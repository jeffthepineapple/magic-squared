#!/usr/bin/env python3
"""Promotion gate: build a swarm module's .olean (serialized `lake build`) and audit its axioms.

Usage:
  python3 orchestrator/build_module.py MagicSquared/Gaussian/Foo.lean [--allow-native]

Steps:
  1. Source scan: no sorry/admit, no kernel-bypass options, no unsafe/extern tricks.
  2. `lake build MagicSquared.Gaussian.Foo` under ONE global build lock + one shared Lean slot,
     producing the .olean so other workers can `import` the module.
  3. Axiom audit (Lean meta-program): every constant defined in the module may depend only on
     propext / Classical.choice / Quot.sound. Lean.ofReduceBool (native_decide) is accepted only
     with --allow-native and is then reported as CERTIFIED (computationally verified).
  4. Appends one JSON line to telemetry/verifications.jsonl (append-only, locked).

Exit code 0 = VERIFIED or CERTIFIED, 1 = REJECTED.
Once a module is VERIFIED it is FROZEN: others may import it, so do not edit it again.
"""

import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_lean import (  # noqa: E402
    ELAN_BIN,
    ROOT,
    acquire_slot,
    find_forbidden_tokens,
    lean_env,
    release_slot,
    strip_lean_comments,
)

BUILD_LOCK = "/tmp/magic_squared_lake_build.lock"
COLLAB_LOCK = "/tmp/magic_squared_collab.lock"
CLAIMS_JSON = os.path.join(ROOT, "telemetry", "claims.json")
VERIF_LOG = os.path.join(ROOT, "telemetry", "verifications.jsonl")
AUDIT_DIR = os.path.join(ROOT, "scratch", "audit")
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NATIVE_AXIOMS = {"Lean.ofReduceBool", "Lean.ofReduceNat"}
BANNED_SOURCE = [
    (r"\bskipKernelTC\b", "kernel type-checking bypass"),
    (r"\bunsafe\b", "unsafe definitions"),
    (r"\bimplemented_by\b", "implemented_by override"),
    (r"@\[\s*extern", "extern override"),
    (r"^\s*axiom\s", "custom axiom declaration"),
]

AUDIT_TEMPLATE = """import {mod}
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  match env.getModuleIdx? `{mod} with
  | none => logInfo m!"AUDIT_ERROR module not found in environment"
  | some idx =>
    let mut n := 0
    for (nm, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? nm == some idx && !nm.isInternal then
        n := n + 1
        let axs ← collectAxioms nm
        for a in axs do
          if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
            logInfo m!"AUDIT_AXIOM {{nm}} {{a}}"
    logInfo m!"AUDIT_DECLS {{n}}"
"""


def to_module(arg: str) -> tuple[str, str]:
    """Return (module_name, relative_path) for a path or dotted module name."""
    if arg.endswith(".lean"):
        rel = os.path.relpath(os.path.abspath(arg), ROOT)
        mod = rel[: -len(".lean")].replace(os.sep, ".")
    else:
        mod = arg
        rel = arg.replace(".", os.sep) + ".lean"
    return mod, rel


def latest_records() -> dict:
    out = {}
    if not os.path.exists(VERIF_LOG):
        return out
    with open(VERIF_LOG, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            if r.get("module"):
                out[r["module"]] = r
    return out


def olean_files(mod: str) -> list[str]:
    base = os.path.join(ROOT, ".lake", "build", "lib", *mod.split("."))
    return [base + ext for ext in (".olean", ".ilean", ".trace", ".olean.hash", ".ilean.hash")]


def project_imports(cleaned_src: str) -> list[str]:
    return re.findall(r"^\s*import\s+(\S+)", cleaned_src, re.MULTILINE)


def log_record(rec: dict) -> None:
    os.makedirs(os.path.dirname(VERIF_LOG), exist_ok=True)
    with open(VERIF_LOG, "a", encoding="utf-8") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        f.write(json.dumps(rec) + "\n")
        fcntl.flock(f, fcntl.LOCK_UN)


def main() -> int:
    ap = argparse.ArgumentParser(description="Build + axiom-audit one swarm module")
    ap.add_argument("module", help="MagicSquared/Div/File.lean or MagicSquared.Div.File")
    ap.add_argument("--allow-native", action="store_true",
                    help="Accept Lean.ofReduceBool (native_decide); result is CERTIFIED, not VERIFIED")
    ap.add_argument("--owner", default="", help="Worker/team id (recorded in telemetry)")
    ap.add_argument("--reverify", action="store_true",
                    help="(leads / verify_all only) re-gate a module that is already VERIFIED")
    args = ap.parse_args()

    mod, rel = to_module(args.module)
    path = os.path.join(ROOT, rel)
    rec = {"module": mod, "file": rel, "owner": args.owner,
           "time": datetime.now().isoformat(timespec="seconds")}
    prior = latest_records()
    prev = prior.get(mod)
    was_gated = bool(prev and prev.get("status") in ("VERIFIED", "CERTIFIED"))

    def reject(reason: str) -> int:
        rec.update(status="REJECTED", reason=reason[:2000])
        log_record(rec)
        if not was_gated:
            # A rejected module must not stay importable through a stale .olean.
            for p in olean_files(mod):
                if os.path.exists(p):
                    os.remove(p)
        print(f"[REJECTED] {mod}: {reason}")
        return 1

    if not os.path.exists(path):
        return reject(f"file not found: {rel}")

    # Enforce dynamic peer-to-peer claim ownership if present in telemetry/claims.json
    if os.path.exists(CLAIMS_JSON) and not args.reverify and args.owner not in ("", "verify_all", "coordinator"):
        try:
            with open(CLAIMS_JSON, "r", encoding="utf-8") as cf:
                claims_doc = json.load(cf)
            cl = claims_doc.get("claims", {}).get(rel)
            if cl and cl.get("status") == "ACTIVE" and cl.get("agent") != args.owner:
                return reject(
                    f"[CLAIM_CONFLICT] {rel} is dynamically claimed by `{cl.get('agent')}` "
                    f"(path={cl.get('path_id')}). Coordinate via post_message or `collab.py handoff`!"
                )
        except (json.JSONDecodeError, OSError):
            pass

    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()
    rec["sha256"] = sha
    if was_gated and not args.reverify:
        if prev.get("sha256") == sha:
            print(f"[{prev['status']}] {mod}: already gated and unchanged (owner={prev.get('owner')})."
                  f" Nothing to do.")
            return 0
        print(f"[FROZEN] {mod} is already {prev['status']} and FROZEN, but its source differs from the"
              f" gated version. Do NOT edit verified modules: restore it (git show HEAD:{rel} or ask"
              f" your lead) and put new results in a NEW file. Nothing was recorded.")
        return 1
    hits = find_forbidden_tokens(src)
    cleaned = strip_lean_comments(src)
    for pat, what in BANNED_SOURCE:
        if re.search(pat, cleaned, re.MULTILINE):
            hits.append(f"banned construct: {what}")
    for imp in project_imports(cleaned):
        if imp == "Mathlib":
            hits.append("bare `import Mathlib` is banned (memory); import specific Mathlib files")
        elif imp.startswith("MagicSquared") and imp != mod:
            dep = prior.get(imp)
            if not dep or dep.get("status") not in ("VERIFIED", "CERTIFIED"):
                hits.append(f"imports ungated module {imp} (only VERIFIED/CERTIFIED modules may be"
                            f" imported; see python3 orchestrator/swarm/modules.py)")
            elif dep.get("status") == "CERTIFIED" and not args.allow_native:
                hits.append(f"imports CERTIFIED (native_decide) module {imp}; pass --allow-native only"
                            f" if your task card permits computational certificates")
    if hits:
        return reject("; ".join(hits))

    env = lean_env()
    lake_bin = os.path.join(ELAN_BIN, "lake")

    # --- Step 2: serialized lake build -------------------------------------------------------
    t0 = time.monotonic()
    lock_fd = os.open(BUILD_LOCK, os.O_CREAT | os.O_RDWR, 0o666)
    fcntl.flock(lock_fd, fcntl.LOCK_EX)
    slot = acquire_slot()
    try:
        proc = subprocess.run([lake_bin, "build", mod], env=env, capture_output=True, text=True,
                              cwd=ROOT, timeout=240)
    except subprocess.TimeoutExpired:
        release_slot(slot)
        fcntl.flock(lock_fd, fcntl.LOCK_UN)
        os.close(lock_fd)
        return reject("lake build timed out after 240s (split large decide proofs or optimize tactics)")
    release_slot(slot)
    fcntl.flock(lock_fd, fcntl.LOCK_UN)
    os.close(lock_fd)
    build_s = time.monotonic() - t0
    out = "\n".join(x for x in (proc.stdout.strip(), proc.stderr.strip()) if x)
    if proc.returncode != 0:
        tail = "\n".join(out.splitlines()[-40:])
        return reject(f"lake build failed (rc={proc.returncode}):\n{tail}")
    if "declaration uses 'sorry'" in out:
        return reject("build log reports sorry usage")

    # --- Step 3: axiom audit ------------------------------------------------------------------
    os.makedirs(AUDIT_DIR, exist_ok=True)
    audit_path = os.path.join(AUDIT_DIR, mod.replace(".", "_") + "_audit.lean")
    with open(audit_path, "w", encoding="utf-8") as f:
        f.write(AUDIT_TEMPLATE.format(mod=mod))
    slot = acquire_slot()
    try:
        aproc = subprocess.run([lake_bin, "env", "lean", "-M3000", audit_path], env=env,
                               capture_output=True, text=True, cwd=ROOT, timeout=900)
    except subprocess.TimeoutExpired:
        release_slot(slot)
        return reject("axiom audit timed out")
    release_slot(slot)
    aout = "\n".join(x for x in (aproc.stdout.strip(), aproc.stderr.strip()) if x)
    if aproc.returncode != 0 or "AUDIT_DECLS" not in aout:
        return reject(f"axiom audit failed to run:\n{aout[-3000:]}")
    if "AUDIT_ERROR" in aout:
        return reject(f"axiom audit error:\n{aout[-2000:]}")

    decls = int(re.search(r"AUDIT_DECLS (\d+)", aout).group(1))
    extra: dict[str, set[str]] = {}
    for m in re.finditer(r"AUDIT_AXIOM (\S+) (\S+)", aout):
        extra.setdefault(m.group(2), set()).add(m.group(1))
    nonnative = {a: d for a, d in extra.items() if a not in NATIVE_AXIOMS}
    native = {a: d for a, d in extra.items() if a in NATIVE_AXIOMS}
    rec.update(decls=decls, build_seconds=round(build_s, 1))
    if nonnative:
        detail = "; ".join(f"{a} used by {sorted(d)[:5]}" for a, d in nonnative.items())
        return reject(f"non-standard axioms: {detail}")
    if native and not args.allow_native:
        detail = "; ".join(f"{a} used by {sorted(d)[:5]}" for a, d in native.items())
        return reject(f"native_decide axioms not allowed for this module (pass --allow-native only if "
                      f"your task card permits it): {detail}")
    status = "CERTIFIED" if native else "VERIFIED"
    rec.update(status=status, axioms=sorted(STD_AXIOMS | set(native)))
    log_record(rec)

    # Mark any dynamic peer claim on `rel` as COMPLETED in telemetry/claims.json
    if os.path.exists(CLAIMS_JSON):
        try:
            cfd = os.open(COLLAB_LOCK, os.O_CREAT | os.O_RDWR, 0o666)
            fcntl.flock(cfd, fcntl.LOCK_EX)
            with open(CLAIMS_JSON, "r", encoding="utf-8") as cf:
                claims_doc = json.load(cf)
            cl = claims_doc.get("claims", {}).get(rel)
            if cl and cl.get("status") == "ACTIVE":
                cl["status"] = "COMPLETED"
                cl["gate_status"] = status
                cl["completed_at"] = rec["time"]
                cl["updated_at"] = rec["time"]
                tmp_c = CLAIMS_JSON + ".tmp"
                with open(tmp_c, "w", encoding="utf-8") as cf:
                    json.dump(claims_doc, cf, indent=2)
                os.replace(tmp_c, CLAIMS_JSON)
            fcntl.flock(cfd, fcntl.LOCK_UN)
            os.close(cfd)
        except (json.JSONDecodeError, OSError):
            pass

    print(f"[{status}] {mod}: built in {build_s:.1f}s, {decls} declarations, axioms ⊆ "
          f"{{propext, Classical.choice, Quot.sound}}{' + Lean.ofReduceBool' if native else ''}."
          f" Module is now importable and FROZEN.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
