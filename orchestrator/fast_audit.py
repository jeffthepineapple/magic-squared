#!/usr/bin/env python3
"""Fast (< 10s), flock-safe whole-library verifier for MagicSquared.

Performs two complete verification phases across EVERY gated module in
`telemetry/verifications.jsonl`:

  1. Static & artifact integrity scan:
     - Verifies source `.lean` existence and exact SHA-256 match against the
       frozen gate record in `telemetry/verifications.jsonl`.
     - Verifies compiled `.olean` existence and non-zero size in `.lake/build/lib/`.
     - Strips Lean line comments (`--`) and nested block comments (`/- ... -/`)
       while respecting string and character literals, then scans for zero
       `sorry`/`admit` tokens, zero kernel-bypass or soundness-breaking tokens
       (`skipKernelTC`, `unsafe`, `implemented_by`, `@[extern]`, `@[csimp]`,
       `axiom`, `set_option maxHeartbeats 0`), zero bare `import Mathlib` /
       `import Mathlib.Tactic`, and clean `VERIFIED`/`CERTIFIED` import closure.

  2. Whole-library Lean 4 kernel axiom audit (two metaprograms):
     - Metaprogram 1 imports `MagicSquared` (plus any newly gated `VERIFIED`
       modules not yet integrated into `MagicSquared.lean`) and verifies standard
       Lean kernel `trustLevel` (`<= 1025`), zero declared axioms, and transitive
       `collectAxioms` closure `⊆ {propext, Classical.choice, Quot.sound}` across
       every non-internal constant of every `VERIFIED` module.
     - Metaprogram 2 imports `MagicSquared.CertifiedAll` (plus any newly gated
       `VERIFIED`/`CERTIFIED` modules not yet integrated into `CertifiedAll.lean`)
       and verifies standard Lean kernel `trustLevel` (`<= 1025`), zero declared
       axioms, and transitive `collectAxioms` closure
       `⊆ {propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.ofReduceNat}`
       across every non-internal constant of every gated module in the library.

Writes a comprehensive machine-readable report atomically to `telemetry/fast_audit.json`.

Usage:
  python3 orchestrator/fast_audit.py
  python3 orchestrator/fast_audit.py --out telemetry/fast_audit.json
  python3 orchestrator/fast_audit.py --sequential
"""

from __future__ import annotations

import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime
from typing import Any

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_lean import (  # noqa: E402
    ELAN_BIN,
    LOCK_PATHS,
    ROOT,
    acquire_slot,
    lean_env,
    mem_available_mb,
    release_slot,
)

VERIF_LOG = os.path.join(ROOT, "telemetry", "verifications.jsonl")
DEFAULT_OUT = os.path.join(ROOT, "telemetry", "fast_audit.json")
ROOT_LEAN = os.path.join(ROOT, "MagicSquared.lean")
CERTIFIED_ALL_LEAN = os.path.join(ROOT, "MagicSquared", "CertifiedAll.lean")
LAKE_MANIFEST = os.path.join(ROOT, "lake-manifest.json")

FAST_AUDIT_LOCK = "/tmp/magic_squared_fast_audit.lock"
INTEGRATE_LOCK = "/tmp/magic_squared_integrate.lock"
SCRATCH_DIR = os.path.join(ROOT, "scratch", "w4d910-10")

STD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
NATIVE_AXIOMS = ("Lean.ofReduceBool", "Lean.ofReduceNat")
STD_AXIOM_SET = set(STD_AXIOMS)
CERT_AXIOM_SET = set(STD_AXIOMS) | set(NATIVE_AXIOMS)

CHAR_LIT_RE = re.compile(r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
IMPORT_RE = re.compile(r"^\s*import\s+(\S+)", re.MULTILINE)

BANNED_SOURCE_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bsorry\b"), "forbidden 'sorry' token"),
    (re.compile(r"\badmit\b"), "forbidden 'admit' token"),
    (re.compile(r"\bskipKernelTC\b"), "kernel type-checking bypass (skipKernelTC)"),
    (re.compile(r"\bunsafe\b"), "unsafe definition"),
    (re.compile(r"\bimplemented_by\b"), "implemented_by override"),
    (re.compile(r"@\[\s*extern\b"), "extern override"),
    (re.compile(r"@\[\s*csimp\b"), "csimp compiler override"),
    (re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s", re.MULTILINE), "custom axiom declaration"),
    (re.compile(r"\bset_option\s+maxHeartbeats\s+0\b"), "unbounded set_option maxHeartbeats 0"),
]


def strip_lean_comments_and_literals(source: str) -> str:
    """Strip Lean 4 `--` line comments, nested `/- ... -/` block comments, and
    blank string/character literal interiors while preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                else:
                    out.append("  ")
                i += 2
            elif ch == '"':
                out.append('"')
                in_str = False
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "'":
            m = CHAR_LIT_RE.match(source[i:])
            if m:
                lit = m.group(0)
                out.append("' '")
                i += len(lit)
                continue
        if ch == '"':
            in_str = True
            out.append('"')
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def src_rel_path(mod: str, rec: dict[str, Any]) -> str:
    rel = rec.get("file")
    if isinstance(rel, str) and rel:
        return rel
    return mod.replace(".", "/") + ".lean"


def olean_rel_path(mod: str) -> str:
    return os.path.join(".lake", "build", "lib", *mod.split(".")) + ".olean"


def read_verifications_snapshot() -> tuple[dict[str, dict[str, Any]], int]:
    """Read latest verification record per module under shared locks on
    INTEGRATE_LOCK (if available) and VERIF_LOG."""
    latest: dict[str, dict[str, Any]] = {}
    total_lines = 0
    if not os.path.isfile(VERIF_LOG):
        return latest, 0

    int_fd: int | None = None
    try:
        fd = os.open(INTEGRATE_LOCK, os.O_CREAT | os.O_RDWR, 0o666)
        try:
            fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
            int_fd = fd
        except BlockingIOError:
            os.close(fd)
    except OSError:
        int_fd = None

    try:
        with open(VERIF_LOG, "r", encoding="utf-8") as fh:
            fcntl.flock(fh, fcntl.LOCK_SH)
            try:
                for raw in fh:
                    line = raw.strip()
                    if not line:
                        continue
                    total_lines += 1
                    try:
                        rec = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    mod = rec.get("module")
                    if isinstance(mod, str) and mod:
                        latest[mod] = rec
            finally:
                fcntl.flock(fh, fcntl.LOCK_UN)
    finally:
        if int_fd is not None:
            fcntl.flock(int_fd, fcntl.LOCK_UN)
            os.close(int_fd)

    return latest, total_lines


def read_file_imports(path: str) -> set[str]:
    if not os.path.isfile(path):
        return set()
    with open(path, "r", encoding="utf-8") as fh:
        cleaned = strip_lean_comments_and_literals(fh.read())
    return set(IMPORT_RE.findall(cleaned))


def resolve_lean_path(env: dict[str, str]) -> str:
    """Resolve LEAN_PATH directly from lake-manifest.json in <1ms, falling back
    to `lake env printenv LEAN_PATH` only if manifest directories are absent."""
    if os.path.isfile(LAKE_MANIFEST):
        try:
            with open(LAKE_MANIFEST, "r", encoding="utf-8") as fh:
                manifest = json.load(fh)
            pkg_root = os.path.join(ROOT, manifest.get("packagesDir", ".lake/packages"))
            cand_paths = [
                os.path.join(ROOT, ".lake", "build", "lib", "lean"),
                os.path.join(ROOT, ".lake", "build", "lib"),
            ]
            for pkg in manifest.get("packages", []):
                name = pkg.get("name")
                if name:
                    cand_paths.append(os.path.join(pkg_root, name, ".lake", "build", "lib", "lean"))
                    cand_paths.append(os.path.join(pkg_root, name, ".lake", "build", "lib"))
            existing = [p for p in cand_paths if os.path.isdir(p)]
            if existing and os.path.isdir(os.path.join(ROOT, ".lake", "build", "lib")):
                return ":".join(existing)
        except (OSError, json.JSONDecodeError, KeyError):
            pass

    lake_bin = os.path.join(ELAN_BIN, "lake")
    proc = subprocess.run(
        [lake_bin, "env", "printenv", "LEAN_PATH"],
        env=env,
        capture_output=True,
        text=True,
        cwd=ROOT,
        timeout=60,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        return proc.stdout.strip()
    raise RuntimeError(f"Failed to resolve LEAN_PATH: {proc.stderr.strip()}")


def try_acquire_extra_slot(min_mem_mb: int = 6000) -> int | None:
    """Non-blockingly acquire a second Lean flock slot if sufficient RAM is free.
    Never blocks while holding slot 1, so deadlock is impossible."""
    if mem_available_mb() < min_mem_mb:
        return None
    for lp in LOCK_PATHS:
        fd = os.open(lp, os.O_CREAT | os.O_RDWR, 0o666)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return fd
        except BlockingIOError:
            os.close(fd)
    return None


def render_verified_metaprogram(
    extra_imports: list[str],
    expected_verified_mods: list[str],
) -> str:
    imports = ["import MagicSquared"] + [f"import {m}" for m in extra_imports]
    imports += [
        "import Lean.Util.CollectAxioms",
        "import Lean.Elab.Command",
        "",
        "open Lean Elab Command",
        "",
    ]
    mod_literals = ", ".join(f"`{m}" for m in expected_verified_mods)
    body = f"""#eval show CommandElabM Unit from do
  let env ← getEnv
  IO.println s!"FAST_AUDIT_TRUST {{env.header.trustLevel}}"
  let modData := env.header.moduleData
  let expectedMods : Array Name := #[{mod_literals}]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut st : CollectAxioms.State := {{}}
  let mut modsFound := 0
  let mut totalAllConsts := 0
  let mut totalDecls := 0
  let mut uniqueDecls : NameSet := {{}}
  let mut totalThms := 0
  let mut totalDefns := 0
  let mut totalInducts := 0
  let mut totalCtors := 0
  let mut totalRecs := 0
  let mut totalOpaques := 0
  let mut totalDeclaredAxioms := 0
  for m in expectedMods do
    match env.getModuleIdx? m with
    | none =>
      IO.println s!"FAST_AUDIT_MISSING_MOD {{m}}"
    | some idx =>
      modsFound := modsFound + 1
      let cinfoArr := modData[idx.toNat]!.constants
      let mut modDecls := 0
      let mut modThms := 0
      for cinfo in cinfoArr do
        totalAllConsts := totalAllConsts + 1
        let nm := cinfo.name
        if !nm.isInternal then
          modDecls := modDecls + 1
          totalDecls := totalDecls + 1
          uniqueDecls := uniqueDecls.insert nm
          match cinfo with
          | .thmInfo _    => modThms := modThms + 1; totalThms := totalThms + 1
          | .defnInfo _   => totalDefns := totalDefns + 1
          | .inductInfo _ => totalInducts := totalInducts + 1
          | .ctorInfo _   => totalCtors := totalCtors + 1
          | .recInfo _    => totalRecs := totalRecs + 1
          | .opaqueInfo _ => totalOpaques := totalOpaques + 1
          | .axiomInfo _  =>
            totalDeclaredAxioms := totalDeclaredAxioms + 1
            IO.println s!"FAST_AUDIT_DECLARED_AXIOM {{m}} {{nm}}"
          | .quotInfo _   => pure ()
          let (_, st') := ((CollectAxioms.collect nm).run env).run st
          st := st'
      IO.println s!"FAST_AUDIT_MOD {{m}} {{cinfoArr.size}} {{modDecls}} {{modThms}} -"
  let mut hasDisallowed := false
  for a in st.axioms do
    IO.println s!"FAST_AUDIT_GLOBAL_AXIOM {{a}}"
    if !allowed.contains a then
      hasDisallowed := true
      IO.println s!"FAST_AUDIT_DISALLOWED_AXIOM {{a}}"
  if hasDisallowed then
    for m in expectedMods do
      if let some idx := env.getModuleIdx? m then
        for cinfo in modData[idx.toNat]!.constants do
          let nm := cinfo.name
          if !nm.isInternal then
            let axs ← collectAxioms nm
            for a in axs do
              if !allowed.contains a then
                IO.println s!"FAST_AUDIT_BLAME {{m}} {{nm}} {{a}}"
  IO.println s!"FAST_AUDIT_SUMMARY mods={{modsFound}} expected={{expectedMods.size}} all_consts={{totalAllConsts}} decls={{totalDecls}} unique_decls={{uniqueDecls.size}} thms={{totalThms}} defns={{totalDefns}} inducts={{totalInducts}} ctors={{totalCtors}} recs={{totalRecs}} opaques={{totalOpaques}} declared_axioms={{totalDeclaredAxioms}} visited={{st.visited.size}}"
"""
    return "\n".join(imports) + body


def render_certified_metaprogram(
    extra_imports: list[str],
    verified_mods_in_all: list[str],
    certified_mods: list[str],
) -> str:
    imports = ["import MagicSquared.CertifiedAll"] + [f"import {m}" for m in extra_imports]
    imports += [
        "import Lean.Util.CollectAxioms",
        "import Lean.Elab.Command",
        "",
        "open Lean Elab Command",
        "",
    ]
    ver_literals = ", ".join(f"`{m}" for m in verified_mods_in_all)
    cert_literals = ", ".join(f"`{m}" for m in certified_mods)
    body = f"""#eval show CommandElabM Unit from do
  let env ← getEnv
  IO.println s!"FAST_AUDIT_TRUST {{env.header.trustLevel}}"
  let modData := env.header.moduleData
  let verMods : Array Name := #[{ver_literals}]
  let certMods : Array Name := #[{cert_literals}]
  let stdAllowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let certAllowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound, ``Lean.ofReduceBool, ``Lean.ofReduceNat]
  let mut st : CollectAxioms.State := {{}}
  let mut modsFound := 0
  let mut totalAllConsts := 0
  let mut totalDecls := 0
  let mut uniqueDecls : NameSet := {{}}
  let mut totalThms := 0
  let mut totalDefns := 0
  let mut totalInducts := 0
  let mut totalCtors := 0
  let mut totalRecs := 0
  let mut totalOpaques := 0
  let mut totalDeclaredAxioms := 0
  for m in verMods do
    match env.getModuleIdx? m with
    | none =>
      IO.println s!"FAST_AUDIT_MISSING_MOD {{m}}"
    | some idx =>
      modsFound := modsFound + 1
      let cinfoArr := modData[idx.toNat]!.constants
      let mut modDecls := 0
      let mut modThms := 0
      for cinfo in cinfoArr do
        totalAllConsts := totalAllConsts + 1
        let nm := cinfo.name
        if !nm.isInternal then
          modDecls := modDecls + 1
          totalDecls := totalDecls + 1
          uniqueDecls := uniqueDecls.insert nm
          match cinfo with
          | .thmInfo _    => modThms := modThms + 1; totalThms := totalThms + 1
          | .defnInfo _   => totalDefns := totalDefns + 1
          | .inductInfo _ => totalInducts := totalInducts + 1
          | .ctorInfo _   => totalCtors := totalCtors + 1
          | .recInfo _    => totalRecs := totalRecs + 1
          | .opaqueInfo _ => totalOpaques := totalOpaques + 1
          | .axiomInfo _  =>
            totalDeclaredAxioms := totalDeclaredAxioms + 1
            IO.println s!"FAST_AUDIT_DECLARED_AXIOM {{m}} {{nm}}"
          | .quotInfo _   => pure ()
          let (_, st') := ((CollectAxioms.collect nm).run env).run st
          st := st'
      IO.println s!"FAST_AUDIT_MOD {{m}} {{cinfoArr.size}} {{modDecls}} {{modThms}} -"
  let stdVisited := st.visited
  for a in st.axioms do
    if !stdAllowed.contains a then
      IO.println s!"FAST_AUDIT_VERIFIED_IN_CERT_DISALLOWED {{a}}"
  for m in certMods do
    match env.getModuleIdx? m with
    | none =>
      IO.println s!"FAST_AUDIT_MISSING_MOD {{m}}"
    | some idx =>
      modsFound := modsFound + 1
      let cinfoArr := modData[idx.toNat]!.constants
      let mut modDecls := 0
      let mut modThms := 0
      let mut modSt : CollectAxioms.State := {{ visited := stdVisited, axioms := #[] }}
      for cinfo in cinfoArr do
        totalAllConsts := totalAllConsts + 1
        let nm := cinfo.name
        if !nm.isInternal then
          modDecls := modDecls + 1
          totalDecls := totalDecls + 1
          uniqueDecls := uniqueDecls.insert nm
          match cinfo with
          | .thmInfo _    => modThms := modThms + 1; totalThms := totalThms + 1
          | .defnInfo _   => totalDefns := totalDefns + 1
          | .inductInfo _ => totalInducts := totalInducts + 1
          | .ctorInfo _   => totalCtors := totalCtors + 1
          | .recInfo _    => totalRecs := totalRecs + 1
          | .opaqueInfo _ => totalOpaques := totalOpaques + 1
          | .axiomInfo _  =>
            totalDeclaredAxioms := totalDeclaredAxioms + 1
            IO.println s!"FAST_AUDIT_DECLARED_AXIOM {{m}} {{nm}}"
          | .quotInfo _   => pure ()
          let (_, st') := ((CollectAxioms.collect nm).run env).run st
          st := st'
          let (_, modSt') := ((CollectAxioms.collect nm).run env).run modSt
          modSt := modSt'
      let extraCsv := if modSt.axioms.isEmpty then "-" else String.intercalate "," (modSt.axioms.toList.map toString)
      IO.println s!"FAST_AUDIT_MOD {{m}} {{cinfoArr.size}} {{modDecls}} {{modThms}} {{extraCsv}}"
  let mut hasDisallowed := false
  for a in st.axioms do
    IO.println s!"FAST_AUDIT_GLOBAL_AXIOM {{a}}"
    if !certAllowed.contains a then
      hasDisallowed := true
      IO.println s!"FAST_AUDIT_DISALLOWED_AXIOM {{a}}"
  if hasDisallowed then
    for m in (verMods ++ certMods) do
      if let some idx := env.getModuleIdx? m then
        for cinfo in modData[idx.toNat]!.constants do
          let nm := cinfo.name
          if !nm.isInternal then
            let axs ← collectAxioms nm
            for a in axs do
              if !certAllowed.contains a then
                IO.println s!"FAST_AUDIT_BLAME {{m}} {{nm}} {{a}}"
  IO.println s!"FAST_AUDIT_SUMMARY mods={{modsFound}} expected={{verMods.size + certMods.size}} all_consts={{totalAllConsts}} decls={{totalDecls}} unique_decls={{uniqueDecls.size}} thms={{totalThms}} defns={{totalDefns}} inducts={{totalInducts}} ctors={{totalCtors}} recs={{totalRecs}} opaques={{totalOpaques}} declared_axioms={{totalDeclaredAxioms}} visited={{st.visited.size}}"
"""
    return "\n".join(imports) + body


def parse_metaprogram_output(
    label: str,
    returncode: int,
    stdout: str,
    stderr: str,
    elapsed_s: float,
    allowed_axioms: set[str],
    root_module: str,
    extra_imports: list[str],
) -> dict[str, Any]:
    combined = "\n".join(x for x in (stdout.strip(), stderr.strip()) if x)
    trust_level: int | None = None
    missing_mods: list[str] = []
    declared_axioms: list[dict[str, str]] = []
    global_axioms: list[str] = []
    disallowed_axioms: list[str] = []
    blame: list[dict[str, str]] = []
    mod_stats: dict[str, dict[str, Any]] = {}
    summary_kv: dict[str, int] = {}
    verified_in_cert_disallowed: list[str] = []

    for raw in combined.splitlines():
        line = raw.strip()
        if line.startswith("FAST_AUDIT_TRUST "):
            trust_level = int(line.split()[1])
        elif line.startswith("FAST_AUDIT_MISSING_MOD "):
            missing_mods.append(line.split(maxsplit=1)[1])
        elif line.startswith("FAST_AUDIT_DECLARED_AXIOM "):
            parts = line.split()
            if len(parts) >= 3:
                declared_axioms.append({"module": parts[1], "constant": parts[2]})
        elif line.startswith("FAST_AUDIT_GLOBAL_AXIOM "):
            global_axioms.append(line.split(maxsplit=1)[1])
        elif line.startswith("FAST_AUDIT_DISALLOWED_AXIOM "):
            disallowed_axioms.append(line.split(maxsplit=1)[1])
        elif line.startswith("FAST_AUDIT_VERIFIED_IN_CERT_DISALLOWED "):
            verified_in_cert_disallowed.append(line.split(maxsplit=1)[1])
        elif line.startswith("FAST_AUDIT_BLAME "):
            parts = line.split()
            if len(parts) >= 4:
                blame.append({"module": parts[1], "constant": parts[2], "axiom": parts[3]})
        elif line.startswith("FAST_AUDIT_MOD "):
            parts = line.split()
            if len(parts) >= 6:
                extra_axs = [] if parts[5] == "-" else [x for x in parts[5].split(",") if x]
                mod_stats[parts[1]] = {
                    "all_constants": int(parts[2]),
                    "declarations": int(parts[3]),
                    "theorems": int(parts[4]),
                    "non_std_axioms": sorted(extra_axs),
                }
        elif line.startswith("FAST_AUDIT_SUMMARY "):
            for kv in line[len("FAST_AUDIT_SUMMARY ") :].split():
                if "=" in kv:
                    k, v = kv.split("=", 1)
                    if v.isdigit():
                        summary_kv[k] = int(v)

    unexpected_from_global = sorted(set(global_axioms) - allowed_axioms)
    for ax in unexpected_from_global:
        if ax not in disallowed_axioms:
            disallowed_axioms.append(ax)

    violations: list[str] = []
    if returncode != 0:
        tail = "\n".join(combined.splitlines()[-25:])
        violations.append(f"{label}: Lean exited with rc={returncode}: {tail}")
    if not summary_kv:
        violations.append(f"{label}: missing FAST_AUDIT_SUMMARY output")
    if trust_level is None or trust_level > 1025:
        violations.append(f"{label}: unexpected kernel trustLevel {trust_level} (expected <= 1025)")
    if missing_mods:
        violations.append(f"{label}: modules missing from Lean environment: {missing_mods}")
    if summary_kv and summary_kv.get("mods") != summary_kv.get("expected"):
        violations.append(
            f"{label}: audited {summary_kv.get('mods')} modules != expected {summary_kv.get('expected')}"
        )
    if declared_axioms:
        violations.append(f"{label}: custom axiom declarations present: {declared_axioms[:10]}")
    if verified_in_cert_disallowed:
        violations.append(
            f"{label}: VERIFIED subset used non-standard axioms inside CertifiedAll: {verified_in_cert_disallowed}"
        )
    if disallowed_axioms:
        violations.append(f"{label}: disallowed axioms detected: {disallowed_axioms}")

    return {
        "status": "PASS" if not violations else "FAIL",
        "root_import": root_module,
        "extra_unintegrated_imports": extra_imports,
        "elapsed_seconds": round(elapsed_s, 3),
        "returncode": returncode,
        "kernel_trust_level": trust_level,
        "modules_expected": summary_kv.get("expected", 0),
        "modules_audited": summary_kv.get("mods", 0),
        "declarations_audited": summary_kv.get("decls", 0),
        "unique_declarations": summary_kv.get("unique_decls", 0),
        "all_module_constants": summary_kv.get("all_consts", 0),
        "kind_counts": {
            "theorems": summary_kv.get("thms", 0),
            "definitions": summary_kv.get("defns", 0),
            "inductives": summary_kv.get("inducts", 0),
            "constructors": summary_kv.get("ctors", 0),
            "recursors": summary_kv.get("recs", 0),
            "opaques": summary_kv.get("opaques", 0),
            "declared_axioms": summary_kv.get("declared_axioms", 0),
        },
        "transitive_kernel_constants_visited": summary_kv.get("visited", 0),
        "allowed_axioms": sorted(allowed_axioms),
        "observed_axioms": sorted(set(global_axioms)),
        "disallowed_axioms": sorted(set(disallowed_axioms)),
        "declared_axioms": declared_axioms,
        "blame": blame,
        "violations": violations,
        "_mod_stats": mod_stats,
    }


def run_lean_script(lean_bin: str, env: dict[str, str], mem_mb: int, script_path: str) -> tuple[int, str, str, float]:
    t0 = time.monotonic()
    proc = subprocess.run(
        [lean_bin, f"-M{mem_mb}", script_path],
        env=env,
        capture_output=True,
        text=True,
        cwd=ROOT,
        timeout=300,
    )
    return proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0


def run_audit(mem_mb: int = 3000, force_sequential: bool = False) -> dict[str, Any]:
    t_start = time.monotonic()
    latest, total_log_lines = read_verifications_snapshot()

    verified_gated: list[str] = []
    certified_gated: list[str] = []
    rejected_latest: list[str] = []
    other_latest: dict[str, str] = {}

    for mod in sorted(latest.keys()):
        st = latest[mod].get("status", "")
        if st == "VERIFIED":
            verified_gated.append(mod)
        elif st == "CERTIFIED":
            certified_gated.append(mod)
        elif st == "REJECTED":
            rejected_latest.append(mod)
        else:
            other_latest[mod] = str(st)

    all_gated = sorted(verified_gated + certified_gated)
    gated_status_map = {m: latest[m]["status"] for m in all_gated}

    # --- Phase 1: Static & Artifact Integrity Scan across EVERY gated module ---
    t_static0 = time.monotonic()
    static_violations: list[str] = []
    per_module_records: dict[str, dict[str, Any]] = {}
    sha256_ok_count = 0
    olean_ok_count = 0
    source_clean_count = 0
    imports_clean_count = 0
    total_loc = 0
    importable_modules: set[str] = set()

    for mod in all_gated:
        rec = latest[mod]
        status = rec["status"]
        rel = src_rel_path(mod, rec)
        abs_src = os.path.join(ROOT, rel)
        rel_olean = olean_rel_path(mod)
        abs_olean = os.path.join(ROOT, rel_olean)

        mod_issues: list[str] = []
        src_exists = os.path.isfile(abs_src)
        actual_sha = ""
        expected_sha = rec.get("sha256", "")
        sha_ok = False
        loc = 0
        banned_hits: list[str] = []
        import_hits: list[str] = []
        direct_imports: list[str] = []

        if not src_exists:
            mod_issues.append(f"missing source file: {rel}")
        else:
            with open(abs_src, "rb") as bf:
                raw_bytes = bf.read()
            actual_sha = hashlib.sha256(raw_bytes).hexdigest()
            sha_ok = bool(expected_sha) and (actual_sha == expected_sha)
            if not sha_ok:
                mod_issues.append(
                    f"SHA-256 mismatch (expected {expected_sha[:12]}..., got {actual_sha[:12]}...)"
                )
            src_text = raw_bytes.decode("utf-8", errors="replace")
            loc = len(src_text.splitlines())
            total_loc += loc
            cleaned = strip_lean_comments_and_literals(src_text)

            for pat, desc in BANNED_SOURCE_PATTERNS:
                if pat.search(cleaned):
                    banned_hits.append(desc)

            direct_imports = IMPORT_RE.findall(cleaned)
            for imp in direct_imports:
                if imp in ("Mathlib", "Mathlib.Tactic"):
                    banned_hits.append(f"banned coarse import `{imp}`")
                elif imp == "MagicSquared" or imp.startswith("MagicSquared."):
                    if imp == mod:
                        continue
                    dep_status = gated_status_map.get(imp)
                    if dep_status not in ("VERIFIED", "CERTIFIED"):
                        import_hits.append(f"imports non-gated module `{imp}` (status={dep_status})")
                    elif (
                        status == "VERIFIED"
                        and mod != "MagicSquared.CertifiedAll"
                        and (dep_status == "CERTIFIED" or imp == "MagicSquared.CertifiedAll")
                    ):
                        import_hits.append(f"VERIFIED module imports CERTIFIED module `{imp}`")

        olean_exists = os.path.isfile(abs_olean)
        olean_bytes = os.path.getsize(abs_olean) if olean_exists else 0
        olean_ok = olean_exists and olean_bytes > 0
        if not olean_ok:
            mod_issues.append(f"missing or empty .olean: {rel_olean}")

        if sha_ok:
            sha256_ok_count += 1
        if olean_ok:
            olean_ok_count += 1
            importable_modules.add(mod)
        if src_exists and not banned_hits:
            source_clean_count += 1
        else:
            mod_issues.extend(banned_hits)
        if src_exists and not import_hits:
            imports_clean_count += 1
        else:
            mod_issues.extend(import_hits)

        if mod_issues:
            for issue in mod_issues:
                static_violations.append(f"{mod}: {issue}")

        per_module_records[mod] = {
            "module": mod,
            "file": rel,
            "gated_status": status,
            "owner": rec.get("owner", ""),
            "gated_time": rec.get("time", ""),
            "sha256": actual_sha or expected_sha,
            "sha256_ok": sha_ok,
            "olean_ok": olean_ok,
            "olean_bytes": olean_bytes,
            "lines": loc,
            "source_clean": src_exists and not banned_hits,
            "imports_clean": src_exists and not import_hits,
            "project_imports_count": sum(
                1 for x in direct_imports if x == "MagicSquared" or x.startswith("MagicSquared.")
            ),
            "issues": mod_issues,
        }

    static_elapsed = time.monotonic() - t_static0

    # --- Phase 2: Two Whole-Library Lean 4 Kernel Metaprograms ---
    # Pure VERIFIED modules exclude MagicSquared.CertifiedAll (which is an empty import
    # aggregator over MagicSquared + CERTIFIED shards).
    pure_verified_mods = [m for m in verified_gated if m != "MagicSquared.CertifiedAll"]
    root_lean_imports = read_file_imports(ROOT_LEAN)
    cert_all_imports = read_file_imports(CERTIFIED_ALL_LEAN)

    unintegrated_verified = [
        m for m in pure_verified_mods
        if m != "MagicSquared" and m not in root_lean_imports
    ]
    unintegrated_certified = [
        m for m in certified_gated
        if m not in cert_all_imports
    ]

    # Only emit `import <m>` in the metaprogram for modules whose .olean exists;
    # any module with a missing .olean is already flagged in static_violations AND
    # will also fail `expectedMods` lookup if not imported.
    mp1_extra_imports = [m for m in unintegrated_verified if m in importable_modules]
    mp2_extra_imports = [
        m for m in sorted(set(unintegrated_verified) | set(unintegrated_certified))
        if m in importable_modules
    ]

    os.makedirs(SCRATCH_DIR, exist_ok=True)
    mp1_path = os.path.join(SCRATCH_DIR, "fast_audit_verified.lean")
    mp2_path = os.path.join(SCRATCH_DIR, "fast_audit_certified.lean")

    with open(mp1_path, "w", encoding="utf-8") as f1:
        f1.write(render_verified_metaprogram(mp1_extra_imports, pure_verified_mods))

    # In CertifiedAll metaprogram: verified_gated includes MagicSquared.CertifiedAll
    # (which has 0 constants of its own) plus all pure VERIFIED modules.
    with open(mp2_path, "w", encoding="utf-8") as f2:
        f2.write(render_certified_metaprogram(mp2_extra_imports, verified_gated, certified_gated))

    env = lean_env()
    env["LEAN_PATH"] = resolve_lean_path(env)
    lean_bin = os.path.join(ELAN_BIN, "lean")

    t_lean0 = time.monotonic()
    slot1 = acquire_slot()
    slot2 = None if force_sequential else try_acquire_extra_slot(min_mem_mb=6000)

    if slot2 is not None:
        execution_mode = "parallel_2_slots"

        def _worker(path: str, slot_fd: int) -> tuple[int, str, str, float]:
            try:
                return run_lean_script(lean_bin, env, mem_mb, path)
            finally:
                release_slot(slot_fd)

        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            fut1 = pool.submit(_worker, mp1_path, slot1)
            fut2 = pool.submit(_worker, mp2_path, slot2)
            rc1, out1, err1, dt1 = fut1.result()
            rc2, out2, err2, dt2 = fut2.result()
    else:
        execution_mode = "sequential_1_slot"
        try:
            rc1, out1, err1, dt1 = run_lean_script(lean_bin, env, mem_mb, mp1_path)
            rc2, out2, err2, dt2 = run_lean_script(lean_bin, env, mem_mb, mp2_path)
        finally:
            release_slot(slot1)

    lean_wall_s = time.monotonic() - t_lean0

    mp1_report = parse_metaprogram_output(
        label="verified_metaprogram(MagicSquared)",
        returncode=rc1,
        stdout=out1,
        stderr=err1,
        elapsed_s=dt1,
        allowed_axioms=STD_AXIOM_SET,
        root_module="MagicSquared",
        extra_imports=mp1_extra_imports,
    )
    mp2_report = parse_metaprogram_output(
        label="certified_metaprogram(MagicSquared.CertifiedAll)",
        returncode=rc2,
        stdout=out2,
        stderr=err2,
        elapsed_s=dt2,
        allowed_axioms=CERT_AXIOM_SET,
        root_module="MagicSquared.CertifiedAll",
        extra_imports=mp2_extra_imports,
    )

    mp1_mod_stats = mp1_report.pop("_mod_stats", {})
    mp2_mod_stats = mp2_report.pop("_mod_stats", {})

    for mod, mrec in per_module_records.items():
        kstats = mp2_mod_stats.get(mod) or mp1_mod_stats.get(mod)
        if kstats:
            mrec["kernel_all_constants"] = kstats["all_constants"]
            mrec["kernel_declarations"] = kstats["declarations"]
            mrec["kernel_theorems"] = kstats["theorems"]
            if mrec["gated_status"] == "CERTIFIED":
                mrec["non_std_axioms"] = kstats["non_std_axioms"]
            else:
                mrec["non_std_axioms"] = []
        else:
            mrec["kernel_all_constants"] = 0
            mrec["kernel_declarations"] = 0
            mrec["kernel_theorems"] = 0
            mrec["non_std_axioms"] = []

    all_violations = static_violations + mp1_report["violations"] + mp2_report["violations"]
    passed = len(all_violations) == 0
    total_elapsed = time.monotonic() - t_start

    return {
        "status": "PASS" if passed else "FAIL",
        "all_checks_passed": passed,
        "timestamp": datetime.now().isoformat(timespec="seconds"),
        "elapsed_seconds": round(total_elapsed, 3),
        "timing": {
            "static_scan_seconds": round(static_elapsed, 3),
            "lean_audit_wall_seconds": round(lean_wall_s, 3),
            "verified_metaprogram_seconds": mp1_report["elapsed_seconds"],
            "certified_metaprogram_seconds": mp2_report["elapsed_seconds"],
            "execution_mode": execution_mode,
            "total_seconds": round(total_elapsed, 3),
        },
        "counts": {
            "verifications_log_lines": total_log_lines,
            "gated_modules_total": len(all_gated),
            "verified_modules": len(verified_gated),
            "pure_verified_modules": len(pure_verified_mods),
            "certified_modules": len(certified_gated),
            "rejected_latest_modules": len(rejected_latest),
            "total_lean_lines": total_loc,
            "verified_declarations": mp1_report["declarations_audited"],
            "verified_unique_declarations": mp1_report["unique_declarations"],
            "whole_library_declarations": mp2_report["declarations_audited"],
            "whole_library_unique_declarations": mp2_report["unique_declarations"],
            "whole_library_all_constants": mp2_report["all_module_constants"],
            "whole_library_theorems": mp2_report["kind_counts"]["theorems"],
            "whole_library_definitions": mp2_report["kind_counts"]["definitions"],
            "transitive_kernel_constants_visited": mp2_report["transitive_kernel_constants_visited"],
        },
        "static_integrity": {
            "status": "PASS" if not static_violations else "FAIL",
            "modules_checked": len(all_gated),
            "sha256_verified": sha256_ok_count,
            "olean_verified": olean_ok_count,
            "clean_source_verified": source_clean_count,
            "clean_imports_verified": imports_clean_count,
            "violations": static_violations,
        },
        "root_integration_sync": {
            "magic_squared_lean_synced": len(unintegrated_verified) == 0,
            "certified_all_lean_synced": len(unintegrated_certified) == 0,
            "pending_verified_modules": unintegrated_verified,
            "pending_certified_modules": unintegrated_certified,
        },
        "verified_metaprogram": mp1_report,
        "certified_metaprogram": mp2_report,
        "rejected_modules_in_log": rejected_latest,
        "other_status_in_log": other_latest,
        "violations": all_violations,
        "modules": [per_module_records[m] for m in all_gated],
    }


def write_json_atomic(path: str, payload: dict[str, Any]) -> None:
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    tmp_path = f"{path}.tmp.{os.getpid()}"
    with open(tmp_path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)
        fh.write("\n")
    os.replace(tmp_path, path)


def main() -> int:
    ap = argparse.ArgumentParser(description="Fast (< 10s), flock-safe whole-library Lean 4 auditor")
    ap.add_argument("--out", default=DEFAULT_OUT, help="Output JSON report path (default: telemetry/fast_audit.json)")
    ap.add_argument("--mem-mb", type=int, default=3000, help="Per-process Lean memory limit in MB (default: 3000)")
    ap.add_argument("--sequential", action="store_true", help="Run the two Lean metaprograms sequentially on 1 slot")
    ap.add_argument("--json", action="store_true", help="Print compact JSON summary to stdout")
    args = ap.parse_args()

    lock_fd = os.open(FAST_AUDIT_LOCK, os.O_CREAT | os.O_RDWR, 0o666)
    fcntl.flock(lock_fd, fcntl.LOCK_EX)
    try:
        report = run_audit(mem_mb=args.mem_mb, force_sequential=args.sequential)
        write_json_atomic(args.out, report)
    finally:
        fcntl.flock(lock_fd, fcntl.LOCK_UN)
        os.close(lock_fd)

    if args.json:
        summary = {
            "status": report["status"],
            "elapsed_seconds": report["elapsed_seconds"],
            "counts": report["counts"],
            "verified_axioms": report["verified_metaprogram"]["observed_axioms"],
            "certified_axioms": report["certified_metaprogram"]["observed_axioms"],
            "violations_count": len(report["violations"]),
        }
        print(json.dumps(summary))
    else:
        c = report["counts"]
        t = report["timing"]
        v_ax = ", ".join(report["verified_metaprogram"]["observed_axioms"])
        c_ax = ", ".join(report["certified_metaprogram"]["observed_axioms"])
        print(
            f"[{report['status']}] fast_audit completed in {t['total_seconds']:.2f}s "
            f"(static {t['static_scan_seconds']:.2f}s + Lean {t['lean_audit_wall_seconds']:.2f}s [{t['execution_mode']}])"
        )
        print(
            f"  Gated modules : {c['gated_modules_total']} "
            f"({c['verified_modules']} VERIFIED + {c['certified_modules']} CERTIFIED), "
            f"SHA-256={report['static_integrity']['sha256_verified']}/{c['gated_modules_total']}, "
            f".olean={report['static_integrity']['olean_verified']}/{c['gated_modules_total']}, "
            f"clean-src={report['static_integrity']['clean_source_verified']}/{c['gated_modules_total']}"
        )
        print(
            f"  Declarations  : {c['whole_library_declarations']} non-internal "
            f"({c['whole_library_unique_declarations']} unique, {c['whole_library_theorems']} theorems, "
            f"{c['whole_library_all_constants']} module constants, "
            f"{c['transitive_kernel_constants_visited']} transitive kernel constants visited)"
        )
        print(f"  MagicSquared  : trustLevel={report['verified_metaprogram']['kernel_trust_level']}, axioms={{ {v_ax} }}")
        print(f"  CertifiedAll  : trustLevel={report['certified_metaprogram']['kernel_trust_level']}, axioms={{ {c_ax} }}")
        if report["violations"]:
            print(f"  VIOLATIONS ({len(report['violations'])}):")
            for v in report["violations"][:20]:
                print(f"    - {v}")
        print(f"  Report written: {os.path.relpath(os.path.abspath(args.out), ROOT)}")

    return 0 if report["all_checks_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
