#!/usr/bin/env python3
"""List project modules that are safe to import (VERIFIED/CERTIFIED with a built .olean).

Usage:
  python3 orchestrator/swarm/modules.py                 # table of all gated modules
  python3 orchestrator/swarm/modules.py MagicSquared.Gaussian.Foo   # status of one module
  python3 orchestrator/swarm/modules.py --decls MagicSquared.Modular.Mod24  # theorem/def names (grep)

A module is importable only if its status is VERIFIED or CERTIFIED *and* its .olean exists.
Latest record wins (a later REJECTED overrides an earlier VERIFIED).
"""

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LOG = os.path.join(ROOT, "telemetry", "verifications.jsonl")


def latest_status() -> dict:
    out = {}
    if not os.path.exists(LOG):
        return out
    with open(LOG, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            mod = rec.get("module")
            if mod:
                out[mod] = rec
    return out


def olean_path(mod: str) -> str:
    return os.path.join(ROOT, ".lake", "build", "lib", *mod.split(".")) + ".olean"


def src_path(mod: str) -> str:
    return os.path.join(ROOT, *mod.split(".")) + ".lean"


def importable(rec: dict) -> bool:
    return rec.get("status") in ("VERIFIED", "CERTIFIED") and os.path.exists(olean_path(rec["module"]))


def decls(mod: str) -> None:
    p = src_path(mod)
    if not os.path.exists(p):
        print(f"no source file {p}")
        return
    pat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                     r"(theorem|lemma|def|abbrev|structure|instance|inductive)\s+([^\s:(\[{]+)")
    ns = []
    with open(p, "r", encoding="utf-8") as f:
        for lineno, line in enumerate(f, start=1):
            m = re.match(r"^\s*namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r"^\s*end\s+(\S+)", line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
                continue
            m = pat.match(line)
            if m:
                prefix = ".".join(ns)
                name = f"{prefix}.{m.group(2)}" if prefix else m.group(2)
                print(f"{lineno:5d}  {m.group(1):9s} {name}")


def main() -> int:
    args = sys.argv[1:]
    st = latest_status()
    if args and args[0] == "--decls":
        for mod in args[1:]:
            print(f"== {mod}")
            decls(mod)
        return 0
    if args:
        rc = 0
        for mod in args:
            mod = mod[:-5].replace("/", ".") if mod.endswith(".lean") else mod
            rec = st.get(mod)
            if rec is None:
                print(f"{mod}: NOT GATED (no build_module.py record) -> do not import")
                rc = 1
            else:
                ok = importable(rec)
                print(f"{mod}: {rec.get('status')} owner={rec.get('owner')} "
                      f"olean={'yes' if os.path.exists(olean_path(mod)) else 'no'} "
                      f"-> {'IMPORTABLE' if ok else 'do not import'}")
                rc = rc if ok else 1
        return rc
    rows = sorted(st.values(), key=lambda r: r["module"])
    for rec in rows:
        flag = "IMPORTABLE" if importable(rec) else "-"
        print(f"{rec.get('status', '?'):10s} {flag:10s} {rec['module']}  (owner={rec.get('owner')})")
    print(f"{sum(1 for r in rows if importable(r))} importable / {len(rows)} gated modules")
    return 0


if __name__ == "__main__":
    sys.exit(main())
