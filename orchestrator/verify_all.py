#!/usr/bin/env python3
"""Re-run the promotion gate (build_module.py --reverify) over gated MagicSquared modules.

Usage:
  python3 orchestrator/verify_all.py                    # regression check of every VERIFIED/CERTIFIED module
  python3 orchestrator/verify_all.py --include-ungated  # ALSO gate files with no passing record
                                                        # (end of swarm only: gating freezes files!)
Writes a summary to telemetry/verify_all_summary.json.
"""

import argparse
import glob
import json
import os
import subprocess
import sys
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LOG = os.path.join(ROOT, "telemetry", "verifications.jsonl")


def latest_status() -> dict:
    st = {}
    if os.path.exists(LOG):
        with open(LOG, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line:
                    try:
                        r = json.loads(line)
                    except json.JSONDecodeError:
                        continue
                    st[r.get("file")] = r.get("status")
    return st


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--include-ungated", action="store_true",
                    help="also gate files that have never passed (freezes them!)")
    ap.add_argument("--only-unverified", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    files = sorted(glob.glob(os.path.join(ROOT, "MagicSquared", "**", "*.lean"), recursive=True))
    files = [os.path.relpath(f, ROOT) for f in files if "/Staging/" not in f]
    prior = latest_status()
    results = {}
    for rel in files:
        gated = prior.get(rel) in ("VERIFIED", "CERTIFIED")
        if not gated and not args.include_ungated:
            results[rel] = prior.get(rel) or "UNGATED"
            continue
        if args.only_unverified and gated:
            results[rel] = prior[rel]
            continue
        allow = ["--allow-native"] if ("/Certificates/" in rel or "CertifiedAll.lean" in rel or prior.get(rel) == "CERTIFIED") else []
        p = subprocess.run([sys.executable, os.path.join(ROOT, "orchestrator", "build_module.py"), rel,
                            "--owner", "verify_all", "--reverify", *allow],
                           capture_output=True, text=True, cwd=ROOT)
        line = (p.stdout.strip().splitlines() or ["?"])[0]
        status = line.split("]")[0].lstrip("[") if line.startswith("[") else "ERROR"
        results[rel] = status
        print(f"{status:10s} {rel}", flush=True)
    summary = {"time": datetime.now().isoformat(timespec="seconds"), "results": results,
               "counts": {s: list(results.values()).count(s) for s in set(results.values())}}
    with open(os.path.join(ROOT, "telemetry", "verify_all_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps(summary["counts"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
