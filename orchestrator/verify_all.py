#!/usr/bin/env python3
"""Run the promotion gate (build_module.py) over every MagicSquared module and summarize.

Usage: python3 orchestrator/verify_all.py [--only-unverified]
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
    ap.add_argument("--only-unverified", action="store_true")
    args = ap.parse_args()
    files = sorted(glob.glob(os.path.join(ROOT, "MagicSquared", "**", "*.lean"), recursive=True))
    files = [os.path.relpath(f, ROOT) for f in files if "/Staging/" not in f]
    prior = latest_status()
    results = {}
    for rel in files:
        if args.only_unverified and prior.get(rel) in ("VERIFIED", "CERTIFIED"):
            results[rel] = prior[rel]
            continue
        allow = ["--allow-native"] if "/Certificates/" in rel else []
        p = subprocess.run([sys.executable, os.path.join(ROOT, "orchestrator", "build_module.py"), rel,
                            "--owner", "verify_all", *allow], capture_output=True, text=True, cwd=ROOT)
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
