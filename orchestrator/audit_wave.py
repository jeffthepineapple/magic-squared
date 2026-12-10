#!/usr/bin/env python3
"""Check all Lean/search files in any Megawave manifest in parallel and update telemetry/agents.json."""

import argparse
import concurrent.futures
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_lean import check_file

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AGENTS = os.path.join(ROOT, "telemetry", "agents.json")


def test_spec(spec: dict) -> tuple[str, bool, str]:
    fp = os.path.join(ROOT, spec["file"])
    if not os.path.exists(fp):
        return spec["team"], False, "MISSING"
    if fp.endswith(".lean"):
        ok, msg, _ = check_file(fp)
        return spec["team"], ok, msg
    return spec["team"], True, "EXISTS"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--wave", type=int, required=True)
    parser.add_argument("--manifest", required=True)
    args = parser.parse_args()

    with open(args.manifest, "r", encoding="utf-8") as f:
        specs = json.load(f)["agents"]
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(test_spec, specs))

    res_map = {t: (ok, msg) for t, ok, msg in results}
    with open(AGENTS, "r", encoding="utf-8") as f:
        ag_data = json.load(f)
    for ag in ag_data["agents"]:
        if ag.get("wave") == args.wave and ag["team"] in res_map:
            ok, msg = res_map[ag["team"]]
            ag["status"] = "DONE" if ok else "FAILED"
            ag["check_msg"] = msg
    with open(AGENTS, "w", encoding="utf-8") as f:
        json.dump(ag_data, f, indent=2)

    passed = sum(1 for _, ok, _ in results if ok)
    print(f"Megawave {args.wave} audit: {passed}/{len(results)} PASSED")
    for team, ok, msg in results:
        print(f"  [{'PASS' if ok else 'FAIL'}] {team}: {msg[:120]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
