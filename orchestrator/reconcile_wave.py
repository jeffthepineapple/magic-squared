#!/usr/bin/env python3
"""Check status of running subagents in a wave once and verify completed Lean files."""

import argparse
import concurrent.futures
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_lean import check_file
from t3_tools import call_acp_mcp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AGENTS_PATH = os.path.join(ROOT, "telemetry", "agents.json")


def check_agent(agent: dict) -> dict:
    tid = agent.get("childThreadId")
    status = agent.get("status")
    if status == "DONE":
        return agent
    t_status = "unknown"
    if tid:
        try:
            res = call_acp_mcp("t3_thread_read", {"threadId": tid})
            t_status = res.get("structuredContent", {}).get("thread", {}).get("status", "unknown")
        except Exception as exc:
            t_status = f"err:{exc}"

    fp = agent["files"][0] if agent.get("files") else ""
    abs_fp = os.path.join(ROOT, fp)
    if fp.endswith(".lean") and os.path.exists(abs_fp) and t_status == "completed":
        ok, msg, _ = check_file(abs_fp)
        agent["status"] = "DONE" if ok else "NEEDS_FIX"
        agent["check_msg"] = msg
    elif t_status in ("failed", "cancelled", "error"):
        agent["status"] = "FAILED"
    elif os.path.exists(abs_fp) and fp.endswith(".lean"):
        agent["thread_status"] = t_status
    else:
        agent["thread_status"] = t_status
    return agent


def main() -> int:
    parser = argparse.ArgumentParser(description="Reconcile a wave's subagents once")
    parser.add_argument("--wave", type=int, required=True)
    args = parser.parse_args()

    with open(AGENTS_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)

    targets = [a for a in data["agents"] if a.get("wave") == args.wave]
    with concurrent.futures.ThreadPoolExecutor(max_workers=12) as pool:
        updated = list(pool.map(check_agent, targets))

    by_key = {(a["wave"], a["team"]): a for a in updated}
    for i, a in enumerate(data["agents"]):
        k = (a.get("wave"), a.get("team"))
        if k in by_key:
            data["agents"][i] = by_key[k]

    with open(AGENTS_PATH, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)

    counts = {}
    for a in updated:
        st = a["status"]
        counts[st] = counts.get(st, 0) + 1
    print(f"Wave {args.wave} summary: {counts}")
    for a in updated:
        extra = a.get("check_msg") or a.get("thread_status", "")
        print(f"  {a['team']} ({a['model']}) [{a['status']}] {a['files'][0]} :: {extra[:90]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
