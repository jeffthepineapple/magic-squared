#!/usr/bin/env python3
"""Relaunch any FAILED agents in a Megawave manifest (using opus-claude fallback for failed agy-stream opus)."""

import argparse
import json
import os
import sys
import uuid

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from launch_megawave import COMMON_HEADER
from t3_tools import TARGET_PRESETS, call_acp_mcp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AGENTS_PATH = os.path.join(ROOT, "telemetry", "agents.json")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--wave", type=int, required=True)
    parser.add_argument("--manifest", required=True)
    args = parser.parse_args()

    with open(AGENTS_PATH, "r", encoding="utf-8") as f:
        agents_data = json.load(f)
    with open(args.manifest, "r", encoding="utf-8") as f:
        manifest = json.load(f)

    spec_by_team = {s["team"]: s for s in manifest["agents"]}
    relaunched = 0
    for idx, ag in enumerate(agents_data["agents"]):
        if ag.get("wave") != args.wave or ag.get("status") != "FAILED":
            continue
        spec = spec_by_team.get(ag["team"])
        if not spec:
            continue
        preset = spec["preset"]
        model_label = "Opus" if spec["preset"].startswith("opus") else "Neon"
        full_prompt = COMMON_HEADER.format(
            team=spec["team"], role=spec["role"], model_label=model_label, file=spec["file"]
        ) + spec["prompt"].strip() + "\n"
        req_id = f"mw{args.wave}-{spec['team']}-retry-{uuid.uuid4().hex[:6]}"
        res = call_acp_mcp("delegate_task", {
            "task": full_prompt,
            "target": TARGET_PRESETS[preset],
            "mode": "async",
            "clientRequestId": req_id,
        })
        sc = res.get("structuredContent", {})
        if sc.get("childThreadId"):
            agents_data["agents"][idx]["thread"] = sc.get("link", "")
            agents_data["agents"][idx]["childThreadId"] = sc["childThreadId"]
            agents_data["agents"][idx]["taskId"] = sc.get("taskId", "")
            agents_data["agents"][idx]["status"] = "RUNNING"
            agents_data["agents"][idx]["retried_preset"] = preset
            relaunched += 1
            print(f"Relaunched {spec['team']} ({preset}) -> {sc.get('link', '')}")
        else:
            print(f"Failed to relaunch {spec['team']}: {res}")

    with open(AGENTS_PATH, "w", encoding="utf-8") as f:
        json.dump(agents_data, f, indent=2)
    print(f"Total relaunched: {relaunched}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
