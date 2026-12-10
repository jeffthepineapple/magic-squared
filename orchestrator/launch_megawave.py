#!/usr/bin/env python3
"""Launch a full Megawave of parallel Opus & Neon subagents via T3 delegate_task."""

import argparse
import concurrent.futures
import json
import os
import sys
import uuid

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from t3_tools import TARGET_PRESETS, call_acp_mcp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AGENTS_PATH = os.path.join(ROOT, "telemetry", "agents.json")
WAVES_PATH = os.path.join(ROOT, "telemetry", "waves.json")

COMMON_HEADER = """You are {team} ({role} — {model_label}) working in `/home/dill/.t3/projects/magic-squared`.
You are a child subagent: do the work yourself and start no subagents.

SHELL RULES (STRICTLY OBEY):
- NEVER use `$(...)`, backticks, `<(...)`, `if`/`then`/`fi`, `for`/`while`/`case`, `[ ... ]`, `[[ ... ]]`, inline `VAR=val`, or `{{a,b}}`.
- Run commands directly (or write a temporary python helper if needed).

OWNED FILE & LOCK-FREE BUILD RULE (CRITICAL):
- ONLY create/edit `{file}`. Do NOT edit any other `.lean` file or `telemetry/` file.
- NEVER run `lake build` (it locks `.lake`). Verify ONLY by running:
  `python3 orchestrator/check_lean.py {file}`
  until it prints `[PASS]` with exit code 0 and ZERO `sorry`/`admit`.

LEAN IMPORTS RULE:
- NEVER write `import Mathlib`. Use only granular imports (`Mathlib.Tactic.Ring`, `Mathlib.Tactic.Omega`, `Mathlib.Data.ZMod.Basic`, etc.) and already-compiled `MagicSquared.*` modules from earlier waves.
- Read any `MagicSquared.Core.*` files you import first so your names and types match exactly.

"""


def launch_one(wave_num: int, spec: dict) -> dict:
    preset = spec["preset"]
    model_label = "Opus" if preset.startswith("opus") else "Neon"
    header = COMMON_HEADER.format(
        team=spec["team"],
        role=spec["role"],
        model_label=model_label,
        file=spec["file"],
    )
    full_prompt = header + spec["prompt"].strip() + "\n"
    req_id = f"mw{wave_num}-{spec['team']}-{uuid.uuid4().hex[:8]}"
    payload = {
        "task": full_prompt,
        "target": TARGET_PRESETS[preset],
        "mode": "async",
        "clientRequestId": req_id,
    }
    res = call_acp_mcp("delegate_task", payload)
    sc = res.get("structuredContent", {})
    return {
        "wave": wave_num,
        "team": spec["team"],
        "model": model_label,
        "role": spec["role"],
        "files": [spec["file"]],
        "thread": sc.get("link", ""),
        "childThreadId": sc.get("childThreadId", ""),
        "taskId": sc.get("taskId", ""),
        "status": "RUNNING" if sc.get("childThreadId") else "ERROR",
        "error": sc if not sc.get("childThreadId") else None,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Launch a parallel Megawave of subagents")
    parser.add_argument("manifest", help="Path to megawave JSON manifest")
    parser.add_argument("--workers", type=int, default=25, help="Parallel RPC launch workers")
    args = parser.parse_args()

    with open(args.manifest, "r", encoding="utf-8") as f:
        manifest = json.load(f)

    wave_num = manifest["wave"]
    title = manifest["title"]
    specs = manifest["agents"]

    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.workers, len(specs))) as pool:
        futs = [pool.submit(launch_one, wave_num, s) for s in specs]
        for fut in futs:
            results.append(fut.result())

    # Update telemetry/agents.json
    if os.path.exists(AGENTS_PATH):
        with open(AGENTS_PATH, "r", encoding="utf-8") as f:
            agents_data = json.load(f)
    else:
        agents_data = {"agents": []}

    existing_keys = {(a.get("wave"), a.get("team")) for a in agents_data["agents"]}
    for r in results:
        clean_entry = {k: v for k, v in r.items() if k != "error"}
        if (r["wave"], r["team"]) not in existing_keys:
            agents_data["agents"].append(clean_entry)

    with open(AGENTS_PATH, "w", encoding="utf-8") as f:
        json.dump(agents_data, f, indent=2)

    # Update telemetry/waves.json
    if os.path.exists(WAVES_PATH):
        with open(WAVES_PATH, "r", encoding="utf-8") as f:
            waves_data = json.load(f)
    else:
        waves_data = {"waves": []}

    waves_data["waves"] = [w for w in waves_data["waves"] if w.get("wave") != wave_num]
    opus_n = sum(1 for r in results if r["model"] == "Opus")
    neon_n = sum(1 for r in results if r["model"] == "Neon")
    waves_data["waves"].append({
        "wave": wave_num,
        "title": title,
        "timestamp": __import__("datetime").datetime.now().isoformat(timespec="seconds"),
        "status": "IN_PROGRESS",
        "notes": f"Launched {len(results)} parallel subagents ({opus_n} Opus, {neon_n} Neon)",
    })
    with open(WAVES_PATH, "w", encoding="utf-8") as f:
        json.dump(waves_data, f, indent=2)

    ok_count = sum(1 for r in results if r["status"] == "RUNNING")
    print(f"Launched Megawave {wave_num}: {ok_count}/{len(results)} RUNNING ({opus_n} Opus, {neon_n} Neon)")
    for r in results:
        print(f"  [{r['status']}] {r['team']} ({r['model']}) -> {r['files'][0]} | {r['thread']}")
        if r.get("error"):
            print(f"    ERROR: {r['error']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
