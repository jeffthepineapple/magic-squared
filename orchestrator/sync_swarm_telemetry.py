#!/usr/bin/env python3
"""Sync telemetry/agents.json and telemetry/waves.json from registry.json, verifications.jsonl, and swarm status."""

import json
import os
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TELEMETRY_DIR = os.path.join(ROOT, "telemetry")
REGISTRY_PATH = os.path.join(ROOT, "orchestrator", "swarm", "registry.json")
VERIF_PATH = os.path.join(TELEMETRY_DIR, "verifications.jsonl")
STATUS_SNAP = "/home/dill/.gemini/antigravity/brain/004abfe4-bed1-4d68-a05d-b6c8bdd8f8c5/.system_generated/steps/426/output.txt"


def load_swarm_members() -> dict:
    if not os.path.exists(STATUS_SNAP):
        return {}
    raw = open(STATUS_SNAP, "r", encoding="utf-8").read()
    idx = raw.find('{"title":')
    if idx < 0:
        return {}
    data = json.loads(raw[idx:].strip())
    return {m["name"]: m for m in data.get("members", [])}


def load_verifications() -> tuple[dict, list]:
    by_file = {}
    events = []
    if os.path.exists(VERIF_PATH):
        for line in open(VERIF_PATH, "r", encoding="utf-8"):
            line = line.strip()
            if not line:
                continue
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            events.append(r)
            if r.get("file"):
                by_file[r["file"]] = r
    return by_file, events


def main() -> None:
    reg = json.load(open(REGISTRY_PATH, "r", encoding="utf-8"))
    members = load_swarm_members()
    by_file, events = load_verifications()

    DIV_NAMES = {
        1: "Core",
        2: "Modular",
        3: "Gaussian",
        4: "Elliptic",
        5: "Geometry",
        6: "Descent",
        7: "Certificates",
        8: "Literature",
        9: "Synthesis",
        10: "Audit",
    }

    agents_out = []
    counts = {"DONE": 0, "RUNNING": 0, "WAITING": 0}
    for w in reg.get("workers", []):
        name = w["worker"]
        fp = w["file"]
        div_num = w["division"]
        card = w["card"]
        m = members.get(name, {})
        m_state = m.get("state", "working")
        vrec = by_file.get(fp)

        is_done = False
        if vrec and vrec.get("status") in ("VERIFIED", "CERTIFIED"):
            is_done = True
        elif not fp.endswith(".lean") and os.path.exists(os.path.join(ROOT, fp)) and name not in ("d7910-9",):
            if name.startswith("lead-"):
                is_done = False
            else:
                is_done = True

        if name.startswith("lead-"):
            status = "RUNNING" if m_state == "working" else "STANDBY"
        elif is_done:
            status = "DONE"
            counts["DONE"] += 1
        elif m_state == "working":
            status = "RUNNING"
            counts["RUNNING"] += 1
        else:
            status = "WAITING"
            counts["WAITING"] += 1

        agents_out.append({
            "wave": 3,
            "worker": name,
            "card": card,
            "division": DIV_NAMES.get(div_num, f"Div{div_num}"),
            "division_num": div_num,
            "model": m.get("model_display_name", "Gemini 4 Carbon (Medium)"),
            "tier": "Lead" if name.startswith("lead-") else "Swarm",
            "role": f"[{name} · {card}] {w['summary']}",
            "files": [fp],
            "status": status,
            "swarm_state": m_state,
            "last_post_time": m.get("last_post_time", ""),
            "gate_status": vrec.get("status") if vrec else None,
            "decls": vrec.get("decls") if vrec else None,
        })

    with open(os.path.join(TELEMETRY_DIR, "agents.json"), "w", encoding="utf-8") as f:
        json.dump({"updated_at": datetime.now().isoformat(timespec="seconds"), "total_swarm_agents": len(agents_out), "agents": agents_out}, f, indent=2)

    waves = [
        {
            "wave": 0,
            "title": "Phase 0 — Lean 4.16 + Mathlib Bootstrap",
            "timestamp": "2026-12-09T19:17:00",
            "status": "DONE",
            "cumulative_proved": 2,
            "cumulative_theorems": 1,
            "open_targets": 22,
            "total_loc": 18,
            "zero_sorry_modules": 1,
            "notes": "Lean v4.16.0 + 6,014 Mathlib cache files + Smoke.lean verified"
        },
        {
            "wave": 1,
            "title": "Wave 1 — Core Foundations & Rust Gaussian Sieve (c <= 5e8)",
            "timestamp": "2026-12-09T19:30:00",
            "status": "DONE",
            "cumulative_proved": 89,
            "cumulative_theorems": 64,
            "open_targets": 18,
            "total_loc": 812,
            "zero_sorry_modules": 5,
            "notes": "Core Basic, Lucas, Primitive, Pythagorean verified + 23.35M centers sieved (c <= 500,000,000)"
        },
        {
            "wave": 2,
            "title": "Wave 2 — Core Extensions & Modular / p-adic Division",
            "timestamp": "2026-12-09T20:08:00",
            "status": "DONE",
            "cumulative_proved": 635,
            "cumulative_theorems": 560,
            "open_targets": 14,
            "total_loc": 5420,
            "zero_sorry_modules": 30,
            "notes": "30 baseline modules gated with SHA-256 freeze & axiom audit (Mod5..Mod32, PrimeMod4, TwoAdicValuations, Ultrametric)"
        },
        {
            "wave": 3,
            "title": "Wave 3 — 107-Agent Native Swarm Across All 10 Research Divisions",
            "timestamp": datetime.now().isoformat(timespec="seconds"),
            "status": "IN_PROGRESS",
            "notes": f"107 swarm agents deployed (10 Division Leads + 97 Workers): {counts['DONE']} tasks DONE, {counts['RUNNING']} actively working, {counts['WAITING']} queued on upstream prerequisites"
        }
    ]
    with open(os.path.join(TELEMETRY_DIR, "waves.json"), "w", encoding="utf-8") as f:
        json.dump({"waves": waves}, f, indent=2)

    print(f"Synced {len(agents_out)} swarm agents: DONE={counts['DONE']}, RUNNING={counts['RUNNING']}, WAITING={counts['WAITING']} (+10 leads), verif_events={len(events)}")


if __name__ == "__main__":
    main()
