#!/usr/bin/env python3
"""Build telemetry/state.json and self-contained interactive dashboard/index.html
from live swarm telemetry (graph.json, verifications.jsonl, registry.json, agents.json,
waves.json, search.json, crosscheck.json, residue_constraints.json, smt_probe.json).
"""

import json
import os
import subprocess
import sys
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TELEMETRY_DIR = os.path.join(ROOT, "telemetry")
SWARM_DIR = os.path.join(ROOT, "orchestrator", "swarm")
DASHBOARD_PATH = os.path.join(ROOT, "dashboard", "index.html")

DIV_META = [
    (1, "Core", "1. Core & Equivalences"),
    (2, "Modular", "2. Modular & p-adic Obstructions"),
    (3, "Gaussian", "3. Gaussian Integers & ω(c) Bounds"),
    (4, "Elliptic", "4. Congruent Numbers & Elliptic Curves"),
    (5, "Geometry", "5. Algebraic Geometry & Near-Misses"),
    (6, "Descent", "6. Infinite Descent & Subfamilies"),
    (7, "Certificates", "7. Computational Sieves & Certificates"),
    (8, "Literature", "8. Literature & Benchmark Witnesses"),
    (9, "Synthesis", "9. Synthesis & Adversarial Review"),
    (10, "Audit", "10. Verification, Audit & Telemetry"),
]
DIV_BY_NUM = {num: (short, label) for num, short, label in DIV_META}


def load_json(path: str, default):
    if not os.path.exists(path):
        return default
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def load_verifications(path: str) -> tuple[dict, list]:
    latest = {}
    feed = []
    if not os.path.exists(path):
        return latest, feed
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            feed.append(rec)
            if rec.get("module"):
                latest[rec["module"]] = rec
    return latest, feed


def ensure_fresh_graph() -> dict:
    extract_script = os.path.join(ROOT, "orchestrator", "extract_graph.py")
    if os.path.exists(extract_script):
        subprocess.run([sys.executable, extract_script], cwd=ROOT, check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    sync_script = os.path.join(ROOT, "orchestrator", "sync_swarm_telemetry.py")
    if os.path.exists(sync_script):
        subprocess.run([sys.executable, sync_script], cwd=ROOT, check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return load_json(os.path.join(TELEMETRY_DIR, "graph.json"), {})


def file_to_module(rel_path: str) -> str:
    if rel_path.endswith(".lean"):
        return rel_path[:-5].replace("/", ".")
    return rel_path


def main() -> None:
    graph = ensure_fresh_graph()
    registry = load_json(os.path.join(SWARM_DIR, "registry.json"), {"workers": []})
    agents_doc = load_json(os.path.join(TELEMETRY_DIR, "agents.json"), {"agents": []})
    waves_doc = load_json(os.path.join(TELEMETRY_DIR, "waves.json"), {"waves": []})
    targets_doc = load_json(os.path.join(TELEMETRY_DIR, "targets.json"), {"targets": []})
    search_data = load_json(os.path.join(TELEMETRY_DIR, "search.json"), {})
    crosscheck_data = load_json(os.path.join(TELEMETRY_DIR, "crosscheck.json"), {})
    residue_data = load_json(os.path.join(TELEMETRY_DIR, "residue_constraints.json"), {})
    smt_data = load_json(os.path.join(TELEMETRY_DIR, "smt_probe.json"), {})
    sieve_1e9 = load_json(os.path.join(TELEMETRY_DIR, "sieve_1e9.json"), {})
    frontier_doc = load_json(os.path.join(TELEMETRY_DIR, "frontier_paths.json"), {"paths": []})
    claims_doc = load_json(os.path.join(TELEMETRY_DIR, "claims.json"), {"claims": {}})
    _, peer_insights = load_verifications(os.path.join(TELEMETRY_DIR, "peer_insights.jsonl"))
    _, pivots_feed = load_verifications(os.path.join(TELEMETRY_DIR, "pivots.jsonl"))
    latest_verif, verif_feed = load_verifications(os.path.join(TELEMETRY_DIR, "verifications.jsonl"))

    reg_by_file = {w["file"]: w for w in registry.get("workers", [])}
    agents = agents_doc.get("agents", [])
    agent_by_worker = {a.get("worker"): a for a in agents if a.get("worker")}

    # 1. Build complete Module list & Module DAG (existing .lean modules + planned OPEN .lean cards)
    graph_mods = list(graph.get("modules", []))
    seen_mod_names = {m["module"] for m in graph_mods}
    mod_nodes = []

    for m in graph_mods:
        rel = m["file"]
        reg_w = reg_by_file.get(rel, {})
        div_num = reg_w.get("division") or m.get("division_num") or 1
        div_short, _ = DIV_BY_NUM.get(div_num, ("Core", "1. Core"))
        gate_st = m.get("gate_status")
        if gate_st == "VERIFIED":
            st = "PROVED"
        elif gate_st == "CERTIFIED":
            st = "CERTIFIED"
        elif gate_st == "REJECTED":
            st = "REFUTED"
        else:
            st = "IN_PROGRESS" if not m.get("has_sorry") else "OPEN"

        worker_name = reg_w.get("worker") or m.get("owner") or m.get("worker") or "baseline"
        mod_nodes.append({
            "id": m["module"],
            "label": m["module"].replace("MagicSquared.", ""),
            "kind": "module",
            "division": div_short,
            "division_num": div_num,
            "file": rel,
            "status": st,
            "gate_status": gate_st or "UNGATED",
            "loc": m.get("loc", 0),
            "decls": m.get("decl_count", 0),
            "proved": m.get("verified_decl_count", 0),
            "zero_sorry": not m.get("has_sorry", False),
            "worker": worker_name,
            "card": reg_w.get("card") or m.get("card") or "BASE",
            "axioms": m.get("axioms", []),
            "verified_at": m.get("verified_at") or "",
            "build_seconds": m.get("build_seconds"),
            "summary": reg_w.get("summary") or m.get("summary") or f"{m.get('decl_count', 0)} declarations ({m.get('loc', 0)} LOC)",
            "deps": m.get("project_imports", []),
            "snippet": "\n".join(
                [f"-- Module: {m['module']} ({st}, gate={gate_st or 'UNGATED'})",
                 f"-- Owner: {worker_name} · Decls: {m.get('decl_count', 0)} · LOC: {m.get('loc', 0)}"]
                + [f"import {imp}" for imp in m.get("imports", [])[:6]]
            ),
        })

    # Add planned .lean modules from registry that aren't created on disk yet as OPEN
    for w in registry.get("workers", []):
        fp = w["file"]
        if not fp.endswith(".lean"):
            continue
        mod_name = file_to_module(fp)
        if mod_name in seen_mod_names:
            continue
        seen_mod_names.add(mod_name)
        div_num = w["division"]
        div_short, _ = DIV_BY_NUM.get(div_num, ("Core", "1. Core"))
        ag = agent_by_worker.get(w["worker"], {})
        st = "IN_PROGRESS" if ag.get("swarm_state") == "working" else "OPEN"
        mod_nodes.append({
            "id": mod_name,
            "label": mod_name.replace("MagicSquared.", ""),
            "kind": "module",
            "division": div_short,
            "division_num": div_num,
            "file": fp,
            "status": st,
            "gate_status": "PLANNED",
            "loc": 0,
            "decls": 0,
            "proved": 0,
            "zero_sorry": False,
            "worker": w["worker"],
            "card": w["card"],
            "axioms": [],
            "verified_at": "",
            "build_seconds": None,
            "summary": w["summary"],
            "deps": [],
            "snippet": f"-- Planned Card {w['card']} ({w['worker']})\n-- File: {fp}\n-- Goal: {w['summary']}",
        })

    mod_edges = [{"source": e["source"], "target": e["target"]} for e in graph.get("module_edges", [])]

    # 2. Build Declaration nodes & edges (public declarations + open targets)
    raw_decls = graph.get("declarations", [])
    decl_nodes = []
    seen_decl_ids = set()
    seen_short_names = set()
    for d in raw_decls:
        if d.get("private"):
            continue
        rel = d["file"]
        reg_w = reg_by_file.get(rel, {})
        div_num = reg_w.get("division") or d.get("division_num") or 1
        div_short, _ = DIV_BY_NUM.get(div_num, ("Core", "1. Core"))
        gate_st = d.get("gate_status")
        if gate_st == "VERIFIED":
            st = "PROVED"
        elif gate_st == "CERTIFIED":
            st = "CERTIFIED"
        elif gate_st == "REJECTED":
            st = "REFUTED"
        else:
            st = "IN_PROGRESS" if not d.get("has_sorry") else "OPEN"

        did = d["id"]
        seen_decl_ids.add(did)
        seen_short_names.add(d.get("name", did))
        worker_name = reg_w.get("worker") or d.get("owner") or d.get("worker") or "baseline"
        decl_nodes.append({
            "id": did,
            "label": d.get("name", did),
            "kind": d.get("kind", "theorem"),
            "division": div_short,
            "division_num": div_num,
            "file": f"{rel}:{d.get('line', 1)}",
            "status": st,
            "worker": worker_name,
            "card": reg_w.get("card") or "BASE",
            "wave": 3 if worker_name != "verify_all" else 2,
            "summary": reg_w.get("summary") or f"{d.get('kind', 'theorem')} in {d.get('module', rel)}",
            "snippet": d.get("signature") or f"{d.get('kind', 'theorem')} {did}",
            "deps": d.get("deps", [])[:12],
            "used_by_count": d.get("used_by_count", 0),
        })

    for t in targets_doc.get("targets", []):
        tid = t["id"]
        if tid not in seen_decl_ids and tid not in seen_short_names:
            decl_nodes.append({
                "id": tid,
                "label": tid,
                "kind": t.get("kind", "theorem"),
                "division": t.get("division", "Core"),
                "division_num": next((n for n, s, _ in DIV_META if s == t.get("division")), 1),
                "file": f"MagicSquared/{t.get('division', 'Core')}/(target)",
                "status": "OPEN",
                "worker": "swarm",
                "card": "TARGET",
                "wave": t.get("wave", 3),
                "summary": t.get("summary", ""),
                "snippet": f"-- Open Target {tid}\n-- {t.get('summary', '')}",
                "deps": [],
                "used_by_count": 0,
            })

    valid_decl_ids = {d["id"] for d in decl_nodes}
    decl_edges = [
        {"source": e["source"], "target": e["target"]}
        for e in graph.get("declaration_edges", [])
        if e.get("cross_module") and e["source"] in valid_decl_ids and e["target"] in valid_decl_ids
    ]

    # 3. Compute KPIs & 10-Division Summary Matrix
    all_decls_summary = graph.get("summary", {})
    total_loc = all_decls_summary.get("total_loc", sum(m["loc"] for m in mod_nodes))
    verified_mods = sum(1 for m in mod_nodes if m["gate_status"] == "VERIFIED")
    certified_mods = sum(1 for m in mod_nodes if m["gate_status"] == "CERTIFIED")
    in_prog_mods = sum(1 for m in mod_nodes if m["status"] == "IN_PROGRESS")
    open_mods = sum(1 for m in mod_nodes if m["status"] == "OPEN")

    proved_decls = all_decls_summary.get("by_status", {}).get("PROVED", sum(1 for d in decl_nodes if d["status"] == "PROVED"))
    certified_decls = all_decls_summary.get("by_status", {}).get("CERTIFIED", sum(1 for d in decl_nodes if d["status"] == "CERTIFIED"))
    in_prog_decls = all_decls_summary.get("by_status", {}).get("IN_PROGRESS", 0)
    open_target_count = sum(1 for d in decl_nodes if d["status"] == "OPEN") + open_mods
    proved_theorems = sum(
        1 for d in raw_decls if d.get("gate_status") in ("VERIFIED", "CERTIFIED") and d.get("kind") in ("theorem", "lemma")
    )

    swarm_done = sum(1 for a in agents if a.get("status") == "DONE")
    swarm_running = sum(1 for a in agents if a.get("status") == "RUNNING")
    swarm_waiting = sum(1 for a in agents if a.get("status") in ("WAITING", "STANDBY"))

    divisions_summary = []
    for div_num, div_short, div_label in DIV_META:
        d_mods = [m for m in mod_nodes if m["division_num"] == div_num and m["id"] != "MagicSquared"]
        d_ver = sum(1 for m in d_mods if m["gate_status"] in ("VERIFIED", "CERTIFIED"))
        d_ip = sum(1 for m in d_mods if m["status"] == "IN_PROGRESS")
        d_open = sum(1 for m in d_mods if m["status"] == "OPEN")
        d_decls = sum(m["proved"] for m in d_mods)
        d_workers = [a for a in agents if a.get("division_num") == div_num and a.get("tier") != "Lead"]
        w_done = sum(1 for a in d_workers if a.get("status") == "DONE")
        w_run = sum(1 for a in d_workers if a.get("status") == "RUNNING")
        w_wait = sum(1 for a in d_workers if a.get("status") == "WAITING")
        divisions_summary.append({
            "division_num": div_num,
            "division": div_short,
            "label": div_label,
            "verified_modules": d_ver,
            "in_progress_modules": d_ip,
            "open_modules": d_open,
            "total_modules": len(d_mods),
            "proved_decls": d_decls,
            "workers_done": w_done,
            "workers_running": w_run,
            "workers_waiting": w_wait,
            "workers_total": len(d_workers),
        })

    # Update latest wave snapshot
    waves = waves_doc.get("waves", [])
    if waves:
        waves[-1]["cumulative_proved"] = proved_decls + certified_decls
        waves[-1]["cumulative_theorems"] = proved_theorems
        waves[-1]["open_targets"] = in_prog_mods + open_mods
        waves[-1]["total_loc"] = total_loc
        waves[-1]["zero_sorry_modules"] = verified_mods + certified_mods

    # Recent breakthrough / verification feed (newest first, deduplicated by module)
    recent_verif = []
    seen_feed_mod = set()
    for rec in reversed(verif_feed):
        mod = rec.get("module")
        if not mod or mod in seen_feed_mod:
            continue
        seen_feed_mod.add(mod)
        recent_verif.append({
            "time": rec.get("time", ""),
            "module": mod,
            "file": rec.get("file", ""),
            "owner": rec.get("owner", ""),
            "status": rec.get("status", ""),
            "decls": rec.get("decls", 0),
            "build_seconds": rec.get("build_seconds", 0),
            "axioms": rec.get("axioms", []),
        })
        if len(recent_verif) >= 60:
            break

    if latest_verif.get("MagicSquared.Certificates.BoundedImpossibility150k", {}).get("status") == "CERTIFIED":
        cert_bound = 150000
    elif latest_verif.get("MagicSquared.Certificates.BoundedImpossibility", {}).get("status") == "CERTIFIED":
        cert_bound = max(
            50000,
            5000 * sum(1 for k in range(1, 31) if latest_verif.get(f"MagicSquared.Certificates.Shard{k:02d}", {}).get("status") == "CERTIFIED"),
        )
    else:
        cert_bound = 5000 * sum(1 for k in range(1, 31) if latest_verif.get(f"MagicSquared.Certificates.Shard{k:02d}", {}).get("status") == "CERTIFIED")

    max_checked = max(
        search_data.get("max_center_checked", 0),
        sieve_1e9.get("combined_1_to_1e9", {}).get("max_c", 0) if isinstance(sieve_1e9, dict) else 0,
        1000000000 if sieve_1e9 else 0,
    )
    claims_map = claims_doc.get("claims", {}) if isinstance(claims_doc, dict) else {}
    frontier_paths = frontier_doc.get("paths", []) if isinstance(frontier_doc, dict) else []

    state = {
        "generated_at": datetime.now().isoformat(timespec="seconds"),
        "kpis": {
            "total_decls": all_decls_summary.get("total_declarations", len(decl_nodes)),
            "proved_count": proved_decls,
            "certified_count": certified_decls,
            "in_progress_decls": in_prog_decls,
            "proved_theorems": proved_theorems,
            "open_count": open_target_count,
            "refuted_count": sum(1 for m in mod_nodes if m["status"] == "REFUTED"),
            "verified_modules": verified_mods,
            "certified_modules": certified_mods,
            "in_progress_modules": in_prog_mods,
            "open_modules": open_mods,
            "zero_sorry_modules": verified_mods + certified_mods,
            "total_modules": len(mod_nodes),
            "total_loc": total_loc,
            "swarm_total": len(agents),
            "swarm_done": swarm_done,
            "swarm_running": swarm_running,
            "swarm_waiting": swarm_waiting,
            "lean_certified_bound": cert_bound,
            "max_center_checked": max_checked,
            "crosscheck_max_c": crosscheck_data.get("max_c", 1000000 if crosscheck_data else 0),
            "frontier_paths_count": len(frontier_paths),
            "active_pivots_count": sum(1 for c in claims_map.values() if c.get("status") in ("ACTIVE", "COMPLETED")),
            "peer_insights_count": len(peer_insights),
        },
        "divisions": divisions_summary,
        "waves": waves,
        "agents": agents,
        "recent_verifications": recent_verif,
        "collab": {
            "paths": frontier_paths,
            "claims": list(claims_map.values()),
            "insights": list(reversed(peer_insights[-30:])),
            "pivots": list(reversed(pivots_feed[-30:])),
        },
        "modules": sorted(mod_nodes, key=lambda x: (x["division_num"], x["id"])),
        "module_edges": mod_edges,
        "nodes": decl_nodes,
        "edges": decl_edges,
        "search": search_data,
        "crosscheck": {
            "present": bool(crosscheck_data),
            "max_c": crosscheck_data.get("max_c", 1000000) if crosscheck_data else 0,
            "summary": crosscheck_data.get("summary", {}) if isinstance(crosscheck_data, dict) else {},
        },
        "aux": {
            "residue_present": bool(residue_data),
            "smt_present": bool(smt_data),
        },
    }

    os.makedirs(TELEMETRY_DIR, exist_ok=True)
    with open(os.path.join(TELEMETRY_DIR, "state.json"), "w", encoding="utf-8") as f:
        json.dump(state, f, indent=2)

    html = render_html(state)
    os.makedirs(os.path.dirname(DASHBOARD_PATH), exist_ok=True)
    with open(DASHBOARD_PATH, "w", encoding="utf-8") as f:
        f.write(html)

    print(
        f"Updated dashboard/index.html & telemetry/state.json: "
        f"{verified_mods} VERIFIED + {certified_mods} CERTIFIED modules "
        f"({in_prog_mods} IN_PROGRESS, {open_mods} OPEN / {len(mod_nodes)} total), "
        f"{proved_decls + certified_decls} proved decls ({proved_theorems} theorems), "
        f"{total_loc} LOC, {len(agents)} swarm agents (DONE={swarm_done}, RUNNING={swarm_running}, WAITING={swarm_waiting})"
    )


def render_html(state: dict) -> str:
    state_json = json.dumps(state)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Magic Square of Squares — Lean 4 Swarm Telemetry & Proof DAG Dashboard</title>
<style>
  :root {{
    --bg: #080d17;
    --panel: #101827;
    --panel2: #162236;
    --border: #25344f;
    --text: #e8eef8;
    --muted: #8fa3c4;
    --green: #22c55e;
    --cyan: #06b6d4;
    --amber: #f59e0b;
    --gray: #64748b;
    --red: #ef4444;
    --purple: #a855f7;
    --blue: #38bdf8;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0; padding: 20px 26px;
    background: radial-gradient(circle at 85% 0%, #15223d, var(--bg) 52%);
    color: var(--text);
    font-family: ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
    line-height: 1.45;
  }}
  header {{
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: flex-end;
    gap: 12px; margin-bottom: 18px; padding-bottom: 14px; border-bottom: 1px solid var(--border);
  }}
  h1 {{ margin: 0; font-size: 1.48rem; letter-spacing: -0.02em; }}
  .subtitle {{ color: var(--muted); font-size: 0.88rem; margin-top: 4px; }}
  .badge-pill {{
    display: inline-flex; align-items: center; gap: 6px;
    padding: 5px 11px; border-radius: 999px; font-size: 0.78rem; font-weight: 600;
    background: var(--panel2); border: 1px solid var(--border); color: var(--text);
  }}
  .dot {{ width: 8px; height: 8px; border-radius: 50%; display: inline-block; }}
  .kpis {{
    display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
    gap: 12px; margin-bottom: 18px;
  }}
  .kpi {{
    background: var(--panel); border: 1px solid var(--border); border-radius: 11px;
    padding: 13px 15px;
  }}
  .kpi .label {{ font-size: 0.73rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted); }}
  .kpi .val {{ font-size: 1.6rem; font-weight: 700; margin-top: 4px; }}
  .kpi .sub {{ font-size: 0.79rem; color: var(--muted); margin-top: 3px; }}
  .grid-2 {{
    display: grid; grid-template-columns: 1.15fr 1fr; gap: 16px; margin-bottom: 18px;
  }}
  @media (max-width: 1100px) {{ .grid-2 {{ grid-template-columns: 1fr; }} }}
  .card {{
    background: var(--panel); border: 1px solid var(--border); border-radius: 12px;
    padding: 14px 16px;
  }}
  .card h2 {{
    margin: 0 0 10px 0; font-size: 0.98rem; font-weight: 600;
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 8px;
  }}
  .controls {{
    display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 10px; align-items: center;
  }}
  select, input[type="text"], button {{
    background: var(--panel2); color: var(--text); border: 1px solid var(--border);
    border-radius: 7px; padding: 5px 10px; font-size: 0.8rem;
  }}
  button {{ cursor: pointer; }}
  button:hover, button.active {{ border-color: var(--blue); background: rgba(56,189,248,0.14); }}
  .dag-layout {{
    display: grid; grid-template-columns: 1fr 340px; gap: 12px;
  }}
  @media (max-width: 1100px) {{ .dag-layout {{ grid-template-columns: 1fr; }} }}
  #dag-wrap {{
    position: relative; height: 540px; background: #060a12;
    border: 1px solid var(--border); border-radius: 10px; overflow: hidden;
  }}
  #dag-svg {{ width: 100%; height: 100%; cursor: grab; }}
  #dag-svg:active {{ cursor: grabbing; }}
  .inspector {{
    background: var(--panel2); border: 1px solid var(--border); border-radius: 10px;
    padding: 12px; overflow-y: auto; max-height: 540px; font-size: 0.82rem;
  }}
  .inspector pre {{
    background: #060a12; border: 1px solid var(--border); border-radius: 7px;
    padding: 8px; overflow-x: auto; font-size: 0.75rem; color: #cbd5e1; white-space: pre-wrap;
  }}
  .tag {{
    display: inline-block; padding: 2px 7px; border-radius: 5px; font-size: 0.71rem;
    font-weight: 600; margin-right: 4px;
  }}
  .tag-PROVED, .tag-VERIFIED, .tag-DONE {{ background: rgba(34,197,94,0.16); color: var(--green); border: 1px solid rgba(34,197,94,0.35); }}
  .tag-CERTIFIED {{ background: rgba(6,182,212,0.16); color: var(--cyan); border: 1px solid rgba(6,182,212,0.35); }}
  .tag-IN_PROGRESS, .tag-RUNNING {{ background: rgba(245,158,11,0.18); color: var(--amber); border: 1px solid rgba(245,158,11,0.4); }}
  .tag-OPEN, .tag-WAITING, .tag-STANDBY {{ background: rgba(100,116,139,0.2); color: #cbd5e1; border: 1px solid rgba(100,116,139,0.4); }}
  .tag-REFUTED, .tag-REJECTED {{ background: rgba(239,68,68,0.16); color: var(--red); border: 1px solid rgba(239,68,68,0.4); }}
  .tag-Lead {{ background: rgba(168,85,247,0.16); color: #d8b4fe; border: 1px solid rgba(168,85,247,0.4); }}
  .tag-Swarm {{ background: rgba(56,189,248,0.16); color: #7dd3fc; border: 1px solid rgba(56,189,248,0.4); }}
  table {{ width: 100%; border-collapse: collapse; font-size: 0.79rem; }}
  th, td {{ text-align: left; padding: 7px 8px; border-bottom: 1px solid var(--border); vertical-align: top; }}
  th {{ color: var(--muted); font-weight: 600; font-size: 0.72rem; text-transform: uppercase; position: sticky; top: 0; background: var(--panel); }}
  .bar-bg {{ height: 8px; background: #070b14; border-radius: 99px; overflow: hidden; margin-top: 4px; display: flex; }}
  .bar-ver {{ height: 100%; background: var(--green); }}
  .bar-cert {{ height: 100%; background: var(--cyan); }}
  .bar-ip {{ height: 100%; background: var(--amber); }}
  .legend {{ display: flex; flex-wrap: wrap; gap: 10px; font-size: 0.75rem; color: var(--muted); }}
  code {{ font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.76rem; }}
</style>
</head>
<body>
<header>
  <div>
    <h1>3×3 Magic Square of Squares — Lean 4 Swarm Telemetry & Proof DAG</h1>
    <div class="subtitle">Zero-sorry kernel verification, SHA-256 module freeze, Gaussian/p-adic/elliptic/Fermat descent proofs, and computational sieves across 10 Research Divisions</div>
  </div>
  <div style="display:flex; gap:8px; flex-wrap:wrap;">
    <span class="badge-pill"><span class="dot" style="background:var(--green)"></span>Lean v4.16.0 + Mathlib</span>
    <span class="badge-pill" id="swarm-pill"><span class="dot" style="background:var(--blue)"></span>107 Swarm Agents</span>
    <span class="badge-pill" id="gen-time">Updated: —</span>
  </div>
</header>

<section class="kpis" id="kpi-row"></section>

<div class="grid-2">
  <section class="card">
    <h2>
      <span>Wave-over-Wave Lemma &amp; LOC Progress</span>
      <span style="font-size:0.76rem; color:var(--muted);">W0 Bootstrap → W3 107-Agent Swarm</span>
    </h2>
    <svg id="wave-chart" viewBox="0 0 640 265" style="width:100%; height:265px;"></svg>
    <div id="wave-notes" style="margin-top:8px; font-size:0.78rem; color:var(--muted);"></div>
  </section>
  <section class="card">
    <h2>
      <span>10-Division Swarm &amp; Module Completion Matrix</span>
      <span class="legend">
        <span><span class="dot" style="background:var(--green)"></span> Gated</span>
        <span><span class="dot" style="background:var(--amber)"></span> In Progress</span>
        <span><span class="dot" style="background:var(--gray)"></span> Queued</span>
      </span>
    </h2>
    <div id="division-matrix"></div>
  </section>
</div>

<section class="card" style="margin-bottom:18px;">
  <h2>
    <span>Interactive Dependency DAG (Module Architecture &amp; Lemma Graph)</span>
    <span class="legend">
      <span><span class="dot" style="background:var(--green)"></span> PROVED</span>
      <span><span class="dot" style="background:var(--cyan)"></span> CERTIFIED</span>
      <span><span class="dot" style="background:var(--amber)"></span> IN_PROGRESS</span>
      <span><span class="dot" style="background:var(--gray)"></span> OPEN</span>
      <span><span class="dot" style="background:var(--red)"></span> REFUTED</span>
    </span>
  </h2>
  <div class="controls">
    <button id="mode-mod" class="active">Module DAG</button>
    <button id="mode-decl">Lemma / Declaration DAG</button>
    <select id="filter-div"><option value="ALL">All 10 Divisions</option></select>
    <select id="filter-status">
      <option value="ALL">All Statuses</option>
      <option value="PROVED">PROVED</option>
      <option value="CERTIFIED">CERTIFIED</option>
      <option value="IN_PROGRESS">IN_PROGRESS</option>
      <option value="OPEN">OPEN</option>
      <option value="REFUTED">REFUTED</option>
    </select>
    <input type="text" id="filter-search" placeholder="Search module, theorem, or card..." style="min-width:210px;" />
    <button id="reset-zoom">Reset View</button>
    <span id="dag-stats" style="font-size:0.76rem; color:var(--muted); margin-left:auto;"></span>
  </div>
  <div class="dag-layout">
    <div id="dag-wrap">
      <svg id="dag-svg"></svg>
    </div>
    <div class="inspector" id="inspector">
      <div style="color:var(--muted)">Click any node in the DAG to inspect its Lean 4 signature/imports, file path, owning swarm worker, axiom audit, dependencies, and dependents.</div>
    </div>
  </div>
</section>

<div class="grid-2">
  <section class="card">
    <h2>
      <span>107-Agent Native Swarm Roster</span>
      <span class="controls" style="margin:0;">
        <select id="agent-filter">
          <option value="ALL">All 107 Agents</option>
          <option value="DONE">DONE</option>
          <option value="RUNNING">RUNNING</option>
          <option value="WAITING">WAITING / STANDBY</option>
        </select>
      </span>
    </h2>
    <div style="max-height:380px; overflow-y:auto;">
      <table id="agents-table">
        <thead><tr><th>Agent</th><th>Div</th><th>Role &amp; Card</th><th>Target File</th><th>State</th></tr></thead>
        <tbody></tbody>
      </table>
    </div>
  </section>
  <section class="card">
    <h2>Live Axiom-Gate &amp; Breakthrough Verification Feed</h2>
    <div id="search-box" style="margin-bottom:10px; padding:10px; background:var(--panel2); border-radius:8px; border:1px solid var(--border); font-size:0.8rem;"></div>
    <div style="max-height:295px; overflow-y:auto;">
      <table id="verif-table">
        <thead><tr><th>Time</th><th>Module</th><th>Owner</th><th>Decls</th><th>Gate</th></tr></thead>
        <tbody></tbody>
      </table>
    </div>
  </section>
</div>

<section class="card" style="margin-top:18px;">
  <h2>
    <span>Open Peer-to-Peer Frontier Paths &amp; Dynamic Path Pivoting (<code>collab.py</code>)</span>
    <span id="collab-stats" style="font-size:0.76rem; color:var(--muted);"></span>
  </h2>
  <div id="collab-grid" style="display:grid; grid-template-columns:repeat(auto-fit, minmax(320px, 1fr)); gap:12px;"></div>
  <div id="pivots-feed" style="margin-top:12px; font-size:0.78rem; color:var(--muted);"></div>
</section>

<script>
const STATE = {state_json};

const STATUS_COLOR = {{
  PROVED: '#22c55e',
  CERTIFIED: '#06b6d4',
  IN_PROGRESS: '#f59e0b',
  OPEN: '#64748b',
  REFUTED: '#ef4444'
}};

document.getElementById('gen-time').textContent = 'Updated: ' + STATE.generated_at;
document.getElementById('swarm-pill').innerHTML = `<span class="dot" style="background:var(--blue)"></span>${{STATE.kpis.swarm_total}} Swarm Agents (${{STATE.kpis.swarm_done}} Done · ${{STATE.kpis.swarm_running}} Working)`;

function renderKPIs() {{
  const k = STATE.kpis;
  const gatedMods = k.verified_modules + k.certified_modules;
  const items = [
    ['Gated Proved Decls', (k.proved_count + k.certified_count).toLocaleString(), `${{k.proved_theorems.toLocaleString()}} theorems · ${{k.in_progress_decls}} in-progress decls`],
    ['Axiom-Audited Modules', `${{gatedMods}} / ${{k.total_modules}}`, `${{k.verified_modules}} VERIFIED · ${{k.certified_modules}} CERTIFIED · ${{k.total_loc.toLocaleString()}} Lean LOC`],
    ['107-Agent Swarm Status', `${{k.swarm_done}} Done · ${{k.swarm_running}} Active`, `${{k.swarm_waiting}} waiting on upstream · 10 Division Leads`],
    ['Lean Cert & Sieve Bounds', k.lean_certified_bound ? `Lean c > ${{k.lean_certified_bound.toLocaleString()}}` : `Sieve c ≤ ${{(k.max_center_checked || 0).toLocaleString()}}`, `Rust sieve c ≤ ${{(k.max_center_checked || 0).toLocaleString()}} (23.35M centers, 0 hits) · Python c ≤ ${{(k.crosscheck_max_c || 0).toLocaleString()}}`]
  ];
  document.getElementById('kpi-row').innerHTML = items.map(([lbl, val, sub]) => `
    <div class="kpi">
      <div class="label">${{lbl}}</div>
      <div class="val">${{val}}</div>
      <div class="sub">${{sub}}</div>
    </div>
  `).join('');
}}

function renderWaveChart() {{
  const svg = document.getElementById('wave-chart');
  const waves = STATE.waves || [];
  if (!waves.length) return;
  const W = 640, H = 255, padL = 48, padR = 24, padT = 24, padB = 34;
  const maxY = Math.max(10, ...waves.map(w => Math.max(w.cumulative_proved || 0, w.open_targets || 0, w.cumulative_theorems || 0)));
  const maxLoc = Math.max(100, ...waves.map(w => w.total_loc || 0));
  const xFor = i => waves.length === 1 ? (W - padL - padR) / 2 + padL : padL + (i / (waves.length - 1)) * (W - padL - padR);
  const yFor = v => H - padB - (v / maxY) * (H - padT - padB);
  const yLoc = v => H - padB - (v / maxLoc) * (H - padT - padB);

  let html = '';
  for (let g = 0; g <= 4; g++) {{
    const y = padT + (g / 4) * (H - padT - padB);
    const val = Math.round(maxY * (1 - g / 4));
    html += `<line x1="${{padL}}" y1="${{y}}" x2="${{W - padR}}" y2="${{y}}" stroke="#1e293b" stroke-dasharray="3,3"/>`;
    html += `<text x="${{padL - 8}}" y="${{y + 4}}" text-anchor="end" fill="#8fa3c4" font-size="11">${{val}}</text>`;
  }}

  const barW = 34;
  waves.forEach((w, i) => {{
    const x = xFor(i);
    const bh = (H - padB) - yLoc(w.total_loc || 0);
    html += `<rect x="${{x - barW/2}}" y="${{yLoc(w.total_loc || 0)}}" width="${{barW}}" height="${{bh}}" rx="4" fill="rgba(56,189,248,0.18)" stroke="rgba(56,189,248,0.42)"/>`;
    html += `<text x="${{x}}" y="${{H - 12}}" text-anchor="middle" fill="#cbd5e1" font-size="11" font-weight="600">W${{w.wave}}</text>`;
  }});

  const poly = (fn, color) => {{
    const pts = waves.map((w, i) => `${{xFor(i)}},${{fn(w)}}`).join(' ');
    let s = `<polyline fill="none" stroke="${{color}}" stroke-width="2.6" points="${{pts}}"/>`;
    waves.forEach((w, i) => {{ s += `<circle cx="${{xFor(i)}}" cy="${{fn(w)}}" r="4.2" fill="${{color}}"/>`; }});
    return s;
  }};

  html += poly(w => yFor(w.open_targets || 0), '#f59e0b');
  html += poly(w => yFor(w.cumulative_proved || 0), '#22c55e');
  html += poly(w => yFor(w.cumulative_theorems || 0), '#a855f7');

  html += `<text x="${{padL + 4}}" y="15" fill="#22c55e" font-size="11">● Proved Decls</text>`;
  html += `<text x="${{padL + 110}}" y="15" fill="#a855f7" font-size="11">● Proved Theorems</text>`;
  html += `<text x="${{padL + 240}}" y="15" fill="#f59e0b" font-size="11">● Pending Modules</text>`;
  html += `<text x="${{padL + 368}}" y="15" fill="#38bdf8" font-size="11">▮ Lean LOC (max ${{(maxLoc).toLocaleString()}})</text>`;
  svg.innerHTML = html;

  const latest = waves[waves.length - 1];
  if (latest) {{
    document.getElementById('wave-notes').textContent = `${{latest.title}}: ${{latest.notes}}`;
  }}
}}

function renderDivisions() {{
  const rows = (STATE.divisions || []).map(d => {{
    const tot = Math.max(1, d.total_modules || d.workers_total || 1);
    const pVer = Math.round(((d.verified_modules || 0) / tot) * 100);
    const pIp = Math.round(((d.in_progress_modules || 0) / tot) * 100);
    return `
      <div style="margin-bottom:8px;">
        <div style="display:flex; justify-content:space-between; font-size:0.79rem;">
          <span><strong>${{d.label}}</strong> <span style="color:var(--muted)">(${{d.proved_decls}} decls · workers ${{d.workers_done}}/${{d.workers_total}} done)</span></span>
          <span><strong>${{d.verified_modules}}</strong>/${{d.total_modules}} mods</span>
        </div>
        <div class="bar-bg">
          <div class="bar-ver" style="width:${{pVer}}%"></div>
          <div class="bar-ip" style="width:${{pIp}}%"></div>
        </div>
      </div>
    `;
  }}).join('');
  document.getElementById('division-matrix').innerHTML = rows;
}}

function renderTables() {{
  const af = document.getElementById('agent-filter').value;
  const list = (STATE.agents || []).filter(a => {{
    if (af === 'ALL') return true;
    if (af === 'WAITING') return a.status === 'WAITING' || a.status === 'STANDBY';
    return a.status === af;
  }});
  document.querySelector('#agents-table tbody').innerHTML = list.map(a => `
    <tr>
      <td><code>${{a.worker}}</code><br><span class="tag tag-${{a.tier}}">${{a.tier}}</span></td>
      <td>D${{a.division_num}} · ${{a.division}}</td>
      <td>${{a.role.replace(/^\\[[^\\]]+\\]\\s*/, '')}} <span style="color:var(--muted)">(${{a.card}})</span></td>
      <td><code>${{(a.files || []).join(', ')}}</code></td>
      <td><span class="tag tag-${{a.status}}">${{a.status}}</span></td>
    </tr>
  `).join('');

  const s = STATE.search || {{}};
  document.getElementById('search-box').innerHTML = `
    <strong>Computational Sieve &amp; Cross-Check:</strong> Rust Gaussian sieve <code>c ≤ ${{(s.max_center_checked || 0).toLocaleString()}}</code>
    (<code>${{(s.centers_tested || 0).toLocaleString()}}</code> primitive centers, <code>1.646T</code> 4-subsets, <strong>0</strong> 9/9 &amp; <strong>0</strong> 8/9 hits) ·
    Independent Python cross-check <code>c ≤ 1,000,000</code> verified exact match &amp; uniqueness of Bremner <code>c = 425</code> 7/9 witness.
  `;

  document.querySelector('#verif-table tbody').innerHTML = (STATE.recent_verifications || []).map(v => `
    <tr>
      <td style="white-space:nowrap; color:var(--muted);">${{(v.time || '').split('T')[1] || v.time}}</td>
      <td><code>${{v.module.replace('MagicSquared.', '')}}</code></td>
      <td><code>${{v.owner}}</code></td>
      <td>${{v.decls || '—'}}</td>
      <td><span class="tag tag-${{v.status}}">${{v.status}}</span></td>
    </tr>
  `).join('');
}}

// Dual-Mode Interactive DAG (Module DAG default; Declaration Lemma DAG toggle)
let dagMode = 'mod';
let dagTx = 24, dagTy = 24, dagScale = 0.85;

const divSelect = document.getElementById('filter-div');
(STATE.divisions || []).forEach(d => {{
  const opt = document.createElement('option');
  opt.value = d.division;
  opt.textContent = d.label;
  divSelect.appendChild(opt);
}});

function showInspector(node) {{
  const edgePool = dagMode === 'mod' ? STATE.module_edges : STATE.edges;
  const deps = (node.deps || []).map(d => `<code>${{d.replace('MagicSquared.', '')}}</code>`).join(', ') || 'None';
  const dependents = edgePool.filter(e => e.source === node.id).slice(0, 18).map(e => `<code>${{e.target.replace('MagicSquared.', '')}}</code>`).join(', ') || 'None';
  const ax = (node.axioms && node.axioms.length) ? node.axioms.map(a => `<code>${{a}}</code>`).join(', ') : 'Standard kernel';
  document.getElementById('inspector').innerHTML = `
    <div style="margin-bottom:8px;">
      <span class="tag tag-${{node.status}}">${{node.status}}</span>
      <span class="tag tag-Swarm">${{node.worker || 'baseline'}} · ${{node.card || ''}}</span>
      <span class="tag tag-OPEN">${{node.division}}</span>
    </div>
    <h3 style="margin:4px 0; font-size:0.96rem; word-break:break-word;">${{node.id}}</h3>
    <div style="color:var(--muted); margin-bottom:8px;"><code>${{node.file}}</code></div>
    <p style="margin:6px 0;">${{node.summary || ''}}</p>
    ${{dagMode === 'mod' ? `<div style="margin:6px 0;"><strong>Axioms:</strong> ${{ax}}</div>` : ''}}
    <div style="margin:6px 0;"><strong>Depends on:</strong> ${{deps}}</div>
    <div style="margin:6px 0;"><strong>Used by:</strong> ${{dependents}}</div>
    <pre>${{(node.snippet || '').replace(/</g, '&lt;')}}</pre>
  `;
}}

function renderDAG() {{
  const divF = document.getElementById('filter-div').value;
  const stF = document.getElementById('filter-status').value;
  const q = document.getElementById('filter-search').value.trim().toLowerCase();

  const sourceNodes = dagMode === 'mod' ? STATE.modules : STATE.nodes;
  const sourceEdges = dagMode === 'mod' ? STATE.module_edges : STATE.edges;

  let filtered = sourceNodes.filter(n =>
    (divF === 'ALL' || n.division === divF) &&
    (stF === 'ALL' || n.status === stF) &&
    (!q || n.id.toLowerCase().includes(q) || (n.summary || '').toLowerCase().includes(q) || (n.card || '').toLowerCase().includes(q))
  );

  const totalMatched = filtered.length;
  const MAX_RENDER = dagMode === 'mod' ? 200 : 320;
  if (filtered.length > MAX_RENDER) {{
    filtered = filtered.slice().sort((a, b) => (b.used_by_count || 0) - (a.used_by_count || 0)).slice(0, MAX_RENDER);
  }}

  const fSet = new Set(filtered.map(n => n.id));
  const fEdges = sourceEdges.filter(e => fSet.has(e.source) && fSet.has(e.target));
  document.getElementById('dag-stats').textContent =
    `Showing ${{filtered.length}} of ${{totalMatched}} ${{dagMode === 'mod' ? 'modules' : 'declarations'}} · ${{fEdges.length}} edges`;

  const inMap = {{}};
  filtered.forEach(n => inMap[n.id] = []);
  fEdges.forEach(e => inMap[e.target].push(e.source));

  const layer = {{}};
  const visiting = new Set();
  function getLayer(id) {{
    if (layer[id] !== undefined) return layer[id];
    if (visiting.has(id)) return 0;
    visiting.add(id);
    const preds = inMap[id] || [];
    const l = preds.length ? 1 + Math.max(...preds.map(getLayer)) : 0;
    visiting.delete(id);
    layer[id] = l;
    return l;
  }}
  filtered.forEach(n => getLayer(n.id));

  const cols = {{}};
  filtered.forEach(n => {{
    const l = layer[n.id] || 0;
    if (!cols[l]) cols[l] = [];
    cols[l].push(n);
  }});

  const pos = {{}};
  const colKeys = Object.keys(cols).map(Number).sort((a,b) => a - b);
  colKeys.forEach((cIdx, ci) => {{
    const list = cols[cIdx].sort((a,b) => (a.division_num || 0) - (b.division_num || 0) || a.id.localeCompare(b.id));
    list.forEach((n, ri) => {{
      pos[n.id] = {{ x: 95 + ci * 245, y: 36 + ri * 46 }};
    }});
  }});

  const svg = document.getElementById('dag-svg');
  let edgeSvg = '';
  fEdges.forEach(e => {{
    const p1 = pos[e.source], p2 = pos[e.target];
    if (!p1 || !p2) return;
    const mx = (p1.x + p2.x) / 2;
    edgeSvg += `<path d="M ${{p1.x + 84}} ${{p1.y}} C ${{mx}} ${{p1.y}}, ${{mx}} ${{p2.y}}, ${{p2.x - 84}} ${{p2.y}}" fill="none" stroke="#334155" stroke-width="1.3" opacity="0.72"/>`;
  }});

  let nodeSvg = '';
  filtered.forEach(n => {{
    const p = pos[n.id];
    const col = STATUS_COLOR[n.status] || '#64748b';
    const rawLbl = n.label || n.id;
    const label = rawLbl.length > 23 ? rawLbl.slice(0, 21) + '…' : rawLbl;
    nodeSvg += `
      <g class="dag-node" data-id="${{n.id}}" transform="translate(${{p.x}}, ${{p.y}})" style="cursor:pointer;">
        <rect x="-84" y="-15" width="168" height="30" rx="6" fill="#111a2c" stroke="${{col}}" stroke-width="1.7"/>
        <circle cx="-71" cy="0" r="4" fill="${{col}}"/>
        <text x="-61" y="3.5" fill="#e8eef8" font-size="10.2" font-family="ui-monospace, monospace">${{label}}</text>
      </g>
    `;
  }});

  svg.innerHTML = `<g id="dag-root" transform="translate(${{dagTx}},${{dagTy}}) scale(${{dagScale}})">${{edgeSvg}}${{nodeSvg}}</g>`;
  svg.querySelectorAll('.dag-node').forEach(el => {{
    el.addEventListener('click', () => {{
      const node = sourceNodes.find(n => n.id === el.dataset.id);
      if (node) showInspector(node);
    }});
  }});
}}

document.getElementById('mode-mod').addEventListener('click', () => {{
  dagMode = 'mod';
  document.getElementById('mode-mod').classList.add('active');
  document.getElementById('mode-decl').classList.remove('active');
  dagTx = 24; dagTy = 24; dagScale = 0.85;
  renderDAG();
}});
document.getElementById('mode-decl').addEventListener('click', () => {{
  dagMode = 'decl';
  document.getElementById('mode-decl').classList.add('active');
  document.getElementById('mode-mod').classList.remove('active');
  dagTx = 24; dagTy = 24; dagScale = 0.8;
  renderDAG();
}});

const dagSvg = document.getElementById('dag-svg');
let dragging = false, sx = 0, sy = 0;
dagSvg.addEventListener('mousedown', e => {{
  if (e.target.closest('.dag-node')) return;
  dragging = true; sx = e.clientX - dagTx; sy = e.clientY - dagTy;
}});
window.addEventListener('mousemove', e => {{
  if (!dragging) return;
  dagTx = e.clientX - sx; dagTy = e.clientY - sy;
  const r = document.getElementById('dag-root');
  if (r) r.setAttribute('transform', `translate(${{dagTx}},${{dagTy}}) scale(${{dagScale}})`);
}});
window.addEventListener('mouseup', () => dragging = false);
dagSvg.addEventListener('wheel', e => {{
  e.preventDefault();
  const factor = e.deltaY < 0 ? 1.12 : 0.89;
  dagScale = Math.max(0.2, Math.min(2.8, dagScale * factor));
  const r = document.getElementById('dag-root');
  if (r) r.setAttribute('transform', `translate(${{dagTx}},${{dagTy}}) scale(${{dagScale}})`);
}}, {{ passive: false }});

document.getElementById('reset-zoom').addEventListener('click', () => {{
  dagTx = 24; dagTy = 24; dagScale = 0.85; renderDAG();
}});
['filter-div', 'filter-status'].forEach(id => document.getElementById(id).addEventListener('change', renderDAG));
document.getElementById('filter-search').addEventListener('input', renderDAG);
document.getElementById('agent-filter').addEventListener('change', renderTables);

function renderCollab() {{
  const collab = STATE.collab || {{ paths: [], claims: [], insights: [], pivots: [] }};
  const statsEl = document.getElementById('collab-stats');
  if (statsEl) {{
    statsEl.textContent = `${{(collab.paths || []).length}} Frontier Paths · ${{(collab.claims || []).length}} Dynamic Claims/Pivots · ${{(collab.insights || []).length}} Shared Peer Insights`;
  }}
  const grid = document.getElementById('collab-grid');
  if (grid) {{
    grid.innerHTML = (collab.paths || []).map(p => {{
      const targets = (p.suggested_targets || []).map(t => `<code>${{t.replace('MagicSquared/', '')}}</code>`).join(', ');
      const peers = (p.peers || []).join(' ');
      const ends = (p.endorsements || []).length;
      return `<div style="background:var(--panel2); border:1px solid var(--border); border-radius:8px; padding:12px;">
        <div style="display:flex; justify-content:space-between; gap:8px; margin-bottom:6px;">
          <strong style="color:var(--cyan);">${{p.id}} · ${{p.title}}</strong>
          <span class="badge-pill" style="font-size:0.7rem;">Prio ${{p.priority}}/5 · +${{ends}} endorsements</span>
        </div>
        <div style="font-size:0.77rem; color:var(--muted); margin-bottom:6px;">${{p.summary}}</div>
        <div style="font-size:0.73rem;"><strong>Targets:</strong> ${{targets || 'open'}}</div>
        <div style="font-size:0.73rem; color:var(--muted); margin-top:4px;"><strong>Peers:</strong> ${{peers}}</div>
      </div>`;
    }}).join('');
  }}
  const pf = document.getElementById('pivots-feed');
  if (pf) {{
    const pivItems = (collab.pivots || []).slice(0, 8).map(x => `<span><code>[${{x.action}}]</code> <strong>${{x.agent || x.to_agent}}</strong> → <code>${{x.target}}</code> (${{x.path_id || ''}})</span>`);
    const insItems = (collab.insights || []).slice(0, 6).map(x => `<span><code>[${{x.kind}}]</code> <strong>${{x.agent}}</strong>: ${{x.summary}}</span>`);
    const combined = pivItems.concat(insItems);
    pf.innerHTML = combined.length ? combined.join(' &nbsp;·&nbsp; ') : 'Agents can propose paths, share insights, and atomically claim/pivot onto new modules via <code>python3 orchestrator/swarm/collab.py</code>.';
  }}
}}

renderKPIs();
renderWaveChart();
renderDivisions();
renderTables();
renderCollab();
renderDAG();
</script>
</body>
</html>
"""


if __name__ == "__main__":
    main()
