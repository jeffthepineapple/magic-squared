#!/usr/bin/env python3
"""Scan Lean 4 modules + telemetry logs to build telemetry/state.json and dashboard/index.html."""

import glob
import json
import os
import re
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.join(ROOT, "MagicSquared")
TELEMETRY_DIR = os.path.join(ROOT, "telemetry")
DASHBOARD_PATH = os.path.join(ROOT, "dashboard", "index.html")

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|structure|abbrev|inductive|instance)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)


def strip_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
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
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def load_json(path: str, default: dict) -> dict:
    if not os.path.exists(path):
        return default
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def infer_division(rel_path: str) -> str:
    parts = rel_path.split(os.sep)
    if len(parts) >= 2 and parts[0] == "MagicSquared":
        if len(parts) == 2:
            return parts[1].replace(".lean", "")
        return parts[1]
    return "Core"


def parse_lean_files(targets_by_id: dict, agent_by_file: dict):
    files = sorted(glob.glob(os.path.join(LEAN_DIR, "**", "*.lean"), recursive=True))
    root_entry = os.path.join(ROOT, "MagicSquared.lean")
    if os.path.exists(root_entry):
        files.append(root_entry)

    decls = []
    module_stats = []
    total_loc = 0

    for fp in files:
        rel = os.path.relpath(fp, ROOT)
        with open(fp, "r", encoding="utf-8") as f:
            raw = f.read()
        clean = strip_comments(raw)
        loc = sum(1 for ln in clean.splitlines() if ln.strip())
        total_loc += loc
        division = infer_division(rel)
        if os.path.basename(fp) == "Smoke.lean":
            continue

        matches = list(DECL_RE.finditer(clean))
        file_has_sorry = bool(re.search(r"\b(sorry|admit)\b", clean))
        agent_meta = agent_by_file.get(rel, {})

        file_decl_count = 0
        file_proved_count = 0

        for idx, m in enumerate(matches):
            kind = m.group(1)
            name = m.group(2)
            start = m.start()
            end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
            body = clean[start:end]
            has_sorry = bool(re.search(r"\b(sorry|admit)\b", body))
            uses_native = "native_decide" in body

            if has_sorry:
                status = "OPEN"
            elif uses_native:
                status = "CERTIFIED"
            else:
                status = "PROVED"

            tmeta = targets_by_id.get(name, {})
            model = agent_meta.get("model") or tmeta.get("model") or ("Opus" if division in ("Gaussian", "Elliptic", "Descent", "Audit") else "Neon")
            wave = agent_meta.get("wave") or tmeta.get("wave") or 1
            summary = tmeta.get("summary") or f"{kind} {name} in {rel}"

            snippet_lines = [ln for ln in body.splitlines() if ln.strip()][:8]
            snippet = "\n".join(snippet_lines)

            decls.append({
                "id": name,
                "kind": kind,
                "division": division,
                "file": rel,
                "status": status,
                "wave": wave,
                "model": model,
                "summary": summary,
                "snippet": snippet,
                "body": body,
                "deps": [],
            })
            file_decl_count += 1
            if status in ("PROVED", "CERTIFIED"):
                file_proved_count += 1

        module_stats.append({
            "file": rel,
            "division": division,
            "loc": loc,
            "decls": file_decl_count,
            "proved": file_proved_count,
            "zero_sorry": not file_has_sorry,
        })

    return decls, module_stats, total_loc


def build_dag(decls: list, targets: list) -> tuple[list, list]:
    seen_ids = {d["id"] for d in decls}
    all_nodes = list(decls)

    for t in targets:
        if t["id"] not in seen_ids:
            all_nodes.append({
                "id": t["id"],
                "kind": t.get("kind", "theorem"),
                "division": t["division"],
                "file": f"MagicSquared/{t['division']}/(planned)",
                "status": t.get("status", "OPEN"),
                "wave": t.get("wave", 1),
                "model": t.get("model", "Opus"),
                "summary": t.get("summary", ""),
                "snippet": f"-- Target {t.get('kind', 'theorem')} {t['id']}\n-- {t.get('summary', '')}",
                "body": "",
                "deps": [],
            })
            seen_ids.add(t["id"])

    known_names = [n["id"] for n in all_nodes]
    token_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\b")
    known_set = set(known_names)
    edges = []
    seen_edges = set()

    for n in all_nodes:
        body = n.get("body", "")
        if not body:
            continue
        tokens = set(token_re.findall(body))
        deps = sorted(tok for tok in tokens if tok in known_set and tok != n["id"])
        n["deps"] = deps
        for d in deps:
            key = (d, n["id"])
            if key not in seen_edges:
                seen_edges.add(key)
                edges.append({"source": d, "target": n["id"]})

    for n in all_nodes:
        n.pop("body", None)

    return all_nodes, edges


def main():
    targets_data = load_json(os.path.join(TELEMETRY_DIR, "targets.json"), {"targets": []})
    waves_data = load_json(os.path.join(TELEMETRY_DIR, "waves.json"), {"waves": []})
    agents_data = load_json(os.path.join(TELEMETRY_DIR, "agents.json"), {"agents": []})
    search_data = load_json(os.path.join(TELEMETRY_DIR, "search.json"), {})

    targets = targets_data.get("targets", [])
    targets_by_id = {t["id"]: t for t in targets}

    agents = agents_data.get("agents", [])
    agent_by_file = {}
    for a in agents:
        for fp in a.get("files", []):
            agent_by_file[fp] = a

    decls, module_stats, total_loc = parse_lean_files(targets_by_id, agent_by_file)
    nodes, edges = build_dag(decls, targets)

    proved_nodes = [n for n in nodes if n["status"] == "PROVED"]
    certified_nodes = [n for n in nodes if n["status"] == "CERTIFIED"]
    open_nodes = [n for n in nodes if n["status"] in ("OPEN", "IN_PROGRESS")]
    refuted_nodes = [n for n in nodes if n["status"] == "REFUTED"]

    proved_theorems = [n for n in proved_nodes + certified_nodes if n["kind"] in ("theorem", "lemma")]

    waves = waves_data.get("waves", [])
    # Update latest wave snapshot metrics if waves exist
    if waves:
        waves[-1]["cumulative_proved"] = len(proved_nodes) + len(certified_nodes)
        waves[-1]["cumulative_theorems"] = len(proved_theorems)
        waves[-1]["open_targets"] = len(open_nodes)
        waves[-1]["total_loc"] = total_loc
        waves[-1]["zero_sorry_modules"] = sum(1 for m in module_stats if m["zero_sorry"])

    state = {
        "generated_at": datetime.now().isoformat(timespec="seconds"),
        "kpis": {
            "total_decls": len(nodes),
            "proved_count": len(proved_nodes),
            "certified_count": len(certified_nodes),
            "proved_theorems": len(proved_theorems),
            "open_count": len(open_nodes),
            "refuted_count": len(refuted_nodes),
            "zero_sorry_modules": sum(1 for m in module_stats if m["zero_sorry"]),
            "total_modules": len(module_stats),
            "total_loc": total_loc,
            "opus_runs": sum(1 for a in agents if a.get("model") == "Opus"),
            "neon_runs": sum(1 for a in agents if a.get("model") == "Neon"),
            "max_center_checked": search_data.get("max_center_checked", 0),
        },
        "waves": waves,
        "agents": agents,
        "modules": module_stats,
        "search": search_data,
        "nodes": nodes,
        "edges": edges,
    }

    os.makedirs(TELEMETRY_DIR, exist_ok=True)
    with open(os.path.join(TELEMETRY_DIR, "state.json"), "w", encoding="utf-8") as f:
        json.dump(state, f, indent=2)

    html = render_html(state)
    os.makedirs(os.path.dirname(DASHBOARD_PATH), exist_ok=True)
    with open(DASHBOARD_PATH, "w", encoding="utf-8") as f:
        f.write(html)
    print(
        f"Updated dashboard: {len(proved_nodes)} PROVED, {len(certified_nodes)} CERTIFIED, "
        f"{len(open_nodes)} OPEN, {len(edges)} DAG edges, {total_loc} LOC"
    )


def render_html(state: dict) -> str:
    state_json = json.dumps(state)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Magic Square of Squares — Lean 4 Swarm Dashboard</title>
<style>
  :root {{
    --bg: #0b101b;
    --panel: #121928;
    --panel2: #172134;
    --border: #26324b;
    --text: #e6edf7;
    --muted: #8fa1c0;
    --green: #22c55e;
    --cyan: #06b6d4;
    --amber: #f59e0b;
    --gray: #64748b;
    --red: #ef4444;
    --opus: #a855f7;
    --neon: #38bdf8;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0; padding: 20px 24px;
    background: radial-gradient(circle at top right, #131d33, var(--bg) 55%);
    color: var(--text);
    font-family: ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
    line-height: 1.45;
  }}
  header {{
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: flex-end;
    gap: 12px; margin-bottom: 18px; padding-bottom: 14px; border-bottom: 1px solid var(--border);
  }}
  h1 {{ margin: 0; font-size: 1.45rem; letter-spacing: -0.02em; }}
  .subtitle {{ color: var(--muted); font-size: 0.88rem; margin-top: 4px; }}
  .badge-pill {{
    display: inline-flex; align-items: center; gap: 6px;
    padding: 4px 10px; border-radius: 999px; font-size: 0.78rem; font-weight: 600;
    background: var(--panel2); border: 1px solid var(--border); color: var(--text);
  }}
  .dot {{ width: 8px; height: 8px; border-radius: 50%; display: inline-block; }}
  .kpis {{
    display: grid; grid-template-columns: repeat(auto-fit, minmax(175px, 1fr));
    gap: 12px; margin-bottom: 18px;
  }}
  .kpi {{
    background: var(--panel); border: 1px solid var(--border); border-radius: 10px;
    padding: 12px 14px;
  }}
  .kpi .label {{ font-size: 0.74rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--muted); }}
  .kpi .val {{ font-size: 1.55rem; font-weight: 700; margin-top: 4px; }}
  .kpi .sub {{ font-size: 0.78rem; color: var(--muted); margin-top: 2px; }}

  .grid-2 {{
    display: grid; grid-template-columns: 1.25fr 1fr; gap: 16px; margin-bottom: 18px;
  }}
  @media (max-width: 1050px) {{ .grid-2 {{ grid-template-columns: 1fr; }} }}

  .card {{
    background: var(--panel); border: 1px solid var(--border); border-radius: 12px;
    padding: 14px 16px;
  }}
  .card h2 {{
    margin: 0 0 10px 0; font-size: 1rem; font-weight: 600;
    display: flex; justify-content: space-between; align-items: center; gap: 8px;
  }}
  .controls {{
    display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 10px; align-items: center;
  }}
  select, input[type="text"], button {{
    background: var(--panel2); color: var(--text); border: 1px solid var(--border);
    border-radius: 7px; padding: 5px 10px; font-size: 0.8rem;
  }}
  button {{ cursor: pointer; }}
  button:hover {{ border-color: var(--neon); }}

  .dag-layout {{
    display: grid; grid-template-columns: 1fr 310px; gap: 12px;
  }}
  @media (max-width: 1050px) {{ .dag-layout {{ grid-template-columns: 1fr; }} }}

  #dag-wrap {{
    position: relative; height: 500px; background: #080c15;
    border: 1px solid var(--border); border-radius: 10px; overflow: hidden;
  }}
  #dag-svg {{ width: 100%; height: 100%; cursor: grab; }}
  #dag-svg:active {{ cursor: grabbing; }}

  .inspector {{
    background: var(--panel2); border: 1px solid var(--border); border-radius: 10px;
    padding: 12px; overflow-y: auto; max-height: 500px; font-size: 0.83rem;
  }}
  .inspector pre {{
    background: #080c15; border: 1px solid var(--border); border-radius: 7px;
    padding: 8px; overflow-x: auto; font-size: 0.75rem; color: #cbd5e1;
  }}
  .tag {{
    display: inline-block; padding: 2px 7px; border-radius: 5px; font-size: 0.72rem;
    font-weight: 600; margin-right: 4px;
  }}
  .tag-PROVED {{ background: rgba(34,197,94,0.16); color: var(--green); border: 1px solid rgba(34,197,94,0.35); }}
  .tag-CERTIFIED {{ background: rgba(6,182,212,0.16); color: var(--cyan); border: 1px solid rgba(6,182,212,0.35); }}
  .tag-OPEN {{ background: rgba(100,116,139,0.2); color: #cbd5e1; border: 1px solid rgba(100,116,139,0.4); }}
  .tag-IN_PROGRESS {{ background: rgba(245,158,11,0.18); color: var(--amber); border: 1px solid rgba(245,158,11,0.4); }}
  .tag-REFUTED {{ background: rgba(239,68,68,0.16); color: var(--red); border: 1px solid rgba(239,68,68,0.4); }}
  .tag-Opus {{ background: rgba(168,85,247,0.16); color: #d8b4fe; border: 1px solid rgba(168,85,247,0.4); }}
  .tag-Neon {{ background: rgba(56,189,248,0.16); color: #7dd3fc; border: 1px solid rgba(56,189,248,0.4); }}

  table {{ width: 100%; border-collapse: collapse; font-size: 0.8rem; }}
  th, td {{ text-align: left; padding: 7px 8px; border-bottom: 1px solid var(--border); }}
  th {{ color: var(--muted); font-weight: 600; font-size: 0.74rem; text-transform: uppercase; }}
  .bar-bg {{ height: 7px; background: #0b101b; border-radius: 99px; overflow: hidden; margin-top: 4px; }}
  .bar-fill {{ height: 100%; background: linear-gradient(90deg, var(--neon), var(--green)); }}
  .legend {{ display: flex; flex-wrap: wrap; gap: 10px; font-size: 0.76rem; color: var(--muted); }}
</style>
</head>
<body>
<header>
  <div>
    <h1>3×3 Magic Square of Squares — Lean 4 Swarm Telemetry</h1>
    <div class="subtitle">Multi-wave Opus &amp; Neon theorem proving, Gaussian/modular obstructions, elliptic curves, and Rust sieve certificates</div>
  </div>
  <div style="display:flex; gap:8px; flex-wrap:wrap;">
    <span class="badge-pill"><span class="dot" style="background:var(--opus)"></span>Claude Opus 5.5</span>
    <span class="badge-pill"><span class="dot" style="background:var(--neon)"></span>Gemini 4 Neon</span>
    <span class="badge-pill" id="gen-time">Updated: —</span>
  </div>
</header>

<section class="kpis" id="kpi-row"></section>

<div class="grid-2">
  <section class="card">
    <h2>Wave-over-Wave Lemma &amp; LOC Progress</h2>
    <svg id="wave-chart" viewBox="0 0 640 250" style="width:100%; height:250px;"></svg>
  </section>
  <section class="card">
    <h2>Division Completion Matrix</h2>
    <div id="division-matrix"></div>
  </section>
</div>

<section class="card" style="margin-bottom:18px;">
  <h2>
    <span>Interactive Lemma Dependency DAG</span>
    <span class="legend">
      <span><span class="dot" style="background:var(--green)"></span> PROVED</span>
      <span><span class="dot" style="background:var(--cyan)"></span> CERTIFIED</span>
      <span><span class="dot" style="background:var(--amber)"></span> IN_PROGRESS</span>
      <span><span class="dot" style="background:var(--gray)"></span> OPEN</span>
      <span><span class="dot" style="background:var(--red)"></span> REFUTED</span>
    </span>
  </h2>
  <div class="controls">
    <select id="filter-div"><option value="ALL">All Divisions</option></select>
    <select id="filter-status">
      <option value="ALL">All Statuses</option>
      <option value="PROVED">PROVED</option>
      <option value="CERTIFIED">CERTIFIED</option>
      <option value="OPEN">OPEN</option>
      <option value="IN_PROGRESS">IN_PROGRESS</option>
      <option value="REFUTED">REFUTED</option>
    </select>
    <input type="text" id="filter-search" placeholder="Search theorem or def..." />
    <button id="reset-zoom">Reset View</button>
  </div>
  <div class="dag-layout">
    <div id="dag-wrap">
      <svg id="dag-svg"></svg>
    </div>
    <div class="inspector" id="inspector">
      <div style="color:var(--muted)">Click any node in the Lemma DAG to inspect its Lean 4 signature, division, dependencies, and proving subagent.</div>
    </div>
  </div>
</section>

<div class="grid-2">
  <section class="card">
    <h2>Opus &amp; Neon Subagent Swarm Log</h2>
    <div style="max-height:340px; overflow-y:auto;">
      <table id="agents-table">
        <thead><tr><th>Wave</th><th>Model</th><th>Role</th><th>Owned Files</th><th>Status</th></tr></thead>
        <tbody></tbody>
      </table>
    </div>
  </section>
  <section class="card">
    <h2>Lean Modules &amp; Computational Sieve</h2>
    <div id="search-box" style="margin-bottom:12px; padding:10px; background:var(--panel2); border-radius:8px; border:1px solid var(--border); font-size:0.82rem;"></div>
    <div style="max-height:260px; overflow-y:auto;">
      <table id="modules-table">
        <thead><tr><th>Module</th><th>Division</th><th>Proved/Decls</th><th>LOC</th><th>Guard</th></tr></thead>
        <tbody></tbody>
      </table>
    </div>
  </section>
</div>

<script>
const STATE = {state_json};

const STATUS_COLOR = {{
  PROVED: '#22c55e',
  CERTIFIED: '#06b6d4',
  IN_PROGRESS: '#f59e0b',
  OPEN: '#64748b',
  REFUTED: '#ef4444'
}};

const MODEL_COLOR = {{
  Opus: '#a855f7',
  Neon: '#38bdf8'
}};

document.getElementById('gen-time').textContent = 'Updated: ' + STATE.generated_at;

function renderKPIs() {{
  const k = STATE.kpis;
  const items = [
    ['Proved Lemmas / Decls', k.proved_count + k.certified_count, `${{k.proved_theorems}} theorems/lemmas · ${{k.open_count}} open`],
    ['Zero-Sorry Modules', `${{k.zero_sorry_modules}} / ${{k.total_modules}}`, `${{k.total_loc}} verified Lean LOC`],
    ['Swarm Deployments', k.opus_runs + k.neon_runs, `${{k.opus_runs}} Opus · ${{k.neon_runs}} Neon agents`],
    ['Verified Center Bound', k.max_center_checked > 0 ? `c > ${{k.max_center_checked.toLocaleString()}}` : 'Pending sieve', STATE.search.notes || '']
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
  const W = 640, H = 250, padL = 44, padR = 24, padT = 20, padB = 34;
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
    html += `<text x="${{padL - 8}}" y="${{y + 4}}" text-anchor="end" fill="#8fa1c0" font-size="11">${{val}}</text>`;
  }}

  const barW = Math.min(28, (W - padL - padR) / Math.max(2, waves.length * 2.2));
  waves.forEach((w, i) => {{
    const x = xFor(i);
    const bh = (H - padB) - yLoc(w.total_loc || 0);
    html += `<rect x="${{x - barW/2}}" y="${{yLoc(w.total_loc || 0)}}" width="${{barW}}" height="${{bh}}" rx="4" fill="rgba(56,189,248,0.18)" stroke="rgba(56,189,248,0.4)"/>`;
    html += `<text x="${{x}}" y="${{H - 12}}" text-anchor="middle" fill="#8fa1c0" font-size="11">W${{w.wave}}</text>`;
  }});

  const poly = (fn, color) => {{
    const pts = waves.map((w, i) => `${{xFor(i)}},${{fn(w)}}`).join(' ');
    let s = `<polyline fill="none" stroke="${{color}}" stroke-width="2.5" points="${{pts}}"/>`;
    waves.forEach((w, i) => {{
      s += `<circle cx="${{xFor(i)}}" cy="${{fn(w)}}" r="4" fill="${{color}}"/>`;
    }});
    return s;
  }};

  html += poly(w => yFor(w.open_targets || 0), '#64748b');
  html += poly(w => yFor(w.cumulative_proved || 0), '#22c55e');
  html += poly(w => yFor(w.cumulative_theorems || 0), '#a855f7');

  html += `<text x="${{padL + 6}}" y="14" fill="#22c55e" font-size="11">● Proved Decls</text>`;
  html += `<text x="${{padL + 106}}" y="14" fill="#a855f7" font-size="11">● Proved Theorems</text>`;
  html += `<text x="${{padL + 228}}" y="14" fill="#64748b" font-size="11">● Open Targets</text>`;
  html += `<text x="${{padL + 328}}" y="14" fill="#38bdf8" font-size="11">▮ Lean LOC</text>`;

  svg.innerHTML = html;
}}

function renderDivisions() {{
  const byDiv = {{}};
  STATE.nodes.forEach(n => {{
    if (!byDiv[n.division]) byDiv[n.division] = {{ total: 0, done: 0, opus: 0, neon: 0 }};
    byDiv[n.division].total += 1;
    if (n.status === 'PROVED' || n.status === 'CERTIFIED') byDiv[n.division].done += 1;
    if (n.model === 'Opus') byDiv[n.division].opus += 1;
    else byDiv[n.division].neon += 1;
  }});

  const rows = Object.entries(byDiv).map(([div, s]) => {{
    const pct = s.total ? Math.round((s.done / s.total) * 100) : 0;
    return `
      <div style="margin-bottom:9px;">
        <div style="display:flex; justify-content:space-between; font-size:0.8rem;">
          <span><strong>${{div}}</strong> <span style="color:var(--muted)">(${{s.opus}} Opus · ${{s.neon}} Neon)</span></span>
          <span>${{s.done}} / ${{s.total}} (${{pct}}%)</span>
        </div>
        <div class="bar-bg"><div class="bar-fill" style="width:${{pct}}%"></div></div>
      </div>
    `;
  }}).join('');
  document.getElementById('division-matrix').innerHTML = rows || '<div style="color:var(--muted)">No declarations yet.</div>';
}}

function renderTables() {{
  const tbodyA = document.querySelector('#agents-table tbody');
  tbodyA.innerHTML = (STATE.agents || []).slice().reverse().map(a => `
    <tr>
      <td>W${{a.wave}}</td>
      <td><span class="tag tag-${{a.model}}">${{a.model}}</span></td>
      <td>${{a.role}}</td>
      <td><code>${{(a.files || []).join(', ')}}</code></td>
      <td><span class="tag tag-${{a.status === 'DONE' ? 'PROVED' : (a.status === 'RUNNING' ? 'IN_PROGRESS' : 'OPEN')}}">${{a.status}}</span></td>
    </tr>
  `).join('') || '<tr><td colspan="5" style="color:var(--muted)">Wave 0 bootstrapping — subagents launch in Wave 1.</td></tr>';

  const s = STATE.search || {{}};
  document.getElementById('search-box').innerHTML = `
    <strong>Rust / Computational Sieve:</strong> max center checked <code>${{(s.max_center_checked || 0).toLocaleString()}}</code>
    · centers tested <code>${{(s.centers_tested || 0).toLocaleString()}}</code>
    · best near-miss: <code>${{s.best_near_miss_squares || 0}}/9 squares, ${{s.best_near_miss_lines || 0}}/8 lines</code>
    <div style="color:var(--muted); margin-top:4px;">${{s.notes || ''}}</div>
  `;

  const tbodyM = document.querySelector('#modules-table tbody');
  tbodyM.innerHTML = (STATE.modules || []).map(m => `
    <tr>
      <td><code>${{m.file}}</code></td>
      <td>${{m.division}}</td>
      <td>${{m.proved}} / ${{m.decls}}</td>
      <td>${{m.loc}}</td>
      <td><span class="tag ${{m.zero_sorry ? 'tag-PROVED' : 'tag-OPEN'}}">${{m.zero_sorry ? '0 sorry' : 'open'}}</span></td>
    </tr>
  `).join('') || '<tr><td colspan="5" style="color:var(--muted)">No Lean modules yet.</td></tr>';
}}

// DAG Rendering with layered topology + zoom/pan
let dagTx = 20, dagTy = 20, dagScale = 1;
const divSelect = document.getElementById('filter-div');
[...new Set(STATE.nodes.map(n => n.division))].sort().forEach(d => {{
  const opt = document.createElement('option');
  opt.value = d; opt.textContent = d;
  divSelect.appendChild(opt);
}});

function showInspector(node) {{
  const deps = (node.deps || []).map(d => `<code>${{d}}</code>`).join(', ') || 'None';
  const dependents = STATE.edges.filter(e => e.source === node.id).map(e => `<code>${{e.target}}</code>`).join(', ') || 'None';
  document.getElementById('inspector').innerHTML = `
    <div style="margin-bottom:8px;">
      <span class="tag tag-${{node.status}}">${{node.status}}</span>
      <span class="tag tag-${{node.model}}">${{node.model}}</span>
      <span class="tag tag-OPEN">${{node.division}} · W${{node.wave}}</span>
    </div>
    <h3 style="margin:4px 0; font-size:0.98rem; word-break:break-word;">${{node.id}}</h3>
    <div style="color:var(--muted); margin-bottom:8px;"><code>${{node.file}}</code></div>
    <p style="margin:6px 0;">${{node.summary || ''}}</p>
    <div style="margin:6px 0;"><strong>Depends on:</strong> ${{deps}}</div>
    <div style="margin:6px 0;"><strong>Used by:</strong> ${{dependents}}</div>
    <pre>${{(node.snippet || '').replace(/</g, '&lt;')}}</pre>
  `;
}}

function renderDAG() {{
  const divF = document.getElementById('filter-div').value;
  const stF = document.getElementById('filter-status').value;
  const q = document.getElementById('filter-search').value.trim().toLowerCase();

  const filtered = STATE.nodes.filter(n =>
    (divF === 'ALL' || n.division === divF) &&
    (stF === 'ALL' || n.status === stF) &&
    (!q || n.id.toLowerCase().includes(q) || (n.summary || '').toLowerCase().includes(q))
  );
  const fSet = new Set(filtered.map(n => n.id));
  const fEdges = STATE.edges.filter(e => fSet.has(e.source) && fSet.has(e.target));

  // Compute topological layer by longest path in DAG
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
    const list = cols[cIdx].sort((a,b) => a.division.localeCompare(b.division) || a.id.localeCompare(b.id));
    list.forEach((n, ri) => {{
      pos[n.id] = {{ x: 90 + ci * 225, y: 40 + ri * 56 }};
    }});
  }});

  const svg = document.getElementById('dag-svg');
  let edgeSvg = '';
  fEdges.forEach(e => {{
    const p1 = pos[e.source], p2 = pos[e.target];
    if (!p1 || !p2) return;
    const mx = (p1.x + p2.x) / 2;
    edgeSvg += `<path d="M ${{p1.x + 76}} ${{p1.y}} C ${{mx}} ${{p1.y}}, ${{mx}} ${{p2.y}}, ${{p2.x - 76}} ${{p2.y}}" fill="none" stroke="#334155" stroke-width="1.4" opacity="0.8"/>`;
  }});

  let nodeSvg = '';
  filtered.forEach(n => {{
    const p = pos[n.id];
    const col = STATUS_COLOR[n.status] || '#64748b';
    const mcol = MODEL_COLOR[n.model] || '#38bdf8';
    const label = n.id.length > 21 ? n.id.slice(0, 19) + '…' : n.id;
    nodeSvg += `
      <g class="dag-node" data-id="${{n.id}}" transform="translate(${{p.x}}, ${{p.y}})" style="cursor:pointer;">
        <rect x="-76" y="-17" width="152" height="34" rx="7" fill="#131c2e" stroke="${{col}}" stroke-width="1.8"/>
        <circle cx="-63" cy="0" r="4.5" fill="${{mcol}}"/>
        <text x="-53" y="4" fill="#e6edf7" font-size="10.5" font-family="ui-monospace, monospace">${{label}}</text>
      </g>
    `;
  }});

  svg.innerHTML = `<g id="dag-root" transform="translate(${{dagTx}},${{dagTy}}) scale(${{dagScale}})">${{edgeSvg}}${{nodeSvg}}</g>`;

  svg.querySelectorAll('.dag-node').forEach(el => {{
    el.addEventListener('click', () => {{
      const node = STATE.nodes.find(n => n.id === el.dataset.id);
      if (node) showInspector(node);
    }});
  }});
}}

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
  const factor = e.deltaY < 0 ? 1.1 : 0.9;
  dagScale = Math.max(0.25, Math.min(2.5, dagScale * factor));
  const r = document.getElementById('dag-root');
  if (r) r.setAttribute('transform', `translate(${{dagTx}},${{dagTy}}) scale(${{dagScale}})`);
}}, {{ passive: false }});

document.getElementById('reset-zoom').addEventListener('click', () => {{
  dagTx = 20; dagTy = 20; dagScale = 1; renderDAG();
}});
['filter-div', 'filter-status'].forEach(id => document.getElementById(id).addEventListener('change', renderDAG));
document.getElementById('filter-search').addEventListener('input', renderDAG);

renderKPIs();
renderWaveChart();
renderDivisions();
renderTables();
renderDAG();
</script>
</body>
</html>
"""


if __name__ == "__main__":
    main()
