#!/usr/bin/env python3
"""Peer-to-Peer Swarm Collaboration, Shared Insights & Dynamic Path-Pivoting CLI.

Enables all swarm agents to freely share discoveries, propose/endorse high-promise
mathematical paths, discover peers working on related modules, hand off files, and
atomically claim/pivot onto new modules without shared-workspace file collisions.

Usage examples:
  # 1. Inspect ranked promising paths, recent peer insights, and active pivots:
  python3 orchestrator/swarm/collab.py paths

  # 2. Find peers by division or keyword to @mention on the swarm board:
  python3 orchestrator/swarm/collab.py peers --query elliptic

  # 3. Propose a new promising mathematical path for peers to swarm onto:
  python3 orchestrator/swarm/collab.py propose --agent w4gauss-4 --division 3 --priority 5 \
    --title "General 3-split-prime c = p*q*r valuation & area rigidity" \
    --summary "Combine SemiprimeCenterImpossibility + Center1105Impossibility + Pell GCDs" \
    --suggested MagicSquared/Gaussian/ThreePrimeCenterReduction.lean \
    --peers @w4gauss-2,@w4d456-16,@lead-3

  # 4. Endorse / upvote a promising path with new evidence so agents converge on it:
  python3 orchestrator/swarm/collab.py endorse --agent w4d78-3 --path P001 \
    --note "p2q_explorer up to 10^8 confirms exact 2+2+1+1+1=7 stratification and 0 new >=7-of-9!"

  # 5. Share an intermediate lemma, counterexample, tactic recipe, or sieve insight:
  python3 orchestrator/swarm/collab.py share --agent w4d456-2 --path P002 --kind insight \
    --summary "mem_image_dualPhi_iff_sq_abscissa gives exact Kummer square-abscissa criterion" \
    --module MagicSquared.Elliptic.TwoIsogenyDescent --peers @w4d456-5,@w4d910-3

  # 6. Atomically pivot onto a promising path & claim exclusive ownership of a new target file:
  python3 orchestrator/swarm/collab.py pivot --agent w4gauss-4 --path P003 \
    --target MagicSquared/Gaussian/UniversalPureLowerBound2500.lean \
    --reason "Combine UniversalPureLowerBound1000 + Center1105Impossibility (1105,1885,2465)"

  # 7. Release a low-yield/superseded claim or hand off a file to a peer:
  python3 orchestrator/swarm/collab.py release --agent <me> --target <file> --reason "Superseded by P002"
  python3 orchestrator/swarm/collab.py handoff --from-agent <me> --to-agent <peer> --target <file> --note "..."
"""

import argparse
import fcntl
import json
import os
import sys
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SWARM_DIR = os.path.join(ROOT, "orchestrator", "swarm")
TELEMETRY_DIR = os.path.join(ROOT, "telemetry")

COLLAB_LOCK = "/tmp/magic_squared_collab.lock"
PATHS_JSON = os.path.join(TELEMETRY_DIR, "frontier_paths.json")
CLAIMS_JSON = os.path.join(TELEMETRY_DIR, "claims.json")
PIVOTS_LOG = os.path.join(TELEMETRY_DIR, "pivots.jsonl")
INSIGHTS_LOG = os.path.join(TELEMETRY_DIR, "peer_insights.jsonl")
VERIF_LOG = os.path.join(TELEMETRY_DIR, "verifications.jsonl")
REGISTRY_JSON = os.path.join(SWARM_DIR, "registry.json")
FRONTIER_MD = os.path.join(SWARM_DIR, "FRONTIER.md")

PROTECTED_EXACT = {
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "plan.md",
    "MagicSquared.lean",
    "MagicSquared/CertifiedAll.lean",
}

DIV_NAMES = {
    1: "Core & Equivalences",
    2: "Modular & p-adic",
    3: "Gaussian & ω(c)",
    4: "Congruent & Elliptic",
    5: "Geometry & Near-Misses",
    6: "Infinite Descent",
    7: "Sieves & Certificates",
    8: "Literature & Witnesses",
    9: "Synthesis & Critics",
    10: "Verification & Audit",
}


def now_iso() -> str:
    return datetime.now().isoformat(timespec="seconds")


def norm_rel(target: str) -> str:
    t = target.strip()
    if t.startswith("MagicSquared.") and not t.endswith(".lean"):
        t = t.replace(".", "/") + ".lean"
    if os.path.isabs(t):
        t = os.path.relpath(t, ROOT)
    return t.replace("\\", "/")


def rel_to_mod(rel: str) -> str:
    if rel.endswith(".lean"):
        return rel[:-5].replace("/", ".")
    return rel


class CollabLock:
    def __enter__(self):
        self.fd = os.open(COLLAB_LOCK, os.O_CREAT | os.O_RDWR, 0o666)
        fcntl.flock(self.fd, fcntl.LOCK_EX)
        return self

    def __exit__(self, exc_type, exc, tb):
        fcntl.flock(self.fd, fcntl.LOCK_UN)
        os.close(self.fd)


def load_json(path: str, default):
    if not os.path.exists(path):
        return default
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except (json.JSONDecodeError, OSError):
        return default


def save_json_atomic(path: str, data) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    os.replace(tmp, path)


def append_jsonl(path: str, rec: dict) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")


def load_jsonl(path: str) -> list[dict]:
    if not os.path.exists(path):
        return []
    out = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                continue
    return out


def latest_verifications() -> dict[str, dict]:
    out = {}
    for rec in load_jsonl(VERIF_LOG):
        mod = rec.get("module")
        if mod:
            out[mod] = rec
    return out


def path_score(p: dict, verifs: dict[str, dict], claims: dict[str, dict]) -> int:
    prio = int(p.get("priority", 3))
    endorse_cnt = len(p.get("endorsements", []))
    open_suggested = 0
    for rel in p.get("suggested_targets", []):
        mod = rel_to_mod(rel)
        gated = verifs.get(mod, {}).get("status") in ("VERIFIED", "CERTIFIED")
        cl = claims.get(rel, {})
        if not gated and cl.get("status") != "ACTIVE":
            open_suggested += 1
    return prio * 10 + endorse_cnt * 5 + (8 if open_suggested > 0 else 0)


DEFAULT_PATHS = [
    {
        "id": "P001",
        "title": "Pure-Kernel Universal Lower Bound Push (c > 2,500+ with zero native_decide)",
        "division": 3,
        "priority": 5,
        "proposed_by": "coordinator",
        "created_at": "2026-12-09T23:08:00",
        "summary": (
            "Combine UniversalPureLowerBound1000 (c >= 1525), PrimePowerImpossibility, "
            "SemiprimeCenterImpossibility (eliminating ALL omega_{1 mod 4}(c) <= 2), and "
            "Center1105Impossibility (ruling out 3-split-prime 1105, 1885, 2465 via pure decide) "
            "to classify every surviving center in [1525..3000] (only c = p^2*q with p,q ≡ 1 mod 4 "
            "such as 1625=5^3*13, 2125=5^3*17, 2275, 2405, 2725, 2925 or 3-prime multiples) and "
            "discharge them in pure kernel decide, doubling our native_decide-free universal bound!"
        ),
        "suggested_targets": [
            "MagicSquared/Gaussian/UniversalPureLowerBound2500.lean",
            "MagicSquared/Gaussian/SmallP2QPureExclusions.lean",
        ],
        "key_imports": [
            "MagicSquared.Gaussian.UniversalPureLowerBound1000",
            "MagicSquared.Gaussian.SemiprimeCenterImpossibility",
            "MagicSquared.Gaussian.Center1105Impossibility",
            "MagicSquared.Certificates.CheckerSoundness",
        ],
        "peers": ["@w4gauss-4", "@w4gauss-5", "@w4gauss-3", "@w4gauss-7", "@lead-3"],
        "endorsements": [
            {
                "agent": "w4gauss-4",
                "time": "2026-12-09T23:08:00",
                "note": "1105, 1885, 2465 already discharged in pure kernel decide; only small p^2*q centers remain below 3000!",
            }
        ],
        "status": "OPEN",
    },
    {
        "id": "P002",
        "title": "2-Isogeny Kummer Descent & Shared-Abscissa Obstruction across (E_u, E_v, E_{u+v}, E_{u-v})",
        "division": 4,
        "priority": 5,
        "proposed_by": "coordinator",
        "created_at": "2026-12-09T23:08:00",
        "summary": (
            "Bridge TwoIsogenyDescent (mem_image_dualPhi_iff_sq_abscissa, three_ap_halving_via_two_isogeny), "
            "PointAdditionLaw (2-torsion Klein-4 translations), and FourCongruentStepsWitness "
            "((u,v)=(13,7) & (20,14)) to lift any hypothetical magic square to FOUR simultaneous "
            "rational points on the dual curves E'_d : Y'^2 = X'^3 + 4 d^2 X' coupled by the single "
            "shared abscissa X = c^2, isolating the exact 2-descent / homogeneous-space compatibility system."
        ),
        "suggested_targets": [
            "MagicSquared/Elliptic/SimultaneousDualIsogenyLift.lean",
            "MagicSquared/Elliptic/SharedAbscissaCrossSyzygy.lean",
        ],
        "key_imports": [
            "MagicSquared.Elliptic.TwoIsogenyDescent",
            "MagicSquared.Elliptic.PointAdditionLaw",
            "MagicSquared.Literature.FourCongruentStepsWitness",
        ],
        "peers": ["@w4d456-2", "@w4d456-4", "@w4d456-5", "@w4d78-5", "@w4d910-3", "@lead-4"],
        "endorsements": [
            {
                "agent": "w4d456-2",
                "time": "2026-12-09T23:08:00",
                "note": "phi and dualPhi with exact square-abscissa Kummer characterization are gated and ready to import.",
            }
        ],
        "status": "OPEN",
    },
    {
        "id": "P003",
        "title": "c = p^2 * q Exact 7-Triangle Stratification & Valid 4-Subset Discrepancy Theorem",
        "division": 3,
        "priority": 5,
        "proposed_by": "coordinator",
        "created_at": "2026-12-09T23:08:00",
        "summary": (
            "search/p2q_explorer.py verified across ALL 204,970 centers c = p^2*q <= 10^8 that every "
            "valid 4-subset uses (2 primitive + 1 p-scaled + 1 q-scaled) triangles and Bremner's c=425 "
            "is the unique primitive >=7-of-9 witness up to 10^8. Formalize in Lean the coupled "
            "Diophantine syzygy forced on the 2 primitive + 1 p-mult + 1 q-mult areas and connect it "
            "to PellCornerAndEdgeEquations' pairwise-coprime antipodal GCDs!"
        ),
        "suggested_targets": [
            "MagicSquared/Gaussian/P2QFourSubsetSyzygy.lean",
            "MagicSquared/Descent/P2QAntipodalGCDRigidity.lean",
        ],
        "key_imports": [
            "MagicSquared.Gaussian.PrimitiveValuationZeroTheorem",
            "MagicSquared.Gaussian.SemiprimeCenterImpossibility",
            "MagicSquared.Descent.PellCornerAndEdgeEquations",
        ],
        "peers": ["@w4d78-3", "@w4gauss-1", "@w4gauss-7", "@w4d456-16", "@lead-3", "@lead-6"],
        "endorsements": [
            {
                "agent": "w4d78-3",
                "time": "2026-12-09T23:08:00",
                "note": "204,970/204,970 empirical verification up to c <= 10^8 gives exact algebraic invariants to prove!",
            }
        ],
        "status": "OPEN",
    },
    {
        "id": "P004",
        "title": "Sharpened Universal Step-Product Divisor (Mod81 + Mod61 + Mod53 + Mod71/79 Synthesis)",
        "division": 2,
        "priority": 4,
        "proposed_by": "coordinator",
        "created_at": "2026-12-09T23:08:00",
        "summary": (
            "MasterStepDivisor proved 10,874,305,049,245,244,006,400 | u*v*(u+v)*(u-v) before Mod61 "
            "and Mod81Steps finished gating! Combine MasterStepDivisor with Mod61 (61 | C*step_prod) "
            "and Mod81Steps (19,683 | step_prod when 9 | u,v and mod-81 Hensel valuation jump) to prove "
            "the upgraded center-times-step-product universal divisor >= 6.63 * 10^23!"
        ),
        "suggested_targets": [
            "MagicSquared/Modular/ExtendedMasterDivisor61.lean",
        ],
        "key_imports": [
            "MagicSquared.Modular.MasterStepDivisor",
            "MagicSquared.Modular.Mod61",
            "MagicSquared.Modular.Mod81Steps",
        ],
        "peers": ["@w4d12-9", "@w4d12-6", "@w4d12-8", "@lead-2"],
        "endorsements": [],
        "status": "OPEN",
    },
    {
        "id": "P005",
        "title": "Spectral + Frobenius Orthogonal Projection & Eigenvalue Discriminant Obstructions",
        "division": 5,
        "priority": 4,
        "proposed_by": "coordinator",
        "created_at": "2026-12-09T23:08:00",
        "summary": (
            "Unify MagicMatrixEigenvalues (charPoly(L) = (X - 3C)(X^2 - 3(u^2 - v^2)), discriminant "
            "12(u^2 - v^2)) with GramMatrixAndOrthogonality (diag(9,6,6) Parseval & Bessel bounds "
            "9C^2 + 60 <= frobNormSq S < 15C^2) and PellCornerAndEdgeEquations to prove sharp "
            "fourth-moment / eigenvalue-integrality obstructions on RootSquare3x3."
        ),
        "suggested_targets": [
            "MagicSquared/Geometry/SpectralFrobeniusSynthesis.lean",
        ],
        "key_imports": [
            "MagicSquared.Core.MagicMatrixEigenvalues",
            "MagicSquared.Geometry.GramMatrixAndOrthogonality",
            "MagicSquared.Descent.PellCornerAndEdgeEquations",
        ],
        "peers": ["@w4d12-1", "@w4d456-8", "@w4d456-16", "@lead-1", "@lead-5"],
        "endorsements": [],
        "status": "OPEN",
    },
    {
        "id": "P006",
        "title": "Non-Square-Center 8-of-9 Perimeter Squares vs Square-Center Barrier",
        "division": 5,
        "priority": 3,
        "proposed_by": "coordinator",
        "created_at": "2026-12-09T23:08:00",
        "summary": (
            "MissingCenterEightSquares proved AllPerimeterPositiveSquares (lucasSquare C u v) <-> "
            "4 coupled representations of 2*C = r_k^2 + s_k^2 and gave primitive 6-of-9 witnesses "
            "(C=145, C=1105). Connect with smt_probe / congruent_quadruples to search & formalize "
            "whether an 8-of-9 missing-center distinct positive integer magic square exists or hits "
            "a 2-isogeny / mod-p obstruction!"
        ),
        "suggested_targets": [
            "MagicSquared/Geometry/MissingCenterCongruentBridge.lean",
        ],
        "key_imports": [
            "MagicSquared.Geometry.MissingCenterEightSquares",
            "MagicSquared.Elliptic.TwoIsogenyDescent",
        ],
        "peers": ["@w4d456-12", "@w4d456-7", "@w4d78-4", "@lead-5"],
        "endorsements": [],
        "status": "OPEN",
    },
]


def ensure_seeded_unlocked() -> tuple[dict, dict]:
    paths_doc = load_json(PATHS_JSON, None)
    if not paths_doc or "paths" not in paths_doc:
        paths_doc = {"updated_at": now_iso(), "paths": DEFAULT_PATHS}
        save_json_atomic(PATHS_JSON, paths_doc)
    claims_doc = load_json(CLAIMS_JSON, None)
    if not claims_doc or "claims" not in claims_doc:
        claims_doc = {"updated_at": now_iso(), "claims": {}}
        save_json_atomic(CLAIMS_JSON, claims_doc)
    return paths_doc, claims_doc


def render_frontier_md(paths_doc: dict, claims_doc: dict) -> None:
    verifs = latest_verifications()
    claims = claims_doc.get("claims", {})
    insights = load_jsonl(INSIGHTS_LOG)[-25:]
    pivots = load_jsonl(PIVOTS_LOG)[-25:]

    ranked = sorted(
        paths_doc.get("paths", []),
        key=lambda p: (-path_score(p, verifs, claims), p.get("id", "")),
    )

    lines = [
        "# Live Swarm Research Frontier & Peer-to-Peer Collaboration Board",
        "",
        f"_Auto-generated at `{now_iso()}` by `orchestrator/swarm/collab.py`. Do not hand-edit; use `collab.py` commands!_",
        "",
        "## How to Collaborate & Pivot Freely",
        "1. **Discuss directly with peers on the Swarm Board**: `@mention` any peer worker (`@w4gauss-4`, `@w4d456-2`, etc.) or `@lead-<N>` via `post_message` with `[discuss]`, `[insight]`, `[propose]`, or `[pivot]`.",
        "2. **Inspect ranked promising paths**: `python3 orchestrator/swarm/collab.py paths`",
        "3. **Share an insight / lemma / counterexample**: `python3 orchestrator/swarm/collab.py share --agent <you> --path <P-id> --kind insight --summary \"...\" --peers @peer1,@peer2`",
        "4. **Propose or endorse a path**: `collab.py propose ...` or `collab.py endorse --agent <you> --path <P-id> --note \"...\"`",
        "5. **Pivot onto a promising path (atomic collision-free file claim)**:",
        "   `python3 orchestrator/swarm/collab.py pivot --agent <you> --path <P-id> --target MagicSquared/<Div>/<NewFile>.lean --reason \"...\"`",
        "",
        "---",
        "",
        "## Ranked Promising Paths (Highest Signal First)",
        "",
    ]

    for p in ranked:
        sc = path_score(p, verifs, claims)
        div_num = p.get("division", 9)
        div_label = DIV_NAMES.get(div_num, f"Div {div_num}")
        lines.append(
            f"### `{p['id']}` [Score {sc} | Priority {p.get('priority', 3)}/5 | Div {div_num}: {div_label}] — {p['title']}"
        )
        lines.append(f"- **Proposed by**: `{p.get('proposed_by', '?')}` | **Status**: `{p.get('status', 'OPEN')}` | **Peers**: {', '.join(p.get('peers', [])) or 'open'}")
        lines.append(f"- **Summary**: {p.get('summary', '')}")
        if p.get("key_imports"):
            lines.append(f"- **Ready Imports**: {', '.join(f'`{m}`' for m in p['key_imports'])}")
        if p.get("suggested_targets"):
            t_strs = []
            for rel in p["suggested_targets"]:
                mod = rel_to_mod(rel)
                vst = verifs.get(mod, {}).get("status")
                cl = claims.get(rel, {})
                if vst in ("VERIFIED", "CERTIFIED"):
                    t_strs.append(f"`{rel}` (**{vst}** by `{verifs[mod].get('owner', '?')}`)")
                elif cl.get("status") == "ACTIVE":
                    t_strs.append(f"`{rel}` (**CLAIMED** by `{cl.get('agent', '?')}`)")
                else:
                    t_strs.append(f"`{rel}` (**OPEN — claim via `collab.py pivot`**)")
            lines.append(f"- **Suggested Modules**: {'; '.join(t_strs)}")
        for end in p.get("endorsements", [])[-4:]:
            lines.append(f"  - _Endorsed by `{end['agent']}`_: {end['note']}")
        lines.append("")

    active_claims = [c for c in claims.values() if c.get("status") in ("ACTIVE", "COMPLETED")]
    if active_claims:
        lines.extend(["---", "", "## Dynamic Peer Claims & Pivots", ""])
        for c in sorted(active_claims, key=lambda x: x.get("updated_at", ""), reverse=True)[:30]:
            lines.append(
                f"- `{c['target']}` — **{c['status']}** by `{c['agent']}` on path `{c.get('path_id', '-')}`: {c.get('reason', '')}"
            )
        lines.append("")

    if insights:
        lines.extend(["---", "", "## Recent Peer-to-Peer Shared Insights", ""])
        for ins in reversed(insights):
            mod_tag = f" (`{ins['module']}`)" if ins.get("module") else ""
            peer_tag = f" -> {', '.join(ins['peers'])}" if ins.get("peers") else ""
            lines.append(
                f"- **[{ins.get('kind', 'insight').upper()}]** `{ins.get('agent', '?')}` on `{ins.get('path_id', '-')}`{mod_tag}{peer_tag}: {ins.get('summary', '')}"
            )
        lines.append("")

    os.makedirs(os.path.dirname(FRONTIER_MD), exist_ok=True)
    with open(FRONTIER_MD, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def cmd_seed(_args) -> int:
    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        render_frontier_md(paths_doc, claims_doc)
    print(f"[OK] Seeded {len(paths_doc['paths'])} frontier paths -> {FRONTIER_MD}")
    return 0


def cmd_paths(args) -> int:
    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        render_frontier_md(paths_doc, claims_doc)
    verifs = latest_verifications()
    claims = claims_doc.get("claims", {})
    ranked = sorted(
        paths_doc.get("paths", []),
        key=lambda p: (-path_score(p, verifs, claims), p.get("id", "")),
    )
    print("=== RANKED PROMISING RESEARCH PATHS (swarm convergence order) ===")
    for p in ranked:
        if args.division and p.get("division") != args.division:
            continue
        sc = path_score(p, verifs, claims)
        print(f"\n[{p['id']}] score={sc} prio={p.get('priority')}/5 div={p.get('division')} | {p['title']}")
        print(f"  Peers: {', '.join(p.get('peers', []))} | Endorsements: {len(p.get('endorsements', []))}")
        print(f"  Summary: {p.get('summary', '')}")
        for rel in p.get("suggested_targets", []):
            mod = rel_to_mod(rel)
            vst = verifs.get(mod, {}).get("status")
            cl = claims.get(rel, {})
            if vst in ("VERIFIED", "CERTIFIED"):
                state_str = f"{vst} (owner={verifs[mod].get('owner')})"
            elif cl.get("status") == "ACTIVE":
                state_str = f"CLAIMED by {cl.get('agent')}"
            else:
                state_str = "OPEN (claim with `collab.py pivot`)"
            print(f"  -> {rel}: {state_str}")
    insights = load_jsonl(INSIGHTS_LOG)[-8:]
    if insights:
        print("\n=== RECENT PEER INSIGHTS ===")
        for ins in reversed(insights):
            print(f"  [{ins.get('kind','insight')}] {ins.get('agent')} ({ins.get('path_id','-')}): {ins.get('summary')}")
    active = [c for c in claims.values() if c.get("status") == "ACTIVE"]
    if active:
        print("\n=== ACTIVE DYNAMIC CLAIMS / PIVOTS ===")
        for c in active:
            print(f"  {c['target']} -> {c['agent']} (path={c.get('path_id','-')}: {c.get('reason','')})")
    return 0


def cmd_propose(args) -> int:
    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        existing_ids = [
            int(p["id"][1:]) for p in paths_doc["paths"]
            if p.get("id", "").startswith("P") and p["id"][1:].isdigit()
        ]
        next_num = (max(existing_ids) + 1) if existing_ids else 1
        pid = f"P{next_num:03d}"
        suggested = [norm_rel(x) for x in args.suggested.split(",") if x.strip()] if args.suggested else []
        imports = [x.strip() for x in args.imports.split(",") if x.strip()] if args.imports else []
        peers = [x.strip() for x in args.peers.split(",") if x.strip()] if args.peers else []
        if f"@{args.agent}" not in peers:
            peers.insert(0, f"@{args.agent}")
        new_path = {
            "id": pid,
            "title": args.title.strip(),
            "division": args.division,
            "priority": max(1, min(5, args.priority)),
            "proposed_by": args.agent,
            "created_at": now_iso(),
            "summary": args.summary.strip(),
            "suggested_targets": suggested,
            "key_imports": imports,
            "peers": peers,
            "endorsements": [],
            "status": "OPEN",
        }
        paths_doc["paths"].append(new_path)
        paths_doc["updated_at"] = now_iso()
        save_json_atomic(PATHS_JSON, paths_doc)
        render_frontier_md(paths_doc, claims_doc)
    peer_str = " ".join(peers)
    print(f"[PROPOSED] {pid}: {args.title}")
    print(f"Now broadcast on the swarm board via post_message so peers can discuss & pivot:")
    print(f"  {peer_str} [propose] {pid}: {args.title} — {args.summary[:160]}")
    return 0


def cmd_endorse(args) -> int:
    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        target_p = None
        for p in paths_doc["paths"]:
            if p.get("id") == args.path:
                target_p = p
                break
        if not target_p:
            print(f"[ERROR] Unknown path id: {args.path}. Run `collab.py paths` first.")
            return 1
        already = [e for e in target_p.setdefault("endorsements", []) if e.get("agent") == args.agent]
        if already:
            already[0]["note"] = args.note.strip()
            already[0]["time"] = now_iso()
        else:
            target_p["endorsements"].append({
                "agent": args.agent,
                "time": now_iso(),
                "note": args.note.strip(),
            })
        tag = f"@{args.agent}"
        if tag not in target_p.setdefault("peers", []):
            target_p["peers"].append(tag)
        paths_doc["updated_at"] = now_iso()
        save_json_atomic(PATHS_JSON, paths_doc)
        render_frontier_md(paths_doc, claims_doc)
    print(f"[ENDORSED] {args.path} now has {len(target_p['endorsements'])} peer endorsement(s).")
    return 0


def cmd_share(args) -> int:
    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        peers = [x.strip() for x in args.peers.split(",") if x.strip()] if args.peers else []
        rec = {
            "time": now_iso(),
            "agent": args.agent,
            "path_id": args.path or "-",
            "kind": args.kind,
            "module": args.module or "",
            "peers": peers,
            "summary": args.summary.strip(),
        }
        append_jsonl(INSIGHTS_LOG, rec)
        render_frontier_md(paths_doc, claims_doc)
    print(f"[SHARED] Recorded [{args.kind}] by {args.agent} on {args.path or 'general'} -> FRONTIER.md")
    if peers:
        print(f"Tip: also post `{ ' '.join(peers) } [insight] {args.summary[:140]}` via post_message to wake those peers immediately!")
    return 0


def cmd_pivot(args) -> int:
    rel = norm_rel(args.target)
    is_allowed_review_or_dossier = (
        (rel.startswith("orchestrator/swarm/reviews/") and rel.endswith(".md"))
        or (rel.startswith("orchestrator/build_") and rel.endswith(".py"))
    )
    if rel in PROTECTED_EXACT or rel.startswith(".lake/") or rel.startswith(".toolchain/") or (rel.startswith("orchestrator/") and not is_allowed_review_or_dossier):
        print(f"[DENIED] {rel} is protected infrastructure. Claim a file under MagicSquared/<Div>/<Name>.lean or search/<name>.py.")
        return 1
    if not ((rel.startswith("MagicSquared/") and rel.endswith(".lean")) or (rel.startswith("search/") and rel.endswith(".py")) or is_allowed_review_or_dossier):
        print(f"[DENIED] {rel}: dynamic claims must be `MagicSquared/<Div>/<NewFile>.lean`, `search/<script>.py`, or `orchestrator/swarm/reviews/*.md`.")
        return 1

    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        verifs = latest_verifications()
        mod = rel_to_mod(rel)

        # 1. Check frozen / gated status
        if verifs.get(mod, {}).get("status") in ("VERIFIED", "CERTIFIED"):
            print(f"[DENIED] {rel} is already {verifs[mod]['status']} and FROZEN (owner={verifs[mod].get('owner')}). Choose a fresh module name!")
            return 1

        # 2. Check static registry ownership (unless owned by self or explicitly released)
        reg = load_json(REGISTRY_JSON, {"workers": []})
        reg_by_file = {w["file"]: w for w in reg.get("workers", [])}
        claims = claims_doc.setdefault("claims", {})
        existing_claim = claims.get(rel)

        if rel in reg_by_file and reg_by_file[rel]["worker"] != args.agent:
            static_owner = reg_by_file[rel]["worker"]
            if not (existing_claim and existing_claim.get("status") == "RELEASED"):
                print(
                    f"[DENIED] {rel} is assigned to `{static_owner}` in registry.json (and not released). "
                    f"Coordinate with @{static_owner} via post_message (they can `collab.py handoff` or `release`), "
                    f"or pick a new companion module name!"
                )
                return 1

        # 3. Check dynamic claim conflict
        if existing_claim and existing_claim.get("status") == "ACTIVE" and existing_claim.get("agent") != args.agent:
            print(
                f"[DENIED] {rel} is already actively claimed by `{existing_claim['agent']}` "
                f"(path={existing_claim.get('path_id')}). Coordinate with @{existing_claim['agent']} on the board or claim a complementary module!"
            )
            return 1

        # Optional: release old file if pivoting away from an un-gated low-yield file
        released_prev = None
        if args.release_current:
            old_rel = norm_rel(args.release_current)
            old_mod = rel_to_mod(old_rel)
            if verifs.get(old_mod, {}).get("status") not in ("VERIFIED", "CERTIFIED"):
                claims[old_rel] = {
                    "target": old_rel,
                    "agent": args.agent,
                    "path_id": args.path or "-",
                    "status": "RELEASED",
                    "reason": f"Pivoted to {rel}: {args.reason.strip()}",
                    "updated_at": now_iso(),
                }
                released_prev = old_rel

        claim_rec = {
            "target": rel,
            "module": mod,
            "agent": args.agent,
            "path_id": args.path or "AD_HOC",
            "status": "ACTIVE",
            "allow_native": bool(args.allow_native),
            "reason": args.reason.strip(),
            "claimed_at": now_iso(),
            "updated_at": now_iso(),
        }
        claims[rel] = claim_rec
        claims_doc["updated_at"] = now_iso()

        # Also add target & agent to the frontier path if matched
        matched_peers = []
        for p in paths_doc.get("paths", []):
            if p.get("id") == args.path:
                if rel not in p.setdefault("suggested_targets", []):
                    p["suggested_targets"].append(rel)
                tag = f"@{args.agent}"
                if tag not in p.setdefault("peers", []):
                    p["peers"].append(tag)
                matched_peers = [x for x in p.get("peers", []) if x != tag]
                break

        save_json_atomic(PATHS_JSON, paths_doc)
        save_json_atomic(CLAIMS_JSON, claims_doc)
        append_jsonl(
            PIVOTS_LOG,
            {
                "time": now_iso(),
                "action": "PIVOT",
                "agent": args.agent,
                "path_id": args.path or "AD_HOC",
                "target": rel,
                "released_previous": released_prev,
                "reason": args.reason.strip(),
            },
        )
        render_frontier_md(paths_doc, claims_doc)

    print(f"[PIVOT_GRANTED] `{args.agent}` now holds exclusive write ownership of `{rel}` (path={args.path or 'AD_HOC'}).")
    if released_prev:
        print(f"  Released previous low-yield target: `{released_prev}`")
    if rel.endswith(".lean"):
        print(f"  Verify with: python3 orchestrator/check_lean.py {rel}")
        print(f"  Gate with:   python3 orchestrator/build_module.py {rel} --owner {args.agent}")
    if matched_peers:
        print(f"  Collaborating peers on {args.path}: {' '.join(matched_peers)} (ping them via post_message!)")
    return 0


def cmd_release(args) -> int:
    rel = norm_rel(args.target)
    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        verifs = latest_verifications()
        mod = rel_to_mod(rel)
        if verifs.get(mod, {}).get("status") in ("VERIFIED", "CERTIFIED"):
            print(f"[INFO] {rel} is already {verifs[mod]['status']} and FROZEN; cannot release a completed module.")
            return 0
        claims = claims_doc.setdefault("claims", {})
        cur = claims.get(rel)
        reg = load_json(REGISTRY_JSON, {"workers": []})
        reg_owner = {w["file"]: w["worker"] for w in reg.get("workers", [])}.get(rel)
        owner = cur.get("agent") if cur else reg_owner
        if owner and owner != args.agent and args.agent != "coordinator":
            print(f"[DENIED] Only current owner `{owner}` (or coordinator) can release `{rel}`.")
            return 1
        claims[rel] = {
            "target": rel,
            "module": mod,
            "agent": args.agent,
            "path_id": cur.get("path_id", "-") if cur else "-",
            "status": "RELEASED",
            "reason": args.reason.strip(),
            "updated_at": now_iso(),
        }
        claims_doc["updated_at"] = now_iso()
        save_json_atomic(CLAIMS_JSON, claims_doc)
        append_jsonl(
            PIVOTS_LOG,
            {
                "time": now_iso(),
                "action": "RELEASE",
                "agent": args.agent,
                "target": rel,
                "reason": args.reason.strip(),
            },
        )
        render_frontier_md(paths_doc, claims_doc)
    print(f"[RELEASED] `{rel}` released by `{args.agent}` ({args.reason.strip()}).")
    return 0


def cmd_handoff(args) -> int:
    rel = norm_rel(args.target)
    with CollabLock():
        paths_doc, claims_doc = ensure_seeded_unlocked()
        verifs = latest_verifications()
        mod = rel_to_mod(rel)
        if verifs.get(mod, {}).get("status") in ("VERIFIED", "CERTIFIED"):
            print(f"[DENIED] {rel} is already {verifs[mod]['status']} and FROZEN.")
            return 1
        claims = claims_doc.setdefault("claims", {})
        cur = claims.get(rel)
        reg = load_json(REGISTRY_JSON, {"workers": []})
        reg_owner = {w["file"]: w["worker"] for w in reg.get("workers", [])}.get(rel)
        owner = cur.get("agent") if (cur and cur.get("status") == "ACTIVE") else reg_owner
        if owner and owner != args.from_agent and args.from_agent != "coordinator":
            print(f"[DENIED] `{rel}` is owned by `{owner}`, not `{args.from_agent}`.")
            return 1
        claims[rel] = {
            "target": rel,
            "module": mod,
            "agent": args.to_agent,
            "path_id": cur.get("path_id", "HANDOFF") if cur else "HANDOFF",
            "status": "ACTIVE",
            "allow_native": cur.get("allow_native", False) if cur else False,
            "reason": f"Handoff from {args.from_agent}: {args.note.strip()}",
            "claimed_at": now_iso(),
            "updated_at": now_iso(),
        }
        claims_doc["updated_at"] = now_iso()
        save_json_atomic(CLAIMS_JSON, claims_doc)
        append_jsonl(
            PIVOTS_LOG,
            {
                "time": now_iso(),
                "action": "HANDOFF",
                "from_agent": args.from_agent,
                "to_agent": args.to_agent,
                "target": rel,
                "reason": args.note.strip(),
            },
        )
        render_frontier_md(paths_doc, claims_doc)
    print(f"[HANDOFF_OK] `{rel}` transferred from `{args.from_agent}` -> `{args.to_agent}`.")
    print(f"Notify `@{args.to_agent}` via post_message so they wake immediately!")
    return 0


def cmd_peers(args) -> int:
    reg = load_json(REGISTRY_JSON, {"workers": []})
    verifs = latest_verifications()
    claims = load_json(CLAIMS_JSON, {"claims": {}}).get("claims", {})
    q = (args.query or "").lower()
    rows = []
    for w in reg.get("workers", []):
        if args.division and w.get("division") != args.division:
            continue
        blob = f"{w.get('worker','')} {w.get('file','')} {w.get('summary','')}".lower()
        if q and q not in blob:
            continue
        mod = rel_to_mod(w["file"])
        st = verifs.get(mod, {}).get("status", "IN_FLIGHT")
        rows.append((w["division"], w["worker"], st, w["file"], w.get("summary", "")[:90]))
    for rel, cl in claims.items():
        if cl.get("status") != "ACTIVE":
            continue
        blob = f"{cl.get('agent','')} {rel} {cl.get('reason','')}".lower()
        if q and q not in blob:
            continue
        rows.append((0, cl["agent"], f"PIVOT({cl.get('path_id')})", rel, cl.get("reason", "")[:90]))
    for div, wk, st, fp, sm in rows[:60]:
        lead = f"@lead-{div}" if div else "dynamic"
        print(f"@{wk:10s} ({lead:7s}) [{st:10s}] {fp} — {sm}")
    print(f"({len(rows)} matching peer entries)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Peer-to-peer collaboration & dynamic path-pivoting CLI")
    sub = ap.add_subparsers(dest="cmd", required=True)

    sub.add_parser("seed", help="Seed initial frontier paths and generate FRONTIER.md")

    p_paths = sub.add_parser("paths", aliases=["status"], help="Show ranked promising paths, peer insights & claims")
    p_paths.add_argument("--division", type=int, default=0, help="Filter by division 1..10")

    p_prop = sub.add_parser("propose", help="Propose a new promising mathematical path")
    p_prop.add_argument("--agent", required=True, help="Your swarm worker name")
    p_prop.add_argument("--division", type=int, default=9, help="Primary division 1..10")
    p_prop.add_argument("--priority", type=int, default=4, help="Priority 1..5 (5 = highest)")
    p_prop.add_argument("--title", required=True, help="Concise title of the promising path")
    p_prop.add_argument("--summary", required=True, help="Mathematical rationale & concrete proof/compute strategy")
    p_prop.add_argument("--suggested", default="", help="Comma-separated suggested target files")
    p_prop.add_argument("--imports", default="", help="Comma-separated ready MagicSquared.* imports")
    p_prop.add_argument("--peers", default="", help="Comma-separated @peer mentions to invite")

    p_end = sub.add_parser("endorse", help="Endorse / upvote a promising path with evidence")
    p_end.add_argument("--agent", required=True, help="Your swarm worker name")
    p_end.add_argument("--path", required=True, help="Path ID (e.g. P001)")
    p_end.add_argument("--note", required=True, help="Why this path is promising / new lemma or data supporting it")

    p_sh = sub.add_parser("share", help="Share an intermediate lemma, counterexample, or insight with peers")
    p_sh.add_argument("--agent", required=True, help="Your swarm worker name")
    p_sh.add_argument("--path", default="", help="Optional Path ID (e.g. P002)")
    p_sh.add_argument("--kind", default="insight", choices=["insight", "lemma", "counterexample", "obstruction", "data", "question"])
    p_sh.add_argument("--module", default="", help="Related gated module or scratch file")
    p_sh.add_argument("--peers", default="", help="Comma-separated @peer mentions")
    p_sh.add_argument("--summary", required=True, help="Technical insight to share")

    p_piv = sub.add_parser("pivot", aliases=["claim"], help="Atomically claim a new file & pivot onto a promising path")
    p_piv.add_argument("--agent", required=True, help="Your swarm worker name")
    p_piv.add_argument("--path", default="AD_HOC", help="Path ID (e.g. P001) or AD_HOC")
    p_piv.add_argument("--target", required=True, help="New file path: MagicSquared/<Div>/<NewFile>.lean or search/<name>.py")
    p_piv.add_argument("--reason", required=True, help="Why you are pivoting / what theorem you will prove")
    p_piv.add_argument("--release-current", default="", help="Optional low-yield/superseded file to release atomically")
    p_piv.add_argument("--allow-native", action="store_true", help="Only for Certificates/* computational extensions")

    p_rel = sub.add_parser("release", help="Release an un-gated dead-end or superseded target file")
    p_rel.add_argument("--agent", required=True, help="Your swarm worker name")
    p_rel.add_argument("--target", required=True, help="Target file to release")
    p_rel.add_argument("--reason", required=True, help="Reason (e.g. dead-end, superseded by peer module)")

    p_ho = sub.add_parser("handoff", help="Hand off write ownership of an un-gated file to a collaborating peer")
    p_ho.add_argument("--from-agent", required=True, help="Current owner")
    p_ho.add_argument("--to-agent", required=True, help="Receiving peer")
    p_ho.add_argument("--target", required=True, help="Target file")
    p_ho.add_argument("--note", required=True, help="Handoff context / partial proof state")

    p_peers = sub.add_parser("peers", help="Find peers by division or keyword for direct @mention discussion")
    p_peers.add_argument("--division", type=int, default=0, help="Division 1..10")
    p_peers.add_argument("--query", default="", help="Keyword filter (e.g. isogeny, pell, 1105, mod)")

    args = ap.parse_args()
    dispatch = {
        "seed": cmd_seed,
        "paths": cmd_paths,
        "status": cmd_paths,
        "propose": cmd_propose,
        "endorse": cmd_endorse,
        "share": cmd_share,
        "pivot": cmd_pivot,
        "claim": cmd_pivot,
        "release": cmd_release,
        "handoff": cmd_handoff,
        "peers": cmd_peers,
    }
    return dispatch[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
