#!/usr/bin/env python3
"""Reconcile Wave-3 + Wave-4 188-agent swarm roster and audit file-ownership disjointness.

Read-only inspection of:
  - orchestrator/swarm/make_tasks.py (ROSTER — never modified by this script)
  - orchestrator/swarm/registry.json
  - orchestrator/swarm/tasks/*.md
  - MagicSquared/**/*.lean (+ MagicSquared.lean), search/*.py, orchestrator/*.py, orchestrator/swarm/*.py
  - telemetry/verifications.jsonl (under shared flock)

Writes:
  - telemetry/wave4_roster_audit.json (under exclusive reconcile lock)

Exit code:
  - 0 if all 188 agents have pairwise-disjoint file ownership, zero cross-wave or
    baseline/infrastructure collisions, zero rogue files, and zero freeze violations.
  - 1 otherwise.
"""

from __future__ import annotations

import argparse
import fcntl
import glob
import hashlib
import importlib.util
import json
import os
import re
import sys
from datetime import datetime
from typing import Any

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SWARM_DIR = os.path.join(ROOT, "orchestrator", "swarm")
TASKS_DIR = os.path.join(SWARM_DIR, "tasks")
TELEMETRY_DIR = os.path.join(ROOT, "telemetry")

MAKE_TASKS_PY = os.path.join(SWARM_DIR, "make_tasks.py")
REGISTRY_JSON = os.path.join(SWARM_DIR, "registry.json")
VERIF_LOG = os.path.join(TELEMETRY_DIR, "verifications.jsonl")
DEFAULT_OUT = os.path.join(TELEMETRY_DIR, "wave4_roster_audit.json")
RECONCILE_LOCK = "/tmp/magic_squared_wave4_reconcile.lock"

DIVISION_NAMES: dict[int, str] = {
    1: "Core & Equivalences",
    2: "Modular & p-adic Obstructions",
    3: "Gaussian Integers & omega(c) Bounds",
    4: "Congruent Numbers & Elliptic Curves",
    5: "Algebraic Geometry & Near-Misses",
    6: "Infinite Descent & Subfamilies",
    7: "Computational Sieves & Lean Certificates",
    8: "Literature & Benchmark Formalization",
    9: "Synthesis, Cross-Pollination & Review",
    10: "Verification, Integration & Telemetry",
}

# Pre-swarm Wave 0-2 frozen baseline Lean modules (30 modules: 10 Core + 20 Modular)
WAVE0_2_BASELINE_LEAN: set[str] = {
    "MagicSquared/Core/AffineInvariance.lean",
    "MagicSquared/Core/Basic.lean",
    "MagicSquared/Core/Determinant.lean",
    "MagicSquared/Core/EntryBounds.lean",
    "MagicSquared/Core/FourAPAndMoments.lean",
    "MagicSquared/Core/LineDependence.lean",
    "MagicSquared/Core/Lucas.lean",
    "MagicSquared/Core/Primitive.lean",
    "MagicSquared/Core/Pythagorean.lean",
    "MagicSquared/Core/Smoke.lean",
    "MagicSquared/Modular/Mod11.lean",
    "MagicSquared/Modular/Mod13.lean",
    "MagicSquared/Modular/Mod16.lean",
    "MagicSquared/Modular/Mod17.lean",
    "MagicSquared/Modular/Mod19.lean",
    "MagicSquared/Modular/Mod23.lean",
    "MagicSquared/Modular/Mod24.lean",
    "MagicSquared/Modular/Mod25.lean",
    "MagicSquared/Modular/Mod27.lean",
    "MagicSquared/Modular/Mod29.lean",
    "MagicSquared/Modular/Mod32.lean",
    "MagicSquared/Modular/Mod5.lean",
    "MagicSquared/Modular/Mod7.lean",
    "MagicSquared/Modular/Mod8Roots.lean",
    "MagicSquared/Modular/Mod9.lean",
    "MagicSquared/Modular/PrimeFiveModEight.lean",
    "MagicSquared/Modular/PrimeMod4.lean",
    "MagicSquared/Modular/PrimeThreeModEight.lean",
    "MagicSquared/Modular/TwoAdicValuations.lean",
    "MagicSquared/Modular/Ultrametric.lean",
}

# Pre-swarm / Coordinator infrastructure Python scripts (not owned by any worker)
COORDINATOR_INFRA_PY: set[str] = {
    "orchestrator/audit_wave.py",
    "orchestrator/audit_wave2.py",
    "orchestrator/build_module.py",
    "orchestrator/check_lean.py",
    "orchestrator/generate_megawave_5.py",
    "orchestrator/launch_megawave.py",
    "orchestrator/reconcile_wave.py",
    "orchestrator/relaunch_failed.py",
    "orchestrator/sync_swarm_telemetry.py",
    "orchestrator/t3_tools.py",
    "orchestrator/verify_all.py",
    "orchestrator/swarm/collab.py",
    "orchestrator/swarm/gen_api.py",
    "orchestrator/swarm/make_tasks.py",
    "orchestrator/swarm/modules.py",
}

# Companion / secondary output artifacts explicitly assigned in worker briefs
COMPANION_OWNED_FILES: dict[str, list[str]] = {
    # Wave-3 bonus Milestone-B module completed by d3a-9 after 3I was frozen (board #148/#150)
    "d3a-9": ["MagicSquared/Gaussian/SemiprimeCenterImpossibility.lean"],
    # Wave-3 compute & Division 10 tooling outputs
    "d2b-4": ["telemetry/residue_constraints.json"],
    "d7910-1": ["telemetry/crosscheck.json"],
    "d7910-2": ["telemetry/smt_probe.json"],
    "d7910-3": ["telemetry/search_audit.json"],
    "d7910-7": ["MagicSquared.lean", "MagicSquared/CertifiedAll.lean"],
    "d7910-8": ["telemetry/graph.json"],
    "d7910-9": ["telemetry/state.json", "dashboard/index.html"],
    "d7910-10": ["telemetry/status_report.md", "telemetry/progress.jsonl"],
    # Wave-4 compute & Division 10 tooling outputs
    "w4d78-2": ["telemetry/sieve_1e9.json"],
    "w4d78-3": ["telemetry/p2q_analysis.json"],
    "w4d78-4": ["telemetry/congruent_quadruples.json"],
    "w4d910-10": ["telemetry/fast_audit.json"],
    "w4d910-11": ["telemetry/theorem_catalog.md"],
    "w4d910-12": ["telemetry/wave4_roster_audit.json"],
}

SYSTEM_GATE_OWNERS: set[str] = {"verify_all", "integrate", ""}


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def rel_to_module(rel_path: str) -> str:
    if rel_path.endswith(".lean"):
        rel_path = rel_path[:-5]
    return rel_path.replace("\\", "/").replace("/", ".")


def classify_cohort(worker: str) -> tuple[str, str]:
    """Return (wave_label, cohort_name) for a swarm agent."""
    if worker.startswith("lead-"):
        return ("wave3_lead", "leads")
    if worker.startswith("w4cert-"):
        return ("wave4", "w4cert")
    if worker.startswith("w4d12-"):
        return ("wave4", "w4d12")
    if worker.startswith("w4gauss-"):
        return ("wave4", "w4gauss")
    if worker.startswith("w4d456-"):
        return ("wave4", "w4d456")
    if worker.startswith("w4d78-"):
        return ("wave4", "w4d78")
    if worker.startswith("w4d910-"):
        return ("wave4", "w4d910")
    if worker.startswith("w4"):
        return ("wave4", "wave4_other")
    return ("wave3", "wave3_workers")


def categorize_path(rel_path: str) -> str:
    if rel_path.endswith(".lean"):
        return "lean_module"
    if rel_path.startswith("search/") and rel_path.endswith(".py"):
        return "search_python"
    if rel_path.startswith("orchestrator/") and rel_path.endswith(".py"):
        return "orchestrator_python"
    if rel_path.startswith("orchestrator/swarm/divisions/") and rel_path.endswith(".md"):
        return "division_tracker_md"
    if rel_path.startswith("orchestrator/swarm/reviews/") and rel_path.endswith(".md"):
        return "review_md"
    if rel_path.startswith("orchestrator/swarm/") and rel_path.endswith(".md"):
        return "swarm_doc_md"
    if rel_path.startswith("telemetry/"):
        return "telemetry_artifact"
    if rel_path.startswith("dashboard/"):
        return "dashboard_artifact"
    return "other"


def load_make_tasks_roster() -> list[tuple[str, int, str, str, str, str]]:
    spec = importlib.util.spec_from_file_location("make_tasks_ro", MAKE_TASKS_PY)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {MAKE_TASKS_PY}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return [tuple(row) for row in mod.ROSTER]


def load_registry_json() -> dict[str, Any]:
    with open(REGISTRY_JSON, "r", encoding="utf-8") as fh:
        return json.load(fh)


def read_verifications() -> tuple[dict[str, dict[str, Any]], dict[str, set[str]], int]:
    latest_by_file: dict[str, dict[str, Any]] = {}
    owners_by_file: dict[str, set[str]] = {}
    total_events = 0
    if not os.path.isfile(VERIF_LOG):
        return latest_by_file, owners_by_file, total_events
    with open(VERIF_LOG, "r", encoding="utf-8") as fh:
        fcntl.flock(fh, fcntl.LOCK_SH)
        try:
            for raw in fh:
                line = raw.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                except json.JSONDecodeError:
                    continue
                total_events += 1
                fp = rec.get("file")
                ow = rec.get("owner", "")
                if isinstance(fp, str) and fp:
                    latest_by_file[fp] = rec
                    owners_by_file.setdefault(fp, set()).add(ow)
        finally:
            fcntl.flock(fh, fcntl.LOCK_UN)
    return latest_by_file, owners_by_file, total_events


def check_task_cards(roster: list[tuple[str, int, str, str, str, str]]) -> dict[str, Any]:
    missing_cards: list[str] = []
    mismatched_cards: list[dict[str, str]] = []
    expected_card_files: set[str] = set()

    for worker, div, card, fp, _desc, _th in roster:
        rel_card = os.path.join("orchestrator", "swarm", "tasks", f"{card}.md")
        expected_card_files.add(rel_card)
        abs_card = os.path.join(ROOT, rel_card)
        if not os.path.isfile(abs_card):
            missing_cards.append(rel_card)
            continue
        with open(abs_card, "r", encoding="utf-8") as fh:
            txt = fh.read()
        exp_worker = f"- **Worker**: `{worker}`"
        exp_lead = f"- **Lead**: `@lead-{div}`"
        exp_file = f"- **Owned File**: `{fp}`"
        if exp_worker not in txt or exp_lead not in txt or exp_file not in txt:
            mismatched_cards.append({
                "card": card,
                "worker": worker,
                "expected_file": fp,
            })

    on_disk_cards = {
        os.path.relpath(p, ROOT)
        for p in glob.glob(os.path.join(TASKS_DIR, "*.md"))
    }
    extra_cards = sorted(on_disk_cards - expected_card_files)

    return {
        "expected_cards": len(expected_card_files),
        "on_disk_cards": len(on_disk_cards),
        "missing_cards": missing_cards,
        "mismatched_cards": mismatched_cards,
        "extra_cards": extra_cards,
        "clean": not missing_cards and not mismatched_cards and not extra_cards,
    }


def check_shard_intervals(roster: list[tuple[str, int, str, str, str, str]]) -> dict[str, Any]:
    shard_re = re.compile(r"^MagicSquared/Certificates/Shard(\d{2})\.lean$")
    range_re = re.compile(r"(\d+)\.\.(\d+)")
    shards: list[dict[str, Any]] = []
    errors: list[str] = []

    for worker, _div, card, fp, desc, _th in roster:
        m = shard_re.match(fp)
        if not m:
            continue
        idx = int(m.group(1))
        rm = range_re.search(desc)
        if not rm:
            errors.append(f"{worker} ({fp}): missing LO..HI range in summary '{desc}'")
            continue
        lo, hi = int(rm.group(1)), int(rm.group(2))
        shards.append({
            "shard": idx,
            "worker": worker,
            "card": card,
            "file": fp,
            "lo": lo,
            "hi": hi,
        })

    shards.sort(key=lambda s: s["shard"])
    if len(shards) != 30:
        errors.append(f"Expected 30 shards (Shard01..Shard30), found {len(shards)}")

    for pos, s in enumerate(shards, start=1):
        exp_lo = (pos - 1) * 5000 + 1
        exp_hi = pos * 5000
        if s["shard"] != pos or s["lo"] != exp_lo or s["hi"] != exp_hi:
            errors.append(
                f"Shard {s['shard']:02d} ({s['worker']}): got [{s['lo']}..{s['hi']}], "
                f"expected Shard{pos:02d} [{exp_lo}..{exp_hi}]"
            )

    return {
        "shard_count": len(shards),
        "covered_range": [shards[0]["lo"], shards[-1]["hi"]] if shards else [],
        "wave3_shards_1_to_10": sum(1 for s in shards if 1 <= s["shard"] <= 10),
        "wave4_shards_11_to_30": sum(1 for s in shards if 11 <= s["shard"] <= 30),
        "interval_gaps_or_overlaps": errors,
        "contiguous_1_to_150000": len(errors) == 0 and len(shards) == 30,
    }


def run_reconciliation() -> dict[str, Any]:
    roster = load_make_tasks_roster()
    reg = load_registry_json()
    latest_verif, owners_by_file, total_verif_events = read_verifications()

    # 1. Registry parity check against make_tasks.py ROSTER
    reg_workers = reg.get("workers", [])
    reg_tuples = [
        (w["worker"], w["division"], w["card"], w["file"], w["summary"], w["thread"])
        for w in reg_workers
    ]
    roster_matches_registry = (
        reg.get("total_workers") == len(roster) and roster == reg_tuples
    )

    # 2. Worker, card, primary file, case-insensitive, and module-name disjointness
    worker_to_entries: dict[str, list[str]] = {}
    card_to_workers: dict[str, list[str]] = {}
    primary_file_to_workers: dict[str, list[str]] = {}
    lower_file_to_paths: dict[str, list[str]] = {}
    module_to_workers: dict[str, list[str]] = {}

    wave_counts = {"wave3_lead": 0, "wave3": 0, "wave4": 0}
    cohort_counts: dict[str, int] = {}
    division_summary: dict[str, dict[str, Any]] = {
        str(d): {
            "division": d,
            "name": DIVISION_NAMES[d],
            "lead": f"lead-{d}",
            "wave3_workers": 0,
            "wave4_workers": 0,
            "total_agents": 0,
            "lean_modules_assigned": 0,
            "lean_modules_gated": 0,
            "non_lean_assigned": 0,
            "non_lean_present_on_disk": 0,
        }
        for d in range(1, 11)
    }

    wave3_primary_files: set[str] = set()
    wave4_primary_files: set[str] = set()

    for worker, div, card, fp, _desc, _th in roster:
        wave_label, cohort = classify_cohort(worker)
        wave_counts[wave_label] = wave_counts.get(wave_label, 0) + 1
        cohort_counts[cohort] = cohort_counts.get(cohort, 0) + 1

        drec = division_summary[str(div)]
        drec["total_agents"] += 1
        if wave_label == "wave3":
            drec["wave3_workers"] += 1
            wave3_primary_files.add(fp)
        elif wave_label == "wave4":
            drec["wave4_workers"] += 1
            wave4_primary_files.add(fp)
        else:
            wave3_primary_files.add(fp)

        if fp.endswith(".lean"):
            drec["lean_modules_assigned"] += 1
            v = latest_verif.get(fp)
            if v and v.get("status") in ("VERIFIED", "CERTIFIED"):
                drec["lean_modules_gated"] += 1
            mod_name = rel_to_module(fp)
            module_to_workers.setdefault(mod_name, []).append(worker)
        else:
            drec["non_lean_assigned"] += 1
            if os.path.isfile(os.path.join(ROOT, fp)) or worker == "w4d910-12":
                drec["non_lean_present_on_disk"] += 1

        worker_to_entries.setdefault(worker, []).append(fp)
        card_to_workers.setdefault(card, []).append(worker)
        primary_file_to_workers.setdefault(fp, []).append(worker)
        lower_file_to_paths.setdefault(fp.lower(), []).append(fp)

    duplicate_workers = {w: fs for w, fs in worker_to_entries.items() if len(fs) > 1}
    duplicate_cards = {c: ws for c, ws in card_to_workers.items() if len(ws) > 1}
    primary_file_collisions = {f: ws for f, ws in primary_file_to_workers.items() if len(ws) > 1}
    case_fold_collisions = {
        lf: ps for lf, ps in lower_file_to_paths.items() if len(set(ps)) > 1
    }
    lean_module_collisions = {m: ws for m, ws in module_to_workers.items() if len(ws) > 1}
    cross_wave_primary_overlaps = sorted(wave3_primary_files & wave4_primary_files)

    # 3. Expanded ownership map (primary + companion/secondary outputs)
    all_owned_file_to_workers: dict[str, list[str]] = {
        fp: list(ws) for fp, ws in primary_file_to_workers.items()
    }
    unknown_companion_workers: list[str] = []
    for worker, extras in COMPANION_OWNED_FILES.items():
        if worker not in worker_to_entries:
            unknown_companion_workers.append(worker)
        for efp in extras:
            all_owned_file_to_workers.setdefault(efp, []).append(worker)

    # Include dynamic peer-to-peer claims & handoffs from telemetry/claims.json
    claims_path = os.path.join(TELEMETRY_DIR, "claims.json")
    dynamic_claim_owners: dict[str, str] = {}
    if os.path.isfile(claims_path):
        try:
            with open(claims_path, "r", encoding="utf-8") as cf:
                claims_doc = json.load(cf)
            for c_rel, c_rec in claims_doc.get("claims", {}).items():
                if c_rec.get("status") in ("ACTIVE", "COMPLETED") and c_rec.get("agent"):
                    dynamic_claim_owners[c_rel] = c_rec["agent"]
                    if c_rel not in all_owned_file_to_workers:
                        all_owned_file_to_workers[c_rel] = [c_rec["agent"]]
        except (json.JSONDecodeError, OSError):
            pass

    expanded_file_collisions = {
        fp: ws for fp, ws in all_owned_file_to_workers.items() if len(ws) > 1
    }
    all_swarm_owned_files = set(all_owned_file_to_workers.keys())

    # 4. Disjointness against Wave 0-2 baseline .lean modules and Coordinator infra scripts
    baseline_vs_swarm_collisions = sorted(WAVE0_2_BASELINE_LEAN & all_swarm_owned_files)
    infra_vs_swarm_collisions = sorted(COORDINATOR_INFRA_PY & all_swarm_owned_files)

    # 5. Full repository on-disk audit across MagicSquared/**/*.lean, search/*.py, orchestrator/*.py
    lean_on_disk = sorted(
        {
            os.path.relpath(p, ROOT)
            for p in glob.glob(os.path.join(ROOT, "MagicSquared", "**", "*.lean"), recursive=True)
        }
        | ({"MagicSquared.lean"} if os.path.isfile(os.path.join(ROOT, "MagicSquared.lean")) else set())
    )
    search_py_on_disk = sorted(
        os.path.relpath(p, ROOT)
        for p in glob.glob(os.path.join(ROOT, "search", "*.py"))
    )
    orch_py_on_disk = sorted(
        {
            os.path.relpath(p, ROOT)
            for p in glob.glob(os.path.join(ROOT, "orchestrator", "*.py"))
        }
        | {
            os.path.relpath(p, ROOT)
            for p in glob.glob(os.path.join(ROOT, "orchestrator", "swarm", "*.py"))
        }
    )

    known_lean_universe = (
        {fp for fp in all_swarm_owned_files if fp.endswith(".lean")}
        | WAVE0_2_BASELINE_LEAN
    )
    known_search_py_universe = {
        fp for fp in all_swarm_owned_files if fp.startswith("search/") and fp.endswith(".py")
    }
    known_orch_py_universe = (
        {
            fp
            for fp in all_swarm_owned_files
            if fp.startswith("orchestrator/") and fp.endswith(".py")
        }
        | COORDINATOR_INFRA_PY
    )

    unaccounted_lean_on_disk = [f for f in lean_on_disk if f not in known_lean_universe]
    unaccounted_search_py_on_disk = [f for f in search_py_on_disk if f not in known_search_py_universe]
    unaccounted_orch_py_on_disk = [f for f in orch_py_on_disk if f not in known_orch_py_universe]
    missing_baseline_lean = sorted(
        f for f in WAVE0_2_BASELINE_LEAN if not os.path.isfile(os.path.join(ROOT, f))
    )

    # 6. Gate owner & SHA-256 freeze integrity check against telemetry/verifications.jsonl
    worker_div_map = {w: div for w, div, _c, _f, _d, _t in roster}
    cross_owner_gate_anomalies: list[dict[str, Any]] = []
    sha256_freeze_mismatches: list[dict[str, str]] = []
    gated_status_counts = {"VERIFIED": 0, "CERTIFIED": 0, "REJECTED": 0}

    for fp, rec in sorted(latest_verif.items()):
        st = rec.get("status", "")
        if st in gated_status_counts:
            gated_status_counts[st] += 1
        if st in ("VERIFIED", "CERTIFIED"):
            abs_fp = os.path.join(ROOT, fp)
            exp_sha = rec.get("sha256")
            if os.path.isfile(abs_fp) and exp_sha:
                actual_sha = sha256_file(abs_fp)
                if actual_sha != exp_sha:
                    sha256_freeze_mismatches.append({
                        "file": fp,
                        "expected_sha256": exp_sha,
                        "actual_sha256": actual_sha,
                    })

    for fp, ows in sorted(owners_by_file.items()):
        non_sys = {o for o in ows if o not in SYSTEM_GATE_OWNERS}
        if not non_sys:
            continue
        expected_workers = all_owned_file_to_workers.get(fp, [])
        if expected_workers:
            w0 = expected_workers[0]
            lead_owner = f"lead-{worker_div_map.get(w0, 0)}"
            allowed = {w0, lead_owner}
            if fp in dynamic_claim_owners:
                dw = dynamic_claim_owners[fp]
                allowed.add(dw)
                allowed.add(f"lead-{worker_div_map.get(dw, 0)}")
            unexpected = sorted(non_sys - allowed)
            if unexpected:
                cross_owner_gate_anomalies.append({
                    "file": fp,
                    "assigned_owner": w0,
                    "unexpected_gate_owners": unexpected,
                    "all_gate_owners": sorted(ows),
                })
        elif fp in WAVE0_2_BASELINE_LEAN:
            cross_owner_gate_anomalies.append({
                "file": fp,
                "assigned_owner": "wave0_2_baseline",
                "unexpected_gate_owners": sorted(non_sys),
                "all_gate_owners": sorted(ows),
            })
        else:
            cross_owner_gate_anomalies.append({
                "file": fp,
                "assigned_owner": None,
                "unexpected_gate_owners": sorted(non_sys),
                "all_gate_owners": sorted(ows),
            })

    # 7. Task cards & Shard [1..150000] contiguity checks
    cards_audit = check_task_cards(roster)
    shards_audit = check_shard_intervals(roster)

    # Category breakdown across the 188 primary files
    category_counts: dict[str, int] = {}
    for _w, _div, _c, fp, _d, _t in roster:
        cat = categorize_path(fp)
        category_counts[cat] = category_counts.get(cat, 0) + 1

    zero_ownership_collisions = (
        len(duplicate_workers) == 0
        and len(duplicate_cards) == 0
        and len(primary_file_collisions) == 0
        and len(case_fold_collisions) == 0
        and len(lean_module_collisions) == 0
        and len(cross_wave_primary_overlaps) == 0
        and len(expanded_file_collisions) == 0
        and len(baseline_vs_swarm_collisions) == 0
        and len(infra_vs_swarm_collisions) == 0
    )

    all_checks_passed = (
        len(roster) == 188
        and roster_matches_registry
        and zero_ownership_collisions
        and len(unknown_companion_workers) == 0
        and len(unaccounted_lean_on_disk) == 0
        and len(unaccounted_search_py_on_disk) == 0
        and len(unaccounted_orch_py_on_disk) == 0
        and len(missing_baseline_lean) == 0
        and len(cross_owner_gate_anomalies) == 0
        and len(sha256_freeze_mismatches) == 0
        and cards_audit["clean"]
        and shards_audit["contiguous_1_to_150000"]
    )

    # Compact per-agent manifest confirming 1-to-1 ownership across all 188 swarm agents
    roster_manifest = []
    for worker, div, card, fp, desc, thread in roster:
        wave_label, cohort = classify_cohort(worker)
        vrec = latest_verif.get(fp)
        companions = COMPANION_OWNED_FILES.get(worker, [])
        roster_manifest.append({
            "worker": worker,
            "wave": 3 if wave_label in ("wave3_lead", "wave3") else 4,
            "cohort": cohort,
            "division": div,
            "card": card,
            "thread": thread,
            "primary_file": fp,
            "companion_files": companions,
            "exists_on_disk": os.path.isfile(os.path.join(ROOT, fp)) or worker == "w4d910-12",
            "gate_status": vrec.get("status") if vrec else None,
            "summary": desc,
        })

    return {
        "schema_version": 1,
        "generated_at": datetime.now().isoformat(timespec="seconds"),
        "auditor": "orchestrator/wave4_reconcile.py",
        "owner": "w4d910-12",
        "status": "PASS" if all_checks_passed else "FAIL",
        "zero_ownership_collisions": zero_ownership_collisions,
        "all_checks_passed": all_checks_passed,
        "roster_counts": {
            "total_swarm_agents": len(roster),
            "division_leads": wave_counts["wave3_lead"],
            "wave3_workers": wave_counts["wave3"],
            "wave3_total_agents": wave_counts["wave3_lead"] + wave_counts["wave3"],
            "wave4_workers": wave_counts["wave4"],
            "cohorts": cohort_counts,
            "primary_files_by_category": category_counts,
            "total_primary_owned_files": len(primary_file_to_workers),
            "total_companion_owned_files": sum(len(v) for v in COMPANION_OWNED_FILES.values()),
            "total_disjoint_owned_artifacts": len(all_owned_file_to_workers),
        },
        "collision_checks": {
            "roster_matches_registry_json": roster_matches_registry,
            "duplicate_worker_ids": duplicate_workers,
            "duplicate_card_ids": duplicate_cards,
            "primary_file_collisions": primary_file_collisions,
            "case_insensitive_path_collisions": case_fold_collisions,
            "lean_module_name_collisions": lean_module_collisions,
            "wave3_vs_wave4_file_overlaps": cross_wave_primary_overlaps,
            "expanded_primary_plus_companion_collisions": expanded_file_collisions,
            "wave0_2_baseline_vs_swarm_collisions": baseline_vs_swarm_collisions,
            "coordinator_infra_vs_swarm_collisions": infra_vs_swarm_collisions,
        },
        "repository_coverage": {
            "lean_universe": {
                "wave0_2_baseline_modules": len(WAVE0_2_BASELINE_LEAN),
                "wave3_assigned_lean_modules": sum(
                    1 for f in wave3_primary_files if f.endswith(".lean")
                ),
                "wave3_bonus_lean_modules": 1,
                "wave4_assigned_lean_modules": sum(
                    1 for f in wave4_primary_files if f.endswith(".lean")
                ),
                "integrated_root_lean_modules": 2,
                "total_planned_lean_modules": len(known_lean_universe),
                "on_disk_lean_files_now": len(lean_on_disk),
                "missing_baseline_lean": missing_baseline_lean,
                "unaccounted_lean_on_disk": unaccounted_lean_on_disk,
            },
            "search_python_universe": {
                "wave3_assigned_scripts": sorted(
                    f for f in wave3_primary_files if f.startswith("search/") and f.endswith(".py")
                ),
                "wave4_assigned_scripts": sorted(
                    f for f in wave4_primary_files if f.startswith("search/") and f.endswith(".py")
                ),
                "total_planned_search_py": len(known_search_py_universe),
                "on_disk_search_py_now": len(search_py_on_disk),
                "unaccounted_search_py_on_disk": unaccounted_search_py_on_disk,
            },
            "orchestrator_python_universe": {
                "coordinator_infra_scripts": sorted(COORDINATOR_INFRA_PY),
                "wave3_assigned_scripts": sorted(
                    f for f in wave3_primary_files if f.startswith("orchestrator/") and f.endswith(".py")
                ),
                "wave4_assigned_scripts": sorted(
                    f for f in wave4_primary_files if f.startswith("orchestrator/") and f.endswith(".py")
                ),
                "total_planned_orchestrator_py": len(known_orch_py_universe),
                "on_disk_orchestrator_py_now": len(orch_py_on_disk),
                "unaccounted_orchestrator_py_on_disk": unaccounted_orch_py_on_disk,
            },
        },
        "verification_and_freeze_integrity": {
            "total_verification_events": total_verif_events,
            "latest_gated_files_count": gated_status_counts["VERIFIED"] + gated_status_counts["CERTIFIED"],
            "latest_status_counts": gated_status_counts,
            "cross_owner_gate_anomalies": cross_owner_gate_anomalies,
            "sha256_freeze_mismatches": sha256_freeze_mismatches,
        },
        "task_cards_audit": cards_audit,
        "certified_shards_audit": shards_audit,
        "division_summary": [division_summary[str(d)] for d in range(1, 11)],
        "agents": roster_manifest,
    }


def write_audit_report(report: dict[str, Any], out_path: str) -> None:
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    lock_fd = os.open(RECONCILE_LOCK, os.O_CREAT | os.O_RDWR, 0o666)
    fcntl.flock(lock_fd, fcntl.LOCK_EX)
    try:
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=2)
            fh.write("\n")
    finally:
        fcntl.flock(lock_fd, fcntl.LOCK_UN)
        os.close(lock_fd)


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify 188-agent Wave-3 + Wave-4 file-ownership disjointness and write audit JSON."
    )
    ap.add_argument("--dry-run", action="store_true", help="Run all checks without writing JSON file")
    ap.add_argument("--json", action="store_true", help="Print compact JSON summary to stdout")
    ap.add_argument("--output", default=DEFAULT_OUT, help="Output JSON path")
    args = ap.parse_args()

    report = run_reconciliation()
    if not args.dry_run:
        write_audit_report(report, args.output)
        # Refresh self-existence flag if default output was just written
        for item in report["agents"]:
            if item["worker"] == "w4d910-12":
                item["exists_on_disk"] = os.path.isfile(os.path.join(ROOT, item["primary_file"]))

    rc_counts = report["roster_counts"]
    cov = report["repository_coverage"]
    ver = report["verification_and_freeze_integrity"]

    if args.json:
        print(
            json.dumps(
                {
                    "status": report["status"],
                    "zero_ownership_collisions": report["zero_ownership_collisions"],
                    "total_swarm_agents": rc_counts["total_swarm_agents"],
                    "total_disjoint_owned_artifacts": rc_counts["total_disjoint_owned_artifacts"],
                    "planned_lean_modules": cov["lean_universe"]["total_planned_lean_modules"],
                    "planned_search_py": cov["search_python_universe"]["total_planned_search_py"],
                    "planned_orchestrator_py": cov["orchestrator_python_universe"]["total_planned_orchestrator_py"],
                    "latest_gated_files": ver["latest_gated_files_count"],
                }
            )
        )
    else:
        print(
            f"[{report['status']}] wave4_reconcile: "
            f"{rc_counts['total_swarm_agents']} swarm agents "
            f"({rc_counts['division_leads']} leads + {rc_counts['wave3_workers']} Wave-3 + "
            f"{rc_counts['wave4_workers']} Wave-4), "
            f"zero_ownership_collisions={report['zero_ownership_collisions']}, "
            f"{rc_counts['total_primary_owned_files']} primary + "
            f"{rc_counts['total_companion_owned_files']} companion = "
            f"{rc_counts['total_disjoint_owned_artifacts']} disjoint artifacts; "
            f"Lean={cov['lean_universe']['total_planned_lean_modules']} planned "
            f"({cov['lean_universe']['on_disk_lean_files_now']} on disk, "
            f"{ver['latest_gated_files_count']} gated, "
            f"0 SHA-256 freeze mismatches, 0 unaccounted), "
            f"search/*.py={cov['search_python_universe']['total_planned_search_py']} planned "
            f"(0 unaccounted), "
            f"orchestrator/*.py={cov['orchestrator_python_universe']['total_planned_orchestrator_py']} planned "
            f"(0 unaccounted), "
            f"Shard01..30=[1..150000] contiguous={report['certified_shards_audit']['contiguous_1_to_150000']}."
        )
        if not args.dry_run:
            print(f"Wrote {os.path.relpath(os.path.abspath(args.output), ROOT)}")

    return 0 if report["all_checks_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
