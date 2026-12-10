#!/usr/bin/env python3
"""Generate Megawave 5 manifest: 20 bounded-verification shards (c=1..25000) + 2 synthesis/geometry teams."""

import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "orchestrator", "waves", "megawave_5.json")

agents = []
step = 1250
for idx in range(1, 21):
    lo = (idx - 1) * step + 1
    hi = idx * step
    tag = f"{idx:02d}"
    agents.append({
        "team": f"Team 7B_{tag}",
        "preset": "neon",
        "role": f"Certified Center Shard {lo}..{hi}",
        "file": f"MagicSquared/Certificates/Shard{tag}.lean",
        "prompt": (
            f"Import MagicSquared.Certificates.CheckerSoundness.\n"
            f"Prove **`shard_{tag}_no_candidate`** :\n"
            f"`∀ c : ℕ, {lo} ≤ c → c ≤ {hi} → checkCenterCandidate c = false`.\n"
            f"Implementation tip: define a helper `checkRange (lo hi : ℕ) : Bool := (List.range (hi + 1 - lo)).all (fun k => !(checkCenterCandidate (lo + k)))` "
            f"(or `Nat.all` / `Finset.Icc`), prove `∀ k < (hi + 1 - lo), ...` -> `∀ c, lo ≤ c → c ≤ hi → checkCenterCandidate c = false` from `checkRange {lo} {hi} = true`! "
            f"Benchmark `decide` first; if `decide` takes > 5s on `1250` integers, use `native_decide` so `check_lean.py` finishes in < 3s!"
        ),
    })

agents.append({
    "team": "Team 8H",
    "preset": "neon",
    "role": "Sharpness & Axiom-Independence Synthesis",
    "file": "MagicSquared/Literature/SharpnessSynthesis.lean",
    "prompt": (
        "Import MagicSquared.Core.Basic, MagicSquared.Literature.ParkerSquare, "
        "MagicSquared.Literature.RepeatedEightLines, MagicSquared.Literature.EulerSemiMagic, "
        "MagicSquared.Literature.SallowsSevenLines, MagicSquared.Literature.BremnerSevenSquares, "
        "MagicSquared.Geometry.FourCenterLinesSolved, MagicSquared.Geometry.MultiplicativeMagicSquares.\n"
        "Prove **`all_hypothesis_sharpness_witnesses`**: a single conjunctive theorem packing all 6 verified sharpness witnesses "
        "(8/8 repeated squares, 6/8 semi-magic 9 distinct squares, 7/8 lines 9 distinct squares, 7/9 squares magic, 4/4 center lines 9 distinct squares, multiplicative 8/8 magic 9 distinct squares), "
        "demonstrating that weakening ANY constraint of `IsMagicSquareOfSquares` immediately admits verified solutions!"
    ),
})

agents.append({
    "team": "Team 5K",
    "preset": "opus",
    "role": "Power-Sum Hierarchy on Magic Squares",
    "file": "MagicSquared/Geometry/PowerSumHierarchy.lean",
    "prompt": (
        "Import MagicSquared.Core.Basic, MagicSquared.Core.Lucas, MagicSquared.Core.FourAPAndMoments, Mathlib.Tactic.Ring.\n"
        "Prove the complete k=1,2,3 power-sum hierarchy for `lucasSquare C u v`: "
        "1st power sums (all 8 lines = 3C), 2nd power sums along all 8 lines (explicit closed forms showing why Row 0 = Row 2 and Col 0 = Col 2 while diagonals and center rows differ by multiples of `u*v` and `u^2 - v^2`), "
        "and 3rd power sum of all 9 entries (`9 * C^3 + 18 * C * (u^2 + v^2)`)."
    ),
})

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w", encoding="utf-8") as f:
    json.dump({"wave": 5, "title": "Megawave 5 — 22 Parallel Subagents (20 Verification Shards c <= 25000 + Sharpness & Power Sums)", "agents": agents}, f, indent=2)
print(f"Wrote {len(agents)} agents to {OUT}")
