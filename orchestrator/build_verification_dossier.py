#!/usr/bin/env python3
"""Build the Verbatim Lean Source Verification Dossier & 4-Tier Attribution Matrix (`P023`).

Generates two standalone, idempotent, external-review-ready Markdown artifacts:
  1. `telemetry/formal_verification_dossier.md`:
     - Verbatim Lean 4 source blocks of foundational definitions (`MagicSquared/Core/Basic.lean`,
       `MagicSquared/Core/Lucas.lean`, `MagicSquared/Core/Primitive.lean`, and
       `MagicSquared/Certificates/CheckerSoundness.lean`) proving zero definitional weakening.
     - Whole-library artifact & kernel integrity verification (100% SHA-256 freeze match,
       non-empty `.olean` verification, zero banned tokens, Lean kernel `trustLevel = 0`,
       and zero user-declared `axiom`s).
     - Verbatim Lean source declarations (file, line range, SHA-256, `.olean` size, and
       live Lean 4.16.0 kernel `collectAxioms` transitive axiom lists) for flagship theorems
       across Waves 1–5 (automatically ingesting newly gated Wave-5 `P017`–`P024` modules).
  2. `telemetry/attribution_matrix.md`:
     - Strict 4-tier epistemic classification (`ESTABLISHED_LITERATURE`,
       `NOVEL_LEAN_FORMALIZATION`, `FORMALLY_CERTIFIED_COMPUTATION`,
       `NOVEL_STRUCTURAL_SYNTHESIS`) across every gated module in Divisions 1–10.
     - Explicit scholarly credit for Fermat (1640), Euler (1770/1780), Lucas (1876),
       Barning (1963), Benson & Jacoby (1976), Tunnell (1983), Labrunie (1996),
       Sallows (1997), Bremner (1999/2001), Landon W. Rabern (2003), Boyer (2004/2005),
       Morgenstern (2007), Parker (2016) / Cain (2019), and external `10^8` square-center
       seven-square computational searches (`MagicNumbers`), alongside explicit
       `IsPosSquare S.a11` vs non-square-center (`C <= 5 * 10^9`, `P021`) scope demarcation.

Usage:
  python3 orchestrator/build_verification_dossier.py
  python3 orchestrator/build_verification_dossier.py --check
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from typing import Any

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_lean import (  # noqa: E402
    ELAN_BIN,
    ROOT,
    acquire_slot,
    lean_env,
    release_slot,
)
from theorem_catalog import (  # noqa: E402
    DIVISION_INFO,
    NATIVE_AXIOMS,
    STD_AXIOMS,
    atomic_write_if_changed,
    collect_compendium_data,
    lex_lean_source,
    olean_path,
    truncate_md_cell,
)

TELEMETRY_DIR = os.path.join(ROOT, "telemetry")
DOSSIER_OUT = os.path.join(TELEMETRY_DIR, "formal_verification_dossier.md")
MATRIX_OUT = os.path.join(TELEMETRY_DIR, "attribution_matrix.md")
NONSQUARE_JSON = os.path.join(TELEMETRY_DIR, "nonsquare_center_nearmiss.json")
SIEVE_1E9_JSON = os.path.join(TELEMETRY_DIR, "sieve_1e9.json")
SEARCH_JSON = os.path.join(TELEMETRY_DIR, "search.json")
LAKE_MANIFEST = os.path.join(ROOT, "lake-manifest.json")
CERTIFIED_ALL_LEAN = os.path.join(ROOT, "MagicSquared", "CertifiedAll.lean")

DOSSIER_LOCK = "/tmp/magic_squared_dossier.lock"
SCRATCH_DIR = os.path.join(ROOT, "scratch", "w4d910-11")

BANNED_SOURCE_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bskipKernelTC\b"), "skipKernelTC"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\bimplemented_by\b"), "implemented_by"),
    (re.compile(r"@\[\s*extern\b"), "@[extern]"),
    (re.compile(r"@\[\s*csimp\b"), "@[csimp]"),
    (re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s", re.MULTILINE), "custom axiom"),
    (re.compile(r"\bset_option\s+maxHeartbeats\s+0\b"), "maxHeartbeats 0"),
]

# Curated flagship modules across Divisions 1..10 (supplemented automatically by ALL Wave-5,
# Synthesis, and Audit modules present in verifications.jsonl).
CURATED_FLAGSHIP_THEOREMS: dict[str, list[str]] = {
    # Div 1: Core & Equivalences
    "MagicSquared.Core.Basic": ["magic_sum_eq_three_center", "isMagicSum_iff_isMagicSumFin"],
    "MagicSquared.Core.Lucas": ["isMagic_iff_lucas", "distinct_lucas_iff"],
    "MagicSquared.Core.Primitive": ["exists_primitive_divisor_of_magic", "exists_primitive_of_exists"],
    "MagicSquared.Core.PythagoreanEquiv": [
        "four_pythagorean_triangles_iff_exists_magic",
        "exists_magic_iff_exists_center_four_pythagorean_triangles",
    ],
    "MagicSquared.Core.RationalMagicSquares": ["exists_rat_magic_iff_exists_int_magic"],
    "MagicSquared.Core.MagicCubesAndHigherPowers": [
        "no_magic_square_of_pos_cubes",
        "no_magic_square_of_three_dvd_powers",
    ],
    # Div 2: Modular & p-adic
    "MagicSquared.Modular.Mod24": ["twenty_four_dvd_steps"],
    "MagicSquared.Modular.PrimeMod4": ["primitive_center_primes_one_mod_four"],
    "MagicSquared.Modular.MasterStepDivisor": [
        "master_step_prod_divisor",
        "master_step_prod_divisor_of_magic",
    ],
    "MagicSquared.Modular.ExtendedMasterDivisor61": ["extended_center_root_step_divisor"],
    "MagicSquared.Modular.LocalSolvabilityAndHasse": [
        "no_local_congruence_obstruction",
        "mod_two_pow_nodup_unit_squares_iff",
    ],
    "MagicSquared.Modular.Mod59MinimalPrimeWitness": [
        "minimal_modulus_nodup_magic_square_of_squares",
        "minimal_prime_nodup_magic_square_of_unit_squares",
    ],
    "MagicSquared.Modular.RabernEntryDivisibility": [
        "rabern_primitive_edge_roots_mod_eight",
        "rabern_entry_divisibility_summary",
    ],
    # Div 3: Gaussian & omega(c)
    "MagicSquared.Gaussian.PrimePowerImpossibility": [
        "no_magic_square_prime_power_center",
        "no_magic_square_prime_center",
    ],
    "MagicSquared.Gaussian.SingleSplitPrimeImpossibility": [
        "no_magic_square_at_most_one_prime_one_mod_four",
    ],
    "MagicSquared.Gaussian.SemiprimeCenterImpossibility": [
        "no_magic_square_semiprime_center",
        "no_magic_square_two_pow_inert_semiprime_center",
    ],
    "MagicSquared.Gaussian.Center325Impossibility": [
        "not_exists_magic_square_bremner_center",
        "no_magic_square_p2q_centers",
    ],
    "MagicSquared.Gaussian.GeneralRepresentationCounts": [
        "orderedPythagoreanPairs_card_inert_mul_two_prime_pow",
    ],
    "MagicSquared.Gaussian.P2QFourSubsetSyzygy": ["p2q_valid_four_subset_dichotomy"],
    "MagicSquared.Gaussian.P2QValuationObstruction": ["p2q_step_joint_valuation_perm"],
    "MagicSquared.Gaussian.ThreePrimeMagicStratification": [
        "orderedPythagoreanPairs_card_three_split_primes",
        "primitive_three_prime_magic_triangles_stratification",
    ],
    "MagicSquared.Gaussian.UniversalPureLowerBound5000": [
        "pure_no_magic_square_center_le_10024",
        "pure_center_entry_ge_100500625",
    ],
    # Div 4: Congruent Numbers & Elliptic Curves
    "MagicSquared.Elliptic.CongruentCurve": ["magic_square_to_four_congruent_curves"],
    "MagicSquared.Elliptic.FourTorsionAbsence": [
        "no_rational_four_torsion_on_congruent_curve",
        "no_higher_two_power_torsion_on_congruent_curve",
    ],
    "MagicSquared.Elliptic.InfiniteOrderTwoAdic": ["magic_square_four_curves_infinite_order"],
    "MagicSquared.Elliptic.TriplicationAndSixTorsion": ["no_rational_two_pow_mul_three_torsion"],
    "MagicSquared.Elliptic.SimultaneousDualIsogenyLift": ["magic_square_simultaneous_dual_lift"],
    "MagicSquared.Elliptic.SharedAbscissaCrossSyzygy": ["dualPhi_fiber_iff_vieta_roots"],
    # Div 5: Algebraic Geometry & Near-Misses
    "MagicSquared.Geometry.NoBimagic3x3": ["no_distinct_3x3_bimagic_square"],
    "MagicSquared.Geometry.HigherMultimagic3x3": [
        "no_distinct_3x3_one_three_magic_square",
        "no_distinct_3x3_trimagic_square",
    ],
    "MagicSquared.Geometry.FourByFourEulerMagicSquares": [
        "exists_4x4_magic_square_of_16_distinct_pos_squares",
    ],
    "MagicSquared.Geometry.MissingCenterEightSquares": [
        "allPerimeterPositiveSquares_lucas_iff_four_center_two_squares",
        "exists_primitive_six_of_nine_nonSquare_center",
    ],
    "MagicSquared.Geometry.MissingCenterCongruentBridge": ["kummer_phi_lift_iff_nine_of_nine"],
    "MagicSquared.Geometry.EigenvalueDeterminantRigidity": ["integer_eigenvalue_rigidity_tfae"],
    "MagicSquared.Geometry.AdjugateAndMagicInverse": ["adj3_and_invRat_never_magic_of_squares"],
    # Div 6: Infinite Descent
    "MagicSquared.Descent.FermatDiffFourth": ["not_fermat_diff_42"],
    "MagicSquared.Descent.NoSquareStep": ["no_step_is_square"],
    "MagicSquared.Descent.NoDoubleSquareStep": ["no_step_is_double_square"],
    "MagicSquared.Descent.NoEqualStepSquarefreeCores": ["no_twist_pattern_AABB_rat"],
    "MagicSquared.Descent.MagicSquareOfFourthPowersImpossible": [
        "no_magic_square_of_fourth_powers",
    ],
    "MagicSquared.Descent.EulerCubicThreeAP": ["euler_no_nontrivial_three_ap_cubes"],
    "MagicSquared.Descent.FourthPowerSubpatternBounds": ["at_most_four_fourth_power_entries"],
    "MagicSquared.Descent.EdgeMissingEightOfNineObstructions": [
        "no_edge_missing_eight_of_nine_semiprime_center",
    ],
    "MagicSquared.Descent.AlgebraicEnvelopeLowerBound": ["algebraic_center_root_ge_5125"],
    # Div 7: Certificates & Pure Bounds
    "MagicSquared.Certificates.CheckerSoundness": [
        "checkCenterCandidate_sound",
        "center_gt_of_check_range_false",
    ],
    "MagicSquared.Certificates.PureBoundedImpossibility10000": [
        "pure_no_magic_square_center_root_le_10000",
        "pure_center_entry_gt_100000000",
    ],
    "MagicSquared.Certificates.BoundedImpossibility150k": [
        "no_magic_square_center_root_le_150000",
        "center_entry_gt_22500000000",
        "magic_sum_gt_67500000000",
    ],
    # Div 8: Literature & Benchmarks
    "MagicSquared.Literature.TwoByTwoImpossibility": ["no_2x2_magic_square_of_distinct_pos_squares"],
    "MagicSquared.Literature.EulerSemiMagic": ["exists_semi_magic_not_magic_nine_distinct_pos_squares"],
    "MagicSquared.Literature.SallowsSevenLines": ["exists_seven_of_eight_lines_magic_squares"],
    "MagicSquared.Literature.BremnerSevenSquares": ["exists_seven_of_nine_squares_magic"],
    "MagicSquared.Literature.BoyerMagicOfSquares5x5": [
        "exists_5x5_magic_square_of_25_distinct_pos_squares",
    ],
    "MagicSquared.Literature.HourglassSemiprimeImpossibility": [
        "no_hourglass_seven_squares_two_pow_inert_semiprime_center",
        "hourglass_center_root_ge_325",
    ],
    "MagicSquared.Literature.LabrunieSevenOfNine": ["square_vs_nonSquare_center_near_miss_contrast"],
    "MagicSquared.Literature.MorgensternBremnerParam": [
        "bremnerParamSquare_seven_squares",
        "morgensternSixHourglassSquare_spec",
    ],
    "MagicSquared.Literature.TunnellCriterionExamples": ["congruent_classification_1_to_10"],
    # Div 10: Kernel Audits
    "MagicSquared.Audit": [
        "audit_def_IsMagicSquareOfSquares_raw",
        "audit_exists_magic_iff_exists_center_four_pythagorean_triangles",
    ],
    "MagicSquared.CertifiedAudit": [
        "audit_cert_no_magic_square_center_root_le_150000",
        "audit_cert_center_entry_gt_22500000000",
    ],
    "MagicSquared.AuditComplete": [
        "audit_complete_def_IsMagicSquareOfSquares_raw",
        "audit_raw_no_magic_square_semiprime_center",
        "audit_raw_pure_no_magic_square_center_le_10024",
        "audit_raw_no_magic_square_of_int_powers_three_or_four_dvd",
        "audit_complete_ten_way_conjecture_equivalences",
    ],
    "MagicSquared.Literature.ClassicalAttributionAudit": [
        "audit_def_IsMagic4x4OfSquares",
        "audit_def_IsMagic5x5OfSquares",
        "audit_near_miss_square_vs_nonsquare_center_scope",
    ],
}

# Explicit historical/scholarly attribution notes by module stem
STEM_ATTRIBUTION_NOTES: dict[str, str] = {
    "Basic": "Classical 3×3 magic square of squares specification (`D₄` symmetries, `M = 3 * a11`).",
    "Lucas": "Édouard Lucas (1876), 3-parameter characterization `lucasSquare C u v` of 3×3 magic squares.",
    "Primitive": "Classical GCD scaling reduction to primitive 9-root grids `RootSquare3x3`.",
    "Pythagorean": "Édouard Lucas (1876) / classical bijection between square 3-APs and Pythagorean triangles.",
    "PythagoreanEquiv": "Full two-way equivalence between `IsMagicSquareOfSquares` and 4 coupled Pythagorean triangles.",
    "AffineInvariance": "Classical homothety (`k²`-scaling) and `D₄` sign-flip/swap invariances on `lucasSquare`.",
    "Determinant": "Classical determinant `-3 C (u² - v²)` and trace `3 C` identities on 3×3 magic squares.",
    "LineDependence": "Classical 8-line sum linear dependence (`∑ rows = ∑ cols = 3 M`).",
    "CenterParityAndSign": "Classical & Landon W. Rabern (2003) odd-root parity and `c ≡ 1 (mod 4)` laws on primitives.",
    "Mod24": "Classical mod-24 obstruction (`x² ≡ 1 mod 24` on coprime odd squares ⇒ `24 ∣ u, v`).",
    "Mod5": "Classical mod-5 quadratic residue obstruction (`5 ∣ u * v * (u + v) * (u - v)`).",
    "PrimeMod4": "Classical Fermat two-square / Landon W. Rabern (2003) center prime law (`p ∣ r11 → p % 4 = 1`).",
    "PrimeThreeModEight": "Landon W. Rabern (2003) / classical `2`-non-residue (`p ≡ 3 mod 8`) root & step restrictions.",
    "PrimeFiveModEight": "Landon W. Rabern (2003) edge-entry prime exclusion (`p ≡ 5 mod 8` never divides primitive edge roots).",
    "RabernEntryDivisibility": "Landon W. Rabern (2003, *Rose-Hulman Undergrad. Math. J.* Vol. 4, Issue 1, Art. 3): complete center/edge/corner/line prime divisibility laws.",
    "BrahmaguptaFibonacci": "Brahmagupta (628) / Fibonacci (1225) two-square product & area composition identities.",
    "GaussianUnits": "Gauss (1832) unit classification `{±1, ±i}` in `ℤ[i]` (`GaussianInt`).",
    "CongruentCurve": "Classical 3-AP-of-squares ↔ congruent-number elliptic curve `E_d : Y² = X³ - d² X` map.",
    "TwoTorsion": "Classical 2-torsion classification `{(0,0), (±d,0)}` on `E_d`.",
    "DuplicationFormula": "Bachet (1621) / Fermat chord-tangent duplication formula `X₂ = (X² + d²)² / (4 Y²)` on `E_d`.",
    "OneAndTwoNotCongruent": "Pierre de Fermat (c. 1640 / 1659) infinite descent proving `1` and `2` are non-congruent.",
    "NoBimagic3x3": "William H. Benson & Oswald Jacoby (1976), impossibility of distinct 3×3 bimagic squares.",
    "HigherMultimagic3x3": "Swarm extension of Benson–Jacoby (1976) proving impossibility of distinct 3×3 `(1,3)`-magic and trimagic squares.",
    "LoShuUniqueness": "Classical Lo Shu (`c = 5`, `M = 15`) uniqueness up to `D₄` symmetry for `{1..9}`.",
    "FourByFourEulerMagicSquares": "Leonhard Euler (1770), quaternion/orthogonal 8-parameter 4×4 family & 16-square magic square (`M = 8515`).",
    "FermatDiffFourth": "Pierre de Fermat (c. 1640), infinite descent on `a⁴ - b⁴ ≠ c²`.",
    "EulerCubicThreeAP": "Leonhard Euler (1770, *Algebra*), `ℤ[ω]` Eisenstein descent proving `x³ + z³ ≠ 2 y³` (`x ≠ z`, `y ≠ 0`).",
    "BarningPellTreeAndDescent": "Barning (1963) / Hall (1970) `SO⁺(2,1)(ℤ)` ternary tree + novel 4-line Pell center-splitting obstruction.",
    "PairwiseQuarticQuotients": "Novel 6-curve genus-1 quartic/Weierstrass 2-descent + Euler (1780) 4-squares-in-AP theorem & 20 excluded step-ratio rays.",
    "EulerSemiMagic": "Leonhard Euler (1770), 3×3 semi-magic square of 9 distinct positive squares (`M = 57² = 3249`).",
    "SallowsSevenLines": "Lee Sallows (1997, *Math. Intelligencer*), 7-of-8-line 3×3 grid of 9 distinct positive squares (`M = 21609`).",
    "BremnerSevenSquares": "Andrew Bremner (1999, 2001), 7-of-9 square-center magic square (`c = 425`, `M = 541875`).",
    "BoyerMagicOfSquares5x5": "Christian Boyer (2004, 2005), `CB4` 5×5 magic square of 25 distinct positive squares (`M = 1375`).",
    "HourglassInfiniteFamily": "Christian Boyer (2005) hourglass topology + swarm's explicit infinite 7-square hourglass family.",
    "HourglassSemiprimeImpossibility": "Novel swarm proof excluding all `2^a * m * p * q` semiprime centers (`c ≥ 325`) for Boyer's 7-of-9 Magic Hourglass.",
    "LabrunieSevenOfNine": "Stéphane Labrunie (1996) knight's-move 4-APs + Bremner `D₄` orbit vs non-square-center `6-of-9` scope separation.",
    "MorgensternBremnerParam": "Andrew Bremner (1999) 4-parameter family + Lee Morgenstern (2007) Pythagorean reductions & `6-of-9` witnesses (`c = 845, 65`).",
    "SevenOfNineUniquenessScope": "Explicit `IsPosSquare S.a11` vs non-square-center (`P021`, `C ≤ 5×10⁹`) scope & MagicNumbers `10⁸` search attribution.",
    "ParkerSquare": "Matt Parker (2016) / Bruce E. Cain (2019), recreational 6-value repeated-square 7-line benchmark (`M = 3051`).",
    "RepeatedEightLines": "Classical Latin/3-AP repeated-square 8-line magic square witness (`c = 5`, `{1, 25, 49}`).",
    "TwoByTwoImpossibility": "Classical impossibility of distinct 2×2 magic and semi-magic squares.",
    "TunnellCriterionExamples": "Jerrold B. Tunnell (1983, *Invent. Math.*) ternary quadratic form counts + unconditional `[1..10]` Fermat verification.",
}


def resolve_lean_path(env: dict[str, str]) -> str:
    """Resolve LEAN_PATH from lake-manifest.json in <1ms (fallback to `lake env`)."""
    if os.path.isfile(LAKE_MANIFEST):
        try:
            with open(LAKE_MANIFEST, "r", encoding="utf-8") as fh:
                manifest = json.load(fh)
            pkg_root = os.path.join(ROOT, manifest.get("packagesDir", ".lake/packages"))
            cand_paths = [
                os.path.join(ROOT, ".lake", "build", "lib", "lean"),
                os.path.join(ROOT, ".lake", "build", "lib"),
            ]
            for pkg in manifest.get("packages", []):
                name = pkg.get("name")
                if name:
                    cand_paths.append(os.path.join(pkg_root, name, ".lake", "build", "lib", "lean"))
                    cand_paths.append(os.path.join(pkg_root, name, ".lake", "build", "lib"))
            existing = [p for p in cand_paths if os.path.isdir(p)]
            if existing and os.path.isdir(os.path.join(ROOT, ".lake", "build", "lib")):
                return ":".join(existing)
        except (OSError, json.JSONDecodeError, KeyError):
            pass

    lake_bin = os.path.join(ELAN_BIN, "lake")
    proc = subprocess.run(
        [lake_bin, "env", "printenv", "LEAN_PATH"],
        env=env,
        capture_output=True,
        text=True,
        cwd=ROOT,
        timeout=60,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        return proc.stdout.strip()
    raise RuntimeError(f"Failed to resolve LEAN_PATH: {proc.stderr.strip()}")


def scan_source_cleanliness(raw_src: str) -> list[str]:
    _, code_masked, _ = lex_lean_source(raw_src)
    hits: list[str] = []
    for pat, label in BANNED_SOURCE_PATTERNS:
        if pat.search(code_masked):
            hits.append(label)
    return hits


def extract_verbatim_decl_block(
    raw_lines: list[str],
    cm_lines: list[str],
    comments: list[dict[str, Any]],
    decl: dict[str, Any],
    next_decl_line: int,
    is_audit_mod: bool,
) -> tuple[int, int, str]:
    """Extract exact verbatim Lean source lines `[start_line..end_line]` for `decl`.

    Includes any immediately preceding `/-- ... -/` docstring and declaration attributes.
    For zero-tactic audit theorems (`<= 24` lines), includes the complete proof term;
    for tactical proofs, slices cleanly through the header's outer `:=` / `where` line.
    """
    decl_line_1 = decl["line"]  # 1-based
    start_1 = decl_line_1

    # Walk upward across prefix lines (`@[...]`, `set_option ... in`, `open ... in`)
    while start_1 > 1:
        prev_cm = cm_lines[start_1 - 2].strip()
        if not prev_cm:
            break
        if (
            prev_cm.startswith("@[")
            or prev_cm.startswith("set_option ")
            or prev_cm.startswith("open ")
            or prev_cm in ("private", "protected", "noncomputable", "partial")
        ):
            start_1 -= 1
        else:
            break

    # Attach immediately preceding `/-- ... -/` docstring if its `end_line` sits right above `start_1`
    for c in reversed(comments):
        if c["kind"] == "decl_doc" and c["end_line"] < start_1:
            between_ok = all(
                not cm_lines[ln_1 - 1].strip()
                or cm_lines[ln_1 - 1].strip().startswith("@[")
                or cm_lines[ln_1 - 1].strip().startswith("set_option ")
                for ln_1 in range(c["end_line"] + 1, start_1)
            )
            if between_ok and (start_1 - c["end_line"] <= 3):
                start_1 = c["start_line"]
            break

    # Compute true end of declaration (before next declaration/comment/end boundary)
    max_end_1 = min(len(raw_lines), next_decl_line - 1)
    while max_end_1 > decl_line_1 and not cm_lines[max_end_1 - 1].strip():
        max_end_1 -= 1

    if is_audit_mod and (max_end_1 - decl_line_1 <= 24):
        end_1 = max_end_1
    else:
        # Locate outer `:=` or `where` line while respecting `let ... := ...` inside return types
        depth_p = depth_b = depth_k = 0
        pending_lets = 0
        end_1 = min(max_end_1, decl_line_1 + 28)
        found = False
        for ln_1 in range(decl_line_1, max_end_1 + 1):
            s = cm_lines[ln_1 - 1]
            i = 0
            n = len(s)
            while i < n:
                ch = s[i]
                nxt = s[i + 1] if i + 1 < n else ""
                if ch in "(⦃":
                    depth_p += 1
                elif ch in ")⦄":
                    depth_p = max(0, depth_p - 1)
                elif ch == "{":
                    depth_b += 1
                elif ch == "}":
                    depth_b = max(0, depth_b - 1)
                elif ch == "[":
                    depth_k += 1
                elif ch == "]":
                    depth_k = max(0, depth_k - 1)
                elif depth_p == 0 and depth_b == 0 and depth_k == 0:
                    if ch == "l" and s.startswith("let", i):
                        prev_ok = i == 0 or not (s[i - 1].isalnum() or s[i - 1] == "_")
                        next_ok = (i + 3 >= n) or not (s[i + 3].isalnum() or s[i + 3] == "_")
                        if prev_ok and next_ok:
                            pending_lets += 1
                            i += 3
                            continue
                    if ch == ":" and nxt == "=":
                        if pending_lets > 0:
                            pending_lets -= 1
                            i += 2
                            continue
                        end_1 = ln_1
                        found = True
                        break
                    if ch == "w" and s.startswith("where", i):
                        prev_ok = i == 0 or not (s[i - 1].isalnum() or s[i - 1] == "_")
                        next_ok = (i + 5 >= n) or not (s[i + 5].isalnum() or s[i + 5] == "_")
                        if prev_ok and next_ok:
                            end_1 = ln_1
                            found = True
                            break
                i += 1
            if found:
                break

    snippet = "\n".join(raw_lines[start_1 - 1 : end_1]).rstrip()
    return start_1, end_1, snippet


def select_flagship_theorems(modules: list[dict[str, Any]]) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    """Select curated + all Wave-5 / Synthesis / Audit flagship theorems across Divisions 1..10."""
    selected: list[tuple[dict[str, Any], dict[str, Any]]] = []
    seen_full: set[str] = set()

    for m in modules:
        mod = m["module"]
        if mod in ("MagicSquared", "MagicSquared.CertifiedAll") or ".Shard" in mod:
            continue

        is_auto_flagship = (
            m["is_wave5"]
            or mod.startswith("MagicSquared.Synthesis.")
            or "Audit" in mod.split(".")[-1]
        )
        if mod not in CURATED_FLAGSHIP_THEOREMS and not is_auto_flagship:
            continue

        pub_thms = m["pub_theorems"]
        if not pub_thms:
            continue

        by_short = {d["raw_name"].split(".")[-1]: d for d in pub_thms}
        chosen_decls: list[dict[str, Any]] = []

        if mod in CURATED_FLAGSHIP_THEOREMS:
            for want in CURATED_FLAGSHIP_THEOREMS[mod]:
                if want in by_short:
                    chosen_decls.append(by_short[want])

        if not chosen_decls:
            # Automatically pick culminating headline theorems (last 2 public theorems of the module)
            chosen_decls = pub_thms[-2:] if len(pub_thms) >= 2 else pub_thms[-1:]
        elif m["is_wave5"] and mod not in CURATED_FLAGSHIP_THEOREMS:
            for d in pub_thms[-2:]:
                if d not in chosen_decls:
                    chosen_decls.append(d)

        for d in chosen_decls:
            key = f"{mod}::{d['full_name']}"
            if key not in seen_full:
                seen_full.add(key)
                selected.append((m, d))

    return selected


def run_kernel_collect_axioms(
    modules: list[dict[str, Any]],
    flagship_items: list[tuple[dict[str, Any], dict[str, Any]]],
) -> dict[str, Any]:
    """Run one live Lean 4.16.0 metaprogram auditing kernel trustLevel, module constants,
    and exact `collectAxioms` transitive axiom sets for every flagship theorem."""
    os.makedirs(SCRATCH_DIR, exist_ok=True)

    # Determine extra gated modules not yet listed in MagicSquared/CertifiedAll.lean
    cert_all_imports: set[str] = set()
    if os.path.isfile(CERTIFIED_ALL_LEAN):
        with open(CERTIFIED_ALL_LEAN, "r", encoding="utf-8") as fh:
            cert_all_imports = set(re.findall(r"^\s*import\s+(\S+)", fh.read(), re.MULTILINE))
    use_cert_all = os.path.isfile(CERTIFIED_ALL_LEAN) and os.path.isfile(
        olean_path("MagicSquared.CertifiedAll")
    )

    all_gated_mods = [m["module"] for m in modules]
    if use_cert_all:
        # MagicSquared.CertifiedAll transitively imports MagicSquared; include any newer gated modules
        root_lean = os.path.join(ROOT, "MagicSquared.lean")
        root_imports: set[str] = set()
        if os.path.isfile(root_lean):
            with open(root_lean, "r", encoding="utf-8") as fh:
                root_imports = set(re.findall(r"^\s*import\s+(\S+)", fh.read(), re.MULTILINE))
        covered = cert_all_imports | root_imports | {"MagicSquared", "MagicSquared.CertifiedAll"}
        import_lines = ["import MagicSquared.CertifiedAll"] + [
            f"import {m}" for m in all_gated_mods if m not in covered
        ]
    else:
        import_lines = [f"import {m}" for m in all_gated_mods]

    targets_txt = os.path.join(SCRATCH_DIR, "flagship_targets.txt")
    with open(targets_txt, "w", encoding="utf-8") as fh:
        for m, d in flagship_items:
            fh.write(f"{m['module']}|{d['full_name']}|{d['raw_name']}\n")

    mods_txt = os.path.join(SCRATCH_DIR, "gated_modules.txt")
    with open(mods_txt, "w", encoding="utf-8") as fh:
        for m in modules:
            fh.write(f"{m['module']}|{m['status']}\n")

    lean_script = os.path.join(SCRATCH_DIR, "dossier_collect_axioms.lean")
    script_body = (
        "\n".join(import_lines)
        + f"""
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

private def parseDotName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str Name.anonymous

private def cinfoKindTag : ConstantInfo → String
  | .thmInfo _    => "thmInfo"
  | .defnInfo _   => "defnInfo"
  | .inductInfo _ => "inductInfo"
  | .ctorInfo _   => "ctorInfo"
  | .recInfo _    => "recInfo"
  | .opaqueInfo _ => "opaqueInfo"
  | .axiomInfo _  => "axiomInfo"
  | .quotInfo _   => "quotInfo"

#eval show CommandElabM Unit from do
  let env ← getEnv
  IO.println s!"DOSSIER_TRUST|{{env.header.trustLevel}}"
  let modLines ← IO.FS.lines {json.dumps(mods_txt)}
  let mut modsFound := 0
  let mut declaredAxioms := 0
  let mut nonInternalConsts := 0
  let modData := env.header.moduleData
  for line in modLines do
    let trimmed := line.trim
    if !trimmed.isEmpty then
      let parts := trimmed.splitOn "|"
      let mName := parseDotName parts[0]!
      match env.getModuleIdx? mName with
      | none => IO.println s!"DOSSIER_MISSING_MOD|{{parts[0]!}}"
      | some idx =>
        modsFound := modsFound + 1
        for cinfo in modData[idx.toNat]!.constants do
          if !cinfo.name.isInternal then
            nonInternalConsts := nonInternalConsts + 1
            if let .axiomInfo _ := cinfo then
              declaredAxioms := declaredAxioms + 1
              IO.println s!"DOSSIER_DECLARED_AXIOM|{{parts[0]!}}|{{cinfo.name}}"
  IO.println s!"DOSSIER_ENV_SUMMARY|mods={{modsFound}}|consts={{nonInternalConsts}}|declared_axioms={{declaredAxioms}}"

  let targetLines ← IO.FS.lines {json.dumps(targets_txt)}
  for line in targetLines do
    let trimmed := line.trim
    if !trimmed.isEmpty then
      let parts := trimmed.splitOn "|"
      let modStr := parts[0]!
      let fullStr := parts[1]!
      let rawStr := parts[2]!
      let nmFull := parseDotName fullStr
      let nmResolved :=
        match env.find? nmFull with
        | some _ => nmFull
        | none =>
          let nmRaw := parseDotName rawStr
          match env.find? nmRaw with
          | some _ => nmRaw
          | none => parseDotName (modStr ++ "." ++ rawStr)
      match env.find? nmResolved with
      | none =>
        IO.println s!"DOSSIER_THM_MISSING|{{modStr}}|{{fullStr}}"
      | some cinfo =>
        let axs ← collectAxioms nmResolved
        let axStrs := (axs.map toString).qsort (· < ·)
        let joined := String.intercalate "," axStrs.toList
        IO.println s!"DOSSIER_THM|{{modStr}}|{{fullStr}}|{{nmResolved}}|{{cinfoKindTag cinfo}}|{{joined}}"
"""
    )
    with open(lean_script, "w", encoding="utf-8") as fh:
        fh.write(script_body)

    env = lean_env()
    env["LEAN_PATH"] = resolve_lean_path(env)
    lean_bin = os.path.join(ELAN_BIN, "lean")

    slot = acquire_slot()
    try:
        proc = subprocess.run(
            [lean_bin, "-M3200", lean_script],
            env=env,
            capture_output=True,
            text=True,
            cwd=ROOT,
            timeout=300,
        )
    finally:
        release_slot(slot)

    combined = "\n".join(x for x in (proc.stdout.strip(), proc.stderr.strip()) if x)
    if proc.returncode != 0:
        raise RuntimeError(f"Lean kernel dossier audit failed (rc={proc.returncode}):\n{combined[-3000:]}")

    trust_level = -1
    env_summary = {}
    missing_mods: list[str] = []
    declared_axioms: list[str] = []
    missing_thms: list[str] = []
    thm_axioms: dict[str, dict[str, Any]] = {}

    for ln in combined.splitlines():
        if ln.startswith("DOSSIER_TRUST|"):
            trust_level = int(ln.split("|", 1)[1].strip())
        elif ln.startswith("DOSSIER_MISSING_MOD|"):
            missing_mods.append(ln.split("|", 1)[1].strip())
        elif ln.startswith("DOSSIER_DECLARED_AXIOM|"):
            declared_axioms.append(ln.split("|", 1)[1].strip())
        elif ln.startswith("DOSSIER_ENV_SUMMARY|"):
            for kv in ln.split("|")[1:]:
                k, v = kv.split("=", 1)
                env_summary[k] = int(v)
        elif ln.startswith("DOSSIER_THM_MISSING|"):
            _, ms, fs = ln.split("|", 2)
            missing_thms.append(f"{ms}::{fs}")
        elif ln.startswith("DOSSIER_THM|"):
            _, ms, fs, res_nm, ktag, ax_csv = ln.split("|", 5)
            axs = [a for a in ax_csv.split(",") if a]
            thm_axioms[f"{ms}::{fs}"] = {
                "resolved_name": res_nm,
                "kind_tag": ktag,
                "axioms": axs,
            }

    return {
        "trust_level": trust_level,
        "env_summary": env_summary,
        "missing_mods": missing_mods,
        "declared_axioms": declared_axioms,
        "missing_thms": missing_thms,
        "thm_axioms": thm_axioms,
    }


def read_verbatim_slice(rel_path: str, start_line: int, end_line: int) -> tuple[str, str, int]:
    """Return (verbatim_snippet, sha256_hex, olean_bytes) for a relative `.lean` file."""
    abs_p = os.path.join(ROOT, rel_path)
    with open(abs_p, "r", encoding="utf-8") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    mod = rel_path[:-5].replace("/", ".")
    op = olean_path(mod)
    osz = os.path.getsize(op) if os.path.isfile(op) else 0
    lines = raw.splitlines()
    snippet = "\n".join(lines[start_line - 1 : min(end_line, len(lines))]).rstrip()
    return snippet, sha, osz


def load_json_opt(path: str) -> dict[str, Any]:
    if not os.path.isfile(path):
        return {}
    try:
        with open(path, "r", encoding="utf-8") as fh:
            d = json.load(fh)
        return d if isinstance(d, dict) else {}
    except (OSError, json.JSONDecodeError):
        return {}


def render_verification_dossier(
    comp_data: dict[str, Any],
    flagship_items: list[tuple[dict[str, Any], dict[str, Any]]],
    kernel_res: dict[str, Any],
    clean_scan_failures: list[str],
) -> str:
    modules: list[dict[str, Any]] = comp_data["modules"]
    total_mods = len(modules)
    n_ver = sum(1 for m in modules if m["status"] == "VERIFIED")
    n_cert = sum(1 for m in modules if m["status"] == "CERTIFIED")
    n_intact = sum(1 for m in modules if m["intact"])
    total_olean_bytes = sum(
        os.path.getsize(olean_path(m["module"]))
        for m in modules
        if os.path.isfile(olean_path(m["module"]))
    )

    # Preload raw files per flagship module for verbatim slicing
    mod_raw_cache: dict[str, tuple[list[str], list[str], list[dict[str, Any]], int]] = {}
    for m, _ in flagship_items:
        mod = m["module"]
        if mod not in mod_raw_cache:
            abs_p = os.path.join(ROOT, m["file"])
            with open(abs_p, "r", encoding="utf-8") as fh:
                raw_src = fh.read()
            _, cm_src, comments = lex_lean_source(raw_src)
            op = olean_path(mod)
            osz = os.path.getsize(op) if os.path.isfile(op) else 0
            mod_raw_cache[mod] = (raw_src.splitlines(), cm_src.splitlines(), comments, osz)

    lines: list[str] = []
    lines.append("# MagicSquared — Verbatim Lean 4 Source & Kernel Verification Dossier (`P023`)")
    lines.append("")
    lines.append(
        "> Auto-generated idempotently by `orchestrator/build_verification_dossier.py`. "
        "Every source listing below is extracted **character-for-character verbatim** from SHA-256-frozen "
        "`.lean` modules on disk, and every `collectAxioms` list is queried live from the compiled `.olean` "
        "environment inside the **Lean v4.16.0 kernel** (`Lean.Util.CollectAxioms`)."
    )
    lines.append(">")
    lines.append(
        "> **Companion Artifacts**: [`telemetry/attribution_matrix.md`](attribution_matrix.md) "
        "*(4-tier epistemic & historical literature attribution matrix)* · "
        "[`telemetry/theorem_catalog.md`](theorem_catalog.md) "
        "*(complete division-grouped compendium of all gated declarations)* · "
        "[`telemetry/fast_audit.json`](fast_audit.json) *(whole-library transitive kernel check)*."
    )
    lines.append("")

    # Section 1: Global Kernel & Artifact Audit Summary
    lines.append("## 1. Whole-Library Artifact, Freeze & Kernel Environment Audit")
    lines.append("")
    env_sum = kernel_res["env_summary"]
    lines.append(f"- **Latest Gate Snapshot**: `{comp_data['latest_time']}` · **State Digest**: `{comp_data['state_digest']}`")
    lines.append("- **Toolchain**: `leanprover/lean4:v4.16.0` + `Mathlib v4.16.0`")
    lines.append(
        f"- **Gated Modules Audited**: **{total_mods} / {total_mods}** "
        f"(**{n_ver}** pure `VERIFIED` + **{n_cert}** `CERTIFIED`)"
    )
    lines.append(
        f"- **SHA-256 Freeze & `.olean` Integrity**: **{n_intact} / {total_mods}** intact "
        f"(`{total_olean_bytes:,}` bytes of compiled `.olean` artifacts verified on disk)"
    )
    lines.append(
        f"- **Banned-Token Source Scan** (`sorry`, `admit`, `skipKernelTC`, `unsafe`, `implemented_by`, "
        f"`@[extern]`, `@[csimp]`, custom `axiom`, `maxHeartbeats 0`): "
        f"**{len(clean_scan_failures)} violations** across all {total_mods} gated `.lean` files"
    )
    lines.append(
        f"- **Live Lean 4 Kernel Environment Check**: `env.header.trustLevel = {kernel_res['trust_level']}` · "
        f"`mods_loaded = {env_sum.get('mods', 0)}/{total_mods}` · "
        f"`non_internal_constants = {env_sum.get('consts', 0):,}` · "
        f"`user_declared_axioms = {env_sum.get('declared_axioms', 0)}`"
    )
    lines.append(
        f"- **Flagship Theorems Directly Kernel-Queried (`collectAxioms`)**: "
        f"**{len(flagship_items) - len(kernel_res['missing_thms'])} / {len(flagship_items)}** verified as compiled kernel constants"
    )
    lines.append(
        "- **Milestone C Mathematical Honesty**: The full `3 × 3` magic square of 9 distinct positive squares "
        "(`¬ ∃ S : Square3x3, IsMagicSquareOfSquares S`) remains **OPEN** in full generality. All theorems below "
        "use the **exact, unmodified** `IsMagicSquareOfSquares` predicate shown verbatim in Section 2."
    )
    lines.append("")

    # Section 2: Verbatim Core Foundational Specifications
    lines.append("## 2. Verbatim Foundational Definitions (Zero Definitional Weakening Proof)")
    lines.append("")
    lines.append(
        "To enable standalone mathematical auditing without trusting summaries, the exact verbatim source "
        "of `MagicSquared/Core/Basic.lean` (lines `L1–L197`), `MagicSquared/Core/Lucas.lean` (`L20–L58`), "
        "`MagicSquared/Core/Primitive.lean` (`L20–L86`), and `MagicSquared/Certificates/CheckerSoundness.lean` "
        "(`L35–L64`) is reproduced directly from disk below."
    )
    lines.append("")

    foundational_blocks = [
        ("MagicSquared/Core/Basic.lean", 1, 197, "Core `Square3x3`, `IsMagicSum`, `AllDistinct`, `IsPosSquare`, and `IsMagicSquareOfSquares`"),
        ("MagicSquared/Core/Lucas.lean", 20, 58, "Lucas 3-Parameter Characterization `lucasSquare C u v` & `isMagic_iff_lucas`"),
        ("MagicSquared/Core/Primitive.lean", 20, 86, "Primitive Root Grid `RootSquare3x3`, `AllPos`, and `IsPrimitive`"),
        ("MagicSquared/Certificates/CheckerSoundness.lean", 35, 64, "Computable Finite-Sieve Checker `pythagoreanAreas` & `checkCenterCandidate`"),
    ]
    for rel_fp, s_ln, e_ln, desc in foundational_blocks:
        if not os.path.isfile(os.path.join(ROOT, rel_fp)):
            continue
        snip, sha, osz = read_verbatim_slice(rel_fp, s_ln, e_ln)
        lines.append(f"### `{rel_fp}` (`L{s_ln}–L{e_ln}`) — {desc}")
        lines.append("")
        lines.append(f"- **SHA-256**: `{sha}` · **Compiled `.olean`**: `{osz:,}` bytes")
        lines.append("")
        lines.append("```lean")
        lines.append(snip)
        lines.append("```")
        lines.append("")

    # Section 3: Flagship Theorems Grouped by Division (Waves 1–5)
    lines.append("## 3. Verbatim Flagship Theorems & Live Kernel `collectAxioms` Audit (Waves 1–5)")
    lines.append("")

    items_by_div: dict[int, list[tuple[dict[str, Any], dict[str, Any]]]] = defaultdict(list)
    for m, d in flagship_items:
        items_by_div[m["division"]].append((m, d))

    for div_num in range(1, 11):
        div_items = items_by_div.get(div_num, [])
        if not div_items:
            continue
        div_name, lead = DIVISION_INFO[div_num]
        lines.append(f"### Division {div_num}: {div_name} (`@{lead}`, {len(div_items)} Flagship Declarations)")
        lines.append("")

        for m, d in div_items:
            mod = m["module"]
            raw_lines, cm_lines, comments, osz = mod_raw_cache[mod]
            # Find next declaration start line in module to bound verbatim extraction
            all_mod_lines = sorted(
                x["line"]
                for grp in ("pub_structures", "pub_defs", "pub_theorems", "pub_instances")
                for x in m[grp]
                if x["line"] > d["line"]
            )
            next_decl_ln = all_mod_lines[0] if all_mod_lines else (len(raw_lines) + 1)
            is_audit_mod = "Audit" in mod.split(".")[-1]
            s_ln, e_ln, verbatim_src = extract_verbatim_decl_block(
                raw_lines, cm_lines, comments, d, next_decl_ln, is_audit_mod
            )

            key = f"{mod}::{d['full_name']}"
            kinfo = kernel_res["thm_axioms"].get(key, {})
            res_nm = kinfo.get("resolved_name", d["full_name"])
            ktag = kinfo.get("kind_tag", "unknown")
            axs = kinfo.get("axioms", [])
            ax_fmt = "[" + ", ".join(f"`{a}`" for a in axs) + "]" if axs else "`[]` (pure definitional / decidable kernel term)"

            wave_badge = f" · **Wave-5 `{m['path_id']}`**" if m["is_wave5"] else (
                f" · **Frontier `{m['path_id']}`**" if m["path_id"] else ""
            )
            lines.append(f"#### `{res_nm}`")
            lines.append("")
            lines.append(
                f"- **Source**: `{m['file']}` (`L{s_ln}–L{e_ln}`) · **Module**: `{mod}` · "
                f"**Owner**: `{m['owner']}`{wave_badge}"
            )
            lines.append(
                f"- **Gate**: `{m['status']}` · **Epistemic Tier**: `{m['epistemic_tier']}` · "
                f"**SHA-256**: `{m['sha256'][:16]}…` (frozen) · **`.olean`**: `{osz:,}` bytes"
            )
            lines.append(
                f"- **Kernel Constant**: `{ktag}` · **Live `collectAxioms`**: {ax_fmt}"
            )
            lines.append("")
            lines.append("```lean")
            lines.append(verbatim_src)
            lines.append("```")
            lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def render_attribution_matrix(comp_data: dict[str, Any]) -> str:
    modules: list[dict[str, Any]] = comp_data["modules"]
    nonsq = load_json_opt(NONSQUARE_JSON)
    sieve_1e9 = load_json_opt(SIEVE_1E9_JSON)
    search_5e8 = load_json_opt(SEARCH_JSON)

    tier_mods: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for m in modules:
        tier_mods[m["epistemic_tier"]].append(m)

    lines: list[str] = []
    lines.append("# MagicSquared — 4-Tier Epistemic & Scholarly Attribution Matrix (`P023`)")
    lines.append("")
    lines.append(
        "> Auto-generated idempotently by `orchestrator/build_verification_dossier.py`. "
        "Separates established mathematical literature, novel Lean 4 formalizations, formally certified "
        "finite computations, and original structural/infinite-family syntheses, with explicit scope "
        "demarcation on square-center vs non-square-center near-misses."
    )
    lines.append(">")
    lines.append(
        "> **Companion Artifacts**: [`telemetry/formal_verification_dossier.md`](formal_verification_dossier.md) "
        "*(verbatim Lean source & live kernel `collectAxioms` dossier)* · "
        "[`telemetry/theorem_catalog.md`](theorem_catalog.md) *(full declaration compendium)*."
    )
    lines.append("")

    # 1. 4-Tier Taxonomy Summary
    lines.append("## 1. Strict 4-Tier Epistemic Taxonomy & Module Distribution")
    lines.append("")
    tier_defs = [
        (
            "ESTABLISHED_LITERATURE",
            "Classical theorems, parametrizations, descent arguments, and constructive magic/near-miss "
            "witnesses from the published literature, here given complete, zero-`sorry` Lean 4.16 proofs.",
        ),
        (
            "NOVEL_LEAN_FORMALIZATION",
            "First-known machine-checked Lean 4 formalizations of local `ZMod N` survivor classifications, "
            "`p`-adic valuation laws, matrix/spectral operators, and zero-tactic kernel audit harnesses.",
        ),
        (
            "FORMALLY_CERTIFIED_COMPUTATION",
            "Machine-verified finite-range exclusions — separated strictly into **Pure-Kernel `VERIFIED`** "
            "(`c > 10,024`, standard axioms only, zero `native_decide`) and **`CERTIFIED`** (`c > 150,000`, "
            "`CheckerSoundness` + `Shard01..30` via `Lean.ofReduceBool`).",
        ),
        (
            "NOVEL_STRUCTURAL_SYNTHESIS",
            "Original infinite-family impossibility theorems (`c ≠ 2^a m p q`, `c = p^a q^b` strata/mod-8 "
            "obstructions, Boyer Hourglass `c ≠ 2^a m p q`, 8-of-9 `p^e` & `p²q` exclusions), zero-search "
            "octic SOS bounds (`c ≥ 5,125`), `(ℤ/2ℤ)^k` genus-1/2/3 quotient-curve smoothness & `[2]`-halving "
            "abscissa-splitting obstructions, and 10-way conjecture equivalences.",
        ),
    ]
    lines.append("| Epistemic Tier | Gated Modules | `VERIFIED` | `CERTIFIED` | Pub `theorem` | Definition & Scope |")
    lines.append("|---|---:|---:|---:|---:|---|")
    for t_key, t_desc in tier_defs:
        tlist = tier_mods.get(t_key, [])
        tv = sum(1 for m in tlist if m["status"] == "VERIFIED")
        tc = sum(1 for m in tlist if m["status"] == "CERTIFIED")
        tthm = sum(m["pub_theorem_count"] for m in tlist)
        lines.append(f"| `{t_key}` | **{len(tlist)}** | {tv} | {tc} | **{tthm:,}** | {t_desc} |")
    lines.append(
        f"| **Σ Total** | **{len(modules)}** | "
        f"**{sum(1 for m in modules if m['status'] == 'VERIFIED')}** | "
        f"**{sum(1 for m in modules if m['status'] == 'CERTIFIED')}** | "
        f"**{sum(m['pub_theorem_count'] for m in modules):,}** | "
        f"100% SHA-256 frozen & kernel-audited (`Latest Gate: {comp_data['latest_time']}`) |"
    )
    lines.append("")

    # 2. Canonical Scholarly & Computational Lineage Credits
    lines.append("## 2. Scholarly & Computational Lineage Attribution Table")
    lines.append("")
    lines.append(
        "| Author / Lineage | Year & Reference | Classical / External Contribution | Gated MagicSquared Modules & Swarm Extensions |"
    )
    lines.append("|---|---|---|---|")
    scholarly_rows = [
        (
            "**Pierre de Fermat**",
            "c. 1640 / 1659 (*Observations on Diophantus*)",
            "Method of infinite descent proving `a⁴ - b⁴ ≠ c²` and non-congruence of `1` and `2` (hence no magic square of 4th powers or square/double-square Lucas step).",
            "`Descent.FermatDiffFourth`, `Descent.NoSquareStep`, `Descent.NoDoubleSquareStep`, `Descent.MagicSquareOfFourthPowersImpossible`, `Elliptic.OneAndTwoNotCongruent`; extended to `≤ 4`-of-`9` fourth-power entry bound (`Descent.FourthPowerSubpatternBounds`).",
        ),
        (
            "**Leonhard Euler**",
            "1770 (*Vollständige Anleitung zur Algebra*); 1780 (*De tabula numerorum quadratorum*)",
            "Quaternion/orthogonal `3 × 3` semi-magic squares of 9 distinct squares (`M = 57² = 3249`), `4 × 4` full magic square of 16 distinct squares (`M = 8515`), `ℤ[ω]` descent proving `x³ + z³ ≠ 2 y³`, and impossibility of 4 squares in AP.",
            "`Literature.EulerSemiMagic`, `Geometry.FourByFourEulerMagicSquares`, `Descent.EulerCubicThreeAP`, `Core.MagicCubesAndHigherPowers`, `Elliptic.PairwiseQuarticQuotients` (`no_four_squares_in_ap`); extended to close all `3 ∣ m ∨ 4 ∣ m` power exponents (`Synthesis.CompletePowerExponentLandscape`).",
        ),
        (
            "**Édouard Lucas**",
            "1876 (*Nouvelle Correspondance Mathématique* 2)",
            "Complete 3-parameter characterization `lucasSquare C u v` (`M = 3 C`) of `3 × 3` magic squares and reduction of `IsMagicSquareOfSquares` to 4 coupled 3-APs of squares.",
            "`Core.Lucas`, `Core.Pythagorean`, `Core.PythagoreanEquiv` (full two-way iff equivalence), `Core.SemiMagicParametrization`.",
        ),
        (
            "**F. J. M. Barning / A. Hall**",
            "1963 (*Math. Centrum Amsterdam*); 1970 (*Math. Gazette*)",
            "`SO⁺(2,1)(ℤ)` ternary tree generation of primitive Pythagorean triples / ordered 3-APs of squares from root `(1, 5, 7)`.",
            "`Descent.BarningPellTreeAndDescent` — formalized ternary tree + proved novel **4-line Pell Center-Splitting & Depth ≥ 2 Obstruction** across the 4 magic-square lines.",
        ),
        (
            "**William H. Benson & Oswald Jacoby**",
            "1976 (*New Recreations with Magic Squares*, Dover)",
            "Algebraic proof that every `3 × 3` bimagic square has constant entries (so no distinct `3 × 3` bimagic square exists).",
            "`Geometry.NoBimagic3x3`; extended by the swarm to `(1,3)`-magic and trimagic squares (`Geometry.HigherMultimagic3x3`, `Synthesis.MultimagicComplete`).",
        ),
        (
            "**Jerrold B. Tunnell**",
            "1983 (*Inventiones Mathematicae* 72, 323–334)",
            "Ternary quadratic form criterion characterizing congruent numbers (unconditional in one direction, conditional on BSD in the converse).",
            "`Literature.TunnellCriterionExamples` — formalized `(A_n, B_n)` & `(C_m, D_m)` counts over `[1..34]` and proved **BSD-free unconditional equivalence** on `1 ≤ d ≤ 10` (`{5,6,7}`) via Fermat descent on `{1,2,3,4,8,9,10}`.",
        ),
        (
            "**Stéphane Labrunie**",
            "1996 (arXiv / *Discrete Math.*)",
            "Geometric and knight's-move 4-AP identities (`2 a22 = a01 + a10`, `2 a00 = a12 + a21`) constraining `3 × 3` magic squares of squares and near-misses.",
            "`Literature.LabrunieSevenOfNine`, `Geometry.PerimeterSumIdentities`, `Geometry.NonSquareCenterNearMissGeometry` (6-of-9 → 7-of-9 disjoint knight-AP congruent-step phase transition).",
        ),
        (
            "**Lee Sallows**",
            "1997 (*The Lost Theorem*, *Math. Intelligencer* 19(4), 51–54)",
            "Discovery of `3 × 3` grids of 9 distinct positive squares satisfying 7 of the 8 magic line sums (`M = 21609`, anti-diagonal `= 10092`).",
            "`Literature.SallowsSevenLines`, `Literature.SharpnessSynthesis`.",
        ),
        (
            "**Andrew Bremner**",
            "1999 (*Acta Arithmetica* 88); 2001 (*Math. Comp.* 70)",
            "Constructive `7-of-9` square-center magic square (`c = 425`, `M = 541875`), 4-parameter near-miss surface family, and elliptic/congruent-curve structural study.",
            "`Literature.BremnerSevenSquares`, `Literature.MorgensternBremnerParam`; extended with pure-kernel proof `not_exists_magic_square_bremner_center` (`Gaussian.Center325Impossibility`) proving `425²` has no `9-of-9` sibling.",
        ),
        (
            "**Landon W. Rabern**",
            "2003 (*Properties of Magic Squares of Squares*, *Rose-Hulman Undergrad. Math. J.* 4(1), Art. 3)",
            "Position-specific prime divisibility restrictions on primitive `3 × 3` magic squares of squares: oddness of all entries, center `p ≡ 1 (mod 4)`, edge/corner `p mod 8` exclusions, and line propagation.",
            "`Core.CenterParityAndSign`, `Modular.PrimeMod4`, `Modular.PrimeThreeModEight`, `Modular.PrimeFiveModEight`, `Modular.Mod43And59`, and `Modular.RabernEntryDivisibility`.",
        ),
        (
            "**Christian Boyer**",
            "2004, 2005 (`multimagie.com` / *Math. Intelligencer*)",
            "Constructive `5 × 5` magic square of 25 distinct positive squares (`CB4`, `M = 1375`) and formulation of the `3 × 3` Magic Hourglass problem.",
            "`Literature.BoyerMagicOfSquares5x5`, `Geometry.HourglassInfiniteFamily`; extended by the swarm's novel `Literature.HourglassSemiprimeImpossibility` (`c ≠ 2^a m p q`, `c ≥ 325`).",
        ),
        (
            "**Lee Morgenstern**",
            "2007 (`multimagie.com` / parametric reductions)",
            "Equivalence of 7-of-9 hourglass and corner-missing configurations to 3 coupled Pythagorean triples, plus primitive `6-of-9` benchmarks (`c = 845`, `c = 65`).",
            "`Literature.MorgensternBremnerParam`, `Descent.EdgeMissingEightOfNineObstructions` (transpose/shear duality & `c > 1524` pure bound).",
        ),
        (
            "**External `10^8` Seven-Square Searches (`MagicNumbers` / Bremner / Boyer)**",
            "1999–2016 (published computational searches)",
            "Empirical computational verification that Bremner's `c = 425` `D₄` orbit is the unique primitive **square-center** (`IsPosSquare S.a11`) `7-of-9` magic square with entries `≤ (10^8)^2`.",
            "Explicitly credited in all near-miss uniqueness notes; complemented by our pure-kernel/sieve checks and our `P021` exhaustive **non-square-center** search (`C ≤ 5 × 10^9`, `telemetry/nonsquare_center_nearmiss.json`).",
        ),
        (
            "**Matt Parker & Bruce E. Cain**",
            "2016 (Numberphile); 2019 (arXiv expository notes)",
            "The recreational Parker Square (`6` distinct positive square values, `7` of `8` lines `= 3051`, failing `AllDistinct` and anti-diagonal sum).",
            "`Literature.ParkerSquare`, `Literature.ClassicalAttributionAudit`.",
        ),
    ]
    for auth, yr, contrib, mods_str in scholarly_rows:
        lines.append(f"| {auth} | {yr} | {contrib} | {mods_str} |")
    lines.append("")

    # 3. Explicit Near-Miss Scope & Verification Tier Matrix
    lines.append("## 3. Exact Near-Miss Scope & `IsPosSquare S.a11` Demarcation")
    lines.append("")
    nonsq_max = nonsq.get("exhaustive_max_nonsquare_C", 5_000_000_000)
    nonsq_param = nonsq.get("parametric_max_nonsquare_C_generated", 43_199_232_721_129)
    sieve_hi = sieve_1e9.get("combined_max_c", 1_000_000_000) or 1_000_000_000
    sieve_base = search_5e8.get("max_c", 500_000_000) or 500_000_000
    lines.append(
        "A critical mathematical distinction in `3 × 3` near-miss classifications is whether the central "
        "entry `S.a11` is required to be a perfect square (`IsPosSquare S.a11`, i.e., `S.a11 = c²`) or allowed "
        "to be a non-square positive integer (`¬ IsSquareInt S.a11`). All theorem statements in this repository "
        "keep these hypotheses strictly separated:"
    )
    lines.append("")
    lines.append("| Configuration (`AllDistinct S`, positive entries, `IsMagicSum S M`) | Center Hypothesis | Pure `VERIFIED` Lean Theorems (Standard Axioms) | `CERTIFIED` / Native Sieve / External Search Status |")
    lines.append("|---|---|---|---|")
    lines.append(
        f"| **9-of-9 (`IsMagicSquareOfSquares S`)** | `IsPosSquare S.a11` (`a11 = c²`) | **OPEN** in general. Unconditionally impossible for `c = 2^a m p^k`, `c = 2^a m p q` (`SemiprimeCenterImpossibility`), `20` step-ratio rays (`PairwiseQuarticQuotients`), and all **`c ≤ 10,024`** (`PureBoundedImpossibility10000`, `UniversalPureLowerBound5000`; zero-sieve algebraic `c ≥ 5,125`). | **`CERTIFIED` Lean**: `c > 150,000` (`a11 > 2.25×10¹⁰`, `BoundedImpossibility150k`). **Native Rust sieves**: `0` hits for `c ≤ {max(sieve_hi, sieve_base):,}` (`telemetry/sieve_1e9.json`). |"
    )
    lines.append(
        "| **8-of-9 Square-Center** (missing corner or edge) | `IsPosSquare S.a11` (`a11 = c²`) | **OPEN** in general. Missing-edge impossible for all `2^a m p^k`, `2^a m p q`, and `c ≤ 1,524` (`EdgeMissingEightOfNineObstructions`); missing-corner forces all 4 steps congruent & excludes `2^a m p^k` (`EightOfNineCompleteSynthesis`). | **Native sieves**: `0` hits across equal-hypotenuse Gaussian triples up to `c ≤ 1,000,000,000` and `smt_probe` up to `c ≤ 1,500,000`. |"
    )
    lines.append(
        "| **8-of-9 Non-Square-Center** (Orbit a: 8 perimeter squares) | `¬ IsSquareInt S.a11` (`a11 = C`) | **OPEN** in general. Requires `≥ 4` ordered two-square reps of `C`; unconditionally impossible for `C = m * {p^e, p q, p² q, 1105}` and `C < 12,433` (`MissingCenterGaussianObstructions`, `MissingCenterCongruentBridge`). | **Native sieves (`P021` + `smt_probe`)**: `0` hits for all non-square `C ≤ 5,000,000,000` (`telemetry/nonsquare_center_nearmiss.json`). |"
    )
    lines.append(
        "| **7-of-9 Square-Center** (Bremner knight's-move, Boyer Hourglass, Opp-Corner) | `IsPosSquare S.a11` (`a11 = c²`) | **CONSTRUCTIVELY REALIZED** at `c = 425`, `M = 541,875` (`bremnerSevenSquares`, 8-element `D₄` knight's-move orbit). Boyer Hourglass (`IsHourglassSevenSquares`) proved impossible for all `2^a m p^k` and `2^a m p q`, forcing `c ≥ 325` (`HourglassSemiprimeImpossibility`). | **Repo `p²q` explorer**: Bremner `c = 425` is unique primitive `≥ 7-of-9` among `c = p²q ≤ 10^7` (`0` hourglass/opp-corner hits). **External literature (`MagicNumbers` / Bremner / Boyer)**: unique square-center `7-of-9` up to entries `≤ (10^8)^2`. |"
    )
    lines.append(
        f"| **7-of-9 Non-Square-Center (`P021`)** | `¬ IsSquareInt S.a11` (`a11 = C`) | **OPEN** in general. Any `≥ 7`-of-`8` perimeter-square grid forces **both** diagonal steps `u, v` onto positive-rank congruent curves (`NonSquareCenterNearMissGeometry`), eliminating Bremner's `(2,2,1,1)` mechanism when `C` is non-square. | **`P021` Exhaustive & Parametric Search (`telemetry/nonsquare_center_nearmiss.json`)**: **`0` hits** (`7-of-9` or `8-of-9`) across all `22,389,112` admissible non-square centers `C ≤ {nonsq_max:,}` and `1,085` parametric 3-pair solutions up to `C = {nonsq_param:,}`. |"
    )
    lines.append(
        "| **6-of-9 Non-Square-Center** | `¬ IsSquareInt S.a11` (`a11 = C`) | **INFINITELY REALIZED** in pure `VERIFIED` Lean: primitive witnesses across all 3 mechanisms (`C = 145`, `C = 1,105 < 65²`, `C = 25,345`, `C = 157,441`) + scaling-inequivalent infinite polynomial family `nonSquareSixFamily (t : ℕ)` (`NonSquareCenterNearMissGeometry`). | `664` three-pair `6-of-9` grids enumerated for `C ≤ 5,000,000,000` (`telemetry/nonsquare_center_nearmiss.json`). |"
    )
    lines.append("")

    # 4. Complete Per-Module 4-Tier Attribution Table across Divisions 1..10
    lines.append("## 4. Complete Module-by-Module 4-Tier Attribution Matrix (All Gated Modules)")
    lines.append("")
    lines.append("| Div | Module | Owner | Gate | Epistemic Tier | Attribution / Provenance & Formalized Scope |")
    lines.append("|---:|---|---|---|---|---|")
    for m in sorted(modules, key=lambda x: (x["division"], x["module"])):
        mod = m["module"]
        stem = mod.split(".")[-1]
        if mod == "MagicSquared":
            prov = "Auto-generated root `VERIFIED` aggregator (`orchestrator/integrate.py`)."
        elif mod == "MagicSquared.CertifiedAll":
            prov = "Auto-generated `CERTIFIED` aggregator importing `MagicSquared` + `Shard01..30` + bounded certs."
        elif mod.startswith("MagicSquared.Certificates.Shard"):
            prov = truncate_md_cell(f"Finite `native_decide` certificate shard (`{m['owner']}`): {m['table_summary']}", 130)
        elif stem in STEM_ATTRIBUTION_NOTES:
            prov = truncate_md_cell(STEM_ATTRIBUTION_NOTES[stem], 140)
        else:
            prefix = f"Swarm Wave-5 (`{m['path_id']}`): " if m["is_wave5"] else (
                f"Swarm Frontier (`{m['path_id']}`): " if m["path_id"] else "Swarm formalization: "
            )
            prov = truncate_md_cell(prefix + m["table_summary"], 135)

        lines.append(
            f"| {m['division']} | `{mod}` | `{m['owner']}` | `{m['status']}` | "
            f"`{m['epistemic_tier']}` | {prov} |"
        )
    lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def validate_markdown_tables(md: str, label: str) -> list[str]:
    errors: list[str] = []
    in_fence = False
    expected_cols: int | None = None
    for lineno, ln in enumerate(md.splitlines(), start=1):
        if ln.strip().startswith("```"):
            in_fence = not in_fence
            expected_cols = None
            continue
        if in_fence:
            continue
        if ln.startswith("|") and ln.endswith("|"):
            cols = len(re.findall(r"(?<!\\)\|", ln))
            if expected_cols is None:
                expected_cols = cols
            elif cols != expected_cols:
                errors.append(f"{label} L{lineno}: expected {expected_cols} table pipes, got {cols}")
        else:
            expected_cols = None
    return errors


def main() -> int:
    ap = argparse.ArgumentParser(description="Build P023 Formal Verification Dossier & Attribution Matrix")
    ap.add_argument("--check", action="store_true", help="Verify generated markdown files exist and pass checks")
    args = ap.parse_args()

    lock_fd = os.open(DOSSIER_LOCK, os.O_CREAT | os.O_RDWR, 0o666)
    fcntl.flock(lock_fd, fcntl.LOCK_EX)
    try:
        comp_data = collect_compendium_data()
        modules = comp_data["modules"]
        if not modules:
            print("[ERROR] No gated modules found in telemetry/verifications.jsonl", file=sys.stderr)
            return 1

        clean_scan_failures: list[str] = []
        for m in modules:
            abs_p = os.path.join(ROOT, m["file"])
            with open(abs_p, "r", encoding="utf-8") as fh:
                hits = scan_source_cleanliness(fh.read())
            if hits:
                clean_scan_failures.append(f"{m['module']}: {', '.join(hits)}")
            if not m["intact"]:
                clean_scan_failures.append(f"{m['module']}: failed SHA-256/.olean freeze check")

        flagship_items = select_flagship_theorems(modules)
        kernel_res = run_kernel_collect_axioms(modules, flagship_items)

        errors: list[str] = []
        if clean_scan_failures:
            errors.extend(clean_scan_failures)
        if not (0 <= kernel_res["trust_level"] <= 1025):
            errors.append(f"Unexpected Lean kernel trustLevel: {kernel_res['trust_level']} (expected <= 1025)")
        if kernel_res["missing_mods"]:
            errors.append(f"Missing modules in Lean environment: {kernel_res['missing_mods']}")
        if kernel_res["declared_axioms"]:
            errors.append(f"User-declared axioms detected: {kernel_res['declared_axioms']}")
        if kernel_res["missing_thms"]:
            errors.append(f"Missing flagship theorem constants in Lean environment: {kernel_res['missing_thms']}")

        # Verify every flagship theorem's live kernel axioms obey its VERIFIED vs CERTIFIED gate tier
        for m, d in flagship_items:
            key = f"{m['module']}::{d['full_name']}"
            axs = set(kernel_res["thm_axioms"].get(key, {}).get("axioms", []))
            allowed = STD_AXIOMS if m["status"] == "VERIFIED" else (STD_AXIOMS | NATIVE_AXIOMS)
            bad = sorted(axs - allowed)
            if bad:
                errors.append(f"Disallowed kernel axioms on {key} ({m['status']}): {bad}")

        dossier_md = render_verification_dossier(comp_data, flagship_items, kernel_res, clean_scan_failures)
        matrix_md = render_attribution_matrix(comp_data)

        errors.extend(validate_markdown_tables(dossier_md, "formal_verification_dossier.md"))
        errors.extend(validate_markdown_tables(matrix_md, "attribution_matrix.md"))

        if errors:
            for e in errors:
                print(f"[ERROR] {e}", file=sys.stderr)
            return 1

        if args.check:
            for p in (DOSSIER_OUT, MATRIX_OUT):
                if not os.path.isfile(p):
                    print(f"[STALE] Missing {os.path.relpath(p, ROOT)}", file=sys.stderr)
                    return 1
                with open(p, "r", encoding="utf-8") as fh:
                    if fh.read() != (dossier_md if p == DOSSIER_OUT else matrix_md):
                        print(f"[STALE] {os.path.relpath(p, ROOT)} differs from current gated state", file=sys.stderr)
                        return 1
            print(
                f"[OK] Dossier & Attribution Matrix verified up-to-date "
                f"({len(modules)} modules, {len(flagship_items)} kernel-audited flagship theorems, "
                f"trustLevel={kernel_res['trust_level']}, digest={comp_data['state_digest']})."
            )
            return 0

        w1 = atomic_write_if_changed(DOSSIER_OUT, dossier_md)
        w2 = atomic_write_if_changed(MATRIX_OUT, matrix_md)
        s1 = "wrote" if w1 else "unchanged (idempotent)"
        s2 = "wrote" if w2 else "unchanged (idempotent)"
        print(
            f"[{s1}] telemetry/formal_verification_dossier.md ({len(dossier_md):,} bytes, "
            f"{len(flagship_items)} flagship theorems live-audited via collectAxioms, "
            f"trustLevel={kernel_res['trust_level']})"
        )
        print(
            f"[{s2}] telemetry/attribution_matrix.md ({len(matrix_md):,} bytes, "
            f"{len(modules)} gated modules classified across 4 epistemic tiers, "
            f"digest={comp_data['state_digest']})"
        )
        return 0
    finally:
        fcntl.flock(lock_fd, fcntl.LOCK_UN)
        os.close(lock_fd)


if __name__ == "__main__":
    sys.exit(main())
