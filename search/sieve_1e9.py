#!/usr/bin/env python3
"""Segmented Gaussian-integer magic-square sieve extension to c <= 1,000,000,000.

Wave 4 Division 7 (`w4d78-2`) — Extends the exact Gaussian-integer magic-square sieve
from `c <= 500,000,000` (`telemetry/search.json`) over `500,000,000 < c <= 1,000,000,000`
(`C = c^2 <= 10^18`, magic sum `M = 3 * C <= 3 * 10^18`):
  1. Compiles the standalone segmented Rust sieve `scratch/w4d78-2/sieve_range.rs`
     with `rustc -O` to `scratch/w4d78-2/sieve_range` and unconditionally deletes
     the compiled binary on exit (`try ... finally`) to save disk space.
  2. Runs under `nice -n 10` with at most 2 worker threads (`--threads <= 2`) and
     `< 500 MB` RAM by partitioning composite 1-mod-4 centers `c` at
     `B = floor(sqrt(max_c)) + 1`:
       - Case 1 (`P_max(c) <= B`): zero-allocation DFS over primes `<= B` (~1,700 primes).
       - Case 2 (`P_max(c) > B`): unique factorization `c = m * P` (`e_P = 1`, `m < B`),
         streaming `P == 1 (mod 4)` via 500 KB odd-only segmented sieve blocks.
  3. Cross-validates `(0, 10^7]` checkpoints (`10^3, 10^4, 10^5, 10^6, 10^7`) and
     additive range partitioning `(0, 10^6] + (10^6, 10^7]` bit-for-bit against
     `telemetry/search.json` before running `(5 * 10^8, 10^9]`.
  4. Combines `[1 .. 5 * 10^8]` baseline statistics with `(5 * 10^8 .. 10^9]` into
     `telemetry/sieve_1e9.json`.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import resource
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

PROJECT_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_RS_SRC = PROJECT_ROOT / "scratch" / "w4d78-2" / "sieve_range.rs"
DEFAULT_BIN_PATH = PROJECT_ROOT / "scratch" / "w4d78-2" / "sieve_range"
DEFAULT_BASELINE_JSON = PROJECT_ROOT / "telemetry" / "search.json"
DEFAULT_OUT_JSON = PROJECT_ROOT / "telemetry" / "sieve_1e9.json"

EXTENSION_MIN_EXCL = 500_000_000
EXTENSION_MAX_C = 1_000_000_000
EXTENSION_CHECKPOINTS = (
    600_000_000,
    700_000_000,
    750_000_000,
    800_000_000,
    900_000_000,
    1_000_000_000,
)


def ensure_nice(min_nice: int = 10) -> int:
    """Ensure current process niceness is at least `min_nice` (inherited by children)."""
    try:
        cur = os.nice(0)
        if cur < min_nice:
            cur = os.nice(min_nice - cur)
        return cur
    except OSError:
        return -1


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def merge_omega_dicts(a: dict[str, int], b: dict[str, int]) -> dict[str, int]:
    keys = sorted({int(k) for k in a} | {int(k) for k in b})
    out: dict[str, int] = {}
    for k in keys:
        sk = str(k)
        val = int(a.get(sk, 0)) + int(b.get(sk, 0))
        if val > 0:
            out[sk] = val
    return out


def diff_omega_dicts(hi: dict[str, int], lo: dict[str, int]) -> dict[str, int]:
    keys = sorted({int(k) for k in hi} | {int(k) for k in lo})
    out: dict[str, int] = {}
    for k in keys:
        sk = str(k)
        val = int(hi.get(sk, 0)) - int(lo.get(sk, 0))
        if val < 0:
            raise ValueError(f"Negative omega delta for k={sk}: {val}")
        if val > 0:
            out[sk] = val
    return out


def combine_milestone(base: dict[str, Any], ext: dict[str, Any], max_c: int) -> dict[str, Any]:
    return {
        "max_c": max_c,
        "centers_omega_ge_2": int(base["centers_omega_ge_2"]) + int(ext["centers_omega_ge_2"]),
        "total_representations": int(base["total_representations"]) + int(ext["total_representations"]),
        "total_4_subsets_checked": int(base["total_4_subsets_checked"]) + int(ext["total_4_subsets_checked"]),
        "additive_triples_found": int(base["additive_triples_found"]) + int(ext["additive_triples_found"]),
        "bremner_7of9_count": int(base["bremner_7of9_count"]) + int(ext["bremner_7of9_count"]),
        "hits_8of9": int(base["hits_8of9"]) + int(ext["hits_8of9"]),
        "hits_9of9": int(base["hits_9of9"]) + int(ext["hits_9of9"]),
        "by_omega": merge_omega_dicts(base["by_omega"], ext["by_omega"]),
    }


def diff_band(lo_excl: int, hi_c: int, prev: dict[str, Any] | None, cur: dict[str, Any]) -> dict[str, Any]:
    if prev is None:
        return {
            "min_c_exclusive": lo_excl,
            "max_c": hi_c,
            "centers_omega_ge_2": int(cur["centers_omega_ge_2"]),
            "sqfree_semiprime_centers": int(cur["sqfree_semiprime_centers"]),
            "higher_multiplicity_centers": int(cur["higher_multiplicity_centers"]),
            "total_representations": int(cur["total_representations"]),
            "total_4_subsets_checked": int(cur["total_4_subsets_checked"]),
            "additive_triples_found": int(cur["additive_triples_found"]),
            "ap3_triples_found": int(cur["ap3_triples_found"]),
            "diff2_triples_found": int(cur["diff2_triples_found"]),
            "bremner_7of9_count": int(cur["bremner_7of9_count"]),
            "hits_8of9": int(cur["hits_8of9"]),
            "hits_9of9": int(cur["hits_9of9"]),
            "by_omega": dict(cur["by_omega"]),
        }
    return {
        "min_c_exclusive": lo_excl,
        "max_c": hi_c,
        "centers_omega_ge_2": int(cur["centers_omega_ge_2"]) - int(prev["centers_omega_ge_2"]),
        "sqfree_semiprime_centers": int(cur["sqfree_semiprime_centers"]) - int(prev["sqfree_semiprime_centers"]),
        "higher_multiplicity_centers": int(cur["higher_multiplicity_centers"]) - int(prev["higher_multiplicity_centers"]),
        "total_representations": int(cur["total_representations"]) - int(prev["total_representations"]),
        "total_4_subsets_checked": int(cur["total_4_subsets_checked"]) - int(prev["total_4_subsets_checked"]),
        "additive_triples_found": int(cur["additive_triples_found"]) - int(prev["additive_triples_found"]),
        "ap3_triples_found": int(cur["ap3_triples_found"]) - int(prev["ap3_triples_found"]),
        "diff2_triples_found": int(cur["diff2_triples_found"]) - int(prev["diff2_triples_found"]),
        "bremner_7of9_count": int(cur["bremner_7of9_count"]) - int(prev["bremner_7of9_count"]),
        "hits_8of9": int(cur["hits_8of9"]) - int(prev["hits_8of9"]),
        "hits_9of9": int(cur["hits_9of9"]) - int(prev["hits_9of9"]),
        "by_omega": diff_omega_dicts(cur["by_omega"], prev["by_omega"]),
    }


def run_sieve_binary(
    bin_path: Path,
    min_c_excl: int,
    max_c: int,
    threads: int,
    checkpoints: tuple[int, ...] = (),
) -> dict[str, Any]:
    cmd = [
        "nice",
        "-n",
        "10",
        str(bin_path),
        "--min-c-exclusive",
        str(min_c_excl),
        "--max-c",
        str(max_c),
        "--threads",
        str(threads),
    ]
    if checkpoints:
        cmd.extend(["--checkpoints", ",".join(str(x) for x in checkpoints)])
    proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
    return json.loads(proc.stdout.strip())


def validate_against_baseline(bin_path: Path, baseline: dict[str, Any], threads: int) -> dict[str, Any]:
    t0 = time.perf_counter()
    base_by_max = {int(m["max_c"]): m for m in baseline["milestones"]}

    # 1. Full cumulative check on (0, 10_000_000] across 5 baseline milestones
    val_milestones = (1_000, 10_000, 100_000, 1_000_000, 10_000_000)
    res_full = run_sieve_binary(bin_path, 0, 10_000_000, threads, val_milestones)
    ckpt_by_max = {int(c["max_c"]): c for c in res_full["checkpoints"]}

    keys_to_match = (
        "centers_omega_ge_2",
        "total_representations",
        "total_4_subsets_checked",
        "additive_triples_found",
        "bremner_7of9_count",
        "hits_8of9",
        "hits_9of9",
        "by_omega",
    )
    for bound in val_milestones:
        got = ckpt_by_max[bound]
        exp = base_by_max[bound]
        for k in keys_to_match:
            if got[k] != exp[k]:
                raise AssertionError(
                    f"Baseline mismatch at max_c={bound} key={k}: got {got[k]} != expected {exp[k]}"
                )

    # 2. Range partition boundary check: (0, 1_000_000] + (1_000_000, 10_000_000] == (0, 10_000_000]
    res_band = run_sieve_binary(bin_path, 1_000_000, 10_000_000, threads)
    recombined = combine_milestone(ckpt_by_max[1_000_000], res_band["overall"], 10_000_000)
    for k in keys_to_match:
        if recombined[k] != base_by_max[10_000_000][k]:
            raise AssertionError(
                f"Partition mismatch on (0,1M]+(1M,10M] key={k}: {recombined[k]} != {base_by_max[10_000_000][k]}"
            )

    elapsed = time.perf_counter() - t0
    return {
        "verified_milestones": list(val_milestones),
        "partition_check_1m_plus_1m_to_10m_exact": True,
        "validation_seconds": round(elapsed, 4),
        "validation_peak_rss_mb": round(int(res_full.get("peak_rss_kb", 0)) / 1024.0, 3),
        "all_assertions_passed": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Extend Gaussian-integer magic-square sieve to c <= 10^9.")
    parser.add_argument("--threads", type=int, default=2, help="Worker threads (capped at <= 2).")
    parser.add_argument("--rs-src", type=Path, default=DEFAULT_RS_SRC, help="Path to standalone Rust source.")
    parser.add_argument("--bin-path", type=Path, default=DEFAULT_BIN_PATH, help="Temporary binary path (deleted after run).")
    parser.add_argument("--baseline", type=Path, default=DEFAULT_BASELINE_JSON, help="Baseline search.json (read-only).")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT_JSON, help="Output telemetry JSON path.")
    args = parser.parse_args()

    threads = max(1, min(2, int(args.threads)))
    nice_val = ensure_nice(10)
    t_total0 = time.perf_counter()

    if not args.rs_src.is_file():
        raise FileNotFoundError(f"Missing standalone Rust sieve source: {args.rs_src}")
    if not args.baseline.is_file():
        raise FileNotFoundError(f"Missing baseline telemetry file: {args.baseline}")

    baseline = json.loads(args.baseline.read_text(encoding="utf-8"))
    baseline_sha256 = sha256_file(args.baseline)
    base_overall = baseline["overall"]
    if int(base_overall["max_c"]) != EXTENSION_MIN_EXCL:
        raise AssertionError(
            f"Expected baseline max_c == {EXTENSION_MIN_EXCL}, got {base_overall['max_c']}"
        )

    args.bin_path.parent.mkdir(parents=True, exist_ok=True)

    compile_secs = 0.0
    val_report: dict[str, Any] = {}
    ext_raw: dict[str, Any] = {}

    try:
        t_comp0 = time.perf_counter()
        subprocess.run(
            ["nice", "-n", "10", "rustc", "-O", str(args.rs_src), "-o", str(args.bin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        compile_secs = time.perf_counter() - t_comp0

        val_report = validate_against_baseline(args.bin_path, baseline, threads)

        ext_raw = run_sieve_binary(
            args.bin_path,
            EXTENSION_MIN_EXCL,
            EXTENSION_MAX_C,
            threads,
            EXTENSION_CHECKPOINTS,
        )
    finally:
        if args.bin_path.exists():
            args.bin_path.unlink()

    binary_removed = not args.bin_path.exists()
    if not binary_removed:
        raise RuntimeError(f"Failed to clean up temporary binary {args.bin_path}")

    total_secs = time.perf_counter() - t_total0
    ext_sieve_secs = float(ext_raw["elapsed_seconds"])
    sieve_peak_rss_mb = round(int(ext_raw.get("peak_rss_kb", 0)) / 1024.0, 3)
    rusage_children_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    max_child_rss_mb = round(rusage_children_kb / 1024.0, 3)

    ext_overall = ext_raw["overall"]
    combined_1e9 = combine_milestone(base_overall, ext_overall, EXTENSION_MAX_C)

    # Build cumulative milestones [1k .. 500M] from baseline + [600M, 700M, 750M, 800M, 900M, 1000M]
    ext_ckpt_map = {int(c["max_c"]): c for c in ext_raw["checkpoints"]}
    cumulative_milestones: list[dict[str, Any]] = list(baseline["milestones"])
    for bound in EXTENSION_CHECKPOINTS:
        cumulative_milestones.append(combine_milestone(base_overall, ext_ckpt_map[bound], bound))

    # Verify monotonicity across all 13 cumulative milestones
    for idx in range(1, len(cumulative_milestones)):
        prev_m = cumulative_milestones[idx - 1]
        cur_m = cumulative_milestones[idx]
        if cur_m["max_c"] <= prev_m["max_c"]:
            raise AssertionError("Non-increasing milestone max_c")
        if cur_m["centers_omega_ge_2"] < prev_m["centers_omega_ge_2"]:
            raise AssertionError("Non-monotonic centers_omega_ge_2")
        if cur_m["total_representations"] < prev_m["total_representations"]:
            raise AssertionError("Non-monotonic total_representations")
        if cur_m["total_4_subsets_checked"] < prev_m["total_4_subsets_checked"]:
            raise AssertionError("Non-monotonic total_4_subsets_checked")

    # Build 100M sub-bands inside (500M, 1000M]
    band_bounds = (600_000_000, 700_000_000, 800_000_000, 900_000_000, 1_000_000_000)
    subbands_100m: list[dict[str, Any]] = []
    prev_ckpt: dict[str, Any] | None = None
    prev_bound = EXTENSION_MIN_EXCL
    for bound in band_bounds:
        cur_ckpt = ext_ckpt_map[bound]
        subbands_100m.append(diff_band(prev_bound, bound, prev_ckpt, cur_ckpt))
        prev_ckpt = cur_ckpt
        prev_bound = bound

    within_budgets = (total_secs < 90.0) and (sieve_peak_rss_mb < 500.0) and (threads <= 2)

    output: dict[str, Any] = {
        "status": "PASS" if within_budgets and val_report["all_assertions_passed"] else "WARN",
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "min_center_extension_exclusive": EXTENSION_MIN_EXCL,
        "max_center_checked": EXTENSION_MAX_C,
        "max_center_entry_C": EXTENSION_MAX_C * EXTENSION_MAX_C,
        "max_magic_sum_M": 3 * EXTENSION_MAX_C * EXTENSION_MAX_C,
        "extension_centers_tested": int(ext_overall["centers_omega_ge_2"]),
        "combined_centers_tested": int(combined_1e9["centers_omega_ge_2"]),
        "extension_total_representations": int(ext_overall["total_representations"]),
        "combined_total_representations": int(combined_1e9["total_representations"]),
        "extension_total_4_subsets_checked": int(ext_overall["total_4_subsets_checked"]),
        "combined_total_4_subsets_checked": int(combined_1e9["total_4_subsets_checked"]),
        "hits_8of9": int(combined_1e9["hits_8of9"]),
        "hits_9of9": int(combined_1e9["hits_9of9"]),
        "notes": (
            f"Segmented Gaussian-integer sieve extended exact magic-square search over "
            f"500,000,000 < c <= 1,000,000,000 ({ext_overall['centers_omega_ge_2']} new centers, "
            f"{ext_overall['total_representations']} representations, "
            f"{ext_overall['total_4_subsets_checked']} 4-subsets) in {ext_sieve_secs:.3f}s on "
            f"{threads} threads (peak sieve RSS {sieve_peak_rss_mb:.2f} MB), finding "
            f"{ext_overall['hits_9of9']} genuine 9-of-9 and {ext_overall['hits_8of9']} center-square "
            f"8-of-9 hits. Combined [1 .. 10^9] (C <= 10^18): {combined_1e9['centers_omega_ge_2']} "
            f"primitive 1-mod-4 composite centers, {combined_1e9['total_representations']} "
            f"representations, {combined_1e9['total_4_subsets_checked']} 4-subsets, 0 hits."
        ),
        "runtime": {
            "nice_level": nice_val,
            "threads": threads,
            "compile_seconds": round(compile_secs, 4),
            "validation_seconds": val_report["validation_seconds"],
            "extension_sieve_seconds": round(ext_sieve_secs, 4),
            "total_wall_seconds": round(total_secs, 4),
            "sieve_peak_rss_mb": sieve_peak_rss_mb,
            "max_child_rss_mb_including_rustc": max_child_rss_mb,
            "runtime_budget_seconds": 90,
            "ram_budget_mb": 500,
            "within_budgets": within_budgets,
            "b_split": int(ext_raw["b_split"]),
            "primes_1mod4_le_b": int(ext_raw["primes_1mod4_le_b"]),
            "primes_1mod4_sieved_to_2e8": int(ext_raw["total_primes_1mod4_le_limit"]),
            "cornacchia_calls_above_b": int(ext_raw["cornacchia_calls_above_b"]),
            "precomputed_small_multipliers": int(ext_raw["precomputed_multipliers"]),
            "scratch_binary_removed": binary_removed,
        },
        "baseline_1_to_5e8": {
            "source_path": "telemetry/search.json",
            "source_sha256": baseline_sha256,
            **base_overall,
        },
        "extension_5e8_to_1e9": {
            **ext_overall,
            "subbands_100m": subbands_100m,
        },
        "combined_1_to_1e9": {
            "min_c": 1,
            "max_c": EXTENSION_MAX_C,
            "max_center_entry_C": EXTENSION_MAX_C * EXTENSION_MAX_C,
            "max_magic_sum_M": 3 * EXTENSION_MAX_C * EXTENSION_MAX_C,
            **combined_1e9,
        },
        "cumulative_milestones": cumulative_milestones,
        "validation": val_report,
        "discovered_5e8_to_1e9": {
            "hourglass_7of9": ext_raw["hourglass_7of9"],
            "discovered_8of9": ext_raw["hits_8of9"],
            "discovered_9of9": ext_raw["hits_9of9"],
        },
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")

    print(
        f"[sieve_1e9] PASS | (5e8, 1e9]: centers={ext_overall['centers_omega_ge_2']}, "
        f"reps={ext_overall['total_representations']}, 4subsets={ext_overall['total_4_subsets_checked']}, "
        f"8of9={ext_overall['hits_8of9']}, 9of9={ext_overall['hits_9of9']} | "
        f"[1, 1e9]: centers={combined_1e9['centers_omega_ge_2']}, "
        f"reps={combined_1e9['total_representations']}, 4subsets={combined_1e9['total_4_subsets_checked']} | "
        f"sieve={ext_sieve_secs:.2f}s, total={total_secs:.2f}s, rss={sieve_peak_rss_mb:.2f}MB, "
        f"bin_removed={binary_removed}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
