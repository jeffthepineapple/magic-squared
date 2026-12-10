#!/usr/bin/env python3
"""Independent auditor for telemetry/{search,sieve_1e9,p2q_analysis}.json and Lean Certificates.

Performs six verification passes and writes atomic telemetry/search_audit.json:
  1. Audits telemetry/search.json structure, milestone consistency, and independently
     recomputes Gaussian-integer sieve metrics up to c <= 150,000 (verifying milestones
     1,000, 10,000, 100,000 and reference counts at Lean shard bounds 25k, 50k, 100k, 150k).
  2. Recomputes and verifies from scratch every single near-miss square in search.json
     (Euler semi-magic 9-distinct, Sallows 7-of-8 9-distinct, Parker square repeated 7-of-8,
     trivial 3-AP repeated 8-of-8, Bremner 7-of-9 magic square, plus any hourglass/8-of-9/9-of-9
     entries) and exhaustively confirms minimality of M = 3249 (semi-magic) and M = 21609
     (7-of-8) and absence of 8-of-8 solutions up to M <= 25,000.
  3. Recomputes and verifies all 20 entries of lean_center_catalog_first_20 (primality and
     1-mod-4 congruences of factors, exact sequence of first 20 composite 1-mod-4 centers,
     omega(c), Pythagorean representation counts via both divisor formula and direct leg
     enumeration, and checkCenterCandidate(c) == False).
  4. Audits telemetry/sieve_1e9.json (c <= 10^9, C <= 10^18, M <= 3*10^18): verifies baseline
     SHA-256 & metric identity with search.json, exact 5-subband (100M each) partition of
     (5*10^8, 10^9], max-representation witness c = 511,266,925 (607 representations), exact
     combined [1..10^9] totals (46,413,166 centers, 4,591,322,461,869 4-subsets, 0 hits), and
     all 13 cumulative milestones.
  5. Audits telemetry/p2q_analysis.json (c = p^2 * q <= 10^8): independently recomputes c <= 10^5
     counts (5, 48, 391 centers), verifies 2+2+1+1+1 = 7 GCD stratification across all 12 catalog
     centers (325..2425), and verifies exact rational discrepancy fractions on closest-miss witnesses.
  6. Audits all gated MagicSquared/Certificates/{CheckerSoundness,Shard*,BoundedImpossibility*}.lean
     modules in telemetry/verifications.jsonl, verifying .olean presence, source SHA-256 freeze
     integrity, allowed axioms, and theorem range headers, and computes the total contiguous
     certified center bound [1..B] (currently [1..150000] across 30/30 shards).
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import functools
import hashlib
import json
import math
import os
import re
import sys
import time
from typing import Any

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_SEARCH_JSON = os.path.join(ROOT, "telemetry", "search.json")
DEFAULT_SIEVE_1E9_JSON = os.path.join(ROOT, "telemetry", "sieve_1e9.json")
DEFAULT_P2Q_JSON = os.path.join(ROOT, "telemetry", "p2q_analysis.json")
DEFAULT_VERIF_JSONL = os.path.join(ROOT, "telemetry", "verifications.jsonl")
DEFAULT_REGISTRY_JSON = os.path.join(ROOT, "orchestrator", "swarm", "registry.json")
DEFAULT_OUT_JSON = os.path.join(ROOT, "telemetry", "search_audit.json")

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NATIVE_AXIOMS = {"Lean.ofReduceBool", "Lean.ofReduceNat"}
ALLOWED_SHARD_AXIOMS = STD_AXIOMS | NATIVE_AXIOMS


# ---------------------------------------------------------------------------
# Exact arithmetic & number-theory primitives
# ---------------------------------------------------------------------------


def gcd_list(vals: list[int]) -> int:
    return functools.reduce(math.gcd, (abs(v) for v in vals), 0)


def exact_isqrt_square(n: int) -> int | None:
    if n <= 0:
        return None
    r = math.isqrt(n)
    return r if r * r == n else None


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = math.isqrt(n)
    d = 3
    while d <= r:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factorize(n: int) -> list[tuple[int, int]]:
    if n <= 1:
        return []
    factors: list[tuple[int, int]] = []
    cnt = 0
    while n % 2 == 0:
        n //= 2
        cnt += 1
    if cnt:
        factors.append((2, cnt))
    d = 3
    while d * d <= n:
        if n % d == 0:
            cnt = 0
            while n % d == 0:
                n //= d
                cnt += 1
            factors.append((d, cnt))
        d += 2
    if n > 1:
        factors.append((n, 1))
    return factors


def enumerate_pythagorean_pairs_direct(c: int) -> list[tuple[int, int]]:
    """Directly enumerate all (p, q) with 0 < p < q and p^2 + q^2 == c^2."""
    c2 = c * c
    pairs: list[tuple[int, int]] = []
    p_max = math.isqrt((c2 - 1) // 2)
    for p in range(1, p_max + 1):
        q2 = c2 - p * p
        q = math.isqrt(q2)
        if q > p and q * q == q2:
            pairs.append((p, q))
    return pairs


def check_center_candidate_exact(c: int, areas_sorted: list[int] | None = None) -> tuple[bool, int, int]:
    """Exact Python mirror of MagicSquared.Certificates.checkCenterCandidate.

    Returns (has_4triangle_solution, additive_triples_count, reps_count).
    """
    if c <= 0 or c % 4 != 1:
        return False, 0, 0
    if areas_sorted is None:
        pairs = enumerate_pythagorean_pairs_direct(c)
        areas_sorted = sorted(p * q for p, q in pairs)
    r_len = len(areas_sorted)
    if r_len < 3:
        return False, 0, r_len
    area_set = set(areas_sorted)
    triples = 0
    has_quad = False
    for s in range(2, r_len):
        hs = areas_sorted[s]
        lo = 0
        hi = s - 1
        while lo < hi:
            sm = areas_sorted[lo] + areas_sorted[hi]
            if sm == hs:
                triples += 1
                a1 = areas_sorted[hi]
                a2 = areas_sorted[lo]
                if (a1 - a2) in area_set and a1 != 2 * a2:
                    has_quad = True
                if (hs + a1) in area_set:
                    has_quad = True
                if (hs + a2) in area_set:
                    has_quad = True
                lo += 1
                hi -= 1
            elif sm < hs:
                lo += 1
            else:
                hi -= 1
    return has_quad, triples, r_len


# ---------------------------------------------------------------------------
# Independent Gaussian Sieve up to c <= 150,000
# ---------------------------------------------------------------------------


def cornacchia_1mod4(p: int) -> tuple[int, int]:
    exp = (p - 1) // 4
    g = 2
    while True:
        r = pow(g, exp, p)
        if (r * r) % p == p - 1:
            break
        g += 1
    if r > p // 2:
        r = p - r
    x, y = p, r
    while y * y >= p:
        x, y = y, x % y
    a, b = y, x % y
    return (a, b) if a > b else (b, a)


def sieve_primes_1mod4(limit: int) -> list[tuple[int, int, int]]:
    if limit < 5:
        return []
    is_prime_arr = bytearray(b"\x01") * (limit + 1)
    is_prime_arr[0] = 0
    is_prime_arr[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_prime_arr[i]:
            is_prime_arr[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    out: list[tuple[int, int, int]] = []
    for p in range(5, limit + 1, 4):
        if is_prime_arr[p]:
            a, b = cornacchia_1mod4(p)
            out.append((p, a * a - b * b, 2 * a * b))
    return out


def extend_gaussian_reps(
    c0: int,
    reps0: list[tuple[int, int]],
    p: int,
    pi2_re: int,
    pi2_im: int,
    e: int,
) -> list[tuple[int, int]]:
    p_pows = [1] * (e + 1)
    for k in range(1, e + 1):
        p_pows[k] = p_pows[k - 1] * p
    pi2_pows = [(1, 0)] * (e + 1)
    for d in range(1, e + 1):
        pr, pi = pi2_pows[d - 1]
        pi2_pows[d] = (pr * pi2_re - pi * pi2_im, pr * pi2_im + pi * pi2_re)
    w = [(0, 0)] * (e + 1)
    for d in range(1, e + 1):
        sc = p_pows[e - d]
        w[d] = (pi2_pows[d][0] * sc, pi2_pows[d][1] * sc)
    pe = p_pows[e]
    out: list[tuple[int, int]] = []
    for d in range(1, e + 1):
        out.append((c0 * w[d][0], c0 * w[d][1]))
    for zr, zi in reps0:
        out.append((zr * pe, zi * pe))
        for d in range(1, e + 1):
            wr, wi = w[d]
            out.append((zr * wr - zi * wi, zr * wi + zi * wr))
            out.append((zr * wr + zi * wi, zi * wr - zr * wi))
    return out


def recompute_sieve_up_to(max_c: int, checkpoints: list[int]) -> dict[int, dict[str, Any]]:
    primes = sieve_primes_1mod4(max_c // 5)
    plen = len(primes)
    cp_stats: dict[int, dict[str, Any]] = {
        b: {
            "max_c": b,
            "centers_omega_ge_2": 0,
            "total_representations": 0,
            "total_4_subsets_checked": 0,
            "additive_triples_found": 0,
            "hits_9of9": 0,
            "by_omega": {},
        }
        for b in checkpoints
    }

    def record(c: int, omega: int, reps: list[tuple[int, int]], exp_prod: int) -> None:
        r_len = len(reps)
        expected_reps = (exp_prod - 1) // 2
        if r_len != expected_reps:
            raise ValueError(f"Rep count mismatch at c={c}: got {r_len}, expected {expected_reps}")
        if c <= 2000:
            c2 = c * c
            for xr, xi in reps:
                if xr * xr + xi * xi != c2 or xr == 0 or xi == 0:
                    raise ValueError(f"Invalid Gaussian norm at c={c}: ({xr}, {xi})")
        areas = sorted(abs(xr) * abs(xi) for xr, xi in reps)
        has_quad, triples, _ = check_center_candidate_exact(c, areas)
        subsets4 = r_len * (r_len - 1) * (r_len - 2) * (r_len - 3) // 24 if r_len >= 4 else 0
        om_key = str(omega)
        for b in checkpoints:
            if c <= b:
                st = cp_stats[b]
                st["centers_omega_ge_2"] += 1
                st["total_representations"] += r_len
                st["total_4_subsets_checked"] += subsets4
                st["additive_triples_found"] += triples
                if has_quad:
                    st["hits_9of9"] += 1
                st["by_omega"][om_key] = st["by_omega"].get(om_key, 0) + 1

    def dfs(start_idx: int, c0: int, omega: int, reps0: list[tuple[int, int]], exp_prod0: int) -> None:
        for idx in range(start_idx, plen):
            p, pi2_re, pi2_im = primes[idx]
            if c0 > max_c // p:
                break
            c_cur = c0
            e = 0
            while c_cur <= max_c // p:
                c_cur *= p
                e += 1
                next_reps = extend_gaussian_reps(c0, reps0, p, pi2_re, pi2_im, e)
                next_exp_prod = exp_prod0 * (2 * e + 1)
                new_omega = omega + 1
                if new_omega >= 2:
                    record(c_cur, new_omega, next_reps, next_exp_prod)
                if idx + 1 < plen and c_cur <= max_c // primes[idx + 1][0]:
                    dfs(idx + 1, c_cur, new_omega, next_reps, next_exp_prod)

    dfs(0, 1, 0, [], 1)
    return cp_stats


# ---------------------------------------------------------------------------
# Near-Miss Grid & Lucas Square Auditors + Exhaustive Minimality Check
# ---------------------------------------------------------------------------


def compute_line_sums_3x3(sq: list[list[int]]) -> list[int]:
    return [
        sq[0][0] + sq[0][1] + sq[0][2],
        sq[1][0] + sq[1][1] + sq[1][2],
        sq[2][0] + sq[2][1] + sq[2][2],
        sq[0][0] + sq[1][0] + sq[2][0],
        sq[0][1] + sq[1][1] + sq[2][1],
        sq[0][2] + sq[1][2] + sq[2][2],
        sq[0][0] + sq[1][1] + sq[2][2],
        sq[0][2] + sq[1][1] + sq[2][0],
    ]


def build_lucas_square(c_sq: int, u: int, v: int) -> list[list[int]]:
    return [
        [c_sq - u, c_sq + u + v, c_sq - v],
        [c_sq + u - v, c_sq, c_sq - u + v],
        [c_sq + v, c_sq - u - v, c_sq + u],
    ]


def audit_grid_square(
    name: str,
    obj: dict[str, Any],
    expected_lines_equal: int,
    expected_distinct_squares: int,
    errors: list[str],
) -> dict[str, Any]:
    if not isinstance(obj, dict):
        errors.append(f"{name}: missing or non-object near-miss entry")
        return {"name": name, "verified": False}

    roots = obj.get("roots")
    squares = obj.get("squares")
    magic_sum = obj.get("magic_sum")
    lines_equal = obj.get("lines_equal")
    distinct_cnt = obj.get("distinct_squares_count")
    line_sums = obj.get("line_sums")

    local_errs: list[str] = []
    if not (isinstance(roots, list) and len(roots) == 3 and all(isinstance(r, list) and len(r) == 3 for r in roots)):
        local_errs.append("roots is not a 3x3 array")
    if not (isinstance(squares, list) and len(squares) == 3 and all(isinstance(r, list) and len(r) == 3 for r in squares)):
        local_errs.append("squares is not a 3x3 array")
    if local_errs:
        for e in local_errs:
            errors.append(f"{name}: {e}")
        return {"name": name, "verified": False, "errors": local_errs}

    recomputed_squares = [[0] * 3 for _ in range(3)]
    flat_roots: list[int] = []
    flat_squares: list[int] = []
    for r in range(3):
        for c in range(3):
            rt = roots[r][c]
            sq = squares[r][c]
            if not isinstance(rt, int) or rt <= 0:
                local_errs.append(f"non-positive root at ({r},{c}): {rt}")
            recomputed_squares[r][c] = rt * rt
            if recomputed_squares[r][c] != sq:
                local_errs.append(f"square mismatch at ({r},{c}): {rt}^2={rt*rt} != {sq}")
            if exact_isqrt_square(sq) != rt:
                local_errs.append(f"isqrt mismatch at ({r},{c}): {sq}")
            flat_roots.append(rt)
            flat_squares.append(sq)

    recomputed_lines = compute_line_sums_3x3(recomputed_squares)
    if recomputed_lines != line_sums:
        local_errs.append(f"line_sums mismatch: recomputed {recomputed_lines} != recorded {line_sums}")

    recomputed_lines_eq = sum(1 for s in recomputed_lines if s == magic_sum)
    if recomputed_lines_eq != lines_equal:
        local_errs.append(f"lines_equal mismatch: recomputed {recomputed_lines_eq} != recorded {lines_equal}")
    if recomputed_lines_eq != expected_lines_equal:
        local_errs.append(f"expected {expected_lines_equal} equal lines, got {recomputed_lines_eq}")

    recomputed_distinct = len(set(flat_squares))
    if recomputed_distinct != distinct_cnt:
        local_errs.append(
            f"distinct_squares_count mismatch: recomputed {recomputed_distinct} != recorded {distinct_cnt}"
        )
    if recomputed_distinct != expected_distinct_squares:
        local_errs.append(
            f"expected {expected_distinct_squares} distinct squares, got {recomputed_distinct}"
        )

    rows_cols_equal = all(s == magic_sum for s in recomputed_lines[:6])
    if expected_lines_equal >= 6 and not rows_cols_equal:
        local_errs.append("6 rows/columns do not all equal magic_sum")

    is_magic_sum = recomputed_lines_eq == 8
    all_distinct = recomputed_distinct == 9
    all_pos_squares = all(exact_isqrt_square(x) is not None for x in flat_squares)
    if is_magic_sum and all_distinct and all_pos_squares:
        local_errs.append("MILESTONE_C_CANDIDATE: genuine 9-of-9 magic square of distinct positive squares!")

    for e in local_errs:
        errors.append(f"{name}: {e}")

    return {
        "name": name,
        "verified": len(local_errs) == 0,
        "magic_sum": magic_sum,
        "lines_equal": recomputed_lines_eq,
        "distinct_squares_count": recomputed_distinct,
        "all_positive_squares": all_pos_squares,
        "all_distinct": all_distinct,
        "is_full_magic_sum": is_magic_sum,
        "roots_gcd": gcd_list(flat_roots),
        "recomputed_line_sums": recomputed_lines,
    }


def audit_lucas_square(
    name: str,
    obj: dict[str, Any],
    expected_min_squares: int,
    errors: list[str],
) -> dict[str, Any]:
    local_errs: list[str] = []
    c = obj.get("center_c")
    u = obj.get("u")
    v = obj.get("v")
    magic_sum = obj.get("magic_sum")
    lines_equal = obj.get("lines_equal")
    sq_cnt = obj.get("squares_count")
    distinct_sq_cnt = obj.get("distinct_squares_count")
    entries = obj.get("entries")
    roots = obj.get("roots")

    if not (isinstance(c, int) and c > 0 and isinstance(u, int) and isinstance(v, int)):
        errors.append(f"{name}: invalid (center_c, u, v)")
        return {"name": name, "verified": False}

    c_sq = c * c
    recomputed_entries = build_lucas_square(c_sq, u, v)
    if recomputed_entries != entries:
        local_errs.append(f"Lucas entries mismatch: recomputed {recomputed_entries} != recorded {entries}")

    flat_entries = [recomputed_entries[r][col] for r in range(3) for col in range(3)]
    if any(x <= 0 for x in flat_entries):
        local_errs.append(f"non-positive entry in Lucas square: {flat_entries}")

    all_distinct_entries = len(set(flat_entries)) == 9
    if not all_distinct_entries:
        local_errs.append("entries are not all 9 distinct")

    recomputed_lines = compute_line_sums_3x3(recomputed_entries)
    expected_m = 3 * c_sq
    if magic_sum != expected_m:
        local_errs.append(f"magic_sum {magic_sum} != 3*c^2 = {expected_m}")
    if any(s != expected_m for s in recomputed_lines) or lines_equal != 8:
        local_errs.append(f"not all 8 lines equal 3*c^2: {recomputed_lines}")

    recomputed_roots: list[list[int | None]] = [[None] * 3 for _ in range(3)]
    sq_values: list[int] = []
    non_square_positions: list[dict[str, int]] = []
    for r in range(3):
        for col in range(3):
            val = recomputed_entries[r][col]
            rt = exact_isqrt_square(val)
            recomputed_roots[r][col] = rt
            if rt is not None:
                sq_values.append(val)
            else:
                non_square_positions.append({"row": r, "col": col, "value": val})

    if recomputed_roots != roots:
        local_errs.append(f"roots mismatch: recomputed {recomputed_roots} != recorded {roots}")
    if len(sq_values) != sq_cnt:
        local_errs.append(f"squares_count mismatch: recomputed {len(sq_values)} != recorded {sq_cnt}")
    if len(set(sq_values)) != distinct_sq_cnt:
        local_errs.append(
            f"distinct_squares_count mismatch: recomputed {len(set(sq_values))} != recorded {distinct_sq_cnt}"
        )
    if len(set(sq_values)) < expected_min_squares:
        local_errs.append(f"expected >= {expected_min_squares} distinct squares, got {len(set(sq_values))}")

    for e in local_errs:
        errors.append(f"{name}: {e}")

    return {
        "name": name,
        "verified": len(local_errs) == 0,
        "center_c": c,
        "u": u,
        "v": v,
        "magic_sum": expected_m,
        "lines_equal": 8,
        "all_entries_positive": all(x > 0 for x in flat_entries),
        "all_entries_distinct": all_distinct_entries,
        "entries_gcd": gcd_list(flat_entries),
        "squares_count": len(sq_values),
        "distinct_squares_count": len(set(sq_values)),
        "non_square_entries": non_square_positions,
    }


def verify_near_miss_minimality(max_m: int) -> dict[str, Any]:
    """Exhaustively verify minimal semi-magic (6-of-8) and 7-of-8 magic sums up to max_m."""
    buckets: list[list[tuple[int, int, int]]] = [[] for _ in range(max_m + 1)]
    max_x = math.isqrt(max_m // 3)
    for x in range(1, max_x + 1):
        x2 = x * x
        rem_x = max_m - x2
        max_y = math.isqrt(rem_x // 2)
        for y in range(x + 1, max_y + 1):
            xy2 = x2 + y * y
            z_max = math.isqrt(max_m - xy2)
            for z in range(y + 1, z_max + 1):
                buckets[xy2 + z * z].append((x, y, z))

    is_sq_map = {r * r: r for r in range(1, math.isqrt(max_m) + 2)}
    perms = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))

    min_semi_m: int | None = None
    min_7of8_m: int | None = None
    min_8of8_m: int | None = None

    for m in range(1, max_m + 1):
        triples = buckets[m]
        if len(triples) < 6:
            continue
        active = triples
        while True:
            counts: dict[int, int] = {}
            for x, y, z in active:
                counts[x] = counts.get(x, 0) + 1
                counts[y] = counts.get(y, 0) + 1
                counts[z] = counts.get(z, 0) + 1
            nxt = [t for t in active if counts[t[0]] >= 2 and counts[t[1]] >= 2 and counts[t[2]] >= 2]
            if len(nxt) < 6 or len(nxt) == len(active):
                active = nxt
                break
            active = nxt
        if len(active) < 6:
            continue

        adj: dict[int, list[tuple[int, int]]] = {}
        for x, y, z in active:
            adj.setdefault(x, []).append((y, z))
            adj.setdefault(y, []).append((x, z))
            adj.setdefault(z, []).append((x, y))
        if len(adj) < 9:
            continue

        for a in sorted(adj.keys()):
            pairs_a = [(p, q) for (p, q) in adj[a] if a < p < q]
            plen = len(pairs_a)
            for i in range(plen):
                b, c = pairs_a[i]
                b2 = b * b
                c2 = c * c
                for j in range(plen):
                    if i == j:
                        continue
                    d, g = pairs_a[j]
                    if not (b < d) or c == d or c == g:
                        continue
                    for u, v in adj[d]:
                        if u <= a or v <= a or u in (b, c, g) or v in (b, c, g):
                            continue
                        for e, f in ((u, v), (v, u)):
                            h = is_sq_map.get(m - b2 - e * e)
                            if h is None or h <= a:
                                continue
                            iv = is_sq_map.get(m - c2 - f * f)
                            if iv is None or iv <= a or h == iv:
                                continue
                            if h in (b, c, d, e, f, g) or iv in (b, c, d, e, f, g):
                                continue
                            grid = [[a, b, c], [d, e, f], [g, h, iv]]
                            if min_semi_m is None:
                                min_semi_m = m
                            for p0, p1, p2 in perms:
                                if grid[0][p0] ** 2 + grid[1][p1] ** 2 + grid[2][p2] ** 2 == m:
                                    anti = grid[0][p2] ** 2 + grid[1][p1] ** 2 + grid[2][p0] ** 2
                                    if min_7of8_m is None:
                                        min_7of8_m = m
                                    if anti == m and min_8of8_m is None:
                                        min_8of8_m = m

    return {
        "max_magic_sum_rechecked": max_m,
        "min_euler_semi_magic_sum": min_semi_m,
        "min_7of8_lines_magic_sum": min_7of8_m,
        "min_8of8_lines_magic_sum": min_8of8_m,
    }


# ---------------------------------------------------------------------------
# Lean Center Catalog First 20 Auditor
# ---------------------------------------------------------------------------


def audit_lean_center_catalog(catalog: list[dict[str, Any]], errors: list[str]) -> dict[str, Any]:
    if not isinstance(catalog, list) or len(catalog) != 20:
        errors.append(f"lean_center_catalog_first_20 length is {len(catalog) if isinstance(catalog, list) else 'N/A'}, expected 20")
        return {"verified": False, "entries_checked": 0}

    expected_centers: list[int] = []
    cand = 2
    while len(expected_centers) < 20:
        facs = prime_factorize(cand)
        if len(facs) >= 2 and all(p % 4 == 1 for p, _ in facs):
            expected_centers.append(cand)
        cand += 1

    recorded_centers = [item.get("c") for item in catalog]
    sequence_matches = recorded_centers == expected_centers
    if not sequence_matches:
        errors.append(
            f"lean_center_catalog_first_20 sequence mismatch: recorded {recorded_centers} != expected {expected_centers}"
        )

    entry_audits: list[dict[str, Any]] = []
    all_entries_ok = sequence_matches

    for idx, item in enumerate(catalog):
        c = item.get("c")
        omega = item.get("omega")
        reps = item.get("reps")
        factors = item.get("factors")
        item_errs: list[str] = []

        if not isinstance(c, int) or c <= 1:
            item_errs.append(f"invalid c={c}")
            all_entries_ok = False
            for e in item_errs:
                errors.append(f"catalog[{idx}]: {e}")
            continue

        true_factors = prime_factorize(c)
        true_factors_json = [[p, e] for p, e in true_factors]
        if factors != true_factors_json:
            item_errs.append(f"factors mismatch for c={c}: recorded {factors} != true {true_factors_json}")
        if any(not is_prime(p) or p % 4 != 1 or e < 1 for p, e in true_factors):
            item_errs.append(f"non-(1 mod 4) prime factor in c={c}: {true_factors}")
        if omega != len(true_factors):
            item_errs.append(f"omega mismatch for c={c}: recorded {omega} != {len(true_factors)}")

        divisor_reps = (math.prod(2 * e + 1 for _, e in true_factors) - 1) // 2
        direct_pairs = enumerate_pythagorean_pairs_direct(c)
        if len(direct_pairs) != divisor_reps:
            item_errs.append(
                f"internal Pythagorean count mismatch for c={c}: direct {len(direct_pairs)} != formula {divisor_reps}"
            )
        if reps != len(direct_pairs):
            item_errs.append(f"reps mismatch for c={c}: recorded {reps} != recomputed {len(direct_pairs)}")

        areas = sorted(p * q for p, q in direct_pairs)
        if len(set(areas)) != len(areas):
            item_errs.append(f"duplicate triangle area for c={c}: {areas}")
        has_quad, triples, _ = check_center_candidate_exact(c, areas)
        if has_quad:
            item_errs.append(f"checkCenterCandidate({c}) unexpectedly True!")

        if item_errs:
            all_entries_ok = False
            for e in item_errs:
                errors.append(f"catalog[{idx}] (c={c}): {e}")

        entry_audits.append(
            {
                "c": c,
                "omega": len(true_factors),
                "reps": len(direct_pairs),
                "factors": true_factors_json,
                "additive_triples": triples,
                "candidate_excluded": not has_quad,
                "verified": len(item_errs) == 0,
            }
        )

    return {
        "verified": all_entries_ok,
        "entries_checked": len(catalog),
        "exact_first_20_sequence_verified": sequence_matches,
        "c_min": expected_centers[0],
        "c_max": expected_centers[-1],
        "all_20_excluded_by_checker": all(x["candidate_excluded"] for x in entry_audits),
        "entries": entry_audits,
    }


# ---------------------------------------------------------------------------
# Wave 4 Sieve 10^9 & p^2*q <= 10^8 Telemetry Auditors
# ---------------------------------------------------------------------------


def _add_omega_dicts(d1: dict[str, int], d2: dict[str, int]) -> dict[str, int]:
    keys = sorted(set(d1.keys()) | set(d2.keys()), key=int)
    return {k: d1.get(k, 0) + d2.get(k, 0) for k in keys if d1.get(k, 0) + d2.get(k, 0) > 0}


def audit_sieve_1e9(
    sieve_1e9_path: str,
    search_sha: str,
    search_data: dict[str, Any],
    errors: list[str],
    root: str,
) -> dict[str, Any]:
    if not os.path.exists(sieve_1e9_path):
        return {"present": False, "verified": False}

    local_errs: list[str] = []
    s1e9_sha = file_sha256(sieve_1e9_path)
    with open(sieve_1e9_path, "r", encoding="utf-8") as f:
        s1 = json.load(f)

    base = s1.get("baseline_1_to_5e8", {})
    ext = s1.get("extension_5e8_to_1e9", {})
    comb = s1.get("combined_1_to_1e9", {})
    overall_5e8 = search_data.get("overall", {})

    if base.get("source_sha256") != search_sha:
        local_errs.append("baseline_1_to_5e8.source_sha256 != search.json sha256")
    for k in (
        "max_c",
        "centers_omega_ge_2",
        "total_representations",
        "total_4_subsets_checked",
        "additive_triples_found",
        "bremner_7of9_count",
        "hits_8of9",
        "hits_9of9",
        "by_omega",
    ):
        if base.get(k) != overall_5e8.get(k):
            local_errs.append(f"baseline_1_to_5e8.{k} != search.json.overall.{k}")

    # Audit 5 contiguous 100M subbands covering (500M, 1B]
    subbands = ext.get("subbands_100m", [])
    if len(subbands) != 5:
        local_errs.append(f"expected 5 100M subbands in sieve_1e9.json, got {len(subbands)}")
    else:
        expected_lo = 500_000_000
        sum_fields = {
            "centers_omega_ge_2": 0,
            "sqfree_semiprime_centers": 0,
            "higher_multiplicity_centers": 0,
            "total_representations": 0,
            "total_4_subsets_checked": 0,
            "additive_triples_found": 0,
            "ap3_triples_found": 0,
            "diff2_triples_found": 0,
            "bremner_7of9_count": 0,
            "hits_8of9": 0,
            "hits_9of9": 0,
        }
        sum_omega: dict[str, int] = {}
        cum_by_max_c: dict[int, dict[str, Any]] = {}
        running_centers = base.get("centers_omega_ge_2", 0)
        running_reps = base.get("total_representations", 0)
        running_4sub = base.get("total_4_subsets_checked", 0)
        running_omega = dict(base.get("by_omega", {}))

        for sb in subbands:
            if sb.get("min_c_exclusive") != expected_lo:
                local_errs.append(f"subband gap: min_c_exclusive={sb.get('min_c_exclusive')} != {expected_lo}")
            expected_lo = sb.get("max_c", 0)
            if sb.get("sqfree_semiprime_centers", 0) + sb.get("higher_multiplicity_centers", 0) != sb.get(
                "centers_omega_ge_2", -1
            ):
                local_errs.append(f"subband {expected_lo}: sqfree + higher_mult != centers_omega_ge_2")
            if sb.get("sqfree_semiprime_centers", 0) > sb.get("by_omega", {}).get("2", 0):
                local_errs.append(f"subband {expected_lo}: sqfree_semiprime_centers > by_omega['2']")
            if sum(sb.get("by_omega", {}).values()) != sb.get("centers_omega_ge_2", -1):
                local_errs.append(f"subband {expected_lo}: sum(by_omega) != centers_omega_ge_2")

            for k in sum_fields:
                sum_fields[k] += sb.get(k, 0)
            sum_omega = _add_omega_dicts(sum_omega, sb.get("by_omega", {}))

            running_centers += sb.get("centers_omega_ge_2", 0)
            running_reps += sb.get("total_representations", 0)
            running_4sub += sb.get("total_4_subsets_checked", 0)
            running_omega = _add_omega_dicts(running_omega, sb.get("by_omega", {}))
            cum_by_max_c[expected_lo] = {
                "centers_omega_ge_2": running_centers,
                "total_representations": running_reps,
                "total_4_subsets_checked": running_4sub,
                "by_omega": running_omega,
            }

        if expected_lo != 1_000_000_000:
            local_errs.append(f"final subband max_c={expected_lo} != 1000000000")
        for k, v in sum_fields.items():
            if ext.get(k) != v:
                local_errs.append(f"extension_5e8_to_1e9.{k}={ext.get(k)} != subband sum {v}")
        if ext.get("by_omega") != sum_omega:
            local_errs.append("extension_5e8_to_1e9.by_omega != subband sum")

        # Verify cumulative milestones against search.json (<=500M) and cumulative subbands (600M..1B)
        search_ms = {m["max_c"]: m for m in search_data.get("milestones", [])}
        cum_ms = s1.get("cumulative_milestones", [])
        prev_cm = None
        for cm in cum_ms:
            mc = cm.get("max_c", 0)
            if sum(cm.get("by_omega", {}).values()) != cm.get("centers_omega_ge_2"):
                local_errs.append(f"sieve_1e9 milestone {mc}: sum(by_omega) != centers_omega_ge_2")
            if mc in search_ms and cm != search_ms[mc]:
                local_errs.append(f"sieve_1e9 milestone {mc} != search.json milestone")
            if mc in cum_by_max_c:
                for fk in ("centers_omega_ge_2", "total_representations", "total_4_subsets_checked", "by_omega"):
                    if cm.get(fk) != cum_by_max_c[mc][fk]:
                        local_errs.append(f"sieve_1e9 cumulative milestone {mc}.{fk} mismatch")
            if prev_cm is not None:
                for fk in ("max_c", "centers_omega_ge_2", "total_representations", "total_4_subsets_checked"):
                    if cm.get(fk, -1) <= prev_cm.get(fk, 0):
                        local_errs.append(f"sieve_1e9 non-strictly-increasing milestone {fk} at {mc}")
            prev_cm = cm

    # Verify max_representations_center = 511,266,925 -> 607 representations
    max_rep_c = ext.get("max_representations_center")
    max_rep_val = ext.get("max_representations")
    max_rep_factors = prime_factorize(max_rep_c) if isinstance(max_rep_c, int) and max_rep_c > 1 else []
    recomp_max_reps = (math.prod(2 * e + 1 for _, e in max_rep_factors) - 1) // 2 if max_rep_factors else -1
    if not (
        isinstance(max_rep_c, int)
        and 500_000_000 < max_rep_c <= 1_000_000_000
        and len(max_rep_factors) >= 2
        and all(p % 4 == 1 for p, _ in max_rep_factors)
        and recomp_max_reps == max_rep_val
    ):
        local_errs.append(
            f"max_representations_center={max_rep_c} failed check: factors={max_rep_factors}, reps={recomp_max_reps} vs {max_rep_val}"
        )

    # Verify combined = baseline + extension and top-level fields
    for k in (
        "centers_omega_ge_2",
        "total_representations",
        "total_4_subsets_checked",
        "additive_triples_found",
        "bremner_7of9_count",
        "hits_8of9",
        "hits_9of9",
    ):
        if comb.get(k) != base.get(k, 0) + ext.get(k, 0):
            local_errs.append(f"combined_1_to_1e9.{k} != baseline + extension")
    if comb.get("by_omega") != _add_omega_dicts(base.get("by_omega", {}), ext.get("by_omega", {})):
        local_errs.append("combined_1_to_1e9.by_omega != baseline + extension")
    if comb.get("max_c") != 1_000_000_000 or s1.get("max_center_checked") != 1_000_000_000:
        local_errs.append("max_center_checked != 1000000000")
    if comb.get("max_center_entry_C") != 1_000_000_000**2 or comb.get("max_magic_sum_M") != 3 * 1_000_000_000**2:
        local_errs.append("combined C or M bound != 10^18 / 3*10^18")
    if (
        s1.get("combined_centers_tested") != comb.get("centers_omega_ge_2")
        or s1.get("combined_total_representations") != comb.get("total_representations")
        or s1.get("combined_total_4_subsets_checked") != comb.get("total_4_subsets_checked")
        or s1.get("hits_8of9") != 0
        or s1.get("hits_9of9") != 0
    ):
        local_errs.append("top-level combined summary mismatch in sieve_1e9.json")

    for e in local_errs:
        errors.append(f"sieve_1e9.json: {e}")

    return {
        "present": True,
        "verified": len(local_errs) == 0,
        "path": os.path.relpath(sieve_1e9_path, root),
        "sha256": s1e9_sha,
        "max_center_checked": comb.get("max_c"),
        "max_center_entry_C": comb.get("max_center_entry_C"),
        "max_magic_sum_M": comb.get("max_magic_sum_M"),
        "extension_5e8_to_1e9_centers": ext.get("centers_omega_ge_2"),
        "combined_1_to_1e9_centers": comb.get("centers_omega_ge_2"),
        "combined_total_representations": comb.get("total_representations"),
        "combined_total_4_subsets_checked": comb.get("total_4_subsets_checked"),
        "combined_by_omega": comb.get("by_omega"),
        "hits_8of9": comb.get("hits_8of9"),
        "hits_9of9": comb.get("hits_9of9"),
        "subbands_100m_verified": len(subbands),
        "max_representations_witness": {
            "c": max_rep_c,
            "factors": [[p, e] for p, e in max_rep_factors],
            "reps": recomp_max_reps,
        },
    }


def audit_p2q_analysis(p2q_path: str, errors: list[str], root: str) -> dict[str, Any]:
    if not os.path.exists(p2q_path):
        return {"present": False, "verified": False}

    local_errs: list[str] = []
    p2q_sha = file_sha256(p2q_path)
    with open(p2q_path, "r", encoding="utf-8") as f:
        p2q = json.load(f)

    law = p2q.get("wave4_structural_law_verification", {})
    milestones = law.get("milestones", [])

    # Independently enumerate all c = p^2 * q <= 100,000 (p != q primes == 1 mod 4)
    split_primes = [p for p, _, _ in sieve_primes_1mod4(100_000 // 25)]
    p2q_centers_100k: list[tuple[int, int, int]] = []
    for p in split_primes:
        p2 = p * p
        if p2 * 5 > 100_000:
            break
        for q in split_primes:
            if p == q:
                continue
            c = p2 * q
            if c > 100_000:
                break
            p2q_centers_100k.append((c, p, q))
    p2q_centers_100k.sort()

    for m in milestones:
        mc = m.get("max_c", 0)
        cnt = m.get("centers", -1)
        if m.get("p_lt_q", 0) + m.get("p_gt_q", 0) != cnt:
            local_errs.append(f"milestone {mc}: p_lt_q + p_gt_q != centers")
        if m.get("valid_4_subsets") != 2 * cnt:
            local_errs.append(f"milestone {mc}: valid_4_subsets != 2 * centers")
        if m.get("total_triangles") != 7 * cnt:
            local_errs.append(f"milestone {mc}: total_triangles != 7 * centers")
        if mc in (1000, 10000, 100000):
            recomp_cnt = sum(1 for c, _, _ in p2q_centers_100k if c <= mc)
            if cnt != recomp_cnt:
                local_errs.append(f"milestone {mc}: centers={cnt} != recomputed {recomp_cnt}")

    # Recompute and verify all 12 entries of smallest_12_centers_catalog (2+2+1+1+1 = 7 triangles)
    cat12 = law.get("smallest_12_centers_catalog", [])
    if len(cat12) != 12:
        local_errs.append(f"smallest_12_centers_catalog has {len(cat12)} entries, expected 12")
    else:
        expected_12 = [(c, p, q) for c, p, q in p2q_centers_100k[:12]]
        recorded_12 = [(e.get("c"), e.get("p"), e.get("q")) for e in cat12]
        if recorded_12 != expected_12:
            local_errs.append(f"smallest_12_centers_catalog mismatch: {recorded_12} != {expected_12}")
        for e in cat12:
            c, p, q = e["c"], e["p"], e["q"]
            direct_pairs = enumerate_pythagorean_pairs_direct(c)
            if len(direct_pairs) != 7:
                local_errs.append(f"c={c}: expected 7 Pythagorean pairs, got {len(direct_pairs)}")
            by_gcd: dict[int, list[dict[str, Any]]] = {}
            for lp, lq in direct_pairs:
                g = math.gcd(lp, lq)
                by_gcd.setdefault(g, []).append(
                    {"legs": [lp, lq], "gcd": g, "half_step_pq": lp * lq, "step_2pq": 2 * lp * lq}
                )
            if (
                by_gcd.get(1) != e.get("primitives_2")
                or by_gcd.get(p) != e.get("p_multiples_2")
                or by_gcd.get(p * p, [None])[0] != e.get("p2_multiple_1")
                or by_gcd.get(q, [None])[0] != e.get("q_multiple_1")
                or by_gcd.get(p * q, [None])[0] != e.get("pq_multiple_1")
            ):
                local_errs.append(f"c={c}: 2+2+1+1+1 GCD stratification mismatch")

    # Verify exact rational discrepancy fractions on the 4 extremal valid-4-subset witnesses
    disc = p2q.get("valid_4subset_discrepancy_analysis", {}).get("across_all_12_role_permutations_of_valid_4subset", {})
    for w_key in (
        "min_norm_add_gap_witness",
        "min_abs_diff_gap_witness",
        "min_norm_diff_gap_witness",
        "min_joint_simultaneous_witness",
    ):
        w = disc.get(w_key, {})
        c, p, q = w.get("c", 0), w.get("p", 0), w.get("q", 0)
        a1, a2, a3, a4 = w.get("a1", 0), w.get("a2", 0), w.get("a3", 0), w.get("a4", 0)
        if not (is_prime(p) and is_prime(q) and p != q and p % 4 == 1 and q % 4 == 1 and c == p * p * q):
            local_errs.append(f"{w_key}: invalid c=p^2*q ({c}, {p}, {q})")
        add_gap = abs(a3 + a4 - 2 * a1)
        diff_gap = abs(abs(a3 - a4) - 2 * a2)
        if "abs_add_gap_half_step" in w and w["abs_add_gap_half_step"] != add_gap:
            local_errs.append(f"{w_key}: abs_add_gap_half_step mismatch")
        if "abs_diff_gap_half_step" in w and w["abs_diff_gap_half_step"] != diff_gap:
            local_errs.append(f"{w_key}: abs_diff_gap_half_step mismatch")
        if "exact_norm_add_gap_fraction" in w:
            fr = Fraction(add_gap, 2 * a1)
            if f"{fr.numerator}/{fr.denominator}" != w["exact_norm_add_gap_fraction"]:
                local_errs.append(f"{w_key}: exact_norm_add_gap_fraction mismatch")
        if "exact_norm_diff_gap_fraction" in w:
            fr = Fraction(diff_gap, 2 * a2)
            if f"{fr.numerator}/{fr.denominator}" != w["exact_norm_diff_gap_fraction"]:
                local_errs.append(f"{w_key}: exact_norm_diff_gap_fraction mismatch")

    for e in local_errs:
        errors.append(f"p2q_analysis.json: {e}")

    return {
        "present": True,
        "verified": len(local_errs) == 0,
        "path": os.path.relpath(p2q_path, root),
        "sha256": p2q_sha,
        "max_center_checked": p2q.get("max_center_checked"),
        "total_p2q_centers_verified": law.get("total_centers_enumerated"),
        "total_triangles_verified": law.get("total_triangles_verified"),
        "valid_4_subsets_evaluated": p2q.get("valid_4subset_discrepancy_analysis", {}).get("valid_4_subsets_evaluated"),
        "independently_recomputed_100k_centers": len(p2q_centers_100k),
        "smallest_12_catalog_verified": len(cat12),
        "new_primitive_7of9_beyond_bremner_425": p2q.get("two_triangle_primitive_7of9_search", {})
        .get("extended_bound_1e8", {})
        .get("new_primitive_7of9_beyond_bremner_425"),
    }


# ---------------------------------------------------------------------------
# Lean Comment Stripping & Shard*.lean Range Parser
# ---------------------------------------------------------------------------


def strip_lean_comments(source: str) -> str:
    """Strip Lean 4 line comments (--) and nested block comments (/- ... -/)."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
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
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _parse_lean_nat(tok: str) -> int:
    return int(tok.replace("_", ""))


def extract_public_theorems(cleaned_lean: str) -> list[tuple[str, str]]:
    """Return (decl_name, header_text_before_assign) for non-private theorem/lemma declarations."""
    decl_re = re.compile(
        r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?(private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)",
        re.MULTILINE,
    )
    results: list[tuple[str, str]] = []
    for m in decl_re.finditer(cleaned_lean):
        if m.group(1):
            continue
        name = m.group(2)
        pos = m.end()
        n = len(cleaned_lean)
        depth = 0
        end_pos = n
        while pos < n:
            ch = cleaned_lean[pos]
            nxt = cleaned_lean[pos + 1] if pos + 1 < n else ""
            if ch in "([{":
                depth += 1
                pos += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
                pos += 1
            elif depth == 0 and ch == ":" and nxt == "=":
                end_pos = pos
                break
            elif (
                depth == 0
                and cleaned_lean.startswith("where", pos)
                and (pos == 0 or not cleaned_lean[pos - 1].isalnum())
                and (pos + 5 >= n or not cleaned_lean[pos + 5].isalnum())
            ):
                end_pos = pos
                break
            else:
                pos += 1
        results.append((name, cleaned_lean[m.end() : end_pos]))
    return results


def parse_shard_certified_intervals(cleaned_lean: str) -> list[dict[str, Any]]:
    """Extract certified [lo, hi] intervals where checkCenterCandidate c = false holds unconditionally."""
    num_pat = r"\d(?:_?\d)*"
    found: list[dict[str, Any]] = []

    for thm_name, header in extract_public_theorems(cleaned_lean):
        concl_m = re.search(
            r"(?:¬\s*(?:[\w.]*\.)?checkCenterCandidate\s+([A-Za-z_][A-Za-z0-9_']*)\s*=\s*true|"
            r"(?:[\w.]*\.)?checkCenterCandidate\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?:=\s*false|≠\s*true))",
            header,
        )
        if not concl_m:
            continue
        var = concl_m.group(1) or concl_m.group(2)
        v_esc = re.escape(var)
        pre = header[: concl_m.start()]

        lo_vals: list[int] = []
        hi_vals: list[int] = []

        for m in re.finditer(rf"\b{v_esc}\s*∈\s*(?:Finset\.Icc|Set\.Icc)\s+({num_pat})\s+({num_pat})", pre):
            lo_vals.append(_parse_lean_nat(m.group(1)))
            hi_vals.append(_parse_lean_nat(m.group(2)))

        for m in re.finditer(rf"(?<![A-Za-z0-9_'])({num_pat})\s*(?:≤|<=)\s*{v_esc}\b", pre):
            lo_vals.append(_parse_lean_nat(m.group(1)))
        for m in re.finditer(rf"\b{v_esc}\s*(?:≥|>=)\s*({num_pat})(?![A-Za-z0-9_'])", pre):
            lo_vals.append(_parse_lean_nat(m.group(1)))
        for m in re.finditer(rf"(?<![A-Za-z0-9_'])({num_pat})\s*<\s*{v_esc}\b", pre):
            lo_vals.append(_parse_lean_nat(m.group(1)) + 1)

        for m in re.finditer(rf"\b{v_esc}\s*(?:≤|<=)\s*({num_pat})(?![A-Za-z0-9_'])", pre):
            hi_vals.append(_parse_lean_nat(m.group(1)))
        for m in re.finditer(rf"(?<![A-Za-z0-9_'])({num_pat})\s*(?:≥|>=)\s*{v_esc}\b", pre):
            hi_vals.append(_parse_lean_nat(m.group(1)))
        for m in re.finditer(rf"\b{v_esc}\s*<\s*({num_pat})(?![A-Za-z0-9_'])", pre):
            val = _parse_lean_nat(m.group(1))
            if val >= 1:
                hi_vals.append(val - 1)

        if not hi_vals:
            continue
        raw_lo = max(lo_vals) if lo_vals else 0
        raw_hi = min(hi_vals)
        if raw_hi < 1 or raw_lo > raw_hi:
            continue

        extra_side_conditions = bool(re.search(r"(?:%|∣|\bdvd\b|\bPrime\b|≠|!=)", pre))

        found.append(
            {
                "theorem": thm_name,
                "var": var,
                "raw_lo": raw_lo,
                "lo": max(1, raw_lo),
                "hi": raw_hi,
                "unconditional_on_interval": not extra_side_conditions,
            }
        )
    return found


def merge_intervals(intervals: list[tuple[int, int]]) -> tuple[int, list[list[int]], list[list[int]]]:
    """Compute (contiguous_bound_from_1, merged_intervals, gaps_before_max_hi)."""
    valid = sorted((max(1, lo), hi) for lo, hi in intervals if hi >= max(1, lo))
    if not valid:
        return 0, [], []

    merged: list[list[int]] = []
    for lo, hi in valid:
        if not merged or lo > merged[-1][1] + 1:
            merged.append([lo, hi])
        else:
            merged[-1][1] = max(merged[-1][1], hi)

    contiguous_b = merged[0][1] if merged[0][0] == 1 else 0
    gaps: list[list[int]] = []
    if merged[0][0] > 1:
        gaps.append([1, merged[0][0] - 1])
    for idx in range(len(merged) - 1):
        gaps.append([merged[idx][1] + 1, merged[idx + 1][0] - 1])

    return contiguous_b, merged, gaps


def load_latest_verifications(verif_jsonl_path: str) -> dict[str, dict[str, Any]]:
    latest: dict[str, dict[str, Any]] = {}
    if not os.path.exists(verif_jsonl_path):
        return latest
    with open(verif_jsonl_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            mod = rec.get("module")
            if mod:
                latest[mod] = rec
    return latest


def olean_path(root: str, mod: str) -> str:
    return os.path.join(root, ".lake", "build", "lib", *mod.split(".")) + ".olean"


def file_sha256(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _audit_stitched_certificate_module(
    root: str,
    mod: str,
    latest: dict[str, dict[str, Any]],
    expected_theorems: list[str],
    errors: list[str],
) -> dict[str, Any]:
    rec = latest.get(mod)
    if rec is None:
        return {"module": mod, "status": "NOT_GATED", "verified": False}
    rel = mod.replace(".", "/") + ".lean"
    abs_p = os.path.join(root, rel)
    mod_errs: list[str] = []
    status = rec.get("status", "UNKNOWN")
    if status not in ("VERIFIED", "CERTIFIED"):
        return {"module": mod, "status": status, "verified": False}
    olean_ok = os.path.exists(olean_path(root, mod))
    if not olean_ok:
        mod_errs.append("missing .olean artifact")
    if not os.path.exists(abs_p):
        mod_errs.append("missing .lean source file")
        for e in mod_errs:
            errors.append(f"{mod}: {e}")
        return {"module": mod, "status": status, "verified": False}
    if rec.get("sha256") and file_sha256(abs_p) != rec["sha256"]:
        mod_errs.append("SHA-256 mismatch between disk and verifications.jsonl")
    axs = set(rec.get("axioms", []))
    if not axs.issubset(ALLOWED_SHARD_AXIOMS):
        mod_errs.append(f"disallowed axioms: {sorted(axs - ALLOWED_SHARD_AXIOMS)}")
    with open(abs_p, "r", encoding="utf-8") as f:
        cleaned = strip_lean_comments(f.read())
    if re.search(r"\b(?:sorry|admit)\b", cleaned):
        mod_errs.append("contains forbidden sorry/admit token")
    pub_names = {nm for nm, _ in extract_public_theorems(cleaned)}
    missing_thms = [t for t in expected_theorems if t not in pub_names]
    if missing_thms:
        mod_errs.append(f"missing expected public theorems: {missing_thms}")
    for e in mod_errs:
        errors.append(f"{mod}: {e}")
    return {
        "module": mod,
        "status": status,
        "owner": rec.get("owner", ""),
        "olean_exists": olean_ok,
        "sha256_matches": rec.get("sha256") == file_sha256(abs_p) if rec.get("sha256") else True,
        "theorems_verified": expected_theorems if not missing_thms else sorted(pub_names),
        "axioms": sorted(axs),
        "verified": len(mod_errs) == 0,
    }


def audit_certificates_and_shards(
    root: str,
    verif_jsonl_path: str,
    registry_path: str,
    errors: list[str],
) -> dict[str, Any]:
    latest = load_latest_verifications(verif_jsonl_path)

    registry_shards: list[str] = []
    if os.path.exists(registry_path):
        try:
            with open(registry_path, "r", encoding="utf-8") as f:
                reg = json.load(f)
            for w in reg.get("workers", []):
                fp = w.get("file", "")
                if re.match(r"^MagicSquared/Certificates/Shard\d+\.lean$", fp):
                    registry_shards.append(fp[:-5].replace("/", "."))
        except (OSError, json.JSONDecodeError):
            pass
    registry_shards = sorted(set(registry_shards))

    # Audit CheckerSoundness
    cs_mod = "MagicSquared.Certificates.CheckerSoundness"
    cs_rel = "MagicSquared/Certificates/CheckerSoundness.lean"
    cs_abs = os.path.join(root, cs_rel)
    cs_rec = latest.get(cs_mod)
    cs_info: dict[str, Any] = {
        "module": cs_mod,
        "status": cs_rec.get("status") if cs_rec else "NOT_GATED",
        "verified_pure_kernel": False,
        "has_soundness_theorem": False,
    }
    if cs_rec and cs_rec.get("status") in ("VERIFIED", "CERTIFIED"):
        cs_axs = set(cs_rec.get("axioms", []))
        cs_olean_ok = os.path.exists(olean_path(root, cs_mod))
        cs_src_ok = os.path.exists(cs_abs)
        cs_sha_ok = True
        has_sound = False
        no_sorry = False
        if cs_src_ok:
            if cs_rec.get("sha256") and file_sha256(cs_abs) != cs_rec["sha256"]:
                cs_sha_ok = False
                errors.append(f"{cs_mod}: SHA-256 mismatch between disk and verifications.jsonl")
            with open(cs_abs, "r", encoding="utf-8") as f:
                cs_clean = strip_lean_comments(f.read())
            no_sorry = re.search(r"\b(?:sorry|admit)\b", cs_clean) is None
            has_sound = any(nm == "checkCenterCandidate_sound" for nm, _ in extract_public_theorems(cs_clean))
        if cs_rec.get("status") != "VERIFIED" or not cs_axs.issubset(STD_AXIOMS):
            errors.append(f"{cs_mod}: expected pure VERIFIED with standard axioms, got {cs_rec.get('status')} {sorted(cs_axs)}")
        cs_info.update(
            {
                "olean_exists": cs_olean_ok,
                "sha256_matches": cs_sha_ok,
                "zero_sorry": no_sorry,
                "has_soundness_theorem": has_sound,
                "verified_pure_kernel": (
                    cs_rec.get("status") == "VERIFIED"
                    and cs_axs.issubset(STD_AXIOMS)
                    and cs_olean_ok
                    and cs_src_ok
                    and cs_sha_ok
                    and no_sorry
                    and has_sound
                ),
            }
        )

    cert_dir = os.path.join(root, "MagicSquared", "Certificates")
    disk_shards: list[str] = []
    if os.path.isdir(cert_dir):
        for fn in sorted(os.listdir(cert_dir)):
            if re.match(r"^Shard\d+\.lean$", fn):
                disk_shards.append(f"MagicSquared.Certificates.{fn[:-5]}")

    verif_shards = [
        m for m in latest.keys() if re.match(r"^MagicSquared\.Certificates\.Shard\d+$", m)
    ]
    all_shard_mods = sorted(set(registry_shards) | set(disk_shards) | set(verif_shards))

    gated_shard_records: list[dict[str, Any]] = []
    valid_unconditional_intervals: list[tuple[int, int]] = []

    for mod in all_shard_mods:
        rec = latest.get(mod)
        if rec is None or rec.get("status") not in ("VERIFIED", "CERTIFIED"):
            continue
        rel = mod.replace(".", "/") + ".lean"
        abs_p = os.path.join(root, rel)
        shard_errs: list[str] = []

        olean_ok = os.path.exists(olean_path(root, mod))
        if not olean_ok:
            shard_errs.append("missing .olean artifact")
        if not os.path.exists(abs_p):
            shard_errs.append("missing .lean source file")
            for e in shard_errs:
                errors.append(f"{mod}: {e}")
            gated_shard_records.append({"module": mod, "status": rec.get("status"), "valid": False, "errors": shard_errs})
            continue

        expected_sha = rec.get("sha256")
        actual_sha = file_sha256(abs_p)
        if expected_sha and actual_sha != expected_sha:
            shard_errs.append("source SHA-256 differs from gated verifications.jsonl record")

        axs = set(rec.get("axioms", []))
        if not axs.issubset(ALLOWED_SHARD_AXIOMS):
            shard_errs.append(f"disallowed axioms: {sorted(axs - ALLOWED_SHARD_AXIOMS)}")

        with open(abs_p, "r", encoding="utf-8") as f:
            cleaned = strip_lean_comments(f.read())
        if re.search(r"\b(?:sorry|admit)\b", cleaned):
            shard_errs.append("contains forbidden sorry/admit token")
        if not re.search(r"^\s*import\s+MagicSquared\.Certificates\.CheckerSoundness\b", cleaned, re.MULTILINE):
            shard_errs.append("missing `import MagicSquared.Certificates.CheckerSoundness`")

        parsed_intervals = parse_shard_certified_intervals(cleaned)
        uncond = [iv for iv in parsed_intervals if iv["unconditional_on_interval"]]
        if not uncond:
            shard_errs.append("no unconditional `checkCenterCandidate c = false` range theorem found")

        for e in shard_errs:
            errors.append(f"{mod}: {e}")

        shard_valid = len(shard_errs) == 0
        best_iv = max(uncond, key=lambda iv: iv["hi"] - iv["lo"]) if uncond else None
        if shard_valid and best_iv is not None:
            valid_unconditional_intervals.append((best_iv["lo"], best_iv["hi"]))

        gated_shard_records.append(
            {
                "module": mod,
                "file": rel,
                "owner": rec.get("owner", ""),
                "status": rec.get("status"),
                "valid": shard_valid,
                "theorem": best_iv["theorem"] if best_iv else None,
                "lo": best_iv["lo"] if best_iv else None,
                "hi": best_iv["hi"] if best_iv else None,
                "axioms": sorted(axs),
            }
        )

    raw_b, merged_intervals, gaps = merge_intervals(valid_unconditional_intervals)
    certified_b = raw_b if (raw_b > 0 and cs_info["verified_pure_kernel"]) else 0
    if raw_b > 0 and not cs_info["verified_pure_kernel"]:
        errors.append(
            f"Shards cover [1..{raw_b}] but CheckerSoundness is not pure VERIFIED; certified bound clamped to 0"
        )

    bi_50k = _audit_stitched_certificate_module(
        root,
        "MagicSquared.Certificates.BoundedImpossibility",
        latest,
        [
            "no_primitive_magic_center_le_50000",
            "no_magic_square_center_root_le_50000",
            "center_entry_gt_2500000000",
            "magic_sum_gt_7500000000",
        ],
        errors,
    )
    bi_150k = _audit_stitched_certificate_module(
        root,
        "MagicSquared.Certificates.BoundedImpossibility150k",
        latest,
        [
            "no_candidate_le_150000",
            "no_primitive_magic_center_le_150000",
            "no_magic_square_center_root_le_150000",
            "center_entry_gt_22500000000",
            "magic_sum_gt_67500000000",
        ],
        errors,
    )

    total_expected_shards = max(len(registry_shards), len(all_shard_mods))

    return {
        "checker_soundness": cs_info,
        "bounded_impossibility_50k": bi_50k,
        "bounded_impossibility_150k": bi_150k,
        "bounded_impossibility_status": bi_150k["status"] if bi_150k["status"] != "NOT_GATED" else bi_50k["status"],
        "planned_shards_count": total_expected_shards,
        "shards_on_disk_count": len(disk_shards),
        "gated_shards_count": len(gated_shard_records),
        "valid_gated_shards_count": sum(1 for s in gated_shard_records if s["valid"]),
        "contiguous_certified_bound": certified_b,
        "contiguous_certified_interval": f"[1..{certified_b}]" if certified_b >= 1 else "[1..0] (no shards gated yet)",
        "certified_center_square_lower_bound": certified_b * certified_b,
        "certified_magic_sum_lower_bound": 3 * certified_b * certified_b,
        "raw_shard_contiguous_bound": raw_b,
        "merged_covered_intervals": merged_intervals,
        "gaps_detected": gaps,
        "gated_shards": gated_shard_records,
    }


# ---------------------------------------------------------------------------
# Top-level Audit Orchestrator
# ---------------------------------------------------------------------------


def run_audit(
    search_json_path: str = DEFAULT_SEARCH_JSON,
    sieve_1e9_path: str = DEFAULT_SIEVE_1E9_JSON,
    p2q_path: str = DEFAULT_P2Q_JSON,
    verif_jsonl_path: str = DEFAULT_VERIF_JSONL,
    registry_path: str = DEFAULT_REGISTRY_JSON,
    root: str = ROOT,
) -> tuple[dict[str, Any], list[str]]:
    t0 = time.monotonic()
    errors: list[str] = []

    if not os.path.exists(search_json_path):
        raise FileNotFoundError(f"Missing search telemetry file: {search_json_path}")

    search_sha = file_sha256(search_json_path)
    with open(search_json_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    # 1. Milestone & top-level consistency + independent sieve recomputation up to c <= 150,000
    overall = data.get("overall", {})
    milestones = data.get("milestones", [])
    if data.get("max_center_checked") != overall.get("max_c"):
        errors.append("max_center_checked != overall.max_c")
    if data.get("centers_tested") != overall.get("centers_omega_ge_2"):
        errors.append("centers_tested != overall.centers_omega_ge_2")
    if sum(overall.get("by_omega", {}).values()) != overall.get("centers_omega_ge_2"):
        errors.append("sum(overall.by_omega) != overall.centers_omega_ge_2")
    if not milestones or milestones[-1] != overall:
        errors.append("final milestone does not match overall")

    prev_m: dict[str, Any] | None = None
    for m in milestones:
        mc = m.get("max_c", 0)
        if sum(m.get("by_omega", {}).values()) != m.get("centers_omega_ge_2"):
            errors.append(f"milestone max_c={mc}: sum(by_omega) != centers_omega_ge_2")
        if prev_m is not None:
            for k in (
                "max_c",
                "centers_omega_ge_2",
                "total_representations",
                "total_4_subsets_checked",
                "additive_triples_found",
                "bremner_7of9_count",
                "hits_8of9",
                "hits_9of9",
            ):
                if m.get(k, -1) < prev_m.get(k, 0):
                    errors.append(f"non-monotone milestone metric {k} at max_c={mc}")
        prev_m = m

    sieve_checkpoints = [1000, 10000, 25000, 50000, 100000, 150000]
    recomputed_sieve = recompute_sieve_up_to(150000, sieve_checkpoints)
    milestone_by_bound = {m["max_c"]: m for m in milestones if "max_c" in m}
    verified_milestone_bounds: list[int] = []
    for b in (1000, 10000, 100000):
        rec_m = milestone_by_bound.get(b)
        recomp = recomputed_sieve[b]
        if rec_m is None:
            errors.append(f"missing milestone max_c={b} in search.json")
            continue
        for field in (
            "centers_omega_ge_2",
            "total_representations",
            "total_4_subsets_checked",
            "additive_triples_found",
            "hits_9of9",
            "by_omega",
        ):
            if rec_m.get(field) != recomp[field]:
                errors.append(
                    f"milestone max_c={b} field {field} mismatch: recorded {rec_m.get(field)} != recomputed {recomp[field]}"
                )
        verified_milestone_bounds.append(b)

    # 2. Near-misses audit + exhaustive minimality verification up to M <= 25,000
    nm = data.get("near_misses", {})
    euler_audit = audit_grid_square(
        "smallest_euler_semi_magic_9_distinct",
        nm.get("smallest_euler_semi_magic_9_distinct"),
        expected_lines_equal=6,
        expected_distinct_squares=9,
        errors=errors,
    )
    sallows_audit = audit_grid_square(
        "smallest_7of8_lines_9_distinct",
        nm.get("smallest_7of8_lines_9_distinct"),
        expected_lines_equal=7,
        expected_distinct_squares=9,
        errors=errors,
    )
    parker_audit = audit_grid_square(
        "parker_square_repeated_7of8",
        nm.get("parker_square_repeated_7of8"),
        expected_lines_equal=7,
        expected_distinct_squares=6,
        errors=errors,
    )
    trivial_audit = audit_grid_square(
        "trivial_3ap_repeated_8of8",
        nm.get("trivial_3ap_repeated_8of8"),
        expected_lines_equal=8,
        expected_distinct_squares=3,
        errors=errors,
    )

    bremner_list = nm.get("smallest_bremner_7of9_magic_squares", [])
    if not bremner_list:
        errors.append("smallest_bremner_7of9_magic_squares is empty")
    bremner_audits = [
        audit_lucas_square(f"bremner_7of9[{i}]", ex, expected_min_squares=7, errors=errors)
        for i, ex in enumerate(bremner_list)
    ]
    hourglass_audits = [
        audit_lucas_square(f"hourglass_7of9[{i}]", ex, expected_min_squares=7, errors=errors)
        for i, ex in enumerate(nm.get("smallest_hourglass_7of9_magic_squares", []))
    ]
    disc_8of9_audits = [
        audit_lucas_square(f"discovered_8of9[{i}]", ex, expected_min_squares=8, errors=errors)
        for i, ex in enumerate(nm.get("discovered_8of9", []))
    ]
    disc_9of9_audits = [
        audit_lucas_square(f"discovered_9of9[{i}]", ex, expected_min_squares=9, errors=errors)
        for i, ex in enumerate(nm.get("discovered_9of9", []))
    ]
    if len(disc_8of9_audits) != overall.get("hits_8of9", 0):
        errors.append("discovered_8of9 length != overall.hits_8of9")
    if len(disc_9of9_audits) != overall.get("hits_9of9", 0):
        errors.append("discovered_9of9 length != overall.hits_9of9")

    max_m_to_check = min(int(nm.get("max_magic_sum_checked", 25000)), 25000)
    minimality = verify_near_miss_minimality(max_m_to_check)
    if minimality["min_euler_semi_magic_sum"] != euler_audit.get("magic_sum"):
        errors.append(
            f"Euler semi-magic minimality mismatch: min M={minimality['min_euler_semi_magic_sum']} != {euler_audit.get('magic_sum')}"
        )
    if minimality["min_7of8_lines_magic_sum"] != sallows_audit.get("magic_sum"):
        errors.append(
            f"7-of-8 minimality mismatch: min M={minimality['min_7of8_lines_magic_sum']} != {sallows_audit.get('magic_sum')}"
        )
    if minimality["min_8of8_lines_magic_sum"] is not None:
        errors.append(f"Unexpected 8-of-8 solution at M={minimality['min_8of8_lines_magic_sum']}")

    # 3. Lean center catalog first 20 audit
    catalog_audit = audit_lean_center_catalog(data.get("lean_center_catalog_first_20", []), errors)

    # 4. Extended 10^9 Sieve & p^2*q <= 10^8 Telemetry Audits
    sieve_1e9_audit = audit_sieve_1e9(sieve_1e9_path, search_sha, data, errors, root)
    p2q_audit = audit_p2q_analysis(p2q_path, errors, root)

    # 5. Gated Shard*.lean certificates audit & contiguous bound [1..B]
    shards_audit = audit_certificates_and_shards(root, verif_jsonl_path, registry_path, errors)

    elapsed = round(time.monotonic() - t0, 4)
    total_near_misses_verified = (
        int(euler_audit.get("verified", False))
        + int(sallows_audit.get("verified", False))
        + int(parker_audit.get("verified", False))
        + int(trivial_audit.get("verified", False))
        + sum(1 for x in bremner_audits if x.get("verified"))
        + sum(1 for x in hourglass_audits if x.get("verified"))
        + sum(1 for x in disc_8of9_audits if x.get("verified"))
        + sum(1 for x in disc_9of9_audits if x.get("verified"))
    )

    max_computational_c = (
        sieve_1e9_audit["max_center_checked"]
        if sieve_1e9_audit.get("verified")
        else data.get("max_center_checked")
    )

    report: dict[str, Any] = {
        "audit_status": "PASS" if not errors else "FAIL",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "audit_runtime_seconds": elapsed,
        "error_count": len(errors),
        "errors": errors,
        "headline_bounds": {
            "lean_certified_center_bound_B": shards_audit["contiguous_certified_bound"],
            "lean_certified_center_interval": shards_audit["contiguous_certified_interval"],
            "lean_certified_center_entry_C_gt": shards_audit["certified_center_square_lower_bound"],
            "lean_certified_magic_sum_M_gt": shards_audit["certified_magic_sum_lower_bound"],
            "computational_sieve_max_c": max_computational_c,
            "computational_sieve_max_C": max_computational_c * max_computational_c if max_computational_c else 0,
            "computational_sieve_max_M": 3 * max_computational_c * max_computational_c if max_computational_c else 0,
        },
        "search_json_integrity": {
            "path": os.path.relpath(search_json_path, root),
            "sha256": search_sha,
            "max_center_checked": data.get("max_center_checked"),
            "centers_tested": data.get("centers_tested"),
            "milestones_count": len(milestones),
            "milestones_monotonic_and_consistent": len(errors) == 0,
            "independently_recomputed_milestones": verified_milestone_bounds,
            "shard_target_reference_counts": {
                "c_le_25000": recomputed_sieve[25000],
                "c_le_50000": recomputed_sieve[50000],
                "c_le_100000": recomputed_sieve[100000],
                "c_le_150000": recomputed_sieve[150000],
            },
        },
        "sieve_1e9_audit": sieve_1e9_audit,
        "p2q_analysis_audit": p2q_audit,
        "near_misses_audit": {
            "all_verified": (
                euler_audit.get("verified", False)
                and sallows_audit.get("verified", False)
                and parker_audit.get("verified", False)
                and trivial_audit.get("verified", False)
                and all(x.get("verified", False) for x in bremner_audits)
            ),
            "total_squares_verified": total_near_misses_verified,
            "exhaustive_minimality_check": minimality,
            "euler_semi_magic_9_distinct": euler_audit,
            "sallows_7of8_lines_9_distinct": sallows_audit,
            "parker_square_repeated_7of8": parker_audit,
            "trivial_3ap_repeated_8of8": trivial_audit,
            "bremner_7of9_magic_squares": bremner_audits,
            "hourglass_7of9_magic_squares": hourglass_audits,
            "discovered_8of9_count": len(disc_8of9_audits),
            "discovered_9of9_count": len(disc_9of9_audits),
        },
        "lean_center_catalog_first_20_audit": catalog_audit,
        "lean_certificates_audit": shards_audit,
    }
    return report, errors


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit telemetry/{search,sieve_1e9,p2q_analysis}.json and Lean Shards")
    ap.add_argument("--search-json", default=DEFAULT_SEARCH_JSON, help="Path to telemetry/search.json")
    ap.add_argument("--sieve-1e9-json", default=DEFAULT_SIEVE_1E9_JSON, help="Path to telemetry/sieve_1e9.json")
    ap.add_argument("--p2q-json", default=DEFAULT_P2Q_JSON, help="Path to telemetry/p2q_analysis.json")
    ap.add_argument("--verifications", default=DEFAULT_VERIF_JSONL, help="Path to telemetry/verifications.jsonl")
    ap.add_argument("--registry", default=DEFAULT_REGISTRY_JSON, help="Path to orchestrator/swarm/registry.json")
    ap.add_argument("--out", default=DEFAULT_OUT_JSON, help="Output path for telemetry/search_audit.json")
    args = ap.parse_args()

    report, errors = run_audit(
        search_json_path=args.search_json,
        sieve_1e9_path=args.sieve_1e9_json,
        p2q_path=args.p2q_json,
        verif_jsonl_path=args.verifications,
        registry_path=args.registry,
    )

    out_abs = os.path.abspath(args.out)
    os.makedirs(os.path.dirname(out_abs), exist_ok=True)
    tmp_abs = f"{out_abs}.tmp.{os.getpid()}"
    with open(tmp_abs, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
        f.write("\n")
    os.replace(tmp_abs, out_abs)

    nm_cnt = report["near_misses_audit"]["total_squares_verified"]
    cat_cnt = report["lean_center_catalog_first_20_audit"]["entries_checked"]
    cert = report["lean_certificates_audit"]
    b = cert["contiguous_certified_bound"]
    max_c = report["headline_bounds"]["computational_sieve_max_c"]
    p2q_ok = report["p2q_analysis_audit"].get("verified", False)
    print(
        f"[{report['audit_status']}] search_audit.json written in {report['audit_runtime_seconds']}s | "
        f"near-misses: {nm_cnt} | catalog: {cat_cnt}/20 | "
        f"sieve max_c: {max_c} | p2q<=1e8 verified: {p2q_ok} | "
        f"gated shards: {cert['valid_gated_shards_count']}/{cert['planned_shards_count']} | "
        f"contiguous certified center bound: [1..{b}]"
    )
    if errors:
        for err in errors:
            print(f"  ERROR: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
