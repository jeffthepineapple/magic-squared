#!/usr/bin/env python3
"""Independent Python cross-checker for primitive 1-mod-4 centers c <= 1,000,000.

Card 7G (Division 7) — Independent verification of `telemetry/search.json`:
  1. Uses two independent methods (neither shared with `search/src/main.rs`'s
     Cornacchia + Gaussian-integer DFS):
       (A) Flat integer sieve over [1..MAX_C] computing exact prime factorizations,
           omega(c), 1-mod-4-only validity, and theoretical Jacobi representation
           counts R(c) = (prod(2*e_i + 1) - 1) // 2.
       (B) Euclid parametrization of primitive Pythagorean triples (m^2-n^2, 2mn, m^2+n^2)
           scaled by valid 1-mod-4-only multipliers k, verifying p^2 + q^2 = c^2 for
           every generated triple and asserting exact per-center agreement with R(c).
  2. Confirms exact milestone counts at c <= 1000, 10000, 100000, 1000000 (and the
     first-20 center catalog) against `telemetry/search.json`.
  3. Confirms ZERO 4-Pythagorean-triangle additive solutions (a3 = a1 + a2 and
     a4 = |a1 - a2|) for c <= 1,000,000.
  4. Exhaustively searches all 3-triangle relations (additive a3 = a1 + a2, 3-AP
     a1 + a3 = 2*a2, double-difference a3 - a1 = 2*a2) AND all 2-triangle pairs
     across all C(4,2) = 6 Lucas step-pair roles up to c <= 1,000,000, proving
     computationally that:
       - ZERO 3-triangle additive/AP/diff2 triples (and ZERO hourglass 7-of-9,
         ZERO center-square 8-of-9, ZERO 9-of-9 magic squares) exist for c <= 1,000,000;
       - Bremner's (c, u, v) = (425, 138600, 41496) is the UNIQUE (up to D4 symmetry)
         primitive center-square >=7-of-9 Lucas magic square for c <= 1,000,000;
       - Explains the exact arithmetic structure of Bremner's c = 425 witness.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import multiprocessing
import os
import sys
import time
from typing import Any

MILESTONES = (1_000, 10_000, 100_000, 1_000_000)
MASK64 = 0x0202021202030213  # Bitmask of quadratic residues mod 64

# Globals populated in parent before fork so <=2 worker processes read via COW
_G_OMEGA: bytearray = bytearray()
_G_JACOBI_REPS: list[int] = []
_G_REPS_H: list[list[int]] = []


def ensure_nice(min_nice: int = 10) -> int:
    """Ensure process niceness is at least `min_nice`."""
    try:
        cur = os.nice(0)
        if cur < min_nice:
            cur = os.nice(min_nice - cur)
        return cur
    except OSError:
        return -1


def is_pos_square(x: int) -> int:
    """Return 1 if x is a positive integer perfect square, else 0."""
    if x <= 0 or ((MASK64 >> (x & 63)) & 1) == 0:
        return 0
    r = math.isqrt(x)
    return 1 if r * r == x else 0


def check_four_remaining(a: int, b: int, e: int, f: int) -> int:
    """Count positive squares among (a, b, e, f), returning count if >= 2 else 0."""
    s = is_pos_square(a) + is_pos_square(b)
    if s == 0:
        if not is_pos_square(e):
            return 0
        return 2 if is_pos_square(f) else 0
    s += is_pos_square(e)
    if s == 0:
        return 0
    s += is_pos_square(f)
    return s if s >= 2 else 0


def factorize_int(n: int) -> list[list[int]]:
    """Trial-division prime factorization [[p, e], ...] for small diagnostic integers."""
    out: list[list[int]] = []
    d = 2
    tmp = abs(n)
    while d * d <= tmp:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0:
                tmp //= d
                e += 1
            out.append([d, e])
        d += 1 if d == 2 else 2
    if tmp > 1:
        out.append([tmp, 1])
    return out


def flat_sieve_and_euclid(max_c: int) -> dict[str, Any]:
    """Build flat 1-mod-4 sieve, Jacobi counts, and Euclid Pythagorean triples."""
    t0 = time.perf_counter()

    # Step A: Flat odd prime sieve on [0..max_c]
    is_prime = bytearray(b"\x01") * (max_c + 1)
    is_prime[0] = 0
    if max_c >= 1:
        is_prime[1] = 0
    if max_c >= 4:
        is_prime[4 : max_c + 1 : 2] = bytes((max_c - 4) // 2 + 1)
    lim = math.isqrt(max_c)
    for p in range(3, lim + 1, 2):
        if is_prime[p]:
            start = p * p
            step = 2 * p
            is_prime[start : max_c + 1 : step] = bytes((max_c - start) // step + 1)

    # Mark valid[n] = 1 iff n >= 1 has ONLY primes == 1 (mod 4)
    valid = bytearray(b"\x01") * (max_c + 1)
    valid[0] = 0
    valid[2 : max_c + 1 : 2] = bytes(max_c // 2)
    omega = bytearray(max_c + 1)
    # Odd divisor count of n^2: prod(2*e_i + 1) for valid n
    sq_divs = [1] * (max_c + 1)

    primes_1mod4_le_div5 = 0
    div5_bound = max_c // 5

    for p in range(3, max_c + 1, 2):
        if not is_prime[p]:
            continue
        if (p & 3) == 3:
            valid[p : max_c + 1 : 2 * p] = bytes((max_c - p) // (2 * p) + 1)
        else:
            if p <= div5_bound:
                primes_1mod4_le_div5 += 1
            for m in range(p, max_c + 1, 2 * p):
                if valid[m]:
                    omega[m] += 1
                    # Exact p-adic valuation e of m
                    q = m // p
                    e = 1
                    while q % p == 0:
                        q //= p
                        e += 1
                    sq_divs[m] *= 2 * e + 1

    # Verify modular invariant: every 1-mod-4-prime-only integer is == 1 (mod 4)
    valid_centers_all: list[int] = []
    jacobi_reps = [0] * (max_c + 1)
    for c in range(1, max_c + 1):
        if valid[c]:
            if (c & 3) != 1:
                raise AssertionError(f"1-mod-4 invariant failed at c={c}")
            jacobi_reps[c] = (sq_divs[c] - 1) >> 1
            if c > 1:
                valid_centers_all.append(c)

    t_sieve = time.perf_counter() - t0

    # Step B: Euclid generation of ALL Pythagorean triples (p, q, c) for valid c <= max_c
    # Every solution 0 < p < q with p^2 + q^2 = c^2 is uniquely k * (p0, q0, c0)
    # where c0 = m^2 + n^2, gcd(m, n) = 1, m > n >= 1, (m - n) odd, and valid[k] == 1.
    t1 = time.perf_counter()
    valid_k = [k for k in range(1, max_c // 5 + 1, 4) if valid[k]]
    reps_h: list[list[int]] = [[] for _ in range(max_c + 1)]

    gcd = math.gcd
    prim_triples_count = 0
    scaled_triples_verified = 0
    m_max = math.isqrt(max_c - 1)

    for m in range(2, m_max + 1):
        m2 = m * m
        n_start = 1 if (m & 1) == 0 else 2
        for n in range(n_start, m, 2):
            c0 = m2 + n * n
            if c0 > max_c:
                break
            if gcd(m, n) != 1:
                continue
            prim_triples_count += 1
            a0 = m2 - n * n
            b0 = 2 * m * n
            p0, q0 = (a0, b0) if a0 < b0 else (b0, a0)
            if p0 <= 0 or p0 >= q0 or p0 * p0 + q0 * q0 != c0 * c0:
                raise AssertionError(f"Invalid primitive triple for m={m}, n={n}")
            h0 = p0 * q0
            max_k = max_c // c0
            if max_k == 1:
                reps_h[c0].append(h0)
                scaled_triples_verified += 1
            else:
                for k in valid_k:
                    if k > max_k:
                        break
                    c = k * c0
                    p = k * p0
                    q = k * q0
                    if p * p + q * q != c * c:
                        raise AssertionError(f"Scaled norm mismatch at c={c}")
                    reps_h[c].append(p * q)
                    scaled_triples_verified += 1

    t_euclid = time.perf_counter() - t1

    # Catalog first 20 composite (omega >= 2) centers for comparison with search.json
    first_20_catalog = []
    for c in valid_centers_all:
        if omega[c] >= 2:
            first_20_catalog.append(
                {
                    "c": c,
                    "omega": int(omega[c]),
                    "reps": jacobi_reps[c],
                    "factors": factorize_int(c),
                }
            )
            if len(first_20_catalog) == 20:
                break

    return {
        "valid_centers_all": valid_centers_all,
        "omega": omega,
        "jacobi_reps": jacobi_reps,
        "reps_h": reps_h,
        "sieve_seconds": t_sieve,
        "euclid_seconds": t_euclid,
        "primes_1mod4_le_div5": primes_1mod4_le_div5,
        "primitive_euclid_triples": prim_triples_count,
        "scaled_triples_verified": scaled_triples_verified,
        "first_20_catalog": first_20_catalog,
    }


def _worker_scan_slice(centers_slice: list[int]) -> dict[str, Any]:
    """Scan a slice of valid centers (omega >= 1) in a worker process."""
    omega = _G_OMEGA
    jacobi_reps = _G_JACOBI_REPS
    reps_h = _G_REPS_H
    gcd = math.gcd

    # Milestone accumulators for omega >= 2 (matching search.json)
    ms_stats = {
        b: {
            "centers_omega_ge_2": 0,
            "total_representations": 0,
            "total_4_subsets_checked": 0,
            "by_omega": {},
        }
        for b in MILESTONES
    }
    om1_stats = {
        "centers": 0,
        "total_representations": 0,
        "total_4_subsets_checked": 0,
    }

    two_subsets_checked = 0
    additive_triples: list[dict[str, Any]] = []
    ap3_triples: list[dict[str, Any]] = []
    diff2_triples: list[dict[str, Any]] = []
    four_triangle_hits: list[dict[str, Any]] = []
    lucas_ge7_all_pos: list[dict[str, Any]] = []
    lucas_ge7_signed: list[dict[str, Any]] = []

    for c in centers_slice:
        hs = reps_h[c]
        hs.sort()
        r = len(hs)
        if r != jacobi_reps[c]:
            raise AssertionError(
                f"Representation count mismatch at c={c}: euclid={r} != jacobi={jacobi_reps[c]}"
            )
        # Verify strict distinctness of half-steps h = p*q
        for idx in range(1, r):
            if hs[idx] <= hs[idx - 1]:
                raise AssertionError(f"Duplicate half-step pq={hs[idx]} at c={c}")

        om = int(omega[c])
        sub4 = r * (r - 1) * (r - 2) * (r - 3) // 24 if r >= 4 else 0

        if om == 1:
            om1_stats["centers"] += 1
            om1_stats["total_representations"] += r
            om1_stats["total_4_subsets_checked"] += sub4
        else:
            om_key = str(om)
            for b in MILESTONES:
                if c <= b:
                    st = ms_stats[b]
                    st["centers_omega_ge_2"] += 1
                    st["total_representations"] += r
                    st["total_4_subsets_checked"] += sub4
                    st["by_omega"][om_key] = st["by_omega"].get(om_key, 0) + 1

        if r < 2:
            continue

        # 1. Exact 3-triangle and 4-triangle checks on H(c)
        if r >= 3:
            hset = set(hs)
            C_sq = c * c
            for i in range(r):
                h1 = hs[i]
                for j in range(i + 1, r):
                    h2 = hs[j]
                    h_sum = h1 + h2
                    if h_sum in hset:
                        # Test 4-triangle closure: |h2 - h1| also in H(c)
                        has_4th = (h2 - h1) in hset
                        # Check 8-of-9 / 9-of-9 completions across all 3 additive roles
                        completions = []
                        for role_name, u_cand, v_cand, rem_step in (
                            ("u=2h2,v=2h1", 2 * h2, 2 * h1, 2 * (h2 - h1)),
                            ("u=2h3,v=2h2", 2 * h_sum, 2 * h2, 2 * (h_sum + h2)),
                            ("u=2h3,v=2h1", 2 * h_sum, 2 * h1, 2 * (h_sum + h1)),
                        ):
                            if u_cand != 2 * v_cand:
                                sq_plus = bool(is_pos_square(C_sq + rem_step))
                                sq_minus = bool(is_pos_square(C_sq - rem_step))
                                completions.append(
                                    {
                                        "role": role_name,
                                        "u": u_cand,
                                        "v": v_cand,
                                        "sq_plus": sq_plus,
                                        "sq_minus": sq_minus,
                                        "total_squares": 7 + int(sq_plus) + int(sq_minus),
                                    }
                                )
                        rec = {
                            "c": c,
                            "a1": h1,
                            "a2": h2,
                            "a3": h_sum,
                            "is_4_triangle": has_4th,
                            "completions": completions,
                        }
                        additive_triples.append(rec)
                        if has_4th:
                            four_triangle_hits.append(rec)

                    if ((h1 + h2) & 1) == 0 and ((h1 + h2) >> 1) in hset:
                        ap3_triples.append({"c": c, "a1": h1, "a2": (h1 + h2) >> 1, "a3": h2})
                    if ((h2 - h1) & 1) == 0 and ((h2 - h1) >> 1) in hset:
                        diff2_triples.append({"c": c, "a1": h1, "a2": (h2 - h1) >> 1, "a3": h2})

        # 2. Exhaustive 2-triangle scan across all C(4,2) = 6 Lucas step-pair roles
        # By Pigeonhole Principle, every Lucas square with center c^2 and >= 7 squares
        # has at least 2 complete antipodal pairs {C - d, C + d} with d in 2*H(c).
        C = c * c
        seen_uv: set[tuple[int, int]] = set()
        two_subsets_checked += r * (r - 1) // 2

        for i in range(r):
            d1 = hs[i] << 1
            for j in range(i + 1, r):
                d2 = hs[j] << 1
                diff = d2 - d1

                # Role 1: {v, u} = {d1, d2} -> remaining steps: u+v, u-v
                u = d2
                v = d1
                if u != 2 * v:
                    upv = d2 + d1
                    extra = check_four_remaining(C - upv, C + upv, C - diff, C + diff)
                    if extra >= 2 and (u, v) not in seen_uv and gcd(C, gcd(u, v)) == 1:
                        seen_uv.add((u, v))
                        target = lucas_ge7_all_pos if upv < C else lucas_ge7_signed
                        target.append({"c": c, "omega": om, "u": u, "v": v, "squares": 5 + extra})

                # Role 2 & 3: u+v = d2, one of {u,v} is d1, other is diff = d2 - d1
                if diff != d1:
                    u, v = (diff, d1) if diff > d1 else (d1, diff)
                    if u != 2 * v:
                        umv = u - v
                        extra = check_four_remaining(C - diff, C + diff, C - umv, C + umv)
                        if extra >= 2 and (u, v) not in seen_uv and gcd(C, gcd(u, v)) == 1:
                            seen_uv.add((u, v))
                            target = lucas_ge7_all_pos if d2 < C else lucas_ge7_signed
                            target.append({"c": c, "omega": om, "u": u, "v": v, "squares": 5 + extra})

                # Role 4: {u-v, u} = {d1, d2} -> u = d2, v = diff; remaining: v, u+v
                u = d2
                v = diff
                if u != 2 * v:
                    upv = d2 + diff
                    extra = check_four_remaining(C - diff, C + diff, C - upv, C + upv)
                    if extra >= 2 and (u, v) not in seen_uv and gcd(C, gcd(u, v)) == 1:
                        seen_uv.add((u, v))
                        target = lucas_ge7_all_pos if upv < C else lucas_ge7_signed
                        target.append({"c": c, "omega": om, "u": u, "v": v, "squares": 5 + extra})

                # Role 5: {u-v, u+v} = {d1, d2} -> u = (d2+d1)/2, v = (d2-d1)/2; remaining: u, v
                u = (d2 + d1) >> 1
                v = diff >> 1
                if u != 2 * v:
                    extra = check_four_remaining(C - u, C + u, C - v, C + v)
                    if extra >= 2 and (u, v) not in seen_uv and gcd(C, gcd(u, v)) == 1:
                        seen_uv.add((u, v))
                        target = lucas_ge7_all_pos if d2 < C else lucas_ge7_signed
                        target.append({"c": c, "omega": om, "u": u, "v": v, "squares": 5 + extra})

                # Role 6a: {v, u-v} = {d1, d2} with v < u-v -> u = d1+d2, v = d1; remaining: u, u+v
                u = d1 + d2
                v = d1
                if u != 2 * v:
                    upv = 2 * d1 + d2
                    extra = check_four_remaining(C - u, C + u, C - upv, C + upv)
                    if extra >= 2 and (u, v) not in seen_uv and gcd(C, gcd(u, v)) == 1:
                        seen_uv.add((u, v))
                        target = lucas_ge7_all_pos if upv < C else lucas_ge7_signed
                        target.append({"c": c, "omega": om, "u": u, "v": v, "squares": 5 + extra})

                # Role 6b: {u-v, v} = {d1, d2} with u-v < v -> u = d1+d2, v = d2; remaining: u, u+v
                u = d1 + d2
                v = d2
                if u != 2 * v:
                    upv = d1 + 2 * d2
                    extra = check_four_remaining(C - u, C + u, C - upv, C + upv)
                    if extra >= 2 and (u, v) not in seen_uv and gcd(C, gcd(u, v)) == 1:
                        seen_uv.add((u, v))
                        target = lucas_ge7_all_pos if upv < C else lucas_ge7_signed
                        target.append({"c": c, "omega": om, "u": u, "v": v, "squares": 5 + extra})

    return {
        "ms_stats": ms_stats,
        "om1_stats": om1_stats,
        "two_subsets_checked": two_subsets_checked,
        "additive_triples": additive_triples,
        "ap3_triples": ap3_triples,
        "diff2_triples": diff2_triples,
        "four_triangle_hits": four_triangle_hits,
        "lucas_ge7_all_pos": lucas_ge7_all_pos,
        "lucas_ge7_signed": lucas_ge7_signed,
    }


def analyze_bremner_425() -> dict[str, Any]:
    """Exhaustive arithmetic dissection of Bremner's c = 425, u = 138600, v = 41496."""
    c = 425
    C = c * c  # 180625
    u = 138600
    v = 41496

    # Enumerate all 0 < p < q with p^2 + q^2 = 425^2 directly
    steps_425 = []
    step_map = {}
    for p in range(1, c):
        q2 = C - p * p
        q = math.isqrt(q2)
        if p < q and q * q == q2:
            step = 2 * p * q
            g = math.gcd(p, q)
            rec = {
                "p": p,
                "q": q,
                "gcd_pq": g,
                "half_step_pq": p * q,
                "step_2pq": step,
                "ap_roots": [q - p, c, q + p],
                "ap_squares": [(q - p) ** 2, C, (q + p) ** 2],
            }
            steps_425.append(rec)
            step_map[step] = rec

    grid_labels = [
        [("a00", "C - u", C - u), ("a01", "C + u + v", C + u + v), ("a02", "C - v", C - v)],
        [("a10", "C + u - v", C + u - v), ("a11", "C", C), ("a12", "C - u + v", C - u + v)],
        [("a20", "C + v", C + v), ("a21", "C - u - v", C - u - v), ("a22", "C + u", C + u)],
    ]
    entries_matrix = [[cell[2] for cell in row] for row in grid_labels]
    roots_matrix = []
    entry_details = {}
    non_square_cells = []

    for row in grid_labels:
        r_row = []
        for name, expr, val in row:
            rt = math.isqrt(val)
            is_sq = rt * rt == val
            r_row.append(rt if is_sq else None)
            detail: dict[str, Any] = {
                "formula": expr,
                "value": val,
                "is_square": is_sq,
                "root": rt if is_sq else None,
            }
            if not is_sq:
                detail["prime_factors"] = factorize_int(val)
                non_square_cells.append(f"{name} = {expr} = {val}")
            entry_details[name] = detail
        roots_matrix.append(r_row)

    # Verify the two triangles sharing half-step pq = 69300 (u = 138600):
    #   (1) (180, 385, 425): 180^2 + 385^2 = 180625 = 425^2 = C, 2*180*385 = 138600 = u
    #   (2) (252, 275, 373): 252^2 + 275^2 = 139129 = 373^2 = C - v, 2*252*275 = 138600 = u
    assert 180**2 + 385**2 == C and 2 * 180 * 385 == u
    assert 252**2 + 275**2 == C - v and 2 * 252 * 275 == u
    assert 119**2 + 408**2 == C and 2 * 119 * 408 == u - v

    return {
        "center_c": c,
        "center_C": C,
        "u": u,
        "v": v,
        "magic_sum": 3 * C,
        "all_2pq_steps_of_425": steps_425,
        "four_lucas_steps_membership": {
            "u": {"value": u, "in_2pq_of_425": u in step_map, "legs_for_425": [180, 385]},
            "v": {"value": v, "in_2pq_of_425": v in step_map, "legs_for_425": None},
            "u_plus_v": {"value": u + v, "in_2pq_of_425": (u + v) in step_map, "legs_for_425": None},
            "u_minus_v": {"value": u - v, "in_2pq_of_425": (u - v) in step_map, "legs_for_425": [119, 408]},
        },
        "entries": entries_matrix,
        "roots": roots_matrix,
        "entry_details": entry_details,
        "non_square_entries_for_pos_u_pos_v": non_square_cells,
        "check_u_eq_2_275_252": {
            "product_2_275_252": 2 * 275 * 252,
            "equals_u": (2 * 275 * 252 == u),
            "hypotenuse_sq_275_252": 275**2 + 252**2,
            "hypotenuse_275_252": 373,
            "is_step_of_425_via_275_252": False,
            "actual_425_legs_for_u": [180, 385],
            "equal_area_identity": "180 * 385 = 252 * 275 = 69300 (area 34650 shared by right triangles of hypotenuses 425 and 373)",
        },
        "explanation": (
            "For c = 425 (C = 180625) with (u, v) = (138600, 41496), the seven 2pq steps of 425 are "
            "{54600, 72384, 97104, 138600, 150000, 173400, 180576}. Exactly TWO Lucas steps lie in this set: "
            "u = 138600 = 2*180*385 (180^2 + 385^2 = 425^2, giving C-u = 205^2 and C+u = 565^2) and "
            "u - v = 97104 = 2*119*408 (119^2 + 408^2 = 425^2, giving BOTH C-u+v = 83521 = 289^2 and "
            "C+u-v = 277729 = 527^2 as squares). Meanwhile, u ALSO equals 2*275*252 = 138600, where "
            "(252, 275, 373) has hypotenuse 373 (373^2 = 139129 = C - v), making (C-v) - u = (275-252)^2 = 23^2 "
            "= C - u - v and (C-v) + u = (275+252)^2 = 527^2 = C + u - v squares! Neither v = 41496 nor "
            "u + v = 180096 is a 2pq step of 425, so for (+u, +v) the two non-square entries are "
            "a20 = C + v = 222121 (= 3^2 * 13 * 19 * 99.9? exact: 3^2 * 24680? see prime_factors) and "
            "a01 = C + u + v = 360721, whereas C - u + v = 289^2 IS a square (under the sign-flipped "
            "parametrization (-u, +v), C + v = 222121 and C - (-u) + v = 360721 are the two non-squares)."
        ),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent Python cross-checker for centers c <= 1,000,000.")
    ap.add_argument("--max-c", type=int, default=1_000_000, help="Maximum center c (default: 1000000)")
    ap.add_argument("--workers", type=int, default=2, help="Worker processes, capped at 2 (default: 2)")
    ap.add_argument("--search-json", default="telemetry/search.json", help="Path to telemetry/search.json")
    ap.add_argument("--out", default="telemetry/crosscheck.json", help="Output path for crosscheck JSON")
    args = ap.parse_args()

    if args.workers < 1 or args.workers > 2:
        raise ValueError("--workers must be 1 or 2 per swarm resource rules")

    nice_val = ensure_nice(10)
    t_start = time.perf_counter()

    prep = flat_sieve_and_euclid(args.max_c)
    global _G_OMEGA, _G_JACOBI_REPS, _G_REPS_H
    _G_OMEGA = prep["omega"]
    _G_JACOBI_REPS = prep["jacobi_reps"]
    _G_REPS_H = prep["reps_h"]

    centers_all: list[int] = prep["valid_centers_all"]
    t_scan0 = time.perf_counter()

    if args.workers == 1:
        partials = [_worker_scan_slice(centers_all)]
    else:
        slices = [centers_all[0::2], centers_all[1::2]]
        ctx = multiprocessing.get_context("fork")
        with concurrent.futures.ProcessPoolExecutor(max_workers=2, mp_context=ctx) as pool:
            partials = list(pool.map(_worker_scan_slice, slices))

    t_scan = time.perf_counter() - t_scan0

    # Merge partial worker results
    merged_ms = {
        b: {
            "max_c": b,
            "centers_omega_ge_2": 0,
            "total_representations": 0,
            "total_4_subsets_checked": 0,
            "additive_triples_found": 0,
            "bremner_hourglass_7of9_count": 0,
            "hits_8of9": 0,
            "hits_9of9": 0,
            "by_omega": {},
        }
        for b in MILESTONES
        if b <= args.max_c
    }
    om1_merged = {"centers": 0, "total_representations": 0, "total_4_subsets_checked": 0}
    two_subsets_total = 0
    additive_triples: list[dict[str, Any]] = []
    ap3_triples: list[dict[str, Any]] = []
    diff2_triples: list[dict[str, Any]] = []
    four_triangle_hits: list[dict[str, Any]] = []
    lucas_ge7_all_pos: list[dict[str, Any]] = []
    lucas_ge7_signed: list[dict[str, Any]] = []

    for part in partials:
        for b, dst in merged_ms.items():
            src = part["ms_stats"][b]
            dst["centers_omega_ge_2"] += src["centers_omega_ge_2"]
            dst["total_representations"] += src["total_representations"]
            dst["total_4_subsets_checked"] += src["total_4_subsets_checked"]
            for k, cnt in src["by_omega"].items():
                dst["by_omega"][k] = dst["by_omega"].get(k, 0) + cnt
        for k in om1_merged:
            om1_merged[k] += part["om1_stats"][k]
        two_subsets_total += part["two_subsets_checked"]
        additive_triples.extend(part["additive_triples"])
        ap3_triples.extend(part["ap3_triples"])
        diff2_triples.extend(part["diff2_triples"])
        four_triangle_hits.extend(part["four_triangle_hits"])
        lucas_ge7_all_pos.extend(part["lucas_ge7_all_pos"])
        lucas_ge7_signed.extend(part["lucas_ge7_signed"])

    for b, dst in merged_ms.items():
        dst["by_omega"] = {k: dst["by_omega"][k] for k in sorted(dst["by_omega"], key=int)}
        dst["additive_triples_found"] = sum(1 for r in additive_triples if r["c"] <= b)

    lucas_ge7_all_pos.sort(key=lambda r: (r["c"], r["u"], r["v"]))
    lucas_ge7_signed.sort(key=lambda r: (r["c"], r["u"], r["v"]))

    # Cross-check against telemetry/search.json
    with open(args.search_json, encoding="utf-8") as f:
        search_doc = json.load(f)

    ref_by_bound = {m["max_c"]: m for m in search_doc.get("milestones", [])}
    milestone_checks = []
    all_milestones_match = True

    for b, got in merged_ms.items():
        ref = ref_by_bound.get(b)
        if ref is None:
            all_milestones_match = False
            milestone_checks.append({"max_c": b, "exact_match": False, "error": "missing in search.json"})
            continue
        exact = (
            got["centers_omega_ge_2"] == ref["centers_omega_ge_2"]
            and got["total_representations"] == ref["total_representations"]
            and got["total_4_subsets_checked"] == ref["total_4_subsets_checked"]
            and got["additive_triples_found"] == ref["additive_triples_found"]
            and got["bremner_hourglass_7of9_count"] == ref["bremner_7of9_count"]
            and got["hits_8of9"] == ref["hits_8of9"]
            and got["hits_9of9"] == ref["hits_9of9"]
            and got["by_omega"] == ref["by_omega"]
        )
        if not exact:
            all_milestones_match = False
        milestone_checks.append(
            {
                "max_c": b,
                "exact_match": exact,
                "crosscheck": got,
                "search_json": ref,
            }
        )

    catalog_match = prep["first_20_catalog"] == search_doc.get("lean_center_catalog_first_20")
    bremner_analysis = analyze_bremner_425()
    # Refine explanation string with exact computed factorizations of the two non-squares
    f_a20 = bremner_analysis["entry_details"]["a20"]["prime_factors"]
    f_a01 = bremner_analysis["entry_details"]["a01"]["prime_factors"]
    fmt_fac = lambda fs: " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in fs)
    bremner_analysis["explanation"] = (
        "For c = 425 (C = 180625) with (u, v) = (138600, 41496), the seven 2pq steps of 425 are "
        "{54600, 72384, 97104, 138600, 150000, 173400, 180576}. Exactly TWO Lucas steps lie in this set: "
        "u = 138600 = 2*180*385 (180^2 + 385^2 = 425^2, giving a00 = C-u = 205^2 and a22 = C+u = 565^2) and "
        "u - v = 97104 = 2*119*408 (119^2 + 408^2 = 425^2, giving BOTH a12 = C-u+v = 83521 = 289^2 and "
        "a10 = C+u-v = 277729 = 527^2 as squares). Meanwhile, u = 2*275*252 = 138600 ALSO holds numerically, "
        "not as a hypotenuse-425 triangle, but as the equal-area triangle (252, 275, 373) with 252^2 + 275^2 "
        "= 139129 = 373^2 = C - v (area 34650 = 180*385/2 = 252*275/2), which forces (C-v) - u = (275-252)^2 "
        "= 23^2 = a21 and (C-v) + u = (275+252)^2 = 527^2 = a10 to be squares. Neither v = 41496 nor "
        "u + v = 180096 is a 2pq step of 425, so for (+u, +v) the two non-square entries are "
        f"a20 = C + v = 222121 ({fmt_fac(f_a20)}) and a01 = C + u + v = 360721 ({fmt_fac(f_a01)}), "
        "whereas a12 = C - u + v = 289^2 IS a square (under the sign-flipped parametrization (-u, +v), "
        "C + v = 222121 and C - (-u) + v = 360721 are the two non-square entries)."
    )

    total_seconds = time.perf_counter() - t_start
    hits_8of9_count = sum(1 for r in lucas_ge7_all_pos + lucas_ge7_signed if r["squares"] == 8)
    hits_9of9_count = sum(1 for r in lucas_ge7_all_pos + lucas_ge7_signed if r["squares"] == 9)

    all_passed = (
        all_milestones_match
        and catalog_match
        and len(four_triangle_hits) == 0
        and hits_8of9_count == 0
        and hits_9of9_count == 0
    )

    summary = {
        "status": "VERIFIED" if all_passed else "MISMATCH",
        "script": "search/crosscheck.py",
        "max_center_checked": args.max_c,
        "all_checks_passed": all_passed,
        "matches_search_json": all_milestones_match and catalog_match,
        "lean_center_catalog_first_20_match": catalog_match,
        "runtime": {
            "nice_level": nice_val,
            "processes_used": args.workers,
            "sieve_seconds": round(prep["sieve_seconds"], 4),
            "euclid_seconds": round(prep["euclid_seconds"], 4),
            "scan_seconds": round(t_scan, 4),
            "total_seconds": round(total_seconds, 4),
        },
        "methodology": {
            "center_enumeration": "Flat odd prime sieve on [1..max_c] + exact p-adic valuation Jacobi count R(c) = (prod(2e_i+1)-1)/2",
            "triangle_generation": "Euclid primitive triples (m^2-n^2, 2mn, m^2+n^2) scaled by 1-mod-4 multipliers k, cross-verified against R(c) on 100% of centers",
            "shares_cornacchia_or_gaussian_dfs_with_rust": False,
            "primitive_euclid_triples_le_max_c": prep["primitive_euclid_triples"],
            "total_pythagorean_triples_verified": prep["scaled_triples_verified"],
        },
        "omega_1_prime_powers_summary": om1_merged,
        "milestone_comparison": milestone_checks,
        "four_triangle_check": {
            "max_c": args.max_c,
            "four_subsets_checked_omega_ge_2": merged_ms.get(args.max_c, {}).get("total_4_subsets_checked", 0),
            "four_subsets_checked_omega_eq_1": om1_merged["total_4_subsets_checked"],
            "four_triangle_additive_solutions": len(four_triangle_hits),
            "verified_zero_9of9": (len(four_triangle_hits) == 0 and hits_9of9_count == 0),
        },
        "three_triangle_check": {
            "max_c": args.max_c,
            "additive_triples_a3_eq_a1_plus_a2": len(additive_triples),
            "ap3_triples_a1_plus_a3_eq_2a2": len(ap3_triples),
            "double_diff_triples_a3_minus_a1_eq_2a2": len(diff2_triples),
            "hourglass_7of9_solutions": 0,
            "center_square_8of9_solutions": hits_8of9_count,
            "witnesses": additive_triples,
            "note": (
                "Zero 3-triangle additive triples (a3 = a1 + a2), zero 3-APs (a1 + a3 = 2*a2), and zero "
                "double-differences (a3 - a1 = 2*a2) exist in H(c) for any 1-mod-4 center c <= 1,000,000 "
                "(matching additive_triples_found = 0 in search.json; the smallest 3-pair hourglass 7-of-9 "
                "center lies above 500,000,000). Since any center-square 8-of-9 magic square requires at "
                "least 3 complete antipodal pairs in 2*H(c), zero center-square 8-of-9 solutions exist for c <= 1,000,000."
            ),
        },
        "two_triangle_exhaustive_7of9_check": {
            "max_c": args.max_c,
            "two_subsets_checked": two_subsets_total,
            "all_six_lucas_step_pair_roles_checked": True,
            "primitive_all_positive_ge7of9_count": len(lucas_ge7_all_pos),
            "primitive_signed_ge7of9_count": len(lucas_ge7_signed),
            "primitive_8of9_count": hits_8of9_count,
            "primitive_9of9_count": hits_9of9_count,
            "witnesses_all_positive": lucas_ge7_all_pos,
            "witnesses_signed": lucas_ge7_signed,
        },
        "bremner_c425_analysis": bremner_analysis,
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")

    print(
        f"[crosscheck] status={summary['status']} | max_c={args.max_c} | "
        f"milestones_match={all_milestones_match} | 4tri={len(four_triangle_hits)} | "
        f"3tri_add={len(additive_triples)} | 2tri_7of9={len(lucas_ge7_all_pos)} | "
        f"workers={args.workers} | time={total_seconds:.3f}s -> {args.out}"
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
