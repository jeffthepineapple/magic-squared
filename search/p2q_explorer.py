#!/usr/bin/env python3
"""Fast analyzer for the minimal algebraically open two-prime family c = p^2 * q.

Wave-4 Division 7 (`w4d78-3`) — Targets centers `c = p^2 * q <= 100,000,000` where
`p != q` are primes congruent to `1 (mod 4)` (`325, 425, 725, 845, ...`):

  1. Enumerates every `c = p^2 * q <= 10^8` and verifies the Wave-4 structural law:
       2 primitives (gcd = 1)
     + 2 p-multiples (gcd = p)
     + 1 p^2-multiple (gcd = p^2)
     + 1 q-multiple (gcd = q)
     + 1 pq-multiple (gcd = p * q)
     = 7 pairwise-distinct Pythagorean triangles with hypotenuse `c`
     (and independently cross-checks against a flat Euclid triple sieve for `c <= 100,000`).
  2. Computes exact minimum additive-gap discrepancies
       min |a_3 + a_4 - 2*a_1| / (2*a_1)   and   min ||a_3 - a_4| - 2*a_2|
     (plus normalized diff-gap and joint simultaneous closure discrepancy) across all
     valid Wave-4 4-subsets (`2` prim + `1` `p`-mult + `1` `q`-mult, `2` per center),
     under both arbitrary 4-subset role permutations and Gaussian role-locked assignments.
  3. Exhaustively searches all `C(7, 2) = 21` 2-triangle pairs across all `C(4, 2) = 6`
     Lucas step-pair roles on `c = p^2 * q <= 10^7` (and extended all the way to `10^8`
     within budget) for any new primitive `>= 7`-of-9 magic squares beyond Bremner's `c = 425`.

Runs under `nice -n 10` on at most 2 processes (`< 20s` total wall time).
"""

from __future__ import annotations

import argparse
import bisect
import concurrent.futures
import json
import math
import multiprocessing
import os
import sys
import time
from typing import Any

MILESTONES = (1_000, 10_000, 100_000, 1_000_000, 10_000_000, 100_000_000)
MASK64 = 0x0202021202030213  # Quadratic residue bitmask mod 64

# Read-only globals shared with forked workers via COW
_G_PRIMES: list[int] = []
_G_LEGS_A: list[int] = []
_G_LEGS_B: list[int] = []
_G_MAX_C_7OF9: int = 100_000_000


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


def reduced_fraction_str(num: int, den: int) -> str:
    """Format exact reduced fraction `num/den`."""
    g = math.gcd(num, den)
    return f"{num // g}/{den // g}"


def sieve_split_primes_with_legs(max_q: int) -> dict[str, Any]:
    """Sieve all primes r == 1 (mod 4) up to max_q and find unique legs a < b with a^2 + b^2 = r^2."""
    t0 = time.perf_counter()
    sieve = bytearray(b"\x01") * (max_q + 1)
    if max_q >= 0:
        sieve[0] = 0
    if max_q >= 1:
        sieve[1] = 0
    if max_q >= 4:
        sieve[4 : max_q + 1 : 2] = bytes((max_q - 4) // 2 + 1)
    for r in range(3, math.isqrt(max_q) + 1, 2):
        if sieve[r]:
            sieve[r * r : max_q + 1 : 2 * r] = bytes((max_q - r * r) // (2 * r) + 1)

    prime_legs: dict[int, tuple[int, int]] = {}
    lim_y = math.isqrt(max_q)
    for y in range(2, lim_y + 1):
        y2 = y * y
        x_start = 1 if (y & 1) == 0 else 2
        max_x = min(y - 1, math.isqrt(max_q - y2))
        for x in range(x_start, max_x + 1, 2):
            n = y2 + x * x
            if sieve[n]:
                a = y2 - x * x
                b = 2 * x * y
                prime_legs[n] = (a, b) if a < b else (b, a)

    primes = [p for p in range(5, max_q + 1, 4) if sieve[p]]
    if len(primes) != len(prime_legs):
        raise AssertionError(
            f"Split-prime Fermat count mismatch up to {max_q}: primes={len(primes)}, legs={len(prime_legs)}"
        )

    legs_a = [0] * len(primes)
    legs_b = [0] * len(primes)
    gcd = math.gcd
    for idx, p in enumerate(primes):
        a, b = prime_legs[p]
        if not (0 < a < b and a * a + b * b == p * p and gcd(a, b) == 1):
            raise AssertionError(f"Invalid prime triangle for p={p}: ({a}, {b})")
        legs_a[idx] = a
        legs_b[idx] = b

    return {
        "primes": primes,
        "legs_a": legs_a,
        "legs_b": legs_b,
        "sieve_seconds": time.perf_counter() - t0,
    }


def independent_euclid_crosscheck(
    max_check_c: int, primes: list[int], legs_a: list[int], legs_b: list[int]
) -> dict[str, Any]:
    """Independently generate all Euclid triples up to max_check_c and cross-check every c = p^2 * q."""
    t0 = time.perf_counter()
    gcd = math.gcd

    # Enumerate all c = p^2 * q <= max_check_c
    target_set: dict[int, tuple[int, int]] = {}
    max_p = math.isqrt(max_check_c // 5)
    for ip, p in enumerate(primes):
        if p > max_p:
            break
        p2 = p * p
        q_end = bisect.bisect_right(primes, max_check_c // p2)
        for iq in range(q_end):
            if iq == ip:
                continue
            q = primes[iq]
            target_set[p2 * q] = (p, q)

    # Generate all primitive Euclid triples (m^2 - n^2, 2mn, m^2 + n^2) with hyp <= max_check_c
    euclid_areas: dict[int, list[tuple[int, int, int]]] = {c: [] for c in target_set}
    lim_m = math.isqrt(max_check_c)
    for m in range(2, lim_m + 1):
        m2 = m * m
        n_start = 1 if (m & 1) == 0 else 2
        max_n = min(m - 1, math.isqrt(max_check_c - m2))
        for n in range(n_start, max_n + 1, 2):
            if gcd(m, n) != 1:
                continue
            h0 = m2 + n * n
            a0 = m2 - n * n
            b0 = 2 * m * n
            if a0 > b0:
                a0, b0 = b0, a0
            for mult in range(1, max_check_c // h0 + 1):
                c = h0 * mult
                if c in euclid_areas:
                    euclid_areas[c].append((mult * a0, mult * b0, mult))

    prime_idx = {p: i for i, p in enumerate(primes)}
    verified = 0
    for c, (p, q) in sorted(target_set.items()):
        triples = sorted(euclid_areas[c], key=lambda t: t[0] * t[1])
        if len(triples) != 7:
            raise AssertionError(f"Euclid triple count {len(triples)} != 7 at c={c} ({p}^2*{q})")
        ip = prime_idx[p]
        iq = prime_idx[q]
        a1, b1 = legs_a[ip], legs_b[ip]
        a2, b2 = legs_a[iq], legs_b[iq]
        u1 = abs(a1 * a1 - b1 * b1)
        v1 = 2 * a1 * b1
        u1_lo, u1_hi = (v1, u1) if u1 > v1 else (u1, v1)
        alg_areas = sorted((
            abs(u1_lo * a2 - u1_hi * b2) * (u1_lo * b2 + u1_hi * a2),
            (u1_lo * a2 + u1_hi * b2) * abs(u1_lo * b2 - u1_hi * a2),
            p * abs(a1 * a2 - b1 * b2) * p * (a1 * b2 + b1 * a2),
            p * (a1 * a2 + b1 * b2) * p * abs(a1 * b2 - b1 * a2),
            (p * p * a2) * (p * p * b2),
            (q * u1_lo) * (q * u1_hi),
            (p * q * a1) * (p * q * b1),
        ))
        euc_areas = [t[0] * t[1] for t in triples]
        if alg_areas != euc_areas:
            raise AssertionError(f"Algebraic vs Euclid mismatch at c={c}: {alg_areas} != {euc_areas}")
        gcds = sorted(t[2] for t in triples)
        expected_gcds = sorted((1, 1, p, p, p * p, q, p * q))
        if gcds != expected_gcds:
            raise AssertionError(f"Euclid gcd profile mismatch at c={c}: {gcds} != {expected_gcds}")
        verified += 1

    return {
        "max_c_euclid_checked": max_check_c,
        "centers_euclid_verified": verified,
        "exact_match_100_percent": True,
        "seconds": round(time.perf_counter() - t0, 4),
    }


def _keep_top_k(heap_list: list[tuple[float, dict[str, Any]]], val: float, rec: dict[str, Any], k: int = 5) -> None:
    """Maintain up to k smallest records sorted by `val`."""
    if len(heap_list) < k or val < heap_list[-1][0]:
        heap_list.append((val, rec))
        heap_list.sort(key=lambda item: (item[0], item[1]["c"]))
        if len(heap_list) > k:
            del heap_list[k:]


def _worker_scan(task_list: list[tuple[int, int, int]]) -> dict[str, Any]:
    """Scan assigned `(ip, iq_lo, iq_hi)` slices of `c = p^2 * q`."""
    primes = _G_PRIMES
    legs_a = _G_LEGS_A
    legs_b = _G_LEGS_B
    max_c_7of9 = _G_MAX_C_7OF9
    gcd = math.gcd

    ms_counts = {
        b: {"centers": 0, "p_lt_q": 0, "p_gt_q": 0, "valid_4_subsets": 0}
        for b in MILESTONES
    }
    structural_verified = 0
    additive_triples_h7: list[dict[str, Any]] = []
    ap3_triples_h7: list[dict[str, Any]] = []
    diff2_triples_h7: list[dict[str, Any]] = []

    # Top-5 trackers for (2) across all 12 permutations of valid 4-subsets {2 prim + 1 p-mult + 1 q-mult}
    top_norm_gap1_perm: list[tuple[float, dict[str, Any]]] = []
    top_abs_gap2_perm: list[tuple[float, dict[str, Any]]] = []
    top_norm_gap2_perm: list[tuple[float, dict[str, Any]]] = []
    top_joint_norm_perm: list[tuple[float, dict[str, Any]]] = []

    # Top-5 trackers for Gaussian role-locked assignments ({a3, a4} = 2 prims, {a1, a2} = {p-mult, q-mult})
    top_norm_gap1_gauss_pq: list[tuple[float, dict[str, Any]]] = []  # fixed a1 = p-mult, a2 = q-mult
    top_abs_gap2_gauss_pq: list[tuple[float, dict[str, Any]]] = []
    top_norm_gap1_gauss_sym: list[tuple[float, dict[str, Any]]] = []  # {a1, a2} = {p-mult, q-mult}
    top_abs_gap2_gauss_sym: list[tuple[float, dict[str, Any]]] = []
    top_joint_norm_gauss_sym: list[tuple[float, dict[str, Any]]] = []

    # Trackers for (3): 2-triangle pairs -> primitive >=7-of-9 Lucas magic squares
    pairs_checked_1e7 = 0
    pairs_checked_max = 0
    ge7_pos_1e7: list[dict[str, Any]] = []
    ge7_signed_1e7: list[dict[str, Any]] = []
    ge7_pos_gt_1e7: list[dict[str, Any]] = []
    ge7_signed_gt_1e7: list[dict[str, Any]] = []

    perm_indices = (
        (2, 3, 1, 0),
        (2, 3, 0, 1),
        (1, 3, 2, 0),
        (1, 3, 0, 2),
        (0, 3, 2, 1),
        (0, 3, 1, 2),
        (1, 2, 3, 0),
        (1, 2, 0, 3),
        (0, 2, 3, 1),
        (0, 2, 1, 3),
        (0, 1, 3, 2),
        (0, 1, 2, 3),
    )

    for ip, iq_lo, iq_hi in task_list:
        p = primes[ip]
        p2 = p * p
        a1_p = legs_a[ip]
        b1_p = legs_b[ip]
        u1 = abs(a1_p * a1_p - b1_p * b1_p)
        v1 = 2 * a1_p * b1_p
        u1_lo, u1_hi = (v1, u1) if u1 > v1 else (u1, v1)

        for iq in range(iq_lo, iq_hi):
            if iq == ip:
                continue
            q = primes[iq]
            c = p2 * q
            c2 = c * c
            a2_q = legs_a[iq]
            b2_q = legs_b[iq]

            for b in MILESTONES:
                if c <= b:
                    st = ms_counts[b]
                    st["centers"] += 1
                    if p < q:
                        st["p_lt_q"] += 1
                    else:
                        st["p_gt_q"] += 1
                    st["valid_4_subsets"] += 2

            # (1) Construct all 7 Pythagorean pairs (A, B) with 0 < A < B and A^2 + B^2 = c^2
            r1a = abs(u1_lo * a2_q - u1_hi * b2_q)
            r1b = u1_lo * b2_q + u1_hi * a2_q
            if r1a > r1b:
                r1a, r1b = r1b, r1a
            r2a = u1_lo * a2_q + u1_hi * b2_q
            r2b = abs(u1_lo * b2_q - u1_hi * a2_q)
            if r2a > r2b:
                r2a, r2b = r2b, r2a

            pm1a = p * abs(a1_p * a2_q - b1_p * b2_q)
            pm1b = p * (a1_p * b2_q + b1_p * a2_q)
            if pm1a > pm1b:
                pm1a, pm1b = pm1b, pm1a
            pm2a = p * (a1_p * a2_q + b1_p * b2_q)
            pm2b = p * abs(a1_p * b2_q - b1_p * a2_q)
            if pm2a > pm2b:
                pm2a, pm2b = pm2b, pm2a

            p2ma = p2 * a2_q
            p2mb = p2 * b2_q
            qma = q * u1_lo
            qmb = q * u1_hi
            pq = p * q
            pqma = pq * a1_p
            pqmb = pq * b1_p

            # Assert exact Wave-4 structural law on 100% of centers c <= 10^8
            if not (
                r1a > 0 and r1a * r1a + r1b * r1b == c2 and gcd(r1a, r1b) == 1
                and r2a > 0 and r2a * r2a + r2b * r2b == c2 and gcd(r2a, r2b) == 1
                and pm1a > 0 and pm1a * pm1a + pm1b * pm1b == c2 and gcd(pm1a, pm1b) == p
                and pm2a > 0 and pm2a * pm2a + pm2b * pm2b == c2 and gcd(pm2a, pm2b) == p
                and p2ma * p2ma + p2mb * p2mb == c2 and gcd(p2ma, p2mb) == p2
                and qma * qma + qmb * qmb == c2 and gcd(qma, qmb) == q
                and pqma * pqma + pqmb * pqmb == c2 and gcd(pqma, pqmb) == pq
            ):
                raise AssertionError(f"Structural law violation at c={c} (p={p}, q={q})")

            h_prim1 = r1a * r1b
            h_prim2 = r2a * r2b
            h_pm1 = pm1a * pm1b
            h_pm2 = pm2a * pm2b
            h_p2m = p2ma * p2mb
            h_qm = qma * qmb
            h_pqm = pqma * pqmb

            hs = sorted((h_prim1, h_prim2, h_pm1, h_pm2, h_p2m, h_qm, h_pqm))
            if (
                hs[0] == hs[1] or hs[1] == hs[2] or hs[2] == hs[3]
                or hs[3] == hs[4] or hs[4] == hs[5] or hs[5] == hs[6]
            ):
                raise AssertionError(f"Duplicate half-step area at c={c}: {hs}")
            structural_verified += 1

            # Check all 3-triangle relations on full 7-element H(c)
            hset = set(hs)
            for i in range(7):
                hi = hs[i]
                for j in range(i + 1, 7):
                    hj = hs[j]
                    if hi + hj in hset:
                        additive_triples_h7.append({"c": c, "p": p, "q": q, "a1": hi, "a2": hj, "a3": hi + hj})
                    if ((hi + hj) & 1) == 0 and ((hi + hj) >> 1) in hset:
                        ap3_triples_h7.append({"c": c, "p": p, "q": q, "a3": hj, "a4": hi, "a1": (hi + hj) >> 1})
                    if ((hj - hi) & 1) == 0 and ((hj - hi) >> 1) in hset:
                        diff2_triples_h7.append({"c": c, "p": p, "q": q, "a3": hj, "a4": hi, "a2": (hj - hi) >> 1})

            # (2) Discrepancy analysis across both valid 4-subsets {prim1, prim2, p_mult_k, q_mult}
            pr_hi, pr_lo = (h_prim1, h_prim2) if h_prim1 > h_prim2 else (h_prim2, h_prim1)
            pr_sum = pr_hi + pr_lo
            pr_diff = pr_hi - pr_lo

            for pm_idx, h_pm in enumerate((h_pm1, h_pm2)):
                # Gaussian role-locked: {a3, a4} = {pr_hi, pr_lo}
                d1_pq = abs(pr_sum - 2 * h_pm)
                ng1_pq = d1_pq / (2 * h_pm)
                d2_pq = abs(pr_diff - 2 * h_qm)
                if len(top_norm_gap1_gauss_pq) < 5 or ng1_pq < top_norm_gap1_gauss_pq[-1][0]:
                    _keep_top_k(
                        top_norm_gap1_gauss_pq,
                        ng1_pq,
                        {
                            "c": c, "p": p, "q": q, "p_mult_index": pm_idx,
                            "a1": h_pm, "a2": h_qm, "a3": pr_hi, "a4": pr_lo,
                            "abs_add_gap_half_step": d1_pq,
                            "norm_add_gap": ng1_pq,
                            "abs_diff_gap_half_step": d2_pq,
                        },
                    )
                if len(top_abs_gap2_gauss_pq) < 5 or d2_pq < top_abs_gap2_gauss_pq[-1][0]:
                    _keep_top_k(
                        top_abs_gap2_gauss_pq,
                        float(d2_pq),
                        {
                            "c": c, "p": p, "q": q, "p_mult_index": pm_idx,
                            "a1": h_pm, "a2": h_qm, "a3": pr_hi, "a4": pr_lo,
                            "abs_diff_gap_half_step": d2_pq,
                            "abs_diff_gap_full_step_2pq": 2 * d2_pq,
                            "norm_diff_gap": d2_pq / (2 * h_qm),
                            "norm_add_gap": ng1_pq,
                        },
                    )

                for a1_g, a2_g, gtag in ((h_pm, h_qm, "a1=p_mult,a2=q_mult"), (h_qm, h_pm, "a1=q_mult,a2=p_mult")):
                    dg1 = abs(pr_sum - 2 * a1_g)
                    ng1 = dg1 / (2 * a1_g)
                    dg2 = abs(pr_diff - 2 * a2_g)
                    ng2 = dg2 / (2 * a2_g)
                    jn = ng1 if ng1 > ng2 else ng2
                    if len(top_norm_gap1_gauss_sym) < 5 or ng1 < top_norm_gap1_gauss_sym[-1][0]:
                        _keep_top_k(
                            top_norm_gap1_gauss_sym,
                            ng1,
                            {
                                "c": c, "p": p, "q": q, "role": gtag, "p_mult_index": pm_idx,
                                "a1": a1_g, "a2": a2_g, "a3": pr_hi, "a4": pr_lo,
                                "abs_add_gap_half_step": dg1,
                                "norm_add_gap": ng1,
                                "abs_diff_gap_half_step": dg2,
                                "norm_diff_gap": ng2,
                            },
                        )
                    if len(top_abs_gap2_gauss_sym) < 5 or dg2 < top_abs_gap2_gauss_sym[-1][0]:
                        _keep_top_k(
                            top_abs_gap2_gauss_sym,
                            float(dg2),
                            {
                                "c": c, "p": p, "q": q, "role": gtag, "p_mult_index": pm_idx,
                                "a1": a1_g, "a2": a2_g, "a3": pr_hi, "a4": pr_lo,
                                "abs_diff_gap_half_step": dg2,
                                "abs_diff_gap_full_step_2pq": 2 * dg2,
                                "norm_diff_gap": ng2,
                                "norm_add_gap": ng1,
                            },
                        )
                    if len(top_joint_norm_gauss_sym) < 5 or jn < top_joint_norm_gauss_sym[-1][0]:
                        _keep_top_k(
                            top_joint_norm_gauss_sym,
                            jn,
                            {
                                "c": c, "p": p, "q": q, "role": gtag, "p_mult_index": pm_idx,
                                "a1": a1_g, "a2": a2_g, "a3": pr_hi, "a4": pr_lo,
                                "joint_max_norm_gap": jn,
                                "norm_add_gap": ng1,
                                "norm_diff_gap": ng2,
                            },
                        )

                # All 12 permutations of (a1, a2, {a3, a4}) across sorted S4 = [s0, s1, s2, s3]
                s4 = sorted((pr_lo, pr_hi, h_pm, h_qm))
                for idx3, idx4, idx1, idx2 in perm_indices:
                    a3 = s4[idx4]
                    a4 = s4[idx3]
                    a1 = s4[idx1]
                    a2 = s4[idx2]
                    d_ap = abs(a3 + a4 - 2 * a1)
                    d_df = abs((a3 - a4) - 2 * a2)
                    ng1 = d_ap / (2 * a1)
                    ng2 = d_df / (2 * a2)
                    jn = ng1 if ng1 > ng2 else ng2

                    if len(top_norm_gap1_perm) < 5 or ng1 < top_norm_gap1_perm[-1][0]:
                        _keep_top_k(
                            top_norm_gap1_perm,
                            ng1,
                            {
                                "c": c, "p": p, "q": q, "p_mult_index": pm_idx,
                                "a1": a1, "a2": a2, "a3": a3, "a4": a4,
                                "abs_add_gap_half_step": d_ap,
                                "abs_add_gap_full_step_2pq": 2 * d_ap,
                                "norm_add_gap": ng1,
                                "abs_diff_gap_half_step": d_df,
                                "norm_diff_gap": ng2,
                            },
                        )
                    if len(top_abs_gap2_perm) < 5 or d_df < top_abs_gap2_perm[-1][0]:
                        _keep_top_k(
                            top_abs_gap2_perm,
                            float(d_df),
                            {
                                "c": c, "p": p, "q": q, "p_mult_index": pm_idx,
                                "a1": a1, "a2": a2, "a3": a3, "a4": a4,
                                "abs_diff_gap_half_step": d_df,
                                "abs_diff_gap_full_step_2pq": 2 * d_df,
                                "norm_diff_gap": ng2,
                                "abs_add_gap_half_step": d_ap,
                                "norm_add_gap": ng1,
                            },
                        )
                    if len(top_norm_gap2_perm) < 5 or ng2 < top_norm_gap2_perm[-1][0]:
                        _keep_top_k(
                            top_norm_gap2_perm,
                            ng2,
                            {
                                "c": c, "p": p, "q": q, "p_mult_index": pm_idx,
                                "a1": a1, "a2": a2, "a3": a3, "a4": a4,
                                "abs_diff_gap_half_step": d_df,
                                "norm_diff_gap": ng2,
                                "norm_add_gap": ng1,
                            },
                        )
                    if len(top_joint_norm_perm) < 5 or jn < top_joint_norm_perm[-1][0]:
                        _keep_top_k(
                            top_joint_norm_perm,
                            jn,
                            {
                                "c": c, "p": p, "q": q, "p_mult_index": pm_idx,
                                "a1": a1, "a2": a2, "a3": a3, "a4": a4,
                                "joint_max_norm_gap": jn,
                                "norm_add_gap": ng1,
                                "norm_diff_gap": ng2,
                                "abs_add_gap_half_step": d_ap,
                                "abs_diff_gap_half_step": d_df,
                            },
                        )

            # (3) Exhaustive 2-triangle 7-of-9 scan across all C(4, 2) = 6 Lucas step-pair roles
            if c <= max_c_7of9:
                pairs_checked_max += 21
                in_1e7 = c <= 10_000_000
                if in_1e7:
                    pairs_checked_1e7 += 21
                C = c2
                seen_uv: set[tuple[int, int]] = set()
                pos_out = ge7_pos_1e7 if in_1e7 else ge7_pos_gt_1e7
                sig_out = ge7_signed_1e7 if in_1e7 else ge7_signed_gt_1e7

                for i in range(7):
                    d1 = hs[i] << 1
                    for j in range(i + 1, 7):
                        d2 = hs[j] << 1
                        diff = d2 - d1

                        # Role 1: {v, u} = {d1, d2}
                        u, v = d2, d1
                        if u != 2 * v:
                            upv = d2 + d1
                            extra = check_four_remaining(C - upv, C + upv, C - diff, C + diff)
                            if extra >= 2 and (u, v) not in seen_uv and gcd(c, gcd(u, v)) == 1:
                                seen_uv.add((u, v))
                                (pos_out if upv < C else sig_out).append(
                                    {"c": c, "p": p, "q": q, "u": u, "v": v, "squares": 5 + extra}
                                )

                        # Role 2 & 3: u + v = d2, {u, v} = {d1, d2 - d1}
                        if diff != d1:
                            u, v = (diff, d1) if diff > d1 else (d1, diff)
                            if u != 2 * v:
                                umv = u - v
                                extra = check_four_remaining(C - diff, C + diff, C - umv, C + umv)
                                if extra >= 2 and (u, v) not in seen_uv and gcd(c, gcd(u, v)) == 1:
                                    seen_uv.add((u, v))
                                    (pos_out if d2 < C else sig_out).append(
                                        {"c": c, "p": p, "q": q, "u": u, "v": v, "squares": 5 + extra}
                                    )

                        # Role 4: {u - v, u} = {d1, d2}
                        u, v = d2, diff
                        if u != 2 * v:
                            upv = d2 + diff
                            extra = check_four_remaining(C - diff, C + diff, C - upv, C + upv)
                            if extra >= 2 and (u, v) not in seen_uv and gcd(c, gcd(u, v)) == 1:
                                seen_uv.add((u, v))
                                (pos_out if upv < C else sig_out).append(
                                    {"c": c, "p": p, "q": q, "u": u, "v": v, "squares": 5 + extra}
                                )

                        # Role 5: {u - v, u + v} = {d1, d2}
                        u, v = (d2 + d1) >> 1, diff >> 1
                        if u != 2 * v:
                            extra = check_four_remaining(C - u, C + u, C - v, C + v)
                            if extra >= 2 and (u, v) not in seen_uv and gcd(c, gcd(u, v)) == 1:
                                seen_uv.add((u, v))
                                (pos_out if d2 < C else sig_out).append(
                                    {"c": c, "p": p, "q": q, "u": u, "v": v, "squares": 5 + extra}
                                )

                        # Role 6a: {v, u - v} = {d1, d2} (v < u - v)
                        u, v = d1 + d2, d1
                        upv = 2 * d1 + d2
                        extra = check_four_remaining(C - u, C + u, C - upv, C + upv)
                        if extra >= 2 and (u, v) not in seen_uv and gcd(c, gcd(u, v)) == 1:
                            seen_uv.add((u, v))
                            (pos_out if upv < C else sig_out).append(
                                {"c": c, "p": p, "q": q, "u": u, "v": v, "squares": 5 + extra}
                            )

                        # Role 6b: {u - v, v} = {d1, d2} (u - v < v)
                        u, v = d1 + d2, d2
                        upv = d1 + 2 * d2
                        extra = check_four_remaining(C - u, C + u, C - upv, C + upv)
                        if extra >= 2 and (u, v) not in seen_uv and gcd(c, gcd(u, v)) == 1:
                            seen_uv.add((u, v))
                            (pos_out if upv < C else sig_out).append(
                                {"c": c, "p": p, "q": q, "u": u, "v": v, "squares": 5 + extra}
                            )

    return {
        "ms_counts": ms_counts,
        "structural_verified": structural_verified,
        "additive_triples_h7": additive_triples_h7,
        "ap3_triples_h7": ap3_triples_h7,
        "diff2_triples_h7": diff2_triples_h7,
        "top_norm_gap1_perm": top_norm_gap1_perm,
        "top_abs_gap2_perm": top_abs_gap2_perm,
        "top_norm_gap2_perm": top_norm_gap2_perm,
        "top_joint_norm_perm": top_joint_norm_perm,
        "top_norm_gap1_gauss_pq": top_norm_gap1_gauss_pq,
        "top_abs_gap2_gauss_pq": top_abs_gap2_gauss_pq,
        "top_norm_gap1_gauss_sym": top_norm_gap1_gauss_sym,
        "top_abs_gap2_gauss_sym": top_abs_gap2_gauss_sym,
        "top_joint_norm_gauss_sym": top_joint_norm_gauss_sym,
        "pairs_checked_1e7": pairs_checked_1e7,
        "pairs_checked_max": pairs_checked_max,
        "ge7_pos_1e7": ge7_pos_1e7,
        "ge7_signed_1e7": ge7_signed_1e7,
        "ge7_pos_gt_1e7": ge7_pos_gt_1e7,
        "ge7_signed_gt_1e7": ge7_signed_gt_1e7,
    }


def build_small_catalog(primes: list[int], legs_a: list[int], legs_b: list[int], count: int = 12) -> list[dict[str, Any]]:
    """Build detailed 7-triangle Wave-4 stratification catalog for the smallest `count` centers c = p^2 * q."""
    cands: list[tuple[int, int, int]] = []
    for ip, p in enumerate(primes):
        if p * p * 5 > 5000:
            break
        for iq, q in enumerate(primes):
            if iq == ip:
                continue
            c = p * p * q
            if c <= 5000:
                cands.append((c, ip, iq))
            else:
                break
    cands.sort()

    catalog = []
    for c, ip, iq in cands[:count]:
        p = primes[ip]
        q = primes[iq]
        a1, b1 = legs_a[ip], legs_b[ip]
        a2, b2 = legs_a[iq], legs_b[iq]
        u1 = abs(a1 * a1 - b1 * b1)
        v1 = 2 * a1 * b1
        u1_lo, u1_hi = (v1, u1) if u1 > v1 else (u1, v1)

        def pair_info(x: int, y: int) -> dict[str, Any]:
            lo, hi = (x, y) if x < y else (y, x)
            return {"legs": [lo, hi], "gcd": math.gcd(lo, hi), "half_step_pq": lo * hi, "step_2pq": 2 * lo * hi}

        catalog.append(
            {
                "c": c,
                "p": p,
                "q": q,
                "formula": f"{p}^2 * {q}",
                "primitives_2": sorted(
                    [
                        pair_info(abs(u1_lo * a2 - u1_hi * b2), u1_lo * b2 + u1_hi * a2),
                        pair_info(u1_lo * a2 + u1_hi * b2, abs(u1_lo * b2 - u1_hi * a2)),
                    ],
                    key=lambda d: d["half_step_pq"],
                ),
                "p_multiples_2": sorted(
                    [
                        pair_info(p * abs(a1 * a2 - b1 * b2), p * (a1 * b2 + b1 * a2)),
                        pair_info(p * (a1 * a2 + b1 * b2), p * abs(a1 * b2 - b1 * a2)),
                    ],
                    key=lambda d: d["half_step_pq"],
                ),
                "p2_multiple_1": pair_info(p * p * a2, p * p * b2),
                "q_multiple_1": pair_info(q * u1_lo, q * u1_hi),
                "pq_multiple_1": pair_info(p * q * a1, p * q * b1),
            }
        )
    return catalog


def _merge_top(parts: list[dict[str, Any]], key: str, k: int = 5) -> list[dict[str, Any]]:
    combined: list[tuple[float, dict[str, Any]]] = []
    for pt in parts:
        combined.extend(pt[key])
    combined.sort(key=lambda item: (item[0], item[1]["c"]))
    return [rec for _, rec in combined[:k]]


def _enrich_fraction(rec: dict[str, Any]) -> dict[str, Any]:
    out = dict(rec)
    if "abs_add_gap_half_step" in out and "a1" in out:
        out["exact_norm_add_gap_fraction"] = reduced_fraction_str(
            int(out["abs_add_gap_half_step"]), 2 * int(out["a1"])
        )
    if "abs_diff_gap_half_step" in out and "a2" in out:
        out["exact_norm_diff_gap_fraction"] = reduced_fraction_str(
            int(out["abs_diff_gap_half_step"]), 2 * int(out["a2"])
        )
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Analyzer for c = p^2 * q <= 100,000,000.")
    ap.add_argument("--max-c", type=int, default=100_000_000, help="Maximum c = p^2 * q (default: 100000000)")
    ap.add_argument(
        "--max-c-7of9",
        type=int,
        default=100_000_000,
        help="Maximum c for exhaustive 2-triangle 7-of-9 search (default: 100000000; >= 10000000)",
    )
    ap.add_argument("--workers", type=int, default=2, help="Worker processes, 1 or 2 (default: 2)")
    ap.add_argument("--out", default="telemetry/p2q_analysis.json", help="Output JSON path")
    args = ap.parse_args()

    if args.workers < 1 or args.workers > 2:
        raise ValueError("--workers must be 1 or 2 per swarm resource rules")
    if args.max_c < 1_000:
        raise ValueError("--max-c must be >= 1000")

    nice_val = ensure_nice(10)
    t_start = time.perf_counter()

    max_q = args.max_c // 25
    prep = sieve_split_primes_with_legs(max_q)
    primes: list[int] = prep["primes"]
    legs_a: list[int] = prep["legs_a"]
    legs_b: list[int] = prep["legs_b"]

    euclid_check = independent_euclid_crosscheck(min(args.max_c, 100_000), primes, legs_a, legs_b)

    global _G_PRIMES, _G_LEGS_A, _G_LEGS_B, _G_MAX_C_7OF9
    _G_PRIMES = primes
    _G_LEGS_A = legs_a
    _G_LEGS_B = legs_b
    _G_MAX_C_7OF9 = min(args.max_c, args.max_c_7of9)

    max_p = math.isqrt(args.max_c // 5)
    tasks0: list[tuple[int, int, int]] = []
    tasks1: list[tuple[int, int, int]] = []
    load0 = 0
    load1 = 0
    for ip, p in enumerate(primes):
        if p > max_p:
            break
        q_end = bisect.bisect_right(primes, args.max_c // (p * p))
        if args.workers == 1:
            tasks0.append((ip, 0, q_end))
        elif q_end > 40_000:
            mid = q_end // 2
            tasks0.append((ip, 0, mid))
            tasks1.append((ip, mid, q_end))
            load0 += mid
            load1 += q_end - mid
        elif load0 <= load1:
            tasks0.append((ip, 0, q_end))
            load0 += q_end
        else:
            tasks1.append((ip, 0, q_end))
            load1 += q_end

    t_scan0 = time.perf_counter()
    if args.workers == 1:
        parts = [_worker_scan(tasks0)]
    else:
        ctx = multiprocessing.get_context("fork")
        with concurrent.futures.ProcessPoolExecutor(max_workers=2, mp_context=ctx) as pool:
            parts = list(pool.map(_worker_scan, [tasks0, tasks1]))
    t_scan = time.perf_counter() - t_scan0

    # Aggregate results
    merged_ms = {
        b: {"max_c": b, "centers": 0, "p_lt_q": 0, "p_gt_q": 0, "valid_4_subsets": 0, "total_triangles": 0}
        for b in MILESTONES
        if b <= args.max_c
    }
    structural_verified = 0
    additive_triples_h7: list[dict[str, Any]] = []
    ap3_triples_h7: list[dict[str, Any]] = []
    diff2_triples_h7: list[dict[str, Any]] = []
    pairs_checked_1e7 = 0
    pairs_checked_max = 0
    ge7_pos_1e7: list[dict[str, Any]] = []
    ge7_signed_1e7: list[dict[str, Any]] = []
    ge7_pos_gt_1e7: list[dict[str, Any]] = []
    ge7_signed_gt_1e7: list[dict[str, Any]] = []

    for pt in parts:
        structural_verified += pt["structural_verified"]
        for b, dst in merged_ms.items():
            src = pt["ms_counts"][b]
            dst["centers"] += src["centers"]
            dst["p_lt_q"] += src["p_lt_q"]
            dst["p_gt_q"] += src["p_gt_q"]
            dst["valid_4_subsets"] += src["valid_4_subsets"]
            dst["total_triangles"] = 7 * dst["centers"]
        additive_triples_h7.extend(pt["additive_triples_h7"])
        ap3_triples_h7.extend(pt["ap3_triples_h7"])
        diff2_triples_h7.extend(pt["diff2_triples_h7"])
        pairs_checked_1e7 += pt["pairs_checked_1e7"]
        pairs_checked_max += pt["pairs_checked_max"]
        ge7_pos_1e7.extend(pt["ge7_pos_1e7"])
        ge7_signed_1e7.extend(pt["ge7_signed_1e7"])
        ge7_pos_gt_1e7.extend(pt["ge7_pos_gt_1e7"])
        ge7_signed_gt_1e7.extend(pt["ge7_signed_gt_1e7"])

    ge7_pos_1e7.sort(key=lambda r: (r["c"], r["u"], r["v"]))
    ge7_signed_1e7.sort(key=lambda r: (r["c"], r["u"], r["v"]))
    ge7_pos_gt_1e7.sort(key=lambda r: (r["c"], r["u"], r["v"]))
    ge7_signed_gt_1e7.sort(key=lambda r: (r["c"], r["u"], r["v"]))

    top_ng1_perm = [_enrich_fraction(r) for r in _merge_top(parts, "top_norm_gap1_perm")]
    top_ag2_perm = [_enrich_fraction(r) for r in _merge_top(parts, "top_abs_gap2_perm")]
    top_ng2_perm = [_enrich_fraction(r) for r in _merge_top(parts, "top_norm_gap2_perm")]
    top_jn_perm = [_enrich_fraction(r) for r in _merge_top(parts, "top_joint_norm_perm")]

    top_ng1_gpq = [_enrich_fraction(r) for r in _merge_top(parts, "top_norm_gap1_gauss_pq")]
    top_ag2_gpq = [_enrich_fraction(r) for r in _merge_top(parts, "top_abs_gap2_gauss_pq")]
    top_ng1_gsym = [_enrich_fraction(r) for r in _merge_top(parts, "top_norm_gap1_gauss_sym")]
    top_ag2_gsym = [_enrich_fraction(r) for r in _merge_top(parts, "top_abs_gap2_gauss_sym")]
    top_jn_gsym = [_enrich_fraction(r) for r in _merge_top(parts, "top_joint_norm_gauss_sym")]

    total_centers = merged_ms[args.max_c]["centers"] if args.max_c in merged_ms else structural_verified
    new_7of9_beyond_425_1e7 = [r for r in ge7_pos_1e7 if not (r["c"] == 425 and r["u"] == 138600 and r["v"] == 41496)]
    new_7of9_beyond_425_max = new_7of9_beyond_425_1e7 + ge7_pos_gt_1e7
    all_ge7 = ge7_pos_1e7 + ge7_signed_1e7 + ge7_pos_gt_1e7 + ge7_signed_gt_1e7
    hits_8of9 = sum(1 for r in all_ge7 if r["squares"] == 8)
    hits_9of9 = sum(1 for r in all_ge7 if r["squares"] == 9)

    all_passed = (
        structural_verified == total_centers
        and euclid_check["exact_match_100_percent"]
        and len(additive_triples_h7) == 0
        and len(ap3_triples_h7) == 0
        and len(diff2_triples_h7) == 0
        and hits_8of9 == 0
        and hits_9of9 == 0
    )

    total_seconds = time.perf_counter() - t_start

    doc: dict[str, Any] = {
        "status": "VERIFIED" if all_passed else "FAIL",
        "script": "search/p2q_explorer.py",
        "family": "c = p^2 * q (p != q primes == 1 mod 4)",
        "max_center_checked": args.max_c,
        "max_center_2triangle_7of9_checked": _G_MAX_C_7OF9,
        "runtime": {
            "nice_level": nice_val,
            "processes_used": args.workers,
            "sieve_seconds": round(prep["sieve_seconds"], 4),
            "euclid_crosscheck_seconds": euclid_check["seconds"],
            "scan_seconds": round(t_scan, 4),
            "total_seconds": round(total_seconds, 4),
            "split_primes_sieved_le_4M": len(primes),
        },
        "wave4_structural_law_verification": {
            "max_c": args.max_c,
            "total_centers_enumerated": structural_verified,
            "total_triangles_verified": 7 * structural_verified,
            "law_statement": "2 primitives (gcd=1) + 2 p-mults (gcd=p) + 1 p^2-mult (gcd=p^2) + 1 q-mult (gcd=q) + 1 pq-mult (gcd=pq) = 7 distinct triangles",
            "centers_satisfying_law": structural_verified,
            "law_verified_100_percent": (structural_verified == total_centers),
            "independent_euclid_crosscheck": euclid_check,
            "milestones": list(merged_ms.values()),
            "three_triangle_syzygy_checks_on_all_7_triangles": {
                "additive_triples_a1_plus_a2_eq_a3": len(additive_triples_h7),
                "ap3_triples_a3_plus_a4_eq_2a1": len(ap3_triples_h7),
                "double_diff_triples_abs_a3_minus_a4_eq_2a2": len(diff2_triples_h7),
            },
            "smallest_12_centers_catalog": build_small_catalog(primes, legs_a, legs_b, count=12),
        },
        "valid_4subset_discrepancy_analysis": {
            "subset_definition": "2 primitives (gcd=1) + 1 p-multiple (gcd=p) + 1 q-multiple (gcd=q)",
            "algebraic_reduction_note": (
                "Of C(7,4) = 35 four-subsets on c = p^2*q, 33 are algebraically obstructed in Lean "
                "(pq-mult violates disjointness, >=2 p-divisible steps violate Ultrametric 3-min=0, "
                "and 2 prim + 1 p^2-mult + 1 q-mult reduces to twoPrimeAreas(u1,v1,p^2,a2,b2,q)), "
                "leaving exactly 2 valid 4-subsets per center."
            ),
            "valid_4_subsets_evaluated": 2 * structural_verified,
            "half_step_convention": "a_i = P_i * Q_i (half-step / double-area; full Lucas step is d_i = 2 * a_i)",
            "across_all_12_role_permutations_of_valid_4subset": {
                "min_norm_add_gap_abs_a3_plus_a4_minus_2a1_over_2a1": top_ng1_perm[0]["norm_add_gap"],
                "min_norm_add_gap_witness": top_ng1_perm[0],
                "min_abs_diff_gap_abs_abs_a3_minus_a4_minus_2a2_half_step": top_ag2_perm[0]["abs_diff_gap_half_step"],
                "min_abs_diff_gap_full_step_2pq": top_ag2_perm[0]["abs_diff_gap_full_step_2pq"],
                "min_abs_diff_gap_witness": top_ag2_perm[0],
                "min_norm_diff_gap_over_2a2": top_ng2_perm[0]["norm_diff_gap"],
                "min_norm_diff_gap_witness": top_ng2_perm[0],
                "min_joint_simultaneous_max_norm_gap": top_jn_perm[0]["joint_max_norm_gap"],
                "min_joint_simultaneous_witness": top_jn_perm[0],
                "top5_closest_norm_add_gap": top_ng1_perm,
                "top5_closest_abs_diff_gap": top_ag2_perm,
                "top5_closest_joint_norm_gap": top_jn_perm,
            },
            "gaussian_role_locked_primitives_as_a3_a4": {
                "fixed_a1_eq_p_mult_a2_eq_q_mult": {
                    "min_norm_add_gap": top_ng1_gpq[0]["norm_add_gap"],
                    "min_norm_add_gap_witness": top_ng1_gpq[0],
                    "min_abs_diff_gap_half_step": top_ag2_gpq[0]["abs_diff_gap_half_step"],
                    "min_abs_diff_gap_full_step_2pq": top_ag2_gpq[0]["abs_diff_gap_full_step_2pq"],
                    "min_abs_diff_gap_witness": top_ag2_gpq[0],
                },
                "either_order_a1_a2_in_p_mult_q_mult": {
                    "min_norm_add_gap": top_ng1_gsym[0]["norm_add_gap"],
                    "min_norm_add_gap_witness": top_ng1_gsym[0],
                    "min_abs_diff_gap_half_step": top_ag2_gsym[0]["abs_diff_gap_half_step"],
                    "min_abs_diff_gap_full_step_2pq": top_ag2_gsym[0]["abs_diff_gap_full_step_2pq"],
                    "min_abs_diff_gap_witness": top_ag2_gsym[0],
                    "min_joint_simultaneous_max_norm_gap": top_jn_gsym[0]["joint_max_norm_gap"],
                    "min_joint_simultaneous_witness": top_jn_gsym[0],
                },
            },
        },
        "two_triangle_primitive_7of9_search": {
            "required_bound_1e7": {
                "max_c": 10_000_000,
                "centers_searched": merged_ms.get(10_000_000, {}).get("centers", 0),
                "two_triangle_pairs_checked": pairs_checked_1e7,
                "all_6_lucas_step_pair_roles_checked": True,
                "primitive_all_positive_ge7of9_found": len(ge7_pos_1e7),
                "new_primitive_7of9_beyond_bremner_425": len(new_7of9_beyond_425_1e7),
                "primitive_signed_ge7of9_found": len(ge7_signed_1e7),
                "witnesses_all_positive": ge7_pos_1e7,
                "witnesses_signed": ge7_signed_1e7,
            },
            "extended_bound_1e8": {
                "max_c": _G_MAX_C_7OF9,
                "centers_searched": structural_verified if _G_MAX_C_7OF9 == args.max_c else None,
                "two_triangle_pairs_checked": pairs_checked_max,
                "all_6_lucas_step_pair_roles_checked": True,
                "primitive_all_positive_ge7of9_found": len(ge7_pos_1e7) + len(ge7_pos_gt_1e7),
                "new_primitive_7of9_beyond_bremner_425": len(new_7of9_beyond_425_max),
                "primitive_signed_ge7of9_found": len(ge7_signed_1e7) + len(ge7_signed_gt_1e7),
                "hits_8of9": hits_8of9,
                "hits_9of9": hits_9of9,
                "new_witnesses_in_1e7_to_1e8": ge7_pos_gt_1e7 + ge7_signed_gt_1e7,
            },
            "bremner_425_p2q_stratification": {
                "c": 425,
                "p": 5,
                "q": 17,
                "u": 138600,
                "v": 41496,
                "u_minus_v": 97104,
                "u_stratum": "p-multiple #1: legs (180, 385) = 5 * (36, 77), gcd = 5, 2*180*385 = 138600",
                "u_minus_v_stratum": "unique q-multiple: legs (119, 408) = 17 * (7, 24), gcd = 17, 2*119*408 = 97104",
                "equal_area_mechanism": (
                    "180 * 385 = 252 * 275 = 69300, where 252^2 + 275^2 = 373^2 = 425^2 - 41496 = C - v, "
                    "creating a 3-AP of squares (23^2, 373^2, 527^2) with step u = 138600 alongside "
                    "(205^2, 425^2, 565^2) and (289^2, 425^2, 527^2)."
                ),
            },
        },
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(doc, f, indent=2)
        f.write("\n")

    print(
        f"[p2q_explorer] status={doc['status']} | centers_le_1e8={structural_verified} | "
        f"valid_4subsets={2 * structural_verified} | "
        f"min_norm_gap1={top_ng1_perm[0]['norm_add_gap']:.3e} | "
        f"min_abs_gap2={top_ag2_perm[0]['abs_diff_gap_half_step']} | "
        f"min_joint_norm={top_jn_perm[0]['joint_max_norm_gap']:.4e} | "
        f"new_7of9_le_1e7={len(new_7of9_beyond_425_1e7)} | "
        f"new_7of9_le_1e8={len(new_7of9_beyond_425_max)} | "
        f"time={total_seconds:.2f}s -> {args.out}"
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
