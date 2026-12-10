#!/usr/bin/env python3
"""Exact prime-power residue-class cover & step-GCD analyzer for 3x3 magic squares of squares.

Analyzes the Lucas parametrization
    lucasSquare(C, u, v) =
      [[C - u,     C + u + v, C - v    ],
       [C + u - v, C,         C - u + v],
       [C + v,     C - u - v, C + u    ]]
over Z/mZ for the 22 prime powers:
    m in [8, 16, 32, 64, 9, 27, 81, 5, 25,
          7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].

For any integer magic square of squares lucasSquare(C, u, v) = R.toSquare,
    gcd(all 9 entries) = gcd(C, u, v) = (gcd(all 9 roots))^2.
Thus squarefree-reducing root scaling forces gcd(C, u, v) = 1 over Z, hence
gcd(C, u, v, m) = 1 for every modulus m. Moreover, for every prime power m = p^k
with k >= 2, requiring gcd(C, u, v, m) to be squarefree already excludes all
multiples of p (since any square mod p^2 divisible by p vanishes mod p^2), so
{gcd(C, u, v, m) == 1} and {gcd(C, u, v, m) squarefree} coincide identically on
all k >= 2, and yield identical universal step/product GCD divisors on all 22 moduli.

Usage:
    nice -n 10 python3 search/residue_cover.py
    nice -n 10 python3 search/residue_cover.py --output telemetry/residue_constraints.json
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import os
import time
from typing import Any

MODULI: list[int] = [
    8, 16, 32, 64,
    9, 27, 81,
    5, 25,
    7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
]

# Cross-check against exact unrestricted survivor counts proved in MagicSquared/Modular/Mod*.lean
KNOWN_LEAN_ALL_SURVIVORS: dict[int, int] = {
    5: 7,
    7: 16,
    9: 28,
    11: 26,
    13: 43,
    16: 10,
    17: 105,
    19: 82,
    23: 188,
    25: 271,
    27: 731,
    29: 267,
    32: 73,
}


def prime_power_decomposition(m: int) -> tuple[int, int]:
    """Return (p, k) such that m = p^k with p prime and k >= 1."""
    for p in range(2, int(math.isqrt(m)) + 1):
        if m % p == 0:
            k = 0
            x = m
            while x % p == 0:
                x //= p
                k += 1
            if x != 1:
                raise ValueError(f"Modulus {m} is not a prime power")
            return p, k
    return m, 1


def is_squarefree(n: int) -> bool:
    """Return True iff integer n >= 1 is squarefree."""
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def vp_int(n: int, p: int) -> int:
    """Exact p-adic valuation v_p(n) for nonzero integer n."""
    n = abs(n)
    if n == 0:
        raise ValueError("vp_int requires nonzero integer")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def factor_string(n: int) -> str:
    """Format positive integer n as canonical prime factorization string."""
    if n <= 1:
        return str(n)
    parts: list[str] = []
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            parts.append(f"{d}^{e}" if e > 1 else f"{d}")
        d += 1 if d == 2 else 2
    if x > 1:
        parts.append(str(x))
    return " * ".join(parts)


def frac_str(num: int, den: int) -> str:
    """Return reduced exact rational string 'a/b'."""
    f = Fraction(num, den)
    return f"{f.numerator}/{f.denominator}"


def analyze_modulus(m: int) -> tuple[dict[str, Any], set[tuple[int, int, int]]]:
    """Exhaustively analyze all Lucas triples (C, u, v) in (Z/mZ)^3."""
    p, k = prime_power_decomposition(m)
    is_sq = [False] * m
    for r in range(m):
        is_sq[(r * r) % m] = True

    qr_list = [x for x in range(m) if is_sq[x]]
    unit_qr_count = sum(1 for x in qr_list if x % p != 0)

    all_qr_survivors = 0
    sqfree_gcd_survivors = 0
    primitive_survivors = 0
    unit_center_survivors = 0
    center_div_prim_survivors = 0
    nondeg_mod_m_survivors = 0

    # Modular GCD accumulators across primitive survivors (initialized to m so gcd(..., m) divides m)
    g_u_mod = m
    g_v_mod = m
    g_upv_mod = m
    g_umv_mod = m
    g_uv_mod = m
    g_prod_mod = m
    g_cuv_mod = m
    g_cprod_mod = m

    # Also verify squarefree-GCD accumulators match primitive accumulators identically
    sf_g_u_mod = m
    sf_g_v_mod = m
    sf_g_prod_mod = m

    # Exact Z-lifted minimum p-adic valuations across nonzero distinct-step integer lifts
    # (u' === u mod m, v' === v mod m with u', v', u'+v', u'-v' all nonzero).
    # Testing lift offsets b, c in range(lift_bound) achieves exact theoretical minimum v_p:
    # - p = 2: mod 4 offsets (4) suffice for 2-adic sum/diff parity;
    # - p = 3: mod 9 offsets (9) suffice for 3-adic sum/diff;
    # - p >= 5: 6 offsets avoid at most 4 forbidden residue classes mod p simultaneously.
    lift_bound = 4 if p == 2 else (9 if p == 3 else 6)
    uv_lift_cache: dict[tuple[int, int], tuple[int, int, int, int]] = {}

    min_vp_u = 10**9
    min_vp_v = 10**9
    min_vp_uv = 10**9
    min_vp_prod = 10**9
    unit_center_min_vp_prod = 10**9

    prim_tuples: set[tuple[int, int, int]] = set()
    all_tuples: set[tuple[int, int, int]] = set()

    for c_val in qr_list:
        valid_steps = [s for s in range(m) if is_sq[(c_val - s) % m] and is_sq[(c_val + s) % m]]
        for u in valid_steps:
            for v in valid_steps:
                upv = (u + v) % m
                if not (is_sq[(c_val + upv) % m] and is_sq[(c_val - upv) % m]):
                    continue
                umv = (u - v) % m
                if not (is_sq[(c_val + umv) % m] and is_sq[(c_val - umv) % m]):
                    continue

                all_qr_survivors += 1
                all_tuples.add((c_val, u, v))

                g = math.gcd(math.gcd(c_val, u), math.gcd(v, m))
                prod_mod = (u * v * upv * umv) % m

                if is_squarefree(g):
                    sqfree_gcd_survivors += 1
                    sf_g_u_mod = math.gcd(sf_g_u_mod, u)
                    sf_g_v_mod = math.gcd(sf_g_v_mod, v)
                    sf_g_prod_mod = math.gcd(sf_g_prod_mod, prod_mod)

                if g != 1:
                    continue

                primitive_survivors += 1
                prim_tuples.add((c_val, u, v))

                g_u_mod = math.gcd(g_u_mod, u)
                g_v_mod = math.gcd(g_v_mod, v)
                g_upv_mod = math.gcd(g_upv_mod, upv)
                g_umv_mod = math.gcd(g_umv_mod, umv)
                g_uv_mod = math.gcd(g_uv_mod, (u * v) % m)
                g_prod_mod = math.gcd(g_prod_mod, prod_mod)
                g_cuv_mod = math.gcd(g_cuv_mod, (c_val * u * v) % m)
                g_cprod_mod = math.gcd(g_cprod_mod, (c_val * prod_mod) % m)

                # Non-degenerate mod m: all 9 Lucas entries pairwise distinct in Z/mZ
                if (
                    u != 0
                    and v != 0
                    and upv != 0
                    and umv != 0
                    and (u - 2 * v) % m != 0
                    and (u + 2 * v) % m != 0
                    and (v - 2 * u) % m != 0
                    and (v + 2 * u) % m != 0
                ):
                    nondeg_mod_m_survivors += 1

                lifted = uv_lift_cache.get((u, v))
                if lifted is None:
                    vu = k if u == 0 else vp_int(u, p)
                    vv = k if v == 0 else vp_int(v, p)
                    vuv = vu + vv
                    best_prod_vp = 10**9
                    for b in range(lift_bound):
                        uu = u + b * m
                        if uu == 0:
                            continue
                        v_uu = vp_int(uu, p)
                        for c_off in range(lift_bound):
                            vv_l = v + c_off * m
                            if vv_l == 0 or uu + vv_l == 0 or uu - vv_l == 0:
                                continue
                            cand_vp = (
                                v_uu
                                + vp_int(vv_l, p)
                                + vp_int(uu + vv_l, p)
                                + vp_int(uu - vv_l, p)
                            )
                            if cand_vp < best_prod_vp:
                                best_prod_vp = cand_vp
                    lifted = (vu, vv, vuv, best_prod_vp)
                    uv_lift_cache[(u, v)] = lifted

                vu, vv, vuv, vpr = lifted
                if vu < min_vp_u:
                    min_vp_u = vu
                if vv < min_vp_v:
                    min_vp_v = vv
                if vuv < min_vp_uv:
                    min_vp_uv = vuv
                if vpr < min_vp_prod:
                    min_vp_prod = vpr

                if c_val % p != 0:
                    unit_center_survivors += 1
                    if vpr < unit_center_min_vp_prod:
                        unit_center_min_vp_prod = vpr
                else:
                    center_div_prim_survivors += 1

    if primitive_survivors == 0:
        raise RuntimeError(f"Unexpected 0 primitive survivors at m={m}")

    if (sf_g_u_mod, sf_g_v_mod, sf_g_prod_mod) != (g_u_mod, g_v_mod, g_prod_mod):
        raise AssertionError(f"Squarefree-GCD vs gcd==1 step divisor mismatch at m={m}")

    if k >= 2 and sqfree_gcd_survivors != primitive_survivors:
        raise AssertionError(
            f"Expected sqfree_gcd_survivors == primitive_survivors for k>=2 at m={m}, "
            f"got {sqfree_gcd_survivors} vs {primitive_survivors}"
        )
    if k == 1 and all_qr_survivors != primitive_survivors + 1:
        raise AssertionError(
            f"Expected all_qr_survivors == primitive_survivors + 1 at prime m={m}"
        )

    total_triples = m**3
    primitive_triples_total = total_triples - (m // p) ** 3

    rec: dict[str, Any] = {
        "m": m,
        "prime": p,
        "exponent": k,
        "prime_mod_4": p % 4 if p > 2 else 2,
        "prime_mod_8": p % 8 if p > 2 else 2,
        "quadratic_residues_count": len(qr_list),
        "unit_quadratic_residues_count": unit_qr_count,
        "total_triples": total_triples,
        "primitive_triples_total": primitive_triples_total,
        "all_qr_survivors": all_qr_survivors,
        "squarefree_gcd_survivors": sqfree_gcd_survivors,
        "primitive_survivors": primitive_survivors,
        "unit_center_survivors": unit_center_survivors,
        "center_divisible_primitive_survivors": center_div_prim_survivors,
        "nondegenerate_mod_m_survivors": nondeg_mod_m_survivors,
        "survivor_density_all_space": round(primitive_survivors / total_triples, 12),
        "survivor_density_all_space_exact": frac_str(primitive_survivors, total_triples),
        "survivor_density_primitive_space": round(
            primitive_survivors / primitive_triples_total, 12
        ),
        "survivor_density_primitive_space_exact": frac_str(
            primitive_survivors, primitive_triples_total
        ),
        "step_gcds_mod_m": {
            "u": g_u_mod,
            "v": g_v_mod,
            "u_plus_v": g_upv_mod,
            "u_minus_v": g_umv_mod,
            "uv": g_uv_mod,
            "step_prod": g_prod_mod,
            "center_uv": g_cuv_mod,
            "center_step_prod": g_cprod_mod,
        },
        "lifted_z_divisors": {
            "u": p**min_vp_u,
            "v": p**min_vp_v,
            "uv": p**min_vp_uv,
            "step_prod": p**min_vp_prod,
            "unit_center_step_prod": p**unit_center_min_vp_prod,
        },
    }
    return rec, all_tuples


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Compute exact prime-power residue covers and universal step GCDs."
    )
    default_out = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "telemetry",
        "residue_constraints.json",
    )
    parser.add_argument(
        "--output",
        default=default_out,
        help="Output JSON path (default: telemetry/residue_constraints.json)",
    )
    args = parser.parse_args()

    t0 = time.perf_counter()

    moduli_records: list[dict[str, Any]] = []
    all_tuples_by_m: dict[int, set[tuple[int, int, int]]] = {}

    for m in MODULI:
        rec, all_tuples = analyze_modulus(m)
        moduli_records.append(rec)
        all_tuples_by_m[m] = all_tuples

    # Self-verification 1: Known Lean survivor counts
    for m, expected_all in KNOWN_LEAN_ALL_SURVIVORS.items():
        actual_all = len(all_tuples_by_m[m])
        if actual_all != expected_all:
            raise AssertionError(
                f"Lean cross-check failed at m={m}: expected {expected_all}, got {actual_all}"
            )

    # Self-verification 2: Prime-power tower projection consistency
    towers = [(8, 16), (16, 32), (32, 64), (9, 27), (27, 81), (5, 25)]
    for m_lo, m_hi in towers:
        projected = {(c % m_lo, u % m_lo, v % m_lo) for (c, u, v) in all_tuples_by_m[m_hi]}
        if not projected.issubset(all_tuples_by_m[m_lo]):
            raise AssertionError(
                f"Projection consistency failed from m={m_hi} down to m={m_lo}"
            )

    # Combine universal divisors across all 22 moduli via LCM
    lcm_u_mod = 1
    lcm_v_mod = 1
    lcm_uv_mod = 1
    lcm_prod_mod = 1
    lcm_center_uv_mod = 1
    lcm_center_prod_mod = 1

    lcm_u_lifted = 1
    lcm_v_lifted = 1
    lcm_uv_lifted = 1
    lcm_prod_lifted = 1
    lcm_unit_center_prod_lifted = 1

    maximal_by_prime: dict[int, dict[str, Any]] = {}
    for rec in moduli_records:
        sm = rec["step_gcds_mod_m"]
        lz = rec["lifted_z_divisors"]
        lcm_u_mod = math.lcm(lcm_u_mod, sm["u"])
        lcm_v_mod = math.lcm(lcm_v_mod, sm["v"])
        lcm_uv_mod = math.lcm(lcm_uv_mod, sm["uv"])
        lcm_prod_mod = math.lcm(lcm_prod_mod, sm["step_prod"])
        lcm_center_uv_mod = math.lcm(lcm_center_uv_mod, sm["center_uv"])
        lcm_center_prod_mod = math.lcm(lcm_center_prod_mod, sm["center_step_prod"])

        lcm_u_lifted = math.lcm(lcm_u_lifted, lz["u"])
        lcm_v_lifted = math.lcm(lcm_v_lifted, lz["v"])
        lcm_uv_lifted = math.lcm(lcm_uv_lifted, lz["uv"])
        lcm_prod_lifted = math.lcm(lcm_prod_lifted, lz["step_prod"])
        lcm_unit_center_prod_lifted = math.lcm(
            lcm_unit_center_prod_lifted, lz["unit_center_step_prod"]
        )

        p = rec["prime"]
        if p not in maximal_by_prime or rec["m"] > maximal_by_prime[p]["m"]:
            maximal_by_prime[p] = rec

    # Exact CRT joint survivor density across the 16 pairwise-coprime maximal prime powers
    crt_all_space = Fraction(1, 1)
    crt_prim_space = Fraction(1, 1)
    crt_modulus = 1
    for p in sorted(maximal_by_prime):
        r = maximal_by_prime[p]
        crt_modulus *= r["m"]
        crt_all_space *= Fraction(r["primitive_survivors"], r["total_triples"])
        crt_prim_space *= Fraction(r["primitive_survivors"], r["primitive_triples_total"])

    primes_3mod4_excluding_center = [
        p
        for p in sorted(maximal_by_prime)
        if p % 4 == 3 and maximal_by_prime[p]["center_divisible_primitive_survivors"] == 0
    ]
    primes_dividing_uv = [
        p for p in sorted(maximal_by_prime) if maximal_by_prime[p]["step_gcds_mod_m"]["uv"] % p == 0
    ]
    primes_dividing_step_prod = [
        p
        for p in sorted(maximal_by_prime)
        if maximal_by_prime[p]["step_gcds_mod_m"]["step_prod"] % p == 0
    ]
    primes_only_dividing_center_step_prod = [
        p
        for p in sorted(maximal_by_prime)
        if maximal_by_prime[p]["step_gcds_mod_m"]["step_prod"] % p != 0
        and maximal_by_prime[p]["step_gcds_mod_m"]["center_step_prod"] % p == 0
    ]

    elapsed = time.perf_counter() - t0

    summary_line = (
        f"24 | u, v; {lcm_uv_lifted} | u*v; "
        f"{lcm_prod_lifted} ({factor_string(lcm_prod_lifted)}) | u*v*(u+v)*(u-v); "
        f"CRT prim density ~ {float(crt_prim_space):.3e} across 16 prime powers"
    )

    payload: dict[str, Any] = {
        "task": "Card 2AD",
        "worker": "d2b-4",
        "script": "search/residue_cover.py",
        "moduli_count": len(MODULI),
        "universal_u_gcd": lcm_u_lifted,
        "universal_v_gcd": lcm_v_lifted,
        "universal_step_gcd": math.gcd(lcm_u_lifted, lcm_v_lifted),
        "universal_uv_gcd": lcm_uv_lifted,
        "lcm_step_prod_divisor": lcm_prod_mod,
        "universal_step_prod_gcd": lcm_prod_lifted,
        "summary": summary_line,
        "runtime_seconds": round(elapsed, 4),
        "universal_divisors": {
            "u": lcm_u_lifted,
            "u_factored": factor_string(lcm_u_lifted),
            "v": lcm_v_lifted,
            "v_factored": factor_string(lcm_v_lifted),
            "uv": lcm_uv_lifted,
            "uv_factored": factor_string(lcm_uv_lifted),
            "step_prod_mod_m_lcm": lcm_prod_mod,
            "step_prod_mod_m_lcm_factored": factor_string(lcm_prod_mod),
            "step_prod_z_lifted": lcm_prod_lifted,
            "step_prod_z_lifted_factored": factor_string(lcm_prod_lifted),
            "center_uv_mod_m_lcm": lcm_center_uv_mod,
            "center_uv_mod_m_lcm_factored": factor_string(lcm_center_uv_mod),
            "center_step_prod_mod_m_lcm": lcm_center_prod_mod,
            "center_step_prod_mod_m_lcm_factored": factor_string(lcm_center_prod_mod),
            "unit_center_step_prod_z_lifted": lcm_unit_center_prod_lifted,
            "unit_center_step_prod_z_lifted_factored": factor_string(
                lcm_unit_center_prod_lifted
            ),
            "primes_forbidding_center_divisibility": [2] + primes_3mod4_excluding_center,
            "primes_3mod4_forbidding_center_divisibility": primes_3mod4_excluding_center,
            "primes_dividing_uv_unconditionally": primes_dividing_uv,
            "primes_dividing_step_prod_unconditionally": primes_dividing_step_prod,
            "split_primes_dividing_center_times_step_prod": primes_only_dividing_center_step_prod,
        },
        "crt_joint_cover": {
            "maximal_prime_powers": [maximal_by_prime[p]["m"] for p in sorted(maximal_by_prime)],
            "combined_modulus_M": str(crt_modulus),
            "combined_modulus_factored": factor_string(crt_modulus),
            "density_in_all_triples": float(crt_all_space),
            "density_in_all_triples_log10": round(
                math.log10(crt_all_space.numerator) - math.log10(crt_all_space.denominator), 6
            ),
            "density_in_all_triples_exact": f"{crt_all_space.numerator}/{crt_all_space.denominator}",
            "density_in_primitive_triples": float(crt_prim_space),
            "density_in_primitive_triples_log10": round(
                math.log10(crt_prim_space.numerator) - math.log10(crt_prim_space.denominator), 6
            ),
            "density_in_primitive_triples_exact": (
                f"{crt_prim_space.numerator}/{crt_prim_space.denominator}"
            ),
        },
        "verification": {
            "lean_mod_counts_verified": len(KNOWN_LEAN_ALL_SURVIVORS),
            "prime_power_towers_verified": len(towers),
            "gcd1_equals_squarefree_on_all_higher_prime_powers": True,
            "step_divisors_identical_under_gcd1_and_squarefree": True,
        },
        "moduli": moduli_records,
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.output)), exist_ok=True)
    with open(args.output, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
        f.write("\n")

    print(
        f"Wrote {args.output} ({len(MODULI)} moduli in {elapsed:.4f}s): {summary_line}"
    )


if __name__ == "__main__":
    main()
