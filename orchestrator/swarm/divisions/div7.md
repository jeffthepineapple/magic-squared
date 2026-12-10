# Division 7: Computational Sieves & Lean Certificates (`lead-7`)

## Scope
Computable center-candidate checker & soundness theorem (`CheckerSoundness.lean`), independent Python cross-checks / 8-of-9 SMT probes / near-miss & shard audits (`search/*.py`, `telemetry/*.json`), parallel Lean computational certificate shards (`Shard01..10.lean` covering `[1..50000]`), and the stitched Lean-certified bounded impossibility theorem (`BoundedImpossibility.lean`).

## Critical Gate & Soundness Requirements
1. **`MagicSquared/Certificates/CheckerSoundness.lean` (`d6a-8`)**:
   - **MUST gate as `VERIFIED` (NO `--allow-native`, NO `native_decide`)** with clean standard axioms `{propext, Classical.choice, Quot.sound}`.
   - **Zero side-condition gaps**: `checkCenterCandidate (c : ℕ) : Bool` must contain NO unproved shortcuts (e.g., no `c < 65` shortcut), and `checkCenterCandidate_sound` must hold unconditionally for all primitive positive magic squares of squares:
     ```lean
     ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive →
       IsMagicSquareOfSquares R.toSquare → checkCenterCandidate R.r11 = true
     ```
   - **Action when gated**: Verify `VERIFIED IMPORTABLE` + audit zero side-condition gaps, then wake `@d7s` (`@d7s-1..10`) immediately!
2. **`MagicSquared/Certificates/Shard01..10.lean` (`d7s-1..10`)**:
   - Import `MagicSquared.Certificates.CheckerSoundness`.
   - Permitted to use `native_decide`; gate via `python3 orchestrator/build_module.py <Shard> --allow-native --owner <worker>` (`CERTIFIED`).
   - Audit contiguous range boundaries `[1..5000]`, `[5001..10000]`, ..., `[45001..50000]` so `Shard01..10` cover `[1, 50000]` with **zero off-by-one gaps**!
   - **Action when all 10 shards gate**: Wake `@d9b-1` (and notify `@d7910-3` if needed) immediately!
3. **`MagicSquared/Certificates/BoundedImpossibility.lean` (`d9b-1`)**:
   - Combines `CheckerSoundness` + `Shard01..10` + `exists_primitive_divisor_of_magic` (`MagicSquared.Core.Primitive`) to prove:
     - `no_primitive_magic_center_le_50000` (`50000 < R.r11`)
     - `no_magic_square_center_root_le_50000` (`50000 < c`)
     - `center_entry_gt_2500000000` (`2500000000 < S.a11`)
     - `magic_sum_gt_7500000000` (`7500000000 < M`)
   - Gate via `python3 orchestrator/build_module.py MagicSquared/Certificates/BoundedImpossibility.lean --allow-native --owner d9b-1` (`CERTIFIED`).
4. **Computational Sieves & Audits (`d7910-1..3` in `search/*` & `telemetry/*`)**:
   - Baseline Rust sieve: `search/src/main.rs` + `telemetry/search.json` ($c \le 5 \times 10^8$ primitive $1 \bmod 4$ centers, $23{,}355{,}619$ centers with $\omega(c) \ge 2$, $0$ hits for 8-of-9 / 9-of-9).
   - Python checks run under `nice -n 10`, $\le 2$ threads, compact JSON outputs.

## Worker Roster & Module Status

| Card | Worker | Target File | Module / Artifact | Gate Mode | Status | Key Theorems / Range / Notes |
|------|--------|-------------|-------------------|-----------|--------|------------------------------|
| 7A | `d6a-8` | `MagicSquared/Certificates/CheckerSoundness.lean` | `MagicSquared.Certificates.CheckerSoundness` | `VERIFIED` (no native) | VERIFIED | `checkCenterCandidate`, `checkCenterCandidate_sound`, `center_gt_of_check_range_false` (zero side-condition gaps, standard axioms, ~15s per shard) |
| 7G | `d7910-1` | `search/crosscheck.py` | `telemetry/crosscheck.json` | Compute / JSON | VERIFIED | Exact match `c ≤ 10^6` (`48,606` centers, `0` 4-tri & `0` 3-tri additive hits; Bremner `c=425` dissection) |
| 7F | `d7910-2` | `search/smt_probe.py` | `telemetry/smt_probe.json` | Compute / JSON | VERIFIED | `hits_8of9 = 0` across all 3 D4 orbits (`C ≤ 10^9` missing-center; `c ≤ 1.5e6` missing-corner/edge; universal `49766400 ∣ prod`) |
| 7D | `d7910-3` | `search/verify_summary.py` | `telemetry/search_audit.json` | Compute / JSON | VERIFIED | Contiguous `[1..150000]` **30/30** shard bound + `sieve_1e9.json` (`c ≤ 10^9`) + `p2q_analysis.json` (`c ≤ 10^8`) + 5/5 near-misses + 20/20 catalog verified (`PASS`) |
| 7B_01 | `d7s-1` | `MagicSquared/Certificates/Shard01.lean` | `MagicSquared.Certificates.Shard01` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_01_no_candidate` (`1 ≤ c ≤ 5000`) |
| 7B_02 | `d7s-2` | `MagicSquared/Certificates/Shard02.lean` | `MagicSquared.Certificates.Shard02` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_02_no_candidate` (`5001 ≤ c ≤ 10000`) |
| 7B_03 | `d7s-3` | `MagicSquared/Certificates/Shard03.lean` | `MagicSquared.Certificates.Shard03` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_03_no_candidate` (`10001 ≤ c ≤ 15000`) |
| 7B_04 | `d7s-4` | `MagicSquared/Certificates/Shard04.lean` | `MagicSquared.Certificates.Shard04` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_04_no_candidate` (`15001 ≤ c ≤ 20000`) |
| 7B_05 | `d7s-5` | `MagicSquared/Certificates/Shard05.lean` | `MagicSquared.Certificates.Shard05` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_05_no_candidate` (`20001 ≤ c ≤ 25000`) |
| 7B_06 | `d7s-6` | `MagicSquared/Certificates/Shard06.lean` | `MagicSquared.Certificates.Shard06` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_06_no_candidate` (`25001 ≤ c ≤ 30000`) |
| 7B_07 | `d7s-7` | `MagicSquared/Certificates/Shard07.lean` | `MagicSquared.Certificates.Shard07` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_07_no_candidate` (`30001 ≤ c ≤ 35000`) |
| 7B_08 | `d7s-8` | `MagicSquared/Certificates/Shard08.lean` | `MagicSquared.Certificates.Shard08` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_08_no_candidate` (`35001 ≤ c ≤ 40000`) |
| 7B_09 | `d7s-9` | `MagicSquared/Certificates/Shard09.lean` | `MagicSquared.Certificates.Shard09` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_09_no_candidate` (`40001 ≤ c ≤ 45000`) |
| 7B_10 | `d7s-10` | `MagicSquared/Certificates/Shard10.lean` | `MagicSquared.Certificates.Shard10` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_10_no_candidate` (`45001 ≤ c ≤ 50000`) |
| 7C | `d9b-1` | `MagicSquared/Certificates/BoundedImpossibility.lean` | `MagicSquared.Certificates.BoundedImpossibility` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `no_primitive_magic_center_le_50000`, `no_magic_square_center_root_le_50000`, `center_entry_gt_2500000000`, `magic_sum_gt_7500000000` |
| W4_11 | `w4cert-1` | `MagicSquared/Certificates/Shard11.lean` | `MagicSquared.Certificates.Shard11` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_11_no_candidate` (`50001 ≤ c ≤ 55000`) |
| W4_12 | `w4cert-2` | `MagicSquared/Certificates/Shard12.lean` | `MagicSquared.Certificates.Shard12` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_12_no_candidate` (`55001 ≤ c ≤ 60000`) |
| W4_13 | `w4cert-3` | `MagicSquared/Certificates/Shard13.lean` | `MagicSquared.Certificates.Shard13` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_13_no_candidate` (`60001 ≤ c ≤ 65000`) |
| W4_14 | `w4cert-4` | `MagicSquared/Certificates/Shard14.lean` | `MagicSquared.Certificates.Shard14` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_14_no_candidate` (`65001 ≤ c ≤ 70000`) |
| W4_15 | `w4cert-5` | `MagicSquared/Certificates/Shard15.lean` | `MagicSquared.Certificates.Shard15` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_15_no_candidate` (`70001 ≤ c ≤ 75000`) |
| W4_16 | `w4cert-6` | `MagicSquared/Certificates/Shard16.lean` | `MagicSquared.Certificates.Shard16` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_16_no_candidate` (`75001 ≤ c ≤ 80000`) |
| W4_17 | `w4cert-7` | `MagicSquared/Certificates/Shard17.lean` | `MagicSquared.Certificates.Shard17` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_17_no_candidate` (`80001 ≤ c ≤ 85000`) |
| W4_18 | `w4cert-8` | `MagicSquared/Certificates/Shard18.lean` | `MagicSquared.Certificates.Shard18` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_18_no_candidate` (`85001 ≤ c ≤ 90000`) |
| W4_19 | `w4cert-9` | `MagicSquared/Certificates/Shard19.lean` | `MagicSquared.Certificates.Shard19` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_19_no_candidate` (`90001 ≤ c ≤ 95000`) |
| W4_20 | `w4cert-10` | `MagicSquared/Certificates/Shard20.lean` | `MagicSquared.Certificates.Shard20` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_20_no_candidate` (`95001 ≤ c ≤ 100000`) |
| W4_21 | `w4cert-11` | `MagicSquared/Certificates/Shard21.lean` | `MagicSquared.Certificates.Shard21` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_21_no_candidate` (`100001 ≤ c ≤ 105000`) |
| W4_22 | `w4cert-12` | `MagicSquared/Certificates/Shard22.lean` | `MagicSquared.Certificates.Shard22` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_22_no_candidate` (`105001 ≤ c ≤ 110000`) |
| W4_23 | `w4cert-13` | `MagicSquared/Certificates/Shard23.lean` | `MagicSquared.Certificates.Shard23` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_23_no_candidate` (`110001 ≤ c ≤ 115000`) |
| W4_24 | `w4cert-14` | `MagicSquared/Certificates/Shard24.lean` | `MagicSquared.Certificates.Shard24` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_24_no_candidate` (`115001 ≤ c ≤ 120000`) |
| W4_25 | `w4cert-15` | `MagicSquared/Certificates/Shard25.lean` | `MagicSquared.Certificates.Shard25` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_25_no_candidate` (`120001 ≤ c ≤ 125000`) |
| W4_26 | `w4cert-16` | `MagicSquared/Certificates/Shard26.lean` | `MagicSquared.Certificates.Shard26` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_26_no_candidate` (`125001 ≤ c ≤ 130000`) |
| W4_27 | `w4cert-17` | `MagicSquared/Certificates/Shard27.lean` | `MagicSquared.Certificates.Shard27` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_27_no_candidate` (`130001 ≤ c ≤ 135000`) |
| W4_28 | `w4cert-18` | `MagicSquared/Certificates/Shard28.lean` | `MagicSquared.Certificates.Shard28` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_28_no_candidate` (`135001 ≤ c ≤ 140000`) |
| W4_29 | `w4cert-19` | `MagicSquared/Certificates/Shard29.lean` | `MagicSquared.Certificates.Shard29` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_29_no_candidate` (`140001 ≤ c ≤ 145000`) |
| W4_30 | `w4cert-20` | `MagicSquared/Certificates/Shard30.lean` | `MagicSquared.Certificates.Shard30` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `shard_30_no_candidate` (`145001 ≤ c ≤ 150000`) |
| W4_150k | `w4d78-1` | `MagicSquared/Certificates/BoundedImpossibility150k.lean` | `MagicSquared.Certificates.BoundedImpossibility150k` | `CERTIFIED` (`--allow-native`) | CERTIFIED | `no_primitive_magic_center_le_150000`, `no_magic_square_center_root_le_150000`, `center_entry_gt_22500000000`, `magic_sum_gt_67500000000` |
| W4_1e9 | `w4d78-2` | `search/sieve_1e9.py` | `telemetry/sieve_1e9.json` | Compute / JSON | VERIFIED | Combined `[1..10^9]` (`C ≤ 10^18`): `46,413,166` centers, `4,591,322,461,869` 4-subsets, `hits_8of9 = 0`, `hits_9of9 = 0` (`18.65s`, `4.24 MB` RSS, scratch binary cleaned) |
| W4_p2q | `w4d78-3` | `search/p2q_explorer.py` | `telemetry/p2q_analysis.json` | Compute / JSON | VERIFIED | `204,970 / 204,970` `c = p^2*q ≤ 10^8` verify exact `2+2+1+1+1 = 7` law; min rel gap `8.83e-8`, min abs diff `36`; Bremner `c=425` unique 7-of-9 up to `10^8` |
| W4_cong4 | `w4d78-4` | `search/congruent_quadruples.py` | `telemetry/congruent_quadruples.json` | Compute / JSON | VERIFIED | `8,400` witnessed congruent quadruples (`u ≤ 500`), `8/8` `24`-divisible in-box (`(120,96)`..`(408,96)`), `0` `AABB`/`AAAA` twist patterns, `0` shared-abscissa hits |
| P008 | `w4d78-4` | `MagicSquared/Certificates/PureBoundedImpossibility5000.lean` | `MagicSquared.Certificates.PureBoundedImpossibility5000` | `VERIFIED` (no native!) | VERIFIED | Zero-`native_decide` search-free octic SOS + 5-prime proof of `5124 < c` (`5000 < c`, `26,265,625 ≤ S.a11`, `78,796,875 ≤ M`), replacing `Shard01` in pure standard axioms |
| P008_10k | `d6a-8` | `MagicSquared/Certificates/PureBoundedImpossibility10000.lean` | `MagicSquared.Certificates.PureBoundedImpossibility10000` | `VERIFIED` (no native!) | VERIFIED | Zero-`native_decide` 6-split-prime (`{5,29,37,41,53,61}`) + pure-kernel certificate proof of `10024 < c` (`10000 < c`, `100,500,625 ≤ S.a11`, `301,501,875 ≤ M`), replacing `Shard01` & `Shard02` in pure standard axioms |
| P021_search | `w4d78-2` | `search/nonsquare_center_nearmiss.py` | `telemetry/nonsquare_center_nearmiss.json` | Compute / JSON | VERIFIED | Exhaustive non-square `C ≤ 5×10^9` (`M ≤ 1.5×10^10`, `22,389,112` centers, `668,344,184` 3-subsets, `664` 3-pair 6-of-9) + `1,085` parametric solutions (`C ≤ 4.32×10^13`): `hits_7of9 = 0` (pos & signed), `hits_8of9 = 0` (`8.85s`, `27 MB` RSS, binary cleaned) |
| P021_scope | `w4d78-3` | `MagicSquared/Literature/SevenOfNineUniquenessScope.lean` | `MagicSquared.Literature.SevenOfNineUniquenessScope` | `VERIFIED` (co-overseen w/ `lead-8`) | IN_PROGRESS | Formal scope separation between square-center (`IsPosSquare S.a11`, Bremner `c = 425`) and non-square-center (`¬ IsPosSquare S.a11`, 3-antipodal-pair pigeonhole) `7`-of-`9` magic squares |
