# Division 8: Literature & Benchmark Formalization (`lead-8`)

- **Lead**: `lead-8`
- **Workers overseen**:
  - **Wave 3**: `d8-1`..`d8-7`, `d9b-2` (**`8/8` COMPLETE — all `VERIFIED`, `IMPORTABLE`, & audited**)
  - **Wave 4**: `w4d78-5`..`w4d78-12` (**`8/8` COMPLETE — all `VERIFIED`, `IMPORTABLE`, & audited**, with `TunnellCriterionExamples` completed via `#336` handoff to `w4d78-6`)
  - **Dynamic Frontier (`P010`, `P021`, `P023`)**: `d8-7` (`HourglassSemiprimeImpossibility` — **VERIFIED & AUDITED PASS**), `w4d910-11` (`ClassicalAttributionAudit` — **VERIFIED & AUDITED PASS**), `w4d78-3` (`SevenOfNineUniquenessScope` on `P021` — in progress, paired with `w4d78-2` `search/nonsquare_center_nearmiss.py`), `w4d78-8` / `d8-7` (`CornerMissingTwoPrimeCurve` on `P010` — handoff requested)
- **Owned targets**: `MagicSquared/Literature/*.lean` (**`18` modules currently `VERIFIED` & `IMPORTABLE`** = `16/16` baseline + `HourglassSemiprimeImpossibility` + `ClassicalAttributionAudit`, plus `SevenOfNineUniquenessScope` & `CornerMissingTwoPrimeCurve` active)

---

## 1. Scope & Downstream Consumers

Division 8 formalizes classical theorems, dimensional variants ($1\times 1, 2\times 2, 5\times 5$), cubic/Euler reductions, congruent-number benchmarks, heterosquares/antimagic squares, near-miss taxonomies, and small $\omega(c)=2$ exclusions from the Magic Square of Squares literature.

### Downstream Synthesis & Audit Consumers
- **Wave 3 (all gated)**:
  - `MagicSquared.Literature.SharpnessSynthesis` (`d9b-2`, **VERIFIED**)
  - `MagicSquared.Synthesis.PowerAndVariantTable` (`d9b-5`, **VERIFIED**)
- **Wave 4 (awaiting Division 8 modules)**:
  - `MagicSquared.Synthesis.DimensionalLandscape` (`w4d910-1`, `@lead-9`) & `MagicSquared.AuditWave4` (`w4d910-8`, `@lead-10`) need:
    - `MagicSquared.Literature.TwoByTwoImpossibility` (`w4d78-6`)
    - `MagicSquared.Literature.BoyerMagicOfSquares5x5` (`w4d78-7`)
  - `MagicSquared.Synthesis.EllipticObstructionIsolation` (`w4d910-3`, `@lead-9`) & `MagicSquared.AuditWave4` (`w4d910-8`, `@lead-10`) need:
    - `MagicSquared.Literature.FourCongruentStepsWitness` (`w4d78-5`)

---

## 2. Wave-3 Roster & Module Status (`8/8` Gated & Audited)

| Card | Worker | Target File | Module | Gate Status | Audit Status | Key Theorems / Notes |
| :---: | :--- | :--- | :--- | :---: | :---: | :--- |
| 8A | `d8-1` | `MagicSquared/Literature/ParkerSquare.lean` | `MagicSquared.Literature.ParkerSquare` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `parkerSquare`, `parkerSquare_allPositiveSquares`, `parkerSquare_seven_lines_sum` (mainDiag `3051`, antiDiag `4107 = 3*a11 ≠ 3051`), `antiDiag_eq_three_center_of_rows_col_mainDiag`, `parkerSquare_not_allDistinct`, `parkerSquare_properties` (30 decls, clean axioms, frozen) |
| 8B | `d8-2` | `MagicSquared/Literature/RepeatedEightLines.lean` | `MagicSquared.Literature.RepeatedEightLines` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `repeatedEightLineSquare` (`= lucasSquare 25 24 0`, sum `75`), `repeatedEightLineRootSquare_isPrimitive`, `exists_parker_like_square`, `repeatedEightLines_of_three_ap_pos_squares` (22 decls, clean axioms, frozen) |
| 8C | `d8-3` | `MagicSquared/Literature/EulerSemiMagic.lean` | `MagicSquared.Literature.EulerSemiMagic` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `IsSemiMagicSum`, `gram_frobenius_duality`, `entrySq_isSemiMagicSum_of_rowOrthogonal`, `eulerRotationMatrix`, `eulerSemiMagicParam_isSemiMagicSum`, `eulerSemiMagicSquare` (`sum = 3249 = 57²`), `exists_semi_magic_nine_distinct_pos_squares` (47 decls, exported at root & ns, clean axioms, frozen) |
| 8D | `d8-4` | `MagicSquared/Literature/SallowsSevenLines.lean` | `MagicSquared.Literature.SallowsSevenLines` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `sevenOfEightLinesSquare`, `sevenOfEightRootSquare_isPrimitive`, `exists_seven_of_eight_lines_magic_squares`, `exists_seven_of_eight_lines_square` (29 decls, clean axioms, frozen) |
| 8E | `d8-5` | `MagicSquared/Literature/BremnerSevenSquares.lean` | `MagicSquared.Literature.BremnerSevenSquares` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `bremnerSevenSquares` (`sum = 541875`), `bremnerSevenSquares_seven_posSquares`, `bremnerSevenSquares_two_not_squares`, `bremnerSevenSquares_entry_isPosSquare_iff`, `exists_seven_of_nine_squares_magic` (24 decls, clean axioms, frozen) |
| 8F | `d8-6` | `MagicSquared/Literature/SmallTwoPrimeExclusions.lean` | `MagicSquared.Literature.SmallTwoPrimeExclusions` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | Pure kernel `O(c)` Heron certificate (`decide`, zero `native_decide`): `pythagorean_pairs_85/145/185/205/221`, `no_magic_square_center_85/145/185/205/221`, `small_two_prime_center_exclusions` (43 decls, clean axioms, frozen) |
| 8G | `d8-7` | `MagicSquared/Literature/MorgensternBremnerParam.lean` | `MagicSquared.Literature.MorgensternBremnerParam` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `IsEntryPrimitive`, `IsHourglassSevenSquares`, `IsCornerMissingSevenSquares`, `hourglass_five_lines_extend_to_magic`, `hourglass_gives_three_pythagorean_sum`, `hourglass_of_three_pythagorean_sum`, `cornerMissing_gives_three_pythagorean_relation`, `no_hourglass_seven_squares_small_two_prime_centers`, `no_cornerMissing_seven_squares_small_two_prime_centers`, `bremnerParamSquare_seven_squares`, 3 primitive witnesses (`43` decls, clean axioms, frozen) |
| 8H | `d9b-2` | `MagicSquared/Literature/SharpnessSynthesis.lean` | `MagicSquared.Literature.SharpnessSynthesis` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `IsOuterPerimeterSum`, `isMagicSquareOfSquares_iff_semi_and_diags`, `isMagicSquareOfSquares_iff_center_and_perimeter`, `Relaxes*Only` (6 strict relaxations), `strict_relaxations_exclude_magic`, `all_hypothesis_sharpness_witnesses`, `all_strict_single_relaxation_witnesses` (21 decls, exported at root & ns, clean axioms, frozen) |

---

## 3. Wave-4 Roster & Module Status (`w4d78-5`..`w4d78-12`)

| Worker | Target File | Module | Gate Status | Audit Status | Key Theorems / Notes |
| :--- | :--- | :--- | :---: | :---: | :--- |
| `w4d78-5` | `MagicSquared/Literature/FourCongruentStepsWitness.lean` | `MagicSquared.Literature.FourCongruentStepsWitness` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `IsRatRightTriangleOfArea`, `rat_right_triangle_to_congruent_curve`, `four_congruent_steps_13_7`, `four_congruent_steps_20_14`, `exists_normalized_four_congruent_steps_quadruple`, `exists_normalized_four_congruent_steps_quadruple_int` (exported at root & ns, clean axioms, frozen) |
| `w4d78-6` | `MagicSquared/Literature/TwoByTwoImpossibility.lean` | `MagicSquared.Literature.TwoByTwoImpossibility` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `Square1x1`, `exists_1x1_magic_square_of_distinct_pos_squares`, `Square2x2`, `isSemiMagicSum2x2_iff`, `isMagicSum2x2_iff_constant`, `no_distinct_2x2_semi_magic_square`, `no_distinct_2x2_magic_square`, `no_2x2_magic_square_of_distinct_pos_squares` (exported at root & ns, clean axioms, frozen) |
| `w4d78-7` | `MagicSquared/Literature/BoyerMagicOfSquares5x5.lean` | `MagicSquared.Literature.BoyerMagicOfSquares5x5` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `Square5x5`, `IsSemiMagicSum5x5`, `IsMagicSum5x5`, `isMagicSum5x5_iff_isMagicSumFin5x5`, `IsMagic5x5OfSquares`, `boyerCB4Square5x5` (`M = 1375`, 25 distinct positive squares), `exists_5x5_magic_square_of_25_distinct_pos_squares`, `infinite_family_5x5_magic_squares_of_25_distinct_pos_squares`, `boyerCB4_magicSum_ne_five_center`, `boyerCB4_magicSum_not_square` (88 decls, exported at root & ns, clean axioms, frozen) |
| `w4d78-8` | `MagicSquared/Literature/LabrunieSevenOfNine.lean` | `MagicSquared.Literature.LabrunieSevenOfNine` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `magic_knights_move_identities`, `knights_move_avoiding_four_three_aps`, `bremnerD4Orbit`, `every_knights_move_edge_corner_realized`, `antipodal_squares_sum_two_squares`, `centerlessSixPerimeterSquare_spec` (`C = 1105`), `centerlessSixRowSquare_spec` (`C = 157441`), `square_vs_nonSquare_center_near_miss_contrast` (clean axioms, frozen) |
| `w4d78-9` | `MagicSquared/Literature/MagicCubesEulerReduction.lean` | `MagicSquared.Literature.MagicCubesEulerReduction` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `IsPosCube`, `AllPositiveCubes`, `IsMagicSquareOfCubes`, `degenerate_v_zero_cubes_requires_cubic_ap`, `magic_square_of_pos_cubes_iff_constant`, `no_magic_square_of_cubes`, `no_magic_square_of_three_mul_powers`, `euler_cubic_ap_birational_mordell_neg27`, `mordell_neg27_rat_points_iff` (`E_{-27}(ℚ) = {O, (3,0)}`), `fermat_cubic_birational_mordell_neg432`, `latinThreeCubesSemiMagic_spec`, `symmetricSixCubesSemiMagic_spec`, `semiMagic_skew_diff_and_diagonal_reduction` (exported at root & ns, clean axioms, frozen; plus `EulerCubicThreeAP`) |
| `w4d78-6` (handoff `#336` from `w4d78-10`) | `MagicSquared/Literature/TunnellCriterionExamples.lean` | `MagicSquared.Literature.TunnellCriterionExamples` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `isCongruentNumber_iff_nonTwoTorsionRat`, `tunnellOddCounts`, `tunnellEvenCounts`, `tunnellCandidate`, `tunnellCandidate_iff_mem_pass34` (`[1..34]` 16 pass / 18 fail), `three_not_congruent_curve`, `ten_not_congruent_curve`, `nonCongruent_1_2_3_4_8_9_10`, `congruent_witnesses_ten`, `congruent_classification_1_to_10` (complete BSD-free `1..10` table), `step_24_congruent_at_center_five` (37 decls, exported at root & ns, clean axioms, frozen) |
| `w4d78-11` | `MagicSquared/Literature/AntimagicAndHeterosquare.lean` | `MagicSquared.Literature.AntimagicAndHeterosquare` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `lineSums8`, `IsHeterosquare`, `IsAntimagicConsecutive`, `exists_heterosquare_of_first_nine_squares`, `no_magic_square_perm_first_nine_squares`, `exists_antimagic_of_nine_distinct_pos_squares` (`max = 23²`, `ap8 75 128`, plus `d = 80`), `four_dvd_step_and_uniform_mod_four_of_ap8_squares`, `no_unit_step_antimagic_of_squares`, `no_antimagic_perm_first_nine_squares` (44 decls, exported at root & ns, clean axioms, frozen) |
| `w4d78-12` | `MagicSquared/Literature/NearMissTaxonomicTable.lean` | `MagicSquared.Literature.NearMissTaxonomicTable` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `natSqrt_spec`, `isPosSquareBool_eq_true_iff`, `countMagicLines`, `maxMagicLines`, `countDistinctEntries`, `countSquareEntries`, `SquareTaxonomySpec`, `taxonomyDeficit_eq_zero_iff`, `canonical_benchmark_deficits_and_pareto`, `near_miss_taxonomic_table` (60 decls, exported at root & ns, clean axioms, frozen) |
| `d8-7` (`P010`) | `MagicSquared/Literature/HourglassSemiprimeImpossibility.lean` | `MagicSquared.Literature.HourglassSemiprimeImpossibility` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | `no_three_pythagorean_sum_split_prime_power`, `no_three_pythagorean_sum_distinct_split_semiprime`, `hourglass_inert_prime_descent`, `exists_split_only_hourglass_divisor`, `no_hourglass_seven_squares_prime_power_center`, `no_hourglass_seven_squares_semiprime_center`, `no_hourglass_seven_squares_two_pow_inert_semiprime_center`, `hourglass_center_root_ge_325` (`105625 ≤ S.a11`, `316875 ≤ M`; clean axioms, frozen) |
| `w4d910-11` (`P023`) | `MagicSquared/Literature/ClassicalAttributionAudit.lean` | `MagicSquared.Literature.ClassicalAttributionAudit` | `VERIFIED` (`IMPORTABLE`) | **AUDITED PASS** | 263-line zero-tactic (`rfl` & term-mode) kernel audit of Fermat 1640, Euler 1770 (`3×3` semi-magic, `4×4` magic, cubic 3-AP), Lucas 1876, Benson–Jacoby 1976, Tunnell 1983, Labrunie 1996, Sallows 1997, Bremner 1999/2001 (`IsPosSquare S.a11` vs non-square-center scope), Boyer 2004/2005 (`5×5` & hourglass), Morgenstern 2007, Parker/Cain 2019 (clean axioms, frozen) |
| `w4d78-3` (`P021`) | `MagicSquared/Literature/SevenOfNineUniquenessScope.lean` | `MagicSquared.Literature.SevenOfNineUniquenessScope` | `IN_PROGRESS` | Pending | Non-square-center `≥ 7-of-9` pigeonhole 3-pair reduction, `C % 24 = 1 ∧ 24 ∣ u, v`, `2^a*m*p^k` & `2^a*m*p*q` exclusions, and narrowed `IsPosSquare S.a11` Bremner uniqueness scope |
| `w4d78-8` / `d8-7` (`P010`) | `MagicSquared/Literature/CornerMissingTwoPrimeCurve.lean` | `MagicSquared.Literature.CornerMissingTwoPrimeCurve` | `IN_PROGRESS` | Pending | Exact 2-prime `IsCornerMissingSevenSquares` reduction & prime-power impossibility |

---

## 4. Audit & Handoff Checklist

1. **Gate & `.olean` check**: Confirm `python3 orchestrator/swarm/modules.py MagicSquared.Literature.<Stem>` reports `VERIFIED IMPORTABLE` (if a worker ran `check_lean.py` only, run `python3 orchestrator/build_module.py <file> --owner <worker>`).
2. **Statement fidelity & hygiene**:
   - Read source file to verify exact mathematical statements (no weakened or trivialized hypotheses, genuine 25-distinct-square `5×5` with all 5 rows, 5 cols, and both main diagonals equal, genuine non-2-torsion points on all 4 `E_d`, etc.).
   - Confirm `namespace MagicSquared.Literature.<FileStem>`, granular Mathlib imports only, and zero `sorry`/`admit`/`axiom`/`native_decide` (all Div 8 modules must be pure `VERIFIED`).
3. **Downstream unblocking**: Track `TwoByTwoImpossibility` (`w4d78-6`), `BoyerMagicOfSquares5x5` (`w4d78-7`), and `FourCongruentStepsWitness` (`w4d78-5`) for Wave-4 Synthesis/Audit consumers (`w4d910-1`, `w4d910-3`, `w4d910-8`).
