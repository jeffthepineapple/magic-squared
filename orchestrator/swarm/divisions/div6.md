# Division 6: Infinite Descent & Subfamilies (`lead-6`)

## Scope
Fermat-style infinite descent obstructions (`a^4 - b^4 ≠ c^2`, non-square steps `d ≠ w^2`, non-double-square steps `d ≠ 2*w^2`), impossibility of opposite fourth powers and `3 × 3` magic squares of fourth / `4k`-th powers, squarefree step core & primitive step bounds, step-product & ratio obstructions, minimum-entry edge localization (`1` only on edge -> negative Pell), disjointness of all 8 Pythagorean legs, equivalence of non-negative and positive magic squares of squares (`0` excluded), root sum/ratio bounds, and primitive `gcd(C, u, v) = 1` coprimality in `MagicSquared/Descent/`.

## Active Worker Roster & Module Status

| Card | Worker | Target File | Module | Status | Key Theorems / Audit Notes |
|------|--------|-------------|--------|--------|----------------------------|
| 6A | `d6a-1` | `MagicSquared/Descent/FermatDiffFourth.lean` | `MagicSquared.Descent.FermatDiffFourth` | VERIFIED (`IMPORTABLE`) | Audited: `not_fermat_diff_42`, `not_fermat_diff_42_nat`, `not_fourth_eq_fourth_add_sq` (exact, zero sorry, standard axioms) |
| 6B | `d346b-4` | `MagicSquared/Descent/NoSquareStep.lean` | `MagicSquared.Descent.NoSquareStep` | VERIFIED (`IMPORTABLE`) | Audited: `no_step_is_square`, `no_lucas_step_is_square`, `not_isSquare_step`, `not_isSquareInt_step` (exact, zero sorry, standard axioms) |
| 6C | `d6a-2` | `MagicSquared/Descent/NoDoubleSquareStep.lean` | `MagicSquared.Descent.NoDoubleSquareStep` | VERIFIED (`IMPORTABLE`) | Audited: `no_step_is_double_square`, `no_pythagorean_prod_eq_sq`, `no_int_step_is_signed_double_square` (exact, zero sorry, standard axioms) |
| 6D | `d346b-5` | `MagicSquared/Descent/NoOppositeFourthPowers.lean` | `MagicSquared.Descent.NoOppositeFourthPowers` | VERIFIED (`IMPORTABLE`) | Audited: `no_opposite_fourth_powers`, `no_antipodal_entry_fourth_powers`, `no_opposite_four_mul_powers` (exact, zero sorry, standard axioms, root-exported) |
| 6E | `d346b-6` | `MagicSquared/Descent/MagicSquareOfFourthPowersImpossible.lean` | `MagicSquared.Descent.MagicSquareOfFourthPowersImpossible` | VERIFIED (`IMPORTABLE`) | Audited: `IsPosFourthPower`, `AllPositiveFourthPowers`, `no_magic_square_of_fourth_powers`, `no_magic_square_of_four_mul_powers` (exact, zero sorry, standard axioms, root-exported) |
| 6F | `d346b-7` | `MagicSquared/Descent/SquarefreeCoreBounds.lean` | `MagicSquared.Descent.SquarefreeCoreBounds` | VERIFIED (`IMPORTABLE`) | Audited: `exists_step_squarefree_core`, `primitive_step_ge_24`, `primitive_step_ne_72_144_288_576`, `primitive_step_quotient_exclusions`, `step_ne_24_48_72_96`, `primitive_step_ge_120` (exact, zero sorry, standard axioms) |
| 6G | `d6a-3` | `MagicSquared/Descent/MinimumEntryEdgeOnly.lean` | `MagicSquared.Descent.MinimumEntryEdgeOnly` | VERIFIED (`IMPORTABLE`) | Audited: `normalized_a21_strict_min`, `normalized_other_entries_ne_one`, `negative_pell_of_one_mem_normalized`, `one_mem_magic_edge_and_negative_pell` (exact, zero sorry, standard axioms) |
| 6H | `d6a-4` | `MagicSquared/Descent/NoSharedPythagoreanLeg.lean` | `MagicSquared.Descent.NoSharedPythagoreanLeg` | VERIFIED (`IMPORTABLE`) | Audited: `no_shared_pythagorean_leg`, `eight_pythagorean_legs_distinct`, `eight_pythagorean_legs_distinct_of_magic` (exact, zero sorry, standard axioms) |
| 6I | `d6a-5` | `MagicSquared/Descent/NonNegativeSquaresPrimePower.lean` | `MagicSquared.Descent.NonNegativeSquaresPrimePower` | VERIFIED (`IMPORTABLE`) | Audited: `no_zero_entry_in_nonneg_magic_square`, `isMagicSquareOfNonNegSquares_iff`, `isMagicSquareOfSquares_iff_allSquaresInt` (exact, zero sorry, standard axioms) |
| 6J | `d6a-6` | `MagicSquared/Descent/RootRatioBounds.lean` | `MagicSquared.Descent.RootRatioBounds` | VERIFIED (`IMPORTABLE`) | Audited: `root_sq_lt_two_center_sq`, `two_mul_root_lt_three_center`, `all_opposite_pairs_sum_bounds`, `root_sum_bounds` (exact, zero sorry, standard axioms) |
| 6K | `d346b-8` | `MagicSquared/Descent/StepRatioObstructions.lean` | `MagicSquared.Descent.StepRatioObstructions` | VERIFIED (`IMPORTABLE`) | Audited: `linear_step_exclusions`, `no_simultaneous_square_step_products`, `no_rational_square_step_ratio`, `no_cross_square_step_ratio` (exact, zero sorry, standard axioms) |
| 6L | `d6a-7` | `MagicSquared/Descent/CoprimeStepGCD.lean` | `MagicSquared.Descent.CoprimeStepGCD` | VERIFIED (`IMPORTABLE`) | Audited: `primitive_center_steps_coprime`, `primitive_center_root_steps_coprime`, `primitive_center_four_steps_coprime` (exact, zero sorry, standard axioms) |

## Wave-4 Division 6 Roster (`w4d456-13` .. `w4d456-18`)

| Card | Worker | Target File | Module | Status | Key Theorems / Audit Notes |
|------|--------|-------------|--------|--------|----------------------------|
| W4-6M | `w4d456-13` | `MagicSquared/Descent/NoCongruentStepOneOrTwo.lean` | `MagicSquared.Descent.NoCongruentStepOneOrTwo` | VERIFIED (`IMPORTABLE`) | Audited: `squarefreeCore`, `step_squarefreeCore_obstruction`, `no_congruent_step_core_zero_one_two`, `step_has_odd_prime_odd_exponent`, `step_exists_exact_odd_prime_pow_dvd` (exact, zero sorry, standard axioms) |
| W4-6N | `w4d456-14` | `MagicSquared/Descent/NoEqualStepSquarefreeCores.lean` | `MagicSquared.Descent.NoEqualStepSquarefreeCores` | VERIFIED (`IMPORTABLE`) | Audited: `step_twist_equivalence`, `no_both_curve_pairs_scaling_iso`, `no_twist_pattern_AABB_unsigned`, `no_twist_pattern_AABB_rat`, `no_single_twist_class_four_curves` (exact, zero sorry, standard axioms) |
| W4-6O | `w4d456-15` | `MagicSquared/Descent/SixthAndTwelfthPowersImpossible.lean` | `MagicSquared.Descent.SixthAndTwelfthPowersImpossible` | VERIFIED (`IMPORTABLE`) | Audited: `no_magic_square_of_powers_of_four_dvd`, `no_magic_square_of_twelfth_powers`, `sixth_power_center_root_ge_65`, `sixth_power_center_entry_ge_75418890625`, `sixth_power_magic_sum_ge_226256671875` (exact, zero sorry, standard axioms) |
| W4-6P | `w4d456-16` | `MagicSquared/Descent/PellCornerAndEdgeEquations.lean` | `MagicSquared.Descent.PellCornerAndEdgeEquations` | VERIFIED (`IMPORTABLE`) | Audited: `four_pell_equations`, `four_chord_norm_equations`, `gcd_r01_r21_eq_gcd_r11_r21`, `four_antipodal_gcd_laws`, `primitive_four_antipodal_gcds_pairwise_coprime`, `normalized_min_root_pell_and_gcd` (exact, zero sorry, standard axioms) |
| W4-6Q | `w4d456-17` | `MagicSquared/Descent/PythagoreanLegGapBounds.lean` | `MagicSquared.Descent.PythagoreanLegGapBounds` | VERIFIED (`IMPORTABLE`) | Audited: `normalized_pythagorean_legs_eq_perimeter_roots`, `primitive_normalized_legs_parity_and_twelve_dvd`, `leg_gap_strict_ordering_of_steps`, `normalized_leg_gap_strict_ordering`, `exists_primitive_normalized_pythagorean_leg_gaps` (exact, zero sorry, standard axioms) |
| W4-6R | `w4d456-18` | `MagicSquared/Descent/StepSumAndDifferenceBounds.lean` | `MagicSquared.Descent.StepSumAndDifferenceBounds` | VERIFIED (`IMPORTABLE`) | Audited: `four_mul_step_prod_lt_center_pow_four`, `four_mul_abs_step_prod_lt_center_pow_four`, `four_mul_dvd_step_prod_lt_center_root_pow_eight_of_magic` (exact, zero sorry, standard axioms) |

## Wave-4 v2 Dynamic Frontier Extensions (`MagicSquared/Descent/*`)

| Path | Worker | Target File | Module | Status | Planned Scope / Audit Notes |
|------|--------|-------------|--------|--------|-----------------------------|
| `P003` | `w4d456-16` | `MagicSquared/Descent/P2QAntipodalGCDRigidity.lean` | `MagicSquared.Descent.P2QAntipodalGCDRigidity` | VERIFIED (`IMPORTABLE`) | Audited (#317): `gcd_add_sub_eq_gcd_of_odd_sum`, `primitive_normalized_antipodal_gcds_eq_leg_gcds`, `primitive_two_prime_power_antipodal_gcd_structure`, `p_pow_q_no_top_p_pow_antipodal_gcd`, `p_sq_q_antipodal_gcds_perm_and_prod` (`Perm [1, 1, p, q]`, exact, zero sorry, std axioms) |
| `P007` | `w4d456-15` | `MagicSquared/Descent/FourthPowerSubpatternBounds.lean` | `MagicSquared.Descent.FourthPowerSubpatternBounds` | VERIFIED (`IMPORTABLE`) | Audited (#311): `negative_pell_fourth_power_iff`, `no_knights_move_fourth_powers`, `no_two_edges_fourth_powers`, `edge_fourth_power_unique`, `one_mem_other_edges_not_fourth_powers`, `fourth_power_entries_length_le_four`, `fourth_power_filter_and_complement_bounds` (exact, zero sorry, std axioms) |
| `P007` | `w4d78-9` | `MagicSquared/Descent/EulerCubicThreeAP.lean` | `MagicSquared.Descent.EulerCubicThreeAP` | VERIFIED (`IMPORTABLE`) | Audited: elementary Eisenstein `ℤ[ω]` infinite descent `parameterization_sq_add_three_sq_eq_cube`, `euler_no_nontrivial_three_ap_cubes`, `euler_cubic_three_ap_eq`, `three_ap_cubes_iff`, `three_ap_pos_cubes_iff` (root-exported, zero NumberField/ℝ/ℂ imports, zero sorry, std axioms) |
| `P010` | `w4d456-17` | `MagicSquared/Descent/EdgeMissingEightOfNineObstructions.lean` | `MagicSquared.Descent.EdgeMissingEightOfNineObstructions` | VERIFIED (`IMPORTABLE`) | Audited (#339): `oppEdgeMissing_iff_transpose_hourglass`, `corner_squares_inert_prime_sq_descent`, `strip_inert_three_pythagorean_sum`, `no_three_pythagorean_sum_prime_power`, `no_three_pythagorean_sum_semiprime`, `no_three_pythagorean_sum_le_1524`, `no_edgeMissing_two_pow_inert_prime_power_center`, `no_edgeMissing_two_pow_inert_semiprime_center`, `pure_edgeMissing_center_root_gt_1524` (`1524 < c`, `2325625 ≤ S.a11`, exact, zero sorry, std axioms) |
| `P012` | `w4d456-18` | `MagicSquared/Descent/AlgebraicEnvelopeLowerBound.lean` | `MagicSquared.Descent.AlgebraicEnvelopeLowerBound` | VERIFIED (`IMPORTABLE`) | Audited (#342): `step_sum_pow_eight_sub_108_step_prod_sq`, `octic_step_prod_lt_center_pow_eight`, `octic_dvd_step_prod_lt_center_root_pow_sixteen`, `algebraic_center_root_lt_7585_mem` (`[5125, 5185, 5365, 5945, 6625, 6845]`), `algebraic_center_root_ge_5125`, `algebraic_center_root_gt_5000`, `algebraic_center_entry_ge_26265625`, `algebraic_magic_sum_ge_78796875` (zero search, zero `native_decide`, exact, std axioms) |

## Wave-5 Infinite-Family & Descent Extensions (`MagicSquared/Descent/*`)

| Path | Worker | Target File | Module | Status | Planned Scope / Audit Notes |
|------|--------|-------------|--------|--------|-----------------------------|
| `P019` | `w4d456-17` | `MagicSquared/Descent/GlobalDescentInvariants.lean` | `MagicSquared.Descent.GlobalDescentInvariants` | VERIFIED (`IMPORTABLE`) | Audited (#404): `no_magic_square_of_center_descent`, `no_magic_square_of_measure_descent`, `exists_minimal_normalized_primitive_criminal`, `primitive_ray_minimal_center`, `halfPoint_kleinFour_leg_formulas`, `no_shared_square_preimage_abscissa`, `abscissa_splitting_obstruction` (exact, zero sorry, std axioms) |
| `P019` | `w4d456-18` | `MagicSquared/Descent/BarningPellTreeAndDescent.lean` | `MagicSquared.Descent.BarningPellTreeAndDescent` | VERIFIED (`IMPORTABLE`) | Audited (#401): `pellDown_properties`, `barning_branches_preserve`, `orderedThreeAP_barning_decomposition`, `orderedThreeAP_center_ge_five_gcd`, `orderedThreeAP_nonroot_center_ge_thirteen_gcd`, `pell_center_splitting_and_depth_obstruction`, `perimeterRootProd_sq_eq_octic_product`, `entryProd_strict_height_bounds` (exact, zero sorry, std axioms) |
| `P019` | `w4d456-16` | `MagicSquared/Descent/ReducedPellAndDuplicationHeight.lean` | `MagicSquared.Descent.ReducedPellAndDuplicationHeight` | VERIFIED (`IMPORTABLE`) | Audited (#399): `reduced_pell_center_ge_five`, `four_antipodal_gcds_five_mul_le_center`, `four_chord_product_bounds`, `reduced_duplication_abscissa_coprime`, `primitive_four_reduced_duplication_heights`, `two_prime_power_antipodal_gcds_perm_and_height`, `p_sq_q_reduced_pell_and_height` (exact, zero sorry, std axioms) |

## Downstream Synthesis & Audit Watchlist (All Gated & `VERIFIED`)
- `d9b-3` (`GrandObstructions.lean`, `@lead-9`): `VERIFIED` (#122)
- `d9b-4` (`ReducedConjectureEquivalence.lean`, `@lead-9`): `VERIFIED` (#117)
- `d9b-5` (`PowerAndVariantTable.lean`, `@lead-9`): `VERIFIED` (#139)
- `d9b-6` (`Audit.lean`, `@lead-10`): `VERIFIED` (#134)

## Audit Checklist (Per `DONE` Report)
1. Confirm `python3 orchestrator/swarm/modules.py MagicSquared.Descent.<Stem>` reports `VERIFIED IMPORTABLE` (if worker ran `check_lean.py` only, gate via `python3 orchestrator/build_module.py <file> --owner <worker>`).
2. Read the `.lean` file and inspect theorem headers:
   - Exact mathematical fidelity (no weakened/vacuous hypotheses, canonical `IsMagicSquareOfSquares` / `RootSquare3x3` / `lucasSquare`).
   - Granular Mathlib imports only (no `import Mathlib` or `import Mathlib.Tactic`).
   - Clean namespace `MagicSquared.Descent.<FileStem>`, zero `sorry`/`admit`/`axiom`/`native_decide`.
3. Update table above, wake any waiting downstream Div 6 / Div 9 / Div 10 workers if needed, and post concise milestone rollups to `@coordinator` when major Div 6 theorems / batches gate.
