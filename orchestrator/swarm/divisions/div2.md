# Division 2: Modular & p-adic Obstructions (`lead-2`)

- **Lead**: `lead-2`
- **Workers overseen**: `d2a-1..6`, `d2b-1..4` (Wave 1–3: 10/10 complete); `w4d12-5..11` (Wave 4: 7/7 complete; Wave 4+ & Wave 5 `P004`, `P016`, `P017`, `P022`: 7/7 complete)
- **Owned targets**: New modules under `MagicSquared/Modular/*.lean` + `search/residue_cover.py`
- **Status**: **COMPLETE** across Waves 1–5 (`43/43` `MagicSquared.Modular.*` modules `VERIFIED`, `IMPORTABLE`, SHA-256 frozen, & line-by-line statement-audited: 20 baseline + 9 Wave 1–3 + 7 Wave 4 + 7 Wave 4+/5 Frontier; plus `search/residue_cover.py` & `telemetry/residue_constraints.json` `VERIFIED`).

---

## 1. Frozen Baseline Modules (`VERIFIED` & `IMPORTABLE` — DO NOT EDIT)

All 20 baseline modules in `MagicSquared/Modular/` are verified, axiom-clean, and frozen:

| Module | Namespace | Key Exported Declarations |
| :--- | :--- | :--- |
| `MagicSquared.Modular.Mod5` | *(top-level)* | `zmod5_lucas_squares_step_prod_zero`, `five_dvd_step_prod` |
| `MagicSquared.Modular.Mod7` | `MagicSquared.Mod7` | `lucasAllSquaresMod7_iff`, `seven_dvd_u_or_v`, `seven_dvd_four_steps_prod`, `seven_dvd_all_entries_of_center_dvd` |
| `MagicSquared.Modular.Mod8Roots` | *(top-level)* | `odd_sq_mod_eight`, `coprime_six_sq_mod_24`, `primitive_sum_all_entries_mod_24` |
| `MagicSquared.Modular.Mod9` | `MagicSquared.Modular.Mod9` | `lucasAllSquaresMod9_iff`, `three_dvd_uv_of_lucas`, `two_hundred_forty_three_dvd_step_prod_of_lucas`, `not_three_dvd_entries_of_magic` |
| `MagicSquared.Modular.Mod11` | `MagicSquared.Modular.Mod11` | `allLucasSquaresMod11_iff`, `dvd_u_or_dvd_v_of_allSquaresInt`, `magic_square_eleven_dichotomy` |
| `MagicSquared.Modular.Mod13` | *(top-level)* | `lucas_mod13_iff`, `lucas_thirteen_dvd_u_or_v`, `magicSquare_thirteen_dvd_center_iff_exists_entry` |
| `MagicSquared.Modular.Mod16` | `MagicSquared.Modular.Mod16` | `allLucasSquaresMod16_iff`, `lucas_eight_dvd_params`, `lucas_sixteen_dvd_one_step`, `magic_square_of_squares_mod16` |
| `MagicSquared.Modular.Mod17` | `MagicSquared.Modular.Mod17` | `mod17_survivor_law_iff`, `lucas_mod17_dvd_u_or_v_of_not_dvd_C`, `lucas_mod17_dvd_prod_steps` |
| `MagicSquared.Modular.Mod19` | `MagicSquared.Modular.Mod19` | `mod19_classification`, `mod19_lucas_dvd_u_or_v`, `mod19_magic_dvd_center_iff_exists_dvd_entry` |
| `MagicSquared.Modular.Mod23` | `MagicSquared.Modular.Mod23` | `allLucasSquaresMod23_iff`, `magicSquare_mod23_step_dvd`, `magicSquare_mod23_center_dvd` |
| `MagicSquared.Modular.Mod24` | *(top-level)* | `primitive_all_roots_coprime_six`, `twenty_four_dvd_sq_sub_one`, `twenty_four_dvd_steps` |
| `MagicSquared.Modular.Mod25` | `MagicSquared.Modular.Mod25` | `allLucasSquaresMod25_iff`, `lucas_twentyfive_dvd_uv`, `lucas_625_dvd_four_steps_of_not_five_dvd_C`, `magicSquare_mod25_dichotomy` |
| `MagicSquared.Modular.Mod27` | `MagicSquared.Modular.Mod27` | `allLucasSquares27_iff`, `lucas_squares_243_dvd_prod`, `lucas_squares_center_div3_forces_27_dvd_uv`, `magic_square_mod27_laws` |
| `MagicSquared.Modular.Mod29` | `MagicSquared.Modular.Mod29` | `lucas_mod29_survivor_iff`, `lucas_dvd_29_of_magic`, `magic_square_dvd_29` |
| `MagicSquared.Modular.Mod32` | `MagicSquared.Modular.Mod32` | `lucas_oddCenter_allSq32_iff`, `lucas_allPositiveSquares_step_div16`, `lucas_mod32_sharpness` |
| `MagicSquared.Modular.PrimeMod4` | *(top-level)* | `prime_three_mod_four_dvd_three_ap_legs`, `prime_three_mod_four_dvd_all_roots`, `primitive_center_primes_one_mod_four` |
| `MagicSquared.Modular.PrimeThreeModEight` | *(top-level)* | `two_not_isSquare_of_mod_eight_three`, `primitive_no_root_divisible_by_prime_three_mod_eight` |
| `MagicSquared.Modular.PrimeFiveModEight` | *(top-level)* | `not_isSquare_two_of_mod_eight_eq_five`, `prime_five_mod_eight_opposite_pair`, `prime_five_mod_eight_magic_lucas` |
| `MagicSquared.Modular.TwoAdicValuations` | `TwoAdicValuations` | `roots_odd_of_primitive`, `eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas` |
| `MagicSquared.Modular.Ultrametric` | `MagicSquared.Ultrametric` | `vp`, `vp_add_eq_min_of_ne`, `odd_prime_valuation_three_min`, `odd_prime_valuation_not_all_distinct`, `odd_prime_valuation_at_most_two_values` |

---

## 2. Active Wave Worker Tracker (`d2a-*`, `d2b-*`)

| Worker | Card | Target File | Gate Status | Audit Status | Key Theorems / Notes |
| :--- | :---: | :--- | :---: | :---: | :--- |
| `d2a-1` | 2U | `MagicSquared/Modular/Mod37.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `lucas_mod37_survivor_iff`, `card_lucasAllSquaresMod37_center_one` (17), `card_lucasAllSquaresMod37_center_zero` (109), `lucas_dvd_37_product_of_magic`, `magic_square_37_dvd_center_iff_exists_entry` |
| `d2a-2` | 2V | `MagicSquared/Modular/Mod41.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `lucas_mod41_survivor_iff`, `lucas_mod41_of_nodup`, `lucas_mod41_dichotomy_int`, `magic_square_mod41_dichotomy` |
| `d2a-3` | 2W | `MagicSquared/Modular/Mod43And59.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `dvd_any_root_iff_dvdAll_of_mod_eight_three`, `primitive_small_primes_three_mod_eight_excluded` (`3,11,19,43,59,67,83`), `primitive_roots_coprime_seven_primes_prod` |
| `d2a-4` | 2X | `MagicSquared/Modular/ThreeAdicValuations.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `primitive_three_not_dvd_r11`, `three_adic_steps_min_ge_one`, `three_adic_steps_count_eq_three`, `eighty_one_dvd_step_prod`, `two_hundred_forty_three_dvd_step_prod`, `three_dvd_center_shifts_step_valuations` |
| `d2a-5` | 2Y | `MagicSquared/Modular/FiveAdicValuations.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `five_adic_step_valuation_sum_ge_one`, `five_adic_step_valuation_dichotomy`, `five_adic_mod25_dichotomy` (`25 ∣ C` or `1 ≤ min`) |
| `d2a-6` | 2Z | `MagicSquared/Modular/SevenAdicValuations.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `not_seven_dvd_center_root`, `seven_adic_steps_dichotomy`, `primitive_seven_adic_valuations`, `primitive_dichotomy_steps_or_corner_div49` |
| `d2b-1` | 2AA | `MagicSquared/Modular/ElevenThirteenAdic.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `primitive_no_root_divisible_by_eleven`, `eleven_adic_mod11_dichotomy`, `primitive_thirteen_adic_lucas`, `lucas_143_dvd_uv_and_step_prod` |
| `d2b-2` | 2AB | `MagicSquared/Modular/Mod64Steps.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `mod_eight_eq_one_iff_odd_sq_mod64`, `steps_mod32_and_prod_dichotomy`, `lucas_allPositiveSquares_evenCenter_div32_and_mod64`, `primitive_mod16_mod32_mod64_summary` (`1990656 ∣ prod`) |
| `d2b-3` | 2AC | `MagicSquared/Modular/Mod31And47.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `primitive_center_coprime_7_23_31_47_71_79`, `allLucasSquaresMod31_one_iff`, `lucas_mod31_u_eq_zero_or_v_eq_zero`, `magicSquare_thirty_one_dvd_step_prod` |
| `d2b-4` | 2AD | `search/residue_cover.py`, `telemetry/residue_constraints.json` | `VERIFIED` (0.11s) | **Audited OK** | 22 prime powers; `24 ∣ u, v`, `8,490,081,600 ∣ u*v`, `23,186,151,490,928,025,600 ∣ prod`; CRT density `1.798e-31` |

---

## 2B. Wave 4 Worker Tracker (`w4d12-5..11`)

| Worker | Target File | Gate Status | Audit Status | Key Theorems / Notes |
| :--- | :--- | :---: | :---: | :--- |
| `w4d12-5` | `MagicSquared/Modular/Mod53.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `lucas_mod53_survivor_iff`, `card_lucasAllSquaresMod53_center_one` (33), `card_lucasAllSquaresMod53_center_zero` (157), `lucas_dvd_53_product_of_magic`, `magic_square_53_dvd_center_iff_exists_entry` |
| `w4d12-6` | `MagicSquared/Modular/Mod61.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `lucas_mod61_survivor_iff`, `card_lucasAllSquaresMod61_center_one` (37), `card_lucasAllSquaresMod61_center_zero` (301), `lucas_dvd_61_product_of_magic`, `magic_square_61_dvd_center_iff_exists_entry` |
| `w4d12-7` | `MagicSquared/Modular/Mod71And79.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `primitive_center_coprime_71_79_5609`, `card_allLucasSquaresMod71_center_one` (65), `card_allLucasSquaresMod79_center_one` (65), `mod71_nodup_nonzero_step_prod_witness`, `magicSquare_seventy_one_dvd_step_or_edge`, `magicSquare_seventy_nine_dvd_step_or_edge` |
| `w4d12-8` | `MagicSquared/Modular/Mod81Steps.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `mod_three_eq_one_iff_sq_mod81`, `antipodal_signed_roots_mod81`, `step_prod_dvd_729_and_2187_iff`, `three_adic_valuation_dichotomy_of_magic`, `primitive_mod81_summary` |
| `w4d12-9` | `MagicSquared/Modular/MasterStepDivisor.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `master_uv_divisor` (`59,430,571,200 ∣ u*v`), `master_step_prod_divisor` & `master_step_prod_divisor_of_magic` (`10,874,305,049,245,244,006,400 ∣ prod`) |
| `w4d12-10` | `MagicSquared/Modular/QuadraticResidueObstruction8of9.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `AllPerimeterPositiveSquares`, `primitive_perimeter_mod24` (`C % 24 = 1`, `24 ∣ u, v`), `center_isSquareMod_of_allPerimeterSquaresMod`, `not_dvd_center_of_primitive_8of9`, `not_distinct_mod_and_dvd_step_prod_8of9`, `mod29_and_mod41_dichotomy_and_center_zero_distinct_8of9` |
| `w4d12-11` | `MagicSquared/Modular/ModCubesObstruction.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `lucasAllCubesMod9_iff` (7 survivors), `lucas_cubes_mod9_classification`, `lucas_cubes_universal_divisibility` (`27 ∣ u*v`, `19683 ∣ prod` if `3 ∤ C`), `magic_cubes_sum_dvd_iff` |

---

## 2C. Wave 4+ & Wave 5 Frontier Collaborations (`P004`, `P016`, `P017`, `P022`)

| Worker | Path | Target File | Gate Status | Audit Status | Key Theorems / Notes |
| :--- | :---: | :--- | :---: | :---: | :--- |
| `w4d12-6` | `P004` | `MagicSquared/Modular/ExtendedMasterDivisor61.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `extended_center_root_step_divisor` (`7.7332e30 ∣ c * P`), `extended_center_sq_step_divisor` (`3.8666e31 ∣ C * P`), `pure_algebraic_center_root_ge_3508`, `pure_algebraic_center_entry_ge_12306064`, `mod81_branch_center_root_gt_5715` |
| `w4d12-8` | `P016` | `MagicSquared/Modular/LocalSolvabilityAndHasse.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `isMagicSumMod_iff_lucasMod`, `hensel_odd_unit_sq_lift`, `hensel_two_pow_unit_sq_lift`, `magic_square_of_squares_mod_two_pow_iff` (`7 ≤ k`), `magic_square_of_squares_mod_three_pow_iff` (`3 ≤ k`), `exists_magic_square_of_unit_squares_mod_odd_prime_pow`, `no_local_congruence_obstruction` (`M = 128 * N^3`) |
| `w4d12-7` | `P016` | `MagicSquared/Modular/Mod59MinimalPrimeWitness.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `minimal_modulus_nodup_magic_square_of_squares` (`n = 27`), `prime_le_83_center_one_step_prod_zero_iff` (18 primes), `minimal_prime_nodup_magic_square_of_squares` (`p = 29`), `minimal_prime_nodup_magic_square_of_unit_squares` (`p = 59`), `prime_le_83_exists_unit_magic_iff` (`[59, 73, 83]`) |
| `w4d12-10` | `P017` | `MagicSquared/Modular/Mod67.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `allLucasSquaresMod67_zero_iff`, `allLucasSquaresMod67_one_iff` (41 survivors), `sixty_seven_dvd_step_prod_of_allPositiveSquares`, `magicSquare_sixty_seven_dvd_step_prod`, `not_sixty_seven_dvd_primitive_root` |
| `w4d12-9` | `P017` | `MagicSquared/Modular/CenterDependentMasterDivisor.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `mod67_sq_exponent_one_sharp`, `five_pow_four_div_gcd_dvd_step_prod`, `center_dependent_master_divisor_lucas`, `center_dependent_master_divisor_primitive`, `center_dependent_master_divisor_of_magic`, `masterD3_dvd_center_root_mul_step_prod`, `pure_modular_center_root_gt_4200` (`4201 ≤ c`) |
| `w4d12-6` | `P017` | `MagicSquared/Modular/RamifiedStepValuationJump.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `vp_even_of_lt_two_mul_vp_center`, `ramified_higher_power_jump`, `primitive_ramified_step_profile`, `master_step_divisor_mul_gcd_221`, `upgraded_center_root_step_divisor` (`3.8666e31 ∣ c * P`), `upgraded_pure_algebraic_center_root_gt_4194` (`4195 ≤ c`) |
| `w4d12-8` | `P022` | `MagicSquared/Modular/RabernEntryDivisibility.lean` | `VERIFIED` (IMPORTABLE) | **Audited OK** | `rabern_primitive_edge_not_dvd_five_mod_eight`, `rabern_primitive_edge_prime_mod_eight`, `rabern_primitive_edge_roots_mod_eight` (`r % 8 ∈ {1, 7}`), `rabern_five_mod_eight_corner_dichotomy`, `rabern_three_mod_four_corner_propagates_knight_edges`, `rabern_primitive_no_prime_dvd_outer_line`, `rabern_outer_line_two_dvd_imp_mod_twenty_four_eq_one`, `rabern_countDvd_le_three`, `rabern_countDvd_ne_two_of_mod_twenty_four_ne_one`, `rabern_entry_divisibility_summary` |

---

## 3. Audit & Unblock Protocol

1. **Gate verification**: Run `python3 orchestrator/swarm/modules.py <Module>` to confirm `VERIFIED` and `IMPORTABLE` (`.olean` built).
2. **Missing promotion gate**: If worker passed `check_lean.py` and forgot `build_module.py`, run `python3 orchestrator/build_module.py <File> --owner <worker>`.
3. **Statement fidelity**: Read full Lean file headers and theorem statements to verify:
   - No vacuous hypotheses, weakened conclusions, or altered `IsMagicSquareOfSquares` / `lucasSquare` definitions.
   - Clean namespace (`MagicSquared.Modular.<FileStem>`), granular Mathlib imports only, zero `sorry`/`admit`/`axiom`/`native_decide`.
4. **Compute targets (`search/residue_cover.py`)**: Confirm clean execution guidelines (`nice -n 10`, `≤ 2` threads, compact JSON output) and mathematical consistency with formalized `Mod*` results.
