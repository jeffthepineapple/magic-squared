import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Certificates.CheckerSoundness
import MagicSquared.Certificates.BoundedImpossibility
import MagicSquared.Certificates.Shard11
import MagicSquared.Certificates.Shard12
import MagicSquared.Certificates.Shard13
import MagicSquared.Certificates.Shard14
import MagicSquared.Certificates.Shard15
import MagicSquared.Certificates.Shard16
import MagicSquared.Certificates.Shard17
import MagicSquared.Certificates.Shard18
import MagicSquared.Certificates.Shard19
import MagicSquared.Certificates.Shard20
import MagicSquared.Certificates.Shard21
import MagicSquared.Certificates.Shard22
import MagicSquared.Certificates.Shard23
import MagicSquared.Certificates.Shard24
import MagicSquared.Certificates.Shard25
import MagicSquared.Certificates.Shard26
import MagicSquared.Certificates.Shard27
import MagicSquared.Certificates.Shard28
import MagicSquared.Certificates.Shard29
import MagicSquared.Certificates.Shard30
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Bounded Impossibility (`c > 150,000`, `a₁₁ > 22,500,000,000`, `M > 67,500,000,000`)

This module extends `MagicSquared.Certificates.BoundedImpossibility` (`1 ≤ c ≤ 50000`) by
stitching twenty additional contiguous computational certificate shards (`Shard11`..`Shard30`,
covering `50001 ≤ c ≤ 150000` with zero gaps) together with `checkCenterCandidate_sound` and
`exists_primitive_divisor_of_magic` to establish unconditional certified lower bounds on any
`3×3` magic square of distinct positive squares:

1. `no_candidate_le_150000`: `checkCenterCandidate c = false` for all `1 ≤ c ≤ 150000`.
2. `no_primitive_magic_center_le_150000`: every primitive positive root square `R` whose squares
   form a magic square of distinct positive squares satisfies `150000 < R.r11`.
3. `no_magic_square_center_root_le_150000`: every `S` satisfying `IsMagicSquareOfSquares S` with
   `S.a11 = (c : ℤ) ^ 2` satisfies `150000 < c` (primitive or non-primitive).
4. `center_entry_gt_22500000000`: every `S` satisfying `IsMagicSquareOfSquares S` has center entry
   `22500000000 < S.a11`.
5. `magic_sum_gt_67500000000`: every `S` satisfying `IsMagicSquareOfSquares S` with magic sum `M`
   has `67500000000 < M`.
-/

namespace MagicSquared.Certificates

private theorem no_candidate_50001_to_100000 :
    ∀ c : ℕ, 50001 ≤ c → c ≤ 100000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  by_cases h11 : c ≤ 55000
  · exact shard_11_no_candidate c hlo h11
  · by_cases h12 : c ≤ 60000
    · exact shard_12_no_candidate c (by omega) h12
    · by_cases h13 : c ≤ 65000
      · exact shard_13_no_candidate c (by omega) h13
      · by_cases h14 : c ≤ 70000
        · exact shard_14_no_candidate c (by omega) h14
        · by_cases h15 : c ≤ 75000
          · exact shard_15_no_candidate c (by omega) h15
          · by_cases h16 : c ≤ 80000
            · exact shard_16_no_candidate c (by omega) h16
            · by_cases h17 : c ≤ 85000
              · exact shard_17_no_candidate c (by omega) h17
              · by_cases h18 : c ≤ 90000
                · exact shard_18_no_candidate c (by omega) h18
                · by_cases h19 : c ≤ 95000
                  · exact shard_19_no_candidate c (by omega) h19
                  · exact shard_20_no_candidate c (by omega) hhi

private theorem no_candidate_100001_to_150000 :
    ∀ c : ℕ, 100001 ≤ c → c ≤ 150000 → checkCenterCandidate c = false := by
  intro c hlo hhi
  by_cases h21 : c ≤ 105000
  · exact shard_21_no_candidate c hlo h21
  · by_cases h22 : c ≤ 110000
    · exact shard_22_no_candidate c (by omega) h22
    · by_cases h23 : c ≤ 115000
      · exact shard_23_no_candidate c (by omega) h23
      · by_cases h24 : c ≤ 120000
        · exact shard_24_no_candidate c (by omega) h24
        · by_cases h25 : c ≤ 125000
          · exact shard_25_no_candidate c (by omega) h25
          · by_cases h26 : c ≤ 130000
            · exact shard_26_no_candidate c (by omega) h26
            · by_cases h27 : c ≤ 135000
              · exact shard_27_no_candidate c (by omega) h27
              · by_cases h28 : c ≤ 140000
                · exact shard_28_no_candidate c (by omega) h28
                · by_cases h29 : c ≤ 145000
                  · exact shard_29_no_candidate c (by omega) h29
                  · exact shard_30_no_candidate c (by omega) hhi

/-- Contiguous thirty-shard synthesis: no integer `c` in `[1, 150000]` passes
`checkCenterCandidate`. -/
theorem no_candidate_le_150000 :
    ∀ c : ℕ, 1 ≤ c → c ≤ 150000 → checkCenterCandidate c = false := by
  intro c h1 h150000
  by_cases h50 : c ≤ 50000
  · exact no_candidate_le_50000 c h1 h50
  · by_cases h100 : c ≤ 100000
    · exact no_candidate_50001_to_100000 c (by omega) h100
    · exact no_candidate_100001_to_150000 c (by omega) h150000

/-- Including `c = 0`, no natural number `c ≤ 150000` passes `checkCenterCandidate`. -/
theorem no_candidate_le_150000_of_le :
    ∀ c : ℕ, c ≤ 150000 → checkCenterCandidate c = false := by
  intro c hle
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · exact checkCenterCandidate_zero
  · exact no_candidate_le_150000 c hpos hle

/-- **Primitive Certified Center Root Bound (`150,000`).** Every primitive positive `3×3` magic
square of distinct positive squares has center root `R.r11 > 150000`. -/
theorem no_primitive_magic_center_le_150000 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      150000 < R.r11 := by
  intro R hpos hprim hmagic
  rcases Nat.lt_or_ge 150000 R.r11 with hgt | hle
  · exact hgt
  · exfalso
    have hr11 : 1 ≤ R.r11 := hpos.2.2.2.2.1
    have htrue : checkCenterCandidate R.r11 = true :=
      checkCenterCandidate_sound R hpos hprim hmagic
    have hfalse : checkCenterCandidate R.r11 = false :=
      no_candidate_le_150000 R.r11 hr11 hle
    rw [htrue] at hfalse
    cases hfalse

/-- **Unconditional Certified Center Root Bound (`150,000`).** Every `3×3` magic square of distinct
positive squares (primitive or scaled) with center `S.a11 = c²` satisfies `150000 < c`. -/
theorem no_magic_square_center_root_le_150000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 150000 < c := by
  intro S hS c hc
  exact center_gt_of_check_range_false 150000 no_candidate_le_150000 S hS c hc

/-- **Unconditional Certified Center Entry Bound (`22,500,000,000`).** Every `3×3` magic square of
distinct positive squares has center entry strictly greater than `150000² = 22,500,000,000`. -/
theorem center_entry_gt_22500000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 22500000000 < S.a11 := by
  intro S hS
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : 150000 < R.r11 := no_primitive_magic_center_le_150000 R hpos hprim hmagic
  have hr_int : (150001 : ℤ) ≤ (R.r11 : ℤ) := by omega
  have hg_int : (1 : ℤ) ≤ (g : ℤ) := by omega
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [ha11] at hscale
  have hg_sq : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
  have hr_sq : (22500000000 : ℤ) < (R.r11 : ℤ) ^ 2 := by nlinarith
  have hprod : (R.r11 : ℤ) ^ 2 ≤ (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 := by
    have hsub : 0 ≤ ((g : ℤ) ^ 2 - 1) * (R.r11 : ℤ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  linarith

/-- **Unconditional Certified Magic Sum Bound (`67,500,000,000`).** Every `3×3` magic square of
distinct positive squares has magic sum strictly greater than `3 × 150000² = 67,500,000,000`. -/
theorem magic_sum_gt_67500000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 67500000000 < M := by
  intro S M hS hM
  have hcen : 22500000000 < S.a11 := center_entry_gt_22500000000 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- Negated existential form: no `3×3` magic square of distinct positive squares has center entry
`S.a11 ≤ 22,500,000,000`. -/
theorem not_exists_magic_square_center_le_22500000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 22500000000 := by
  rintro ⟨S, hS, hle⟩
  have hgt : 22500000000 < S.a11 := center_entry_gt_22500000000 S hS
  linarith

/-- Negated existential form: no `3×3` magic square of distinct positive squares has magic sum
`M ≤ 67,500,000,000`. -/
theorem not_exists_magic_square_sum_le_67500000000 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ, IsMagicSquareOfSquares S ∧ IsMagicSum S M ∧ M ≤ 67500000000 := by
  rintro ⟨S, M, hS, hM, hle⟩
  have hgt : 67500000000 < M := magic_sum_gt_67500000000 S M hS hM
  linarith

end MagicSquared.Certificates

namespace MagicSquared.Certificates.BoundedImpossibility150k
export MagicSquared.Certificates
  (no_candidate_le_150000 no_candidate_le_150000_of_le
   no_primitive_magic_center_le_150000 no_magic_square_center_root_le_150000
   center_entry_gt_22500000000 magic_sum_gt_67500000000
   not_exists_magic_square_center_le_22500000000
   not_exists_magic_square_sum_le_67500000000)
end MagicSquared.Certificates.BoundedImpossibility150k

export MagicSquared.Certificates
  (no_candidate_le_150000 no_candidate_le_150000_of_le
   no_primitive_magic_center_le_150000 no_magic_square_center_root_le_150000
   center_entry_gt_22500000000 magic_sum_gt_67500000000
   not_exists_magic_square_center_le_22500000000
   not_exists_magic_square_sum_le_67500000000)
