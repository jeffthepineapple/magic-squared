import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Certificates.CheckerSoundness
import MagicSquared.Certificates.Shard01
import MagicSquared.Certificates.Shard02
import MagicSquared.Certificates.Shard03
import MagicSquared.Certificates.Shard04
import MagicSquared.Certificates.Shard05
import MagicSquared.Certificates.Shard06
import MagicSquared.Certificates.Shard07
import MagicSquared.Certificates.Shard08
import MagicSquared.Certificates.Shard09
import MagicSquared.Certificates.Shard10
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Bounded Impossibility (`c > 50,000`, `a₁₁ > 2,500,000,000`, `M > 7,500,000,000`)

This module stitches the ten contiguous computational certificate shards (`Shard01`..`Shard10`,
covering `1 ≤ c ≤ 50000` with zero gaps) together with the unconditional sieve soundness theorem
`checkCenterCandidate_sound` and the primitive divisor reduction `exists_primitive_divisor_of_magic`
to establish unconditional certified lower bounds on any `3×3` magic square of distinct positive
squares:

1. `no_candidate_le_50000`: `checkCenterCandidate c = false` for all `1 ≤ c ≤ 50000`.
2. `no_primitive_magic_center_le_50000`: every primitive positive root square `R` whose squares
   form a magic square of distinct positive squares satisfies `50000 < R.r11`.
3. `no_magic_square_center_root_le_50000`: every `S` satisfying `IsMagicSquareOfSquares S` with
   `S.a11 = (c : ℤ) ^ 2` satisfies `50000 < c` (primitive or non-primitive).
4. `center_entry_gt_2500000000`: every `S` satisfying `IsMagicSquareOfSquares S` has center entry
   `2500000000 < S.a11`.
5. `magic_sum_gt_7500000000`: every `S` satisfying `IsMagicSquareOfSquares S` with magic sum `M`
   has `7500000000 < M`.
-/

namespace MagicSquared.Certificates

/-- Contiguous ten-shard synthesis: no integer `c` in `[1, 50000]` passes `checkCenterCandidate`. -/
theorem no_candidate_le_50000 :
    ∀ c : ℕ, 1 ≤ c → c ≤ 50000 → checkCenterCandidate c = false := by
  intro c h1 h50000
  by_cases h01 : c ≤ 5000
  · exact shard_01_no_candidate c h1 h01
  · by_cases h02 : c ≤ 10000
    · exact shard_02_no_candidate c (by omega) h02
    · by_cases h03 : c ≤ 15000
      · exact shard_03_no_candidate c (by omega) h03
      · by_cases h04 : c ≤ 20000
        · exact shard_04_no_candidate c (by omega) h04
        · by_cases h05 : c ≤ 25000
          · exact shard_05_no_candidate c (by omega) h05
          · by_cases h06 : c ≤ 30000
            · exact shard_06_no_candidate c (by omega) h06
            · by_cases h07 : c ≤ 35000
              · exact shard_07_no_candidate c (by omega) h07
              · by_cases h08 : c ≤ 40000
                · exact shard_08_no_candidate c (by omega) h08
                · by_cases h09 : c ≤ 45000
                  · exact shard_09_no_candidate c (by omega) h09
                  · exact shard_10_no_candidate c (by omega) h50000

/-- Including `c = 0`, no natural number `c ≤ 50000` passes `checkCenterCandidate`. -/
theorem no_candidate_le_50000_of_le :
    ∀ c : ℕ, c ≤ 50000 → checkCenterCandidate c = false := by
  intro c hle
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · exact checkCenterCandidate_zero
  · exact no_candidate_le_50000 c hpos hle

/-- **Primitive Certified Center Root Bound.** Every primitive positive `3×3` magic square of
distinct positive squares has center root `R.r11 > 50000`. -/
theorem no_primitive_magic_center_le_50000 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      50000 < R.r11 := by
  intro R hpos hprim hmagic
  rcases Nat.lt_or_ge 50000 R.r11 with hgt | hle
  · exact hgt
  · exfalso
    have hr11 : 1 ≤ R.r11 := hpos.2.2.2.2.1
    have htrue : checkCenterCandidate R.r11 = true :=
      checkCenterCandidate_sound R hpos hprim hmagic
    have hfalse : checkCenterCandidate R.r11 = false :=
      no_candidate_le_50000 R.r11 hr11 hle
    rw [htrue] at hfalse
    cases hfalse

/-- **Unconditional Certified Center Root Bound.** Every `3×3` magic square of distinct positive
squares (primitive or scaled) with center `S.a11 = c²` satisfies `50000 < c`. -/
theorem no_magic_square_center_root_le_50000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 50000 < c := by
  intro S hS c hc
  exact center_gt_of_check_range_false 50000 no_candidate_le_50000 S hS c hc

/-- Alias matching the canonical target identifier `no_magic_square_center_le_bound`. -/
theorem no_magic_square_center_le_bound :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 50000 < c :=
  no_magic_square_center_root_le_50000

/-- **Unconditional Certified Center Entry Bound.** Every `3×3` magic square of distinct positive
squares has center entry strictly greater than `50000² = 2,500,000,000`. -/
theorem center_entry_gt_2500000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 2500000000 < S.a11 := by
  intro S hS
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : 50000 < R.r11 := no_primitive_magic_center_le_50000 R hpos hprim hmagic
  have hr_int : (50001 : ℤ) ≤ (R.r11 : ℤ) := by omega
  have hg_int : (1 : ℤ) ≤ (g : ℤ) := by omega
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [ha11] at hscale
  have hg_sq : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
  have hr_sq : (2500000000 : ℤ) < (R.r11 : ℤ) ^ 2 := by nlinarith
  have hprod : (R.r11 : ℤ) ^ 2 ≤ (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 := by
    have hsub : 0 ≤ ((g : ℤ) ^ 2 - 1) * (R.r11 : ℤ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  linarith

/-- **Unconditional Certified Magic Sum Bound.** Every `3×3` magic square of distinct positive
squares has magic sum strictly greater than `3 × 50000² = 7,500,000,000`. -/
theorem magic_sum_gt_7500000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 7500000000 < M := by
  intro S M hS hM
  have hcen : 2500000000 < S.a11 := center_entry_gt_2500000000 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- Negated existential form: no `3×3` magic square of distinct positive squares has center entry
`S.a11 ≤ 2,500,000,000`. -/
theorem not_exists_magic_square_center_le_2500000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 2500000000 := by
  rintro ⟨S, hS, hle⟩
  have hgt : 2500000000 < S.a11 := center_entry_gt_2500000000 S hS
  linarith

/-- Negated existential form: no `3×3` magic square of distinct positive squares has magic sum
`M ≤ 7,500,000,000`. -/
theorem not_exists_magic_square_sum_le_7500000000 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ, IsMagicSquareOfSquares S ∧ IsMagicSum S M ∧ M ≤ 7500000000 := by
  rintro ⟨S, M, hS, hM, hle⟩
  have hgt : 7500000000 < M := magic_sum_gt_7500000000 S M hS hM
  linarith

end MagicSquared.Certificates

export MagicSquared.Certificates
  (no_candidate_le_50000 no_candidate_le_50000_of_le
   no_primitive_magic_center_le_50000 no_magic_square_center_root_le_50000
   no_magic_square_center_le_bound center_entry_gt_2500000000
   magic_sum_gt_7500000000 not_exists_magic_square_center_le_2500000000
   not_exists_magic_square_sum_le_7500000000)
