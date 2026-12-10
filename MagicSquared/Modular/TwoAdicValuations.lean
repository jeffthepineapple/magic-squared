import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# 2-adic valuation of the step product `u * v * (u + v) * (u - v)`

* `two_pow_thirteen_dvd_step_prod_of_eight_dvd`: if `8 ∣ u` and `8 ∣ v` then
  `2 ^ 13 = 8192 ∣ u * v * (u + v) * (u - v)`.  The exponent `13` is sharp
  (`step_prod_not_dvd_16384_example`: `u = 8`, `v = 16`).
* `roots_odd_of_primitive`: every root of a primitive magic square of squares is odd.
* `eight_dvd_steps_of_primitive`: hence the Lucas steps `u = a22 - a11`, `v = a20 - a11`
  are divisible by `8`.
* `eight_thousand_one_hundred_ninety_two_dvd_step_prod`: `8192 ∣ u * v * (u + v) * (u - v)`
  for every primitive magic square of squares (also in Lucas form,
  `eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas`).
-/

namespace TwoAdicValuations

private theorem two_mul_ne_one (A : ℤ) : 2 * A ≠ 1 := by omega
private theorem two_mul_ne_neg_one (A : ℤ) : 2 * A ≠ -1 := by omega
private theorem four_mul_ne_two (A : ℤ) : 4 * A ≠ 2 := by omega
private theorem four_mul_ne_neg_two (A : ℤ) : 4 * A ≠ -2 := by omega

/-- The product `a * b * (a + b) * (a - b)` is always even. -/
theorem two_dvd_step_prod (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact ⟨k * b * (2 * k + b) * (2 * k - b), by ring⟩
  · rcases Int.even_or_odd' b with ⟨l, rfl | rfl⟩
    · exact ⟨(2 * k + 1) * l * (2 * k + 1 + 2 * l) * (2 * k + 1 - 2 * l), by ring⟩
    · exact ⟨(2 * k + 1) * (2 * l + 1) * (k + l + 1) * (2 * k - 2 * l), by ring⟩

/-- **`2 ^ 13` divisibility**: if `8 ∣ u` and `8 ∣ v`, then `8192 ∣ u * v * (u + v) * (u - v)`. -/
theorem two_pow_thirteen_dvd_step_prod_of_eight_dvd (u v : ℤ) (hu : (8 : ℤ) ∣ u)
    (hv : (8 : ℤ) ∣ v) : (8192 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  obtain ⟨t, ht⟩ := two_dvd_step_prod a b
  exact ⟨t, by linear_combination 4096 * ht⟩

/-- Sharpness of the exponent `13`: `u = 8`, `v = 16` gives `-24576 = -3 * 2 ^ 13`. -/
theorem step_prod_not_dvd_16384_example :
    (8 : ℤ) ∣ 8 ∧ (8 : ℤ) ∣ 16 ∧ ¬ (16384 : ℤ) ∣ 8 * 16 * (8 + 16) * (8 - 16) := by
  refine ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ?_⟩
  rintro ⟨t, ht⟩
  omega

/-- If `x ^ 2 + z ^ 2 = 2 * c ^ 2`, then `x`, `z`, `c` all have the same parity. -/
theorem parity_of_sq_add_sq_eq_two_sq (x z c : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) :
    x % 2 = c % 2 ∧ z % 2 = c % 2 := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' z with ⟨l, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' c with ⟨m, rfl | rfl⟩
  · exact ⟨by omega, by omega⟩
  · exact absurd (by linear_combination h) (four_mul_ne_two (k ^ 2 + l ^ 2 - 2 * m ^ 2 - 2 * m))
  · exact absurd (by linear_combination h)
      (two_mul_ne_neg_one (2 * k ^ 2 + 2 * l ^ 2 + 2 * l - 4 * m ^ 2))
  · exact absurd (by linear_combination h)
      (two_mul_ne_one (2 * k ^ 2 + 2 * l ^ 2 + 2 * l - 4 * m ^ 2 - 4 * m))
  · exact absurd (by linear_combination h)
      (two_mul_ne_neg_one (2 * k ^ 2 + 2 * k + 2 * l ^ 2 - 4 * m ^ 2))
  · exact absurd (by linear_combination h)
      (two_mul_ne_one (2 * k ^ 2 + 2 * k + 2 * l ^ 2 - 4 * m ^ 2 - 4 * m))
  · exact absurd (by linear_combination h)
      (four_mul_ne_neg_two (k ^ 2 + k + l ^ 2 + l - 2 * m ^ 2))
  · exact ⟨by omega, by omega⟩

/-- Odd squares are `1 mod 8`. -/
theorem odd_sq_eq_eight_mul_add_one (z : ℤ) (hz : z % 2 = 1) : ∃ t : ℤ, z ^ 2 = 8 * t + 1 := by
  obtain ⟨l, hl⟩ : ∃ l : ℤ, z = 2 * l + 1 := ⟨z / 2, by omega⟩
  subst hl
  rcases Int.even_or_odd' l with ⟨s, rfl | rfl⟩
  · exact ⟨2 * s ^ 2 + s, by ring⟩
  · exact ⟨2 * s ^ 2 + 3 * s + 1, by ring⟩

/-- The difference of two odd squares is divisible by `8`. -/
theorem eight_dvd_sq_sub_sq_of_odd (z c : ℤ) (hz : z % 2 = 1) (hc : c % 2 = 1) :
    (8 : ℤ) ∣ z ^ 2 - c ^ 2 := by
  obtain ⟨t₁, h₁⟩ := odd_sq_eq_eight_mul_add_one z hz
  obtain ⟨t₂, h₂⟩ := odd_sq_eq_eight_mul_add_one c hc
  exact ⟨t₁ - t₂, by rw [h₁, h₂]; ring⟩

/-- If `x ^ 2 + z ^ 2 = 2 * c ^ 2` with `c` odd, then `8 ∣ z ^ 2 - c ^ 2`. -/
theorem eight_dvd_steps_of_odd_center (x z c : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2)
    (hc : c % 2 = 1) : (8 : ℤ) ∣ z ^ 2 - c ^ 2 ∧ (8 : ℤ) ∣ x ^ 2 - c ^ 2 := by
  obtain ⟨hx, hz⟩ := parity_of_sq_add_sq_eq_two_sq x z c h
  exact ⟨eight_dvd_sq_sub_sq_of_odd z c (by omega) hc,
    eight_dvd_sq_sub_sq_of_odd x c (by omega) hc⟩

/-- The four arithmetic progressions through the center of a magic square of squares. -/
theorem pair_sums_of_magic (R : RootSquare3x3) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
    (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
    (R.r01 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
    (R.r10 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by
  obtain ⟨⟨M, hM⟩, _, _⟩ := hmagic
  have hM3 := magic_sum_eq_three_center _ _ hM
  obtain ⟨_, hr1, _, _, hc1, _, hd0, hd1⟩ := hM
  simp only [RootSquare3x3.toSquare] at hr1 hc1 hd0 hd1 hM3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem two_dvd_of_same_parity {r c : ℕ} (h : (r : ℤ) % 2 = (c : ℤ) % 2)
    (hc : ¬ (c : ℤ) % 2 = 1) : 2 ∣ r := by omega

private theorem odd_of_same_parity {r c : ℕ} (h : (r : ℤ) % 2 = (c : ℤ) % 2)
    (hc : (c : ℤ) % 2 = 1) : (r : ℤ) % 2 = 1 := by omega

/-- Every root of a primitive magic square of squares is odd. -/
theorem roots_odd_of_primitive (R : RootSquare3x3) (hprim : R.IsPrimitive)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    (R.r00 : ℤ) % 2 = 1 ∧ (R.r01 : ℤ) % 2 = 1 ∧ (R.r02 : ℤ) % 2 = 1 ∧
    (R.r10 : ℤ) % 2 = 1 ∧ (R.r11 : ℤ) % 2 = 1 ∧ (R.r12 : ℤ) % 2 = 1 ∧
    (R.r20 : ℤ) % 2 = 1 ∧ (R.r21 : ℤ) % 2 = 1 ∧ (R.r22 : ℤ) % 2 = 1 := by
  obtain ⟨p1, p2, p3, p4⟩ := pair_sums_of_magic R hmagic
  obtain ⟨e00, e22⟩ := parity_of_sq_add_sq_eq_two_sq _ _ _ p1
  obtain ⟨e02, e20⟩ := parity_of_sq_add_sq_eq_two_sq _ _ _ p2
  obtain ⟨e01, e21⟩ := parity_of_sq_add_sq_eq_two_sq _ _ _ p3
  obtain ⟨e10, e12⟩ := parity_of_sq_add_sq_eq_two_sq _ _ _ p4
  clear p1 p2 p3 p4
  have hc : (R.r11 : ℤ) % 2 = 1 := by
    by_contra hne
    apply hprim 2 Nat.prime_two
    exact ⟨two_dvd_of_same_parity e00 hne, two_dvd_of_same_parity e01 hne,
      two_dvd_of_same_parity e02 hne, two_dvd_of_same_parity e10 hne,
      two_dvd_of_same_parity rfl hne, two_dvd_of_same_parity e12 hne,
      two_dvd_of_same_parity e20 hne, two_dvd_of_same_parity e21 hne,
      two_dvd_of_same_parity e22 hne⟩
  exact ⟨odd_of_same_parity e00 hc, odd_of_same_parity e01 hc, odd_of_same_parity e02 hc,
    odd_of_same_parity e10 hc, hc, odd_of_same_parity e12 hc,
    odd_of_same_parity e20 hc, odd_of_same_parity e21 hc, odd_of_same_parity e22 hc⟩

/-- In a primitive magic square of squares, both Lucas steps are divisible by `8`. -/
theorem eight_dvd_steps_of_primitive (R : RootSquare3x3) (hprim : R.IsPrimitive)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    (8 : ℤ) ∣ R.toSquare.a22 - R.toSquare.a11 ∧ (8 : ℤ) ∣ R.toSquare.a20 - R.toSquare.a11 := by
  obtain ⟨_, _, _, _, h11, _, h20, _, h22⟩ := roots_odd_of_primitive R hprim hmagic
  exact ⟨eight_dvd_sq_sub_sq_of_odd _ _ h22 h11, eight_dvd_sq_sub_sq_of_odd _ _ h20 h11⟩

/-- **Main theorem**: for every primitive magic square of squares with Lucas steps
`u = a22 - a11`, `v = a20 - a11`, we have `2 ^ 13 = 8192 ∣ u * v * (u + v) * (u - v)`. -/
theorem eight_thousand_one_hundred_ninety_two_dvd_step_prod (R : RootSquare3x3)
    (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    (8192 : ℤ) ∣ (R.toSquare.a22 - R.toSquare.a11) * (R.toSquare.a20 - R.toSquare.a11) *
      ((R.toSquare.a22 - R.toSquare.a11) + (R.toSquare.a20 - R.toSquare.a11)) *
      ((R.toSquare.a22 - R.toSquare.a11) - (R.toSquare.a20 - R.toSquare.a11)) := by
  obtain ⟨hu, hv⟩ := eight_dvd_steps_of_primitive R hprim hmagic
  exact two_pow_thirteen_dvd_step_prod_of_eight_dvd _ _ hu hv

/-- Lucas form of the main theorem: if `lucasSquare C u v` is the square of a primitive
root grid, then `8192 ∣ u * v * (u + v) * (u - v)`. -/
theorem eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas (R : RootSquare3x3)
    (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) (C u v : ℤ)
    (hL : lucasSquare C u v = R.toSquare) : (8192 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨hu, hv⟩ := eight_dvd_steps_of_primitive R hprim hmagic
  have e11 := congrArg Square3x3.a11 hL
  have e20 := congrArg Square3x3.a20 hL
  have e22 := congrArg Square3x3.a22 hL
  simp only [lucasSquare] at e11 e20 e22
  have hu' : u = R.toSquare.a22 - R.toSquare.a11 := by rw [← e11, ← e22]; ring
  have hv' : v = R.toSquare.a20 - R.toSquare.a11 := by rw [← e11, ← e20]; ring
  rw [hu', hv']
  exact two_pow_thirteen_dvd_step_prod_of_eight_dvd _ _ hu hv

end TwoAdicValuations
