import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Elementary Small-Center Impossibility (`c ≤ 5`)

Using only elementary quadratic bounds and the four Pythagorean triangles attached to a
`3 × 3` magic square of distinct positive squares (`four_pythagorean_triangles_of_magic`),
we exclude small center roots `c ≤ 5` directly:

* `pythagorean_hypotenuse_gt_four`: any single Pythagorean pair `0 < p < q` with
  `p ^ 2 + q ^ 2 = c ^ 2` forces `4 < c` (since `5 ≤ p ^ 2 + q ^ 2` rules out `c ≤ 2`,
  and neither `9` nor `16` is a sum of two positive squares).
* `pythagorean_pair_of_hypotenuse_five`: the unique solution to `p ^ 2 + q ^ 2 = 5 ^ 2`
  with `0 < p < q` is `(p, q) = (3, 4)`.
* `no_magic_square_center_le_four`: if `IsMagicSquareOfSquares S` and `S.a11 = (c : ℤ) ^ 2`
  (`0 < c`), then `4 < c`.
* `no_magic_square_center_le_five`: under the same hypotheses, `5 < c` (since `c = 5` admits
  only one ordered Pythagorean pair, whereas a magic square of squares requires four).
* `no_magic_square_center_one` and `magic_square_center_ge_thirty_six`: immediate corollaries
  for `S.a11`.
-/

namespace MagicSquared.Gaussian.CenterOneImpossibility

/-- In any positive Pythagorean relation `p ^ 2 + q ^ 2 = c ^ 2` with `0 < p`, the larger leg
satisfies `q < c`. -/
theorem pythagorean_leg_lt_hypotenuse {p q c : ℕ} (hp : 0 < p) (h : p ^ 2 + q ^ 2 = c ^ 2) :
    q < c := by
  by_contra hqc
  push_neg at hqc
  nlinarith

/-- Any single ordered Pythagorean pair `0 < p < q` with `p ^ 2 + q ^ 2 = c ^ 2` has `4 < c`. -/
theorem pythagorean_hypotenuse_gt_four {p q c : ℕ} (hp : 0 < p) (hpq : p < q)
    (h : p ^ 2 + q ^ 2 = c ^ 2) : 4 < c := by
  by_contra hc
  push_neg at hc
  have hqlt : q < c := pythagorean_leg_lt_hypotenuse hp h
  have hp_cases : p = 1 ∨ p = 2 := by omega
  have hq_cases : q = 2 ∨ q = 3 := by omega
  have hc_cases : c = 3 ∨ c = 4 := by nlinarith
  rcases hp_cases with rfl | rfl <;> rcases hq_cases with rfl | rfl <;>
    rcases hc_cases with rfl | rfl <;> omega

/-- No ordered positive pair `(p, q)` with `0 < p < q` satisfies `p ^ 2 + q ^ 2 = c ^ 2`
when `c ≤ 4`. -/
theorem no_pythagorean_pair_le_four {p q c : ℕ} (hp : 0 < p) (hpq : p < q) (hc : c ≤ 4) :
    p ^ 2 + q ^ 2 ≠ c ^ 2 := by
  intro h
  have hgt : 4 < c := pythagorean_hypotenuse_gt_four hp hpq h
  omega

/-- For hypotenuse `c = 5`, the unique ordered positive Pythagorean pair `0 < p < q`
with `p ^ 2 + q ^ 2 = 5 ^ 2` is `(3, 4)`. -/
theorem pythagorean_pair_of_hypotenuse_five {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (h : p ^ 2 + q ^ 2 = 5 ^ 2) : p = 3 ∧ q = 4 := by
  have hqlt : q < 5 := pythagorean_leg_lt_hypotenuse hp h
  have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  have hq_cases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl <;> omega

/-- No `c ≤ 5` admits two distinct ordered positive Pythagorean pairs with hypotenuse `c`. -/
theorem no_two_pythagorean_pairs_le_five {p₁ q₁ p₂ q₂ c : ℕ}
    (hp₁ : 0 < p₁) (hpq₁ : p₁ < q₁) (h₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2)
    (hp₂ : 0 < p₂) (hpq₂ : p₂ < q₂) (h₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) : 5 < c := by
  have hc4 : 4 < c := pythagorean_hypotenuse_gt_four hp₁ hpq₁ h₁
  by_contra hc5
  push_neg at hc5
  have hc_eq : c = 5 := by omega
  subst hc_eq
  obtain ⟨rfl, rfl⟩ := pythagorean_pair_of_hypotenuse_five hp₁ hpq₁ h₁
  obtain ⟨rfl, rfl⟩ := pythagorean_pair_of_hypotenuse_five hp₂ hpq₂ h₂
  exact hne rfl

/-- **Small center exclusion (`c ≤ 4`).** In any `3 × 3` magic square of distinct positive
squares with center `S.a11 = c ^ 2` (`0 < c`), we have `4 < c`. -/
theorem no_magic_square_center_le_four (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) : 4 < c := by
  obtain ⟨p₁, q₁, -, -, -, -, -, -, ⟨h1p, h1q, h1c⟩, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  exact pythagorean_hypotenuse_gt_four h1p h1q h1c

/-- **Small center exclusion (`c ≤ 5`).** In any `3 × 3` magic square of distinct positive
squares with center `S.a11 = c ^ 2` (`0 < c`), we have `5 < c`. -/
theorem no_magic_square_center_le_five (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) : 5 < c := by
  obtain ⟨p₁, q₁, p₂, q₂, -, -, -, -, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, -, -, ⟨hne12, -⟩, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  exact no_two_pythagorean_pairs_le_five h1p h1q h1c h2p h2q h2c hne12

/-- Any nonnegative integer square root `c : ℕ` of the center of a magic square of squares is
strictly positive. -/
theorem center_root_pos_of_magic (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 0 < c := by
  have ha11 : IsPosSquare S.a11 := hS.2.2 S.a11 (by simp [Square3x3.toList])
  have hpos : 0 < S.a11 := ha11.1
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp at hcen
    linarith
  · exact hc

/-- No `3 × 3` magic square of distinct positive squares has center `(c : ℤ) ^ 2` with `c ≤ 5`. -/
theorem no_magic_square_center_eq_sq_of_le_five (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : c ≤ 5) : S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  have hc0 : 0 < c := center_root_pos_of_magic S hS c hcen
  have hgt : 5 < c := no_magic_square_center_le_five S hS c hc0 hcen
  omega

/-- No `3 × 3` magic square of distinct positive squares has center entry equal to `1`. -/
theorem no_magic_square_center_one (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 1 := by
  simpa using no_magic_square_center_eq_sq_of_le_five S hS 1 (by omega)

/-- The center entry of any `3 × 3` magic square of distinct positive squares is at least `36`. -/
theorem magic_square_center_ge_thirty_six (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    36 ≤ S.a11 := by
  have ha11 : IsPosSquare S.a11 := hS.2.2 S.a11 (by simp [Square3x3.toList])
  obtain ⟨r, hr, hcen⟩ := (isPosSquare_iff_exists_pos_root S.a11).mp ha11
  have hrc : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr.le
  have hc0 : 0 < r.natAbs := Int.natAbs_pos.mpr (by omega)
  have hcen' : S.a11 = (r.natAbs : ℤ) ^ 2 := by rw [hrc]; exact hcen
  have hgt : 5 < r.natAbs := no_magic_square_center_le_five S hS r.natAbs hc0 hcen'
  have hge6 : (6 : ℤ) ≤ (r.natAbs : ℤ) := by exact_mod_cast hgt
  nlinarith

end MagicSquared.Gaussian.CenterOneImpossibility
