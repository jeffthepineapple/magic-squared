import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Brahmagupta–Fibonacci Algebraic Toolkit over `ℤ`

This module provides a self-contained algebraic toolkit over `ℤ` for composing sums of two
squares via the Brahmagupta–Fibonacci identities, together with:
* Both sign variants of the Brahmagupta–Fibonacci identity and hypotenuse composition.
* Three-term arithmetic progression of squares identities over `ℤ`.
* Leg-product (area / step) expansion, sum, difference, and difference-of-squares formulas.
* Coordinate-square difference identities.
* Non-degeneracy and strict area-ordering bounds under `0 < a < b` and `0 < c < d`.
* Distinctness of the two composed representations when `a * b * c * d ≠ 0` (and full
  up-to-sign-and-swap distinctness when `a ^ 2 ≠ b ^ 2` and `c ^ 2 ≠ d ^ 2`).
-/

namespace MagicSquared.Gaussian.BrahmaguptaFibonacci

/-! ## Core Brahmagupta–Fibonacci Identities -/

/-- First Brahmagupta–Fibonacci identity:
`(a * c - b * d)² + (a * d + b * c)² = (a² + b²) * (c² + d²)`. -/
theorem brahmagupta_fibonacci_sub (a b c d : ℤ) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

/-- Second Brahmagupta–Fibonacci identity:
`(a * c + b * d)² + (a * d - b * c)² = (a² + b²) * (c² + d²)`. -/
theorem brahmagupta_fibonacci_add (a b c d : ℤ) :
    (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

/-- Positive-oriented first Brahmagupta–Fibonacci identity (convenient when `0 < a < b`,
`0 < c < d`, where `b * d - a * c > 0`). -/
theorem brahmagupta_fibonacci_sub' (a b c d : ℤ) :
    (b * d - a * c) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

/-- Sign-flipped second Brahmagupta–Fibonacci identity using `b * c - a * d`. -/
theorem brahmagupta_fibonacci_add' (a b c d : ℤ) :
    (a * c + b * d) ^ 2 + (b * c - a * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

/-- Equality of the two Brahmagupta–Fibonacci sums of squares. -/
theorem brahmagupta_fibonacci_eq (a b c d : ℤ) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 =
      (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by ring

/-- Composing two Pythagorean hypotenuse equations `a² + b² = p²` and `c² + d² = q²` yields two
representations of `(p * q)²` as a sum of two squares. -/
theorem brahmagupta_fibonacci_hypotenuse {a b c d p q : ℤ}
    (hab : a ^ 2 + b ^ 2 = p ^ 2) (hcd : c ^ 2 + d ^ 2 = q ^ 2) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (p * q) ^ 2 ∧
      (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (p * q) ^ 2 := by
  have hmul : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (p * q) ^ 2 := by rw [hab, hcd]; ring
  exact ⟨(brahmagupta_fibonacci_sub a b c d).trans hmul,
    (brahmagupta_fibonacci_add a b c d).trans hmul⟩

/-! ## Three-Term Arithmetic Progression of Squares Identities -/

/-- Sum of outer squares in the 3-AP `(q - p)², p² + q², (q + p)²`. -/
theorem three_ap_squares_sum (p q : ℤ) :
    (q - p) ^ 2 + (q + p) ^ 2 = 2 * (p ^ 2 + q ^ 2) := by ring

/-- Upper step of the 3-AP `(q - p)², p² + q², (q + p)²`. -/
theorem three_ap_squares_upper_step (p q : ℤ) :
    (q + p) ^ 2 - (p ^ 2 + q ^ 2) = 2 * p * q := by ring

/-- Lower step of the 3-AP `(q - p)², p² + q², (q + p)²`. -/
theorem three_ap_squares_lower_step (p q : ℤ) :
    (p ^ 2 + q ^ 2) - (q - p) ^ 2 = 2 * p * q := by ring

/-- Total span between outer squares of `(q - p)², p² + q², (q + p)²`. -/
theorem three_ap_squares_diff (p q : ℤ) :
    (q + p) ^ 2 - (q - p) ^ 2 = 4 * p * q := by ring

/-! ## Area and Step Sum / Difference Formulas -/

/-- Leg-product expansion for the first composed representation `(a * c - b * d, a * d + b * c)`. -/
theorem composed_area_sub (a b c d : ℤ) :
    (a * c - b * d) * (a * d + b * c) =
      c * d * (a ^ 2 - b ^ 2) + a * b * (c ^ 2 - d ^ 2) := by ring

/-- Leg-product expansion for the second composed representation `(a * c + b * d, a * d - b * c)`. -/
theorem composed_area_add (a b c d : ℤ) :
    (a * c + b * d) * (a * d - b * c) =
      c * d * (a ^ 2 - b ^ 2) - a * b * (c ^ 2 - d ^ 2) := by ring

/-- Positive-oriented leg-product expansion for `(b * d - a * c, a * d + b * c)`. -/
theorem composed_area_pos_sub (a b c d : ℤ) :
    (b * d - a * c) * (a * d + b * c) =
      c * d * (b ^ 2 - a ^ 2) + a * b * (d ^ 2 - c ^ 2) := by ring

/-- Sign-flipped leg-product expansion for `(a * c + b * d, b * c - a * d)`. -/
theorem composed_area_pos_add (a b c d : ℤ) :
    (a * c + b * d) * (b * c - a * d) =
      c * d * (b ^ 2 - a ^ 2) - a * b * (d ^ 2 - c ^ 2) := by ring

/-- Sum of the signed leg-products of the two Brahmagupta–Fibonacci compositions. -/
theorem composed_area_sum (a b c d : ℤ) :
    (a * c - b * d) * (a * d + b * c) + (a * c + b * d) * (a * d - b * c) =
      2 * c * d * (a ^ 2 - b ^ 2) := by ring

/-- Difference of the signed leg-products of the two Brahmagupta–Fibonacci compositions. -/
theorem composed_area_diff (a b c d : ℤ) :
    (a * c - b * d) * (a * d + b * c) - (a * c + b * d) * (a * d - b * c) =
      2 * a * b * (c ^ 2 - d ^ 2) := by ring

/-- Sum of the positive-oriented leg-products `(b * d - a * c) * (a * d + b * c)` and
`(a * c + b * d) * (b * c - a * d)`. -/
theorem composed_pos_area_sum (a b c d : ℤ) :
    (b * d - a * c) * (a * d + b * c) + (a * c + b * d) * (b * c - a * d) =
      2 * c * d * (b ^ 2 - a ^ 2) := by ring

/-- Difference of the positive-oriented leg-products `(b * d - a * c) * (a * d + b * c)` and
`(a * c + b * d) * (b * c - a * d)`. -/
theorem composed_pos_area_diff (a b c d : ℤ) :
    (b * d - a * c) * (a * d + b * c) - (a * c + b * d) * (b * c - a * d) =
      2 * a * b * (d ^ 2 - c ^ 2) := by ring

/-- Sum of the 3-AP steps (`2 * leg₁ * leg₂`) of the two composed representations. -/
theorem composed_step_sum (a b c d : ℤ) :
    2 * (a * c - b * d) * (a * d + b * c) + 2 * (a * c + b * d) * (a * d - b * c) =
      4 * c * d * (a ^ 2 - b ^ 2) := by ring

/-- Difference of the 3-AP steps (`2 * leg₁ * leg₂`) of the two composed representations. -/
theorem composed_step_diff (a b c d : ℤ) :
    2 * (a * c - b * d) * (a * d + b * c) - 2 * (a * c + b * d) * (a * d - b * c) =
      4 * a * b * (c ^ 2 - d ^ 2) := by ring

/-- Factored difference of squared leg-products of the two composed representations. -/
theorem composed_area_sq_diff (a b c d : ℤ) :
    ((a * c - b * d) * (a * d + b * c)) ^ 2 - ((a * c + b * d) * (a * d - b * c)) ^ 2 =
      4 * a * b * c * d * (a ^ 2 - b ^ 2) * (c ^ 2 - d ^ 2) := by ring

/-! ## Coordinate-Square Difference Identities -/

/-- Difference of squares of the first coordinates `a * c + b * d` and `a * c - b * d`. -/
theorem composed_first_coord_sq_diff (a b c d : ℤ) :
    (a * c + b * d) ^ 2 - (a * c - b * d) ^ 2 = 4 * (a * b * c * d) := by ring

/-- Difference of squares of the second coordinates `a * d + b * c` and `a * d - b * c`. -/
theorem composed_second_coord_sq_diff (a b c d : ℤ) :
    (a * d + b * c) ^ 2 - (a * d - b * c) ^ 2 = 4 * (a * b * c * d) := by ring

/-- Cross-coordinate difference of squares `(a * c - b * d)² - (a * d - b * c)²`. -/
theorem composed_cross_coord_sq_diff_sub (a b c d : ℤ) :
    (a * c - b * d) ^ 2 - (a * d - b * c) ^ 2 = (a ^ 2 - b ^ 2) * (c ^ 2 - d ^ 2) := by ring

/-- Cross-coordinate difference of squares `(a * c + b * d)² - (a * d + b * c)²`. -/
theorem composed_cross_coord_sq_diff_add (a b c d : ℤ) :
    (a * c + b * d) ^ 2 - (a * d + b * c) ^ 2 = (a ^ 2 - b ^ 2) * (c ^ 2 - d ^ 2) := by ring

/-! ## Non-Degeneracy and Ordering Bounds -/

/-- `a * d + b * c > 0` whenever `a, b, c, d > 0`. -/
theorem ad_add_bc_pos_of_pos {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 < a * d + b * c := by nlinarith

/-- `a * c + b * d > 0` whenever `a, b, c, d > 0`. -/
theorem ac_add_bd_pos_of_pos {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 < a * c + b * d := by nlinarith

/-- Under `0 < a < b` and `0 < c < d`, `a * d + b * c > 0`. -/
theorem ad_add_bc_pos {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) : 0 < a * d + b * c := by nlinarith

/-- Under `0 < a < b` and `0 < c < d`, `a * c + b * d > 0`. -/
theorem ac_add_bd_pos {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) : 0 < a * c + b * d := by nlinarith

/-- Under `0 < a < b` and `0 < c < d`, `b * d - a * c > 0` (so `a * c - b * d < 0`). -/
theorem bd_sub_ac_pos {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) : 0 < b * d - a * c := by nlinarith

/-- Under `0 < a < b` and `0 < c < d`, `a * c - b * d < 0` (hence non-zero). -/
theorem ac_sub_bd_neg {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) : a * c - b * d < 0 := by nlinarith

/-- Bundled non-degeneracy under `0 < a < b` and `0 < c < d`. -/
theorem composed_nondegenerate {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    0 < a * d + b * c ∧ 0 < a * c + b * d ∧ 0 < b * d - a * c ∧ a * c - b * d < 0 :=
  ⟨ad_add_bc_pos ha hab hc hcd, ac_add_bd_pos ha hab hc hcd,
    bd_sub_ac_pos ha hab hc hcd, ac_sub_bd_neg ha hab hc hcd⟩

/-- Under `0 < a < b` and `0 < c < d`, `|a * d - b * c| < a * c + b * d`. -/
theorem abs_ad_sub_bc_lt_ac_add_bd {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    |a * d - b * c| < a * c + b * d := by
  rw [abs_lt]; constructor <;> nlinarith

/-- Under `0 < a < b` and `0 < c < d`, the positive-oriented first composed representation has
strictly larger unsigned leg-product than the second composed representation. -/
theorem abs_composed_area_add_lt_pos_sub {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    |(a * c + b * d) * (a * d - b * c)| < (b * d - a * c) * (a * d + b * c) := by
  have hX : 0 < a * b * (d ^ 2 - c ^ 2) := by
    have hb : 0 < b := by linarith
    have hd2 : 0 < d ^ 2 - c ^ 2 := by nlinarith
    have hab' : 0 < a * b := by nlinarith
    nlinarith
  have hY : 0 < c * d * (b ^ 2 - a ^ 2) := by
    have hd : 0 < d := by linarith
    have hb2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
    have hcd' : 0 < c * d := by nlinarith
    nlinarith
  rw [abs_lt]
  exact ⟨by linarith [composed_area_pos_sub a b c d, composed_area_add a b c d],
    by linarith [composed_area_pos_sub a b c d, composed_area_add a b c d]⟩

/-! ## Distinctness of the Two Composed Representations -/

private theorem ne_and_ne_neg_of_sq_ne {x y : ℤ} (h : x ^ 2 ≠ y ^ 2) :
    x ≠ y ∧ x ≠ -y :=
  ⟨fun hxy => h (hxy ▸ rfl), fun hxy => h (by rw [hxy]; ring)⟩

private theorem abs_ne_of_sq_ne {x y : ℤ} (h : x ^ 2 ≠ y ^ 2) : |x| ≠ |y| := by
  obtain ⟨h1, h2⟩ := ne_and_ne_neg_of_sq_ne h
  intro habs
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at habs; exact h1 habs
  · rw [abs_of_nonneg hx, abs_of_neg hy] at habs; exact h2 habs
  · rw [abs_of_neg hx, abs_of_nonneg hy] at habs; exact h2 (by linarith)
  · rw [abs_of_neg hx, abs_of_neg hy] at habs; exact h1 (by linarith)

/-- When `a * b * c * d ≠ 0`, the squared first coordinates of the two composed representations
are distinct. -/
theorem composed_first_coord_sq_ne {a b c d : ℤ} (h : a * b * c * d ≠ 0) :
    (a * c - b * d) ^ 2 ≠ (a * c + b * d) ^ 2 := by
  intro heq; have := composed_first_coord_sq_diff a b c d; omega

/-- When `a * b * c * d ≠ 0`, the squared second coordinates of the two composed representations
are distinct. -/
theorem composed_second_coord_sq_ne {a b c d : ℤ} (h : a * b * c * d ≠ 0) :
    (a * d + b * c) ^ 2 ≠ (a * d - b * c) ^ 2 := by
  intro heq; have := composed_second_coord_sq_diff a b c d; omega

/-- When `a * b * c * d ≠ 0`, `a * c - b * d` differs from both `±(a * c + b * d)`. -/
theorem composed_first_coord_ne {a b c d : ℤ} (h : a * b * c * d ≠ 0) :
    a * c - b * d ≠ a * c + b * d ∧ a * c - b * d ≠ -(a * c + b * d) :=
  ne_and_ne_neg_of_sq_ne (composed_first_coord_sq_ne h)

/-- When `a * b * c * d ≠ 0`, `a * d + b * c` differs from both `±(a * d - b * c)`. -/
theorem composed_second_coord_ne {a b c d : ℤ} (h : a * b * c * d ≠ 0) :
    a * d + b * c ≠ a * d - b * c ∧ a * d + b * c ≠ -(a * d - b * c) :=
  ne_and_ne_neg_of_sq_ne (composed_second_coord_sq_ne h)

/-- When `a * b * c * d ≠ 0`, both absolute coordinates change between the two composed
representations. -/
theorem composed_abs_coords_ne {a b c d : ℤ} (h : a * b * c * d ≠ 0) :
    |a * c - b * d| ≠ |a * c + b * d| ∧ |a * d + b * c| ≠ |a * d - b * c| :=
  ⟨abs_ne_of_sq_ne (composed_first_coord_sq_ne h),
    abs_ne_of_sq_ne (composed_second_coord_sq_ne h)⟩

/-- When `a * b * c * d ≠ 0`, the two composed pairs `(a * c - b * d, a * d + b * c)` and
`(a * c + b * d, a * d - b * c)` are distinct under arbitrary independent sign flips of their
coordinates. -/
theorem composed_representations_distinct {a b c d : ℤ} (h : a * b * c * d ≠ 0) :
    (a * c - b * d, a * d + b * c) ≠ (a * c + b * d, a * d - b * c) ∧
      (a * c - b * d, a * d + b * c) ≠ (-(a * c + b * d), -(a * d - b * c)) ∧
      (a * c - b * d, a * d + b * c) ≠ (a * c + b * d, -(a * d - b * c)) ∧
      (a * c - b * d, a * d + b * c) ≠ (-(a * c + b * d), a * d - b * c) := by
  obtain ⟨hx1, hx2⟩ := composed_first_coord_ne h
  exact ⟨fun heq => hx1 (congrArg Prod.fst heq),
    fun heq => hx2 (congrArg Prod.fst heq),
    fun heq => hx1 (congrArg Prod.fst heq),
    fun heq => hx2 (congrArg Prod.fst heq)⟩

/-- When `a² ≠ b²` and `c² ≠ d²`, the composed representations cannot even match after swapping
coordinates (`|a * c - b * d| ≠ |a * d - b * c|` and `|a * d + b * c| ≠ |a * c + b * d|`). -/
theorem composed_representations_not_swapped {a b c d : ℤ}
    (hab : a ^ 2 ≠ b ^ 2) (hcd : c ^ 2 ≠ d ^ 2) :
    |a * c - b * d| ≠ |a * d - b * c| ∧ |a * d + b * c| ≠ |a * c + b * d| := by
  have hprod : (a ^ 2 - b ^ 2) * (c ^ 2 - d ^ 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)
  have hsq1 : (a * c - b * d) ^ 2 ≠ (a * d - b * c) ^ 2 := by
    intro heq; have := composed_cross_coord_sq_diff_sub a b c d; omega
  have hsq2 : (a * d + b * c) ^ 2 ≠ (a * c + b * d) ^ 2 := by
    intro heq; have := composed_cross_coord_sq_diff_add a b c d; omega
  exact ⟨abs_ne_of_sq_ne hsq1, abs_ne_of_sq_ne hsq2⟩

/-- When `a * b * c * d ≠ 0`, `a² ≠ b²`, and `c² ≠ d²`, the two composed representations have
distinct squared areas (hence cannot be related by any of the 8 dihedral sign/swap symmetries). -/
theorem composed_areas_sq_ne {a b c d : ℤ}
    (h : a * b * c * d ≠ 0) (hab : a ^ 2 ≠ b ^ 2) (hcd : c ^ 2 ≠ d ^ 2) :
    ((a * c - b * d) * (a * d + b * c)) ^ 2 ≠
      ((a * c + b * d) * (a * d - b * c)) ^ 2 := by
  have h1 : 4 * a * b * c * d ≠ 0 := by
    have h4 : 4 * (a * b * c * d) ≠ 0 := mul_ne_zero (by omega) h
    simpa [mul_assoc] using h4
  have h2 : (a ^ 2 - b ^ 2) * (c ^ 2 - d ^ 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)
  have hfull : 4 * a * b * c * d * (a ^ 2 - b ^ 2) * (c ^ 2 - d ^ 2) ≠ 0 := by
    have hp := mul_ne_zero h1 h2
    simpa [mul_assoc] using hp
  intro heq; have := composed_area_sq_diff a b c d; omega

/-- Under `0 < a < b` and `0 < c < d`, the two composed representations are distinct up to all
sign changes and coordinate swaps, and have strictly distinct unsigned leg-products. -/
theorem composed_strict_ordered_distinct {a b c d : ℤ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    |a * c - b * d| ≠ |a * c + b * d| ∧
      |a * d + b * c| ≠ |a * d - b * c| ∧
      |a * c - b * d| ≠ |a * d - b * c| ∧
      |a * d + b * c| ≠ |a * c + b * d| ∧
      |(a * c - b * d) * (a * d + b * c)| ≠ |(a * c + b * d) * (a * d - b * c)| := by
  have hb : 0 < b := by linarith
  have hd : 0 < d := by linarith
  have habcd : a * b * c * d ≠ 0 := by
    have hp := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (mul_ne_zero hc.ne' hd.ne')
    simpa [mul_assoc] using hp
  have hab_sq : a ^ 2 ≠ b ^ 2 := (by nlinarith : a ^ 2 < b ^ 2).ne
  have hcd_sq : c ^ 2 ≠ d ^ 2 := (by nlinarith : c ^ 2 < d ^ 2).ne
  obtain ⟨h1, h2⟩ := composed_abs_coords_ne habcd
  obtain ⟨h3, h4⟩ := composed_representations_not_swapped hab_sq hcd_sq
  exact ⟨h1, h2, h3, h4, abs_ne_of_sq_ne (composed_areas_sq_ne habcd hab_sq hcd_sq)⟩

end MagicSquared.Gaussian.BrahmaguptaFibonacci
