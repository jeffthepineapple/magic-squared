import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.CurveScaling
import MagicSquared.Elliptic.OneAndTwoNotCongruent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Square and Double-Square Twists of Congruent Number Curves

Combining Fermat's non-congruence of `1` and `2` (`MagicSquared.Elliptic.OneAndTwoNotCongruent`)
with the quadratic-twist scaling isomorphism `E_d(ℚ) ≅ E_{k^2 * d}(ℚ)`
(`MagicSquared.Elliptic.CurveScaling`), this module proves:

1. **Absence of non-2-torsion rational points on `E_{k^2}` and `E_{2 * k^2}`**:
   For every nonzero `k : ℚ` (and in particular every nonzero integer `k : ℤ`), the curves
   `E_{k^2} : Y ^ 2 = X ^ 3 - k ^ 4 * X` and `E_{2 * k^2} : Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X`
   have no non-2-torsion rational points over `ℚ` (`Y = 0` for every rational point `(X, Y)`),
   with complete classifications of their rational and integral points.
2. **Elliptic-curve proof of `NoSquareStep` and `NoDoubleSquareStep` over `ℚ` and `ℤ`**:
   No 3-term arithmetic progression of rational squares `(x ^ 2, c ^ 2, z ^ 2)` can have common
   difference `± k ^ 2` or `± 2 * k ^ 2` for `k ≠ 0` (`k : ℚ`), yielding a purely elliptic-curve
   proof that no step of a `3 × 3` magic square of squares (even over `ℚ`) is a square or twice
   a square.
-/

namespace MagicSquared.Elliptic.SquareAndDoubleSquareTwists

open MagicSquared.Elliptic.CongruentCurve

/-! ### 1. Square twists `E_{k^2} : Y^2 = X^3 - k^4 * X` over `ℚ` and `ℤ` -/

/-- Over `ℚ`, for every `k ≠ 0`, `E_{k^2}` has no non-2-torsion rational points. -/
theorem square_twist_no_non_two_torsion_rat {k : ℚ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (k ^ 2) X Y := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hex : ∃ X' Y' : ℚ, CurveScaling.IsNonTwoTorsionRat (k ^ 2 * 1) X' Y' := by
    refine ⟨X, Y, ?_, hY⟩
    unfold CurveScaling.OnCongruentCurveRat
    unfold OnCongruentCurveRat at hcurve
    rw [mul_one]
    exact hcurve
  obtain ⟨X₀, Y₀, hcurve₀, hY₀⟩ := (CurveScaling.exists_non_two_torsion_rat_scale_iff hk).mpr hex
  apply OneAndTwoNotCongruent.one_not_congruent_curve
  refine ⟨X₀, Y₀, ?_, hY₀⟩
  unfold CurveScaling.OnCongruentCurveRat at hcurve₀
  linarith

/-- Explicit Weierstrass equation form over `ℚ`: for `k ≠ 0`, `Y ^ 2 = X ^ 3 - k ^ 4 * X` has no
rational solution with `Y ≠ 0`. -/
theorem square_twist_curve_no_non_two_torsion_rat {k : ℚ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - k ^ 4 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  apply square_twist_no_non_two_torsion_rat hk
  refine ⟨X, Y, ?_, hY⟩
  unfold OnCongruentCurveRat
  linear_combination hcurve

/-- Every rational point `(X, Y)` on `E_{k^2} : Y ^ 2 = X ^ 3 - k ^ 4 * X` (`k ≠ 0`) satisfies
`Y = 0`. -/
theorem square_twist_rat_ord_eq_zero {k : ℚ} (hk : k ≠ 0) (X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - k ^ 4 * X) : Y = 0 := by
  by_contra hY
  exact square_twist_curve_no_non_two_torsion_rat hk ⟨X, Y, hcurve, hY⟩

/-- Complete classification of rational points on `E_{k^2} : Y ^ 2 = X ^ 3 - k ^ 4 * X` (`k ≠ 0`). -/
theorem rational_points_square_twist_iff {k : ℚ} (hk : k ≠ 0) (X Y : ℚ) :
    Y ^ 2 = X ^ 3 - k ^ 4 * X ↔ Y = 0 ∧ (X = 0 ∨ X = k ^ 2 ∨ X = -(k ^ 2)) := by
  constructor
  · intro hcurve
    have hY : Y = 0 := square_twist_rat_ord_eq_zero hk X Y hcurve
    have hfac : X * (X - k ^ 2) * (X + k ^ 2) = 0 := by
      have h0 : Y ^ 2 = 0 := by rw [hY]; ring
      linear_combination -hcurve + h0
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with hX0 | hsub
      · exact ⟨hY, Or.inl hX0⟩
      · exact ⟨hY, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨hY, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨rfl, rfl | rfl | rfl⟩ <;> ring

/-- For every nonzero integer `k : ℤ`, `E_{k^2} : Y ^ 2 = X ^ 3 - k ^ 4 * X` has no non-2-torsion
rational points over `ℚ`. -/
theorem int_square_twist_no_non_two_torsion_rat {k : ℤ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - (k : ℚ) ^ 4 * X ∧ Y ≠ 0 :=
  square_twist_curve_no_non_two_torsion_rat (Int.cast_ne_zero.mpr hk)

/-- For every nonzero integer `k : ℤ` and rational point `(X, Y)` on `E_{k^2}`, `Y = 0`. -/
theorem int_square_twist_rat_ord_eq_zero {k : ℤ} (hk : k ≠ 0) (X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - (k : ℚ) ^ 4 * X) : Y = 0 :=
  square_twist_rat_ord_eq_zero (Int.cast_ne_zero.mpr hk) X Y hcurve

/-- Complete classification of rational points on `E_{k^2}` for nonzero integer `k : ℤ`. -/
theorem rational_points_int_square_twist_iff {k : ℤ} (hk : k ≠ 0) (X Y : ℚ) :
    Y ^ 2 = X ^ 3 - (k : ℚ) ^ 4 * X ↔
      Y = 0 ∧ (X = 0 ∨ X = (k : ℚ) ^ 2 ∨ X = -((k : ℚ) ^ 2)) :=
  rational_points_square_twist_iff (Int.cast_ne_zero.mpr hk) X Y

/-- Complete classification of integral points on `E_{k^2}` for nonzero integer `k : ℤ`. -/
theorem integral_points_square_twist_iff {k : ℤ} (hk : k ≠ 0) (X Y : ℤ) :
    Y ^ 2 = X ^ 3 - k ^ 4 * X ↔ Y = 0 ∧ (X = 0 ∨ X = k ^ 2 ∨ X = -(k ^ 2)) := by
  constructor
  · intro hcurve
    have hq : (Y : ℚ) ^ 2 = (X : ℚ) ^ 3 - (k : ℚ) ^ 4 * (X : ℚ) := by exact_mod_cast hcurve
    obtain ⟨hY, hX⟩ := (rational_points_int_square_twist_iff hk (X : ℚ) (Y : ℚ)).mp hq
    refine ⟨by exact_mod_cast hY, ?_⟩
    rcases hX with h0 | hp | hn
    · exact Or.inl (by exact_mod_cast h0)
    · exact Or.inr (Or.inl (by exact_mod_cast hp))
    · exact Or.inr (Or.inr (by exact_mod_cast hn))
  · rintro ⟨rfl, rfl | rfl | rfl⟩ <;> ring

/-! ### 2. Double-square twists `E_{2 * k^2} : Y^2 = X^3 - 4 * k^4 * X` over `ℚ` and `ℤ` -/

/-- Over `ℚ`, for every `k ≠ 0`, `E_{2 * k^2}` has no non-2-torsion rational points. -/
theorem double_square_twist_no_non_two_torsion_rat {k : ℚ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (2 * k ^ 2) X Y := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hex : ∃ X' Y' : ℚ, CurveScaling.IsNonTwoTorsionRat (k ^ 2 * 2) X' Y' := by
    refine ⟨X, Y, ?_, hY⟩
    unfold CurveScaling.OnCongruentCurveRat
    unfold OnCongruentCurveRat at hcurve
    linear_combination hcurve
  obtain ⟨X₀, Y₀, hcurve₀, hY₀⟩ := (CurveScaling.exists_non_two_torsion_rat_scale_iff hk).mpr hex
  apply OneAndTwoNotCongruent.two_not_congruent_curve
  refine ⟨X₀, Y₀, ?_, hY₀⟩
  unfold CurveScaling.OnCongruentCurveRat at hcurve₀
  linarith

/-- Explicit Weierstrass equation form over `ℚ`: for `k ≠ 0`, `Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X` has
no rational solution with `Y ≠ 0`. -/
theorem double_square_twist_curve_no_non_two_torsion_rat {k : ℚ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  apply double_square_twist_no_non_two_torsion_rat hk
  refine ⟨X, Y, ?_, hY⟩
  unfold OnCongruentCurveRat
  linear_combination hcurve

/-- Every rational point `(X, Y)` on `E_{2 * k^2} : Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X` (`k ≠ 0`)
satisfies `Y = 0`. -/
theorem double_square_twist_rat_ord_eq_zero {k : ℚ} (hk : k ≠ 0) (X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X) : Y = 0 := by
  by_contra hY
  exact double_square_twist_curve_no_non_two_torsion_rat hk ⟨X, Y, hcurve, hY⟩

/-- Complete classification of rational points on `E_{2 * k^2} : Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X`
(`k ≠ 0`). -/
theorem rational_points_double_square_twist_iff {k : ℚ} (hk : k ≠ 0) (X Y : ℚ) :
    Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X ↔
      Y = 0 ∧ (X = 0 ∨ X = 2 * k ^ 2 ∨ X = -(2 * k ^ 2)) := by
  constructor
  · intro hcurve
    have hY : Y = 0 := double_square_twist_rat_ord_eq_zero hk X Y hcurve
    have hfac : X * (X - 2 * k ^ 2) * (X + 2 * k ^ 2) = 0 := by
      have h0 : Y ^ 2 = 0 := by rw [hY]; ring
      linear_combination -hcurve + h0
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with hX0 | hsub
      · exact ⟨hY, Or.inl hX0⟩
      · exact ⟨hY, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨hY, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨rfl, rfl | rfl | rfl⟩ <;> ring

/-- For every nonzero integer `k : ℤ`, `E_{2 * k^2} : Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X` has no
non-2-torsion rational points over `ℚ`. -/
theorem int_double_square_twist_no_non_two_torsion_rat {k : ℤ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 4 * (k : ℚ) ^ 4 * X ∧ Y ≠ 0 :=
  double_square_twist_curve_no_non_two_torsion_rat (Int.cast_ne_zero.mpr hk)

/-- For every nonzero integer `k : ℤ` and rational point `(X, Y)` on `E_{2 * k^2}`, `Y = 0`. -/
theorem int_double_square_twist_rat_ord_eq_zero {k : ℤ} (hk : k ≠ 0) (X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - 4 * (k : ℚ) ^ 4 * X) : Y = 0 :=
  double_square_twist_rat_ord_eq_zero (Int.cast_ne_zero.mpr hk) X Y hcurve

/-- Complete classification of rational points on `E_{2 * k^2}` for nonzero integer `k : ℤ`. -/
theorem rational_points_int_double_square_twist_iff {k : ℤ} (hk : k ≠ 0) (X Y : ℚ) :
    Y ^ 2 = X ^ 3 - 4 * (k : ℚ) ^ 4 * X ↔
      Y = 0 ∧ (X = 0 ∨ X = 2 * (k : ℚ) ^ 2 ∨ X = -(2 * (k : ℚ) ^ 2)) :=
  rational_points_double_square_twist_iff (Int.cast_ne_zero.mpr hk) X Y

/-- Complete classification of integral points on `E_{2 * k^2}` for nonzero integer `k : ℤ`. -/
theorem integral_points_double_square_twist_iff {k : ℤ} (hk : k ≠ 0) (X Y : ℤ) :
    Y ^ 2 = X ^ 3 - 4 * k ^ 4 * X ↔ Y = 0 ∧ (X = 0 ∨ X = 2 * k ^ 2 ∨ X = -(2 * k ^ 2)) := by
  constructor
  · intro hcurve
    have hq : (Y : ℚ) ^ 2 = (X : ℚ) ^ 3 - 4 * (k : ℚ) ^ 4 * (X : ℚ) := by exact_mod_cast hcurve
    obtain ⟨hY, hX⟩ := (rational_points_int_double_square_twist_iff hk (X : ℚ) (Y : ℚ)).mp hq
    refine ⟨by exact_mod_cast hY, ?_⟩
    rcases hX with h0 | hp | hn
    · exact Or.inl (by exact_mod_cast h0)
    · exact Or.inr (Or.inl (by exact_mod_cast hp))
    · exact Or.inr (Or.inr (by exact_mod_cast hn))
  · rintro ⟨rfl, rfl | rfl | rfl⟩ <;> ring

/-! ### 3. Elliptic-curve proof of `NoSquareStep` and `NoDoubleSquareStep` over `ℚ` and `ℤ` -/

/-- Over `ℚ`, `a ^ 2 ≠ 2 * b ^ 2` whenever `b ≠ 0`. -/
theorem rat_sq_ne_two_mul_sq {a b : ℚ} (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hda : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz a)
  have hdb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz b)
  have hbn : b.num ≠ 0 := by intro h0; apply hb; rw [← Rat.num_div_den b, h0]; simp
  have hda_int : (a.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Rat.den_nz a)
  have hprod_ne : b.num * (a.den : ℤ) ≠ 0 := mul_ne_zero hbn hda_int
  apply OneAndTwoNotCongruent.int_sq_ne_two_mul_sq (a := a.num * (b.den : ℤ)) hprod_ne
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hfrac : ((a.num : ℚ) / (a.den : ℚ)) ^ 2 = 2 * ((b.num : ℚ) / (b.den : ℚ)) ^ 2 := by
    rwa [Rat.num_div_den a, Rat.num_div_den b]
  field_simp [hda, hdb] at hfrac
  linear_combination hfrac

/-- **Rational No-Square-Step Theorem (3-AP form).**
Over `ℚ`, no 3-term arithmetic progression of rational squares `(x ^ 2, c ^ 2, z ^ 2)` can have
common difference `k ^ 2` for `k ≠ 0` (even allowing `x, c, z` to vanish a priori). -/
theorem no_rat_three_ap_square_step {x c z k : ℚ} (hk : k ≠ 0)
    (h1 : c ^ 2 - x ^ 2 = k ^ 2) (h2 : z ^ 2 - c ^ 2 = k ^ 2) : False := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc : c ≠ 0 := by intro hc0; rw [hc0] at h1; linarith [sq_nonneg x]
  have hz : z ≠ 0 := by intro hz0; rw [hz0] at h2; linarith [sq_nonneg c]
  have hx : x ≠ 0 := by
    intro hx0; rw [hx0] at h1; exact rat_sq_ne_two_mul_sq hk (a := z) (by linarith)
  exact square_twist_no_non_two_torsion_rat hk
    ⟨c ^ 2, c * x * z, three_ap_squares_rat_to_congruent_curve (k ^ 2) x c z hx hc hz h1 h2⟩

/-- **Rational No-Double-Square-Step Theorem (3-AP form).**
Over `ℚ`, no 3-term arithmetic progression of rational squares `(x ^ 2, c ^ 2, z ^ 2)` can have
common difference `2 * k ^ 2` for `k ≠ 0` (even allowing `x, c, z` to vanish a priori). -/
theorem no_rat_three_ap_double_square_step {x c z k : ℚ} (hk : k ≠ 0)
    (h1 : c ^ 2 - x ^ 2 = 2 * k ^ 2) (h2 : z ^ 2 - c ^ 2 = 2 * k ^ 2) : False := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc : c ≠ 0 := by intro hc0; rw [hc0] at h1; linarith [sq_nonneg x]
  have hz : z ≠ 0 := by intro hz0; rw [hz0] at h2; linarith [sq_nonneg c]
  have hx : x ≠ 0 := by
    intro hx0; rw [hx0] at h1; exact rat_sq_ne_two_mul_sq hk (a := c) (by linarith)
  exact double_square_twist_no_non_two_torsion_rat hk
    ⟨c ^ 2, c * x * z,
      three_ap_squares_rat_to_congruent_curve (2 * k ^ 2) x c z hx hc hz h1 h2⟩

/-- Signed rational 3-AP obstruction: for any `x, c, z, d, k : ℚ` with `c ^ 2 - d = x ^ 2`,
`c ^ 2 + d = z ^ 2`, and `d ≠ 0`, `d` is never `± k ^ 2` and never `± 2 * k ^ 2`. -/
theorem no_rat_three_ap_signed_square_or_double_square {x c z d : ℚ}
    (hd : d ≠ 0) (hm : c ^ 2 - d = x ^ 2) (hp : c ^ 2 + d = z ^ 2) (k : ℚ) :
    d ≠ k ^ 2 ∧ d ≠ -(k ^ 2) ∧ d ≠ 2 * k ^ 2 ∧ d ≠ -(2 * k ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; apply hd; linarith)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact no_rat_three_ap_square_step hk (x := x) (c := c) (z := z) (by linarith) (by linarith)
    · intro h; exact no_rat_three_ap_square_step hk (x := z) (c := c) (z := x) (by linarith) (by linarith)
    · intro h; exact no_rat_three_ap_double_square_step hk (x := x) (c := c) (z := z) (by linarith) (by linarith)
    · intro h; exact no_rat_three_ap_double_square_step hk (x := z) (c := c) (z := x) (by linarith) (by linarith)

/-- Helper linking any Lucas step `s ∈ [u, v, u + v, u - v]` of `IsMagicSquareOfSquares (lucasSquare C u v)`
to a non-degenerate 3-AP of rational squares. -/
private theorem rat_three_ap_of_lucas_step {C u v : ℤ}
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) {s : ℤ}
    (hs_mem : s ∈ [u, v, u + v, u - v]) :
    s ≠ 0 ∧ ∃ x c z : ℚ, c ^ 2 - (s : ℚ) = x ^ 2 ∧ c ^ 2 + (s : ℚ) = z ^ 2 := by
  rcases hS with ⟨_, hdist, hpos⟩
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hdist
  obtain ⟨_, c, hc⟩ := hpos C (by simp [Square3x3.toList, lucasSquare])
  have pair_to_rat : ∀ t : ℤ, t ≠ 0 → IsPosSquare (C - t) → IsPosSquare (C + t) →
      t ≠ 0 ∧ ∃ x c' z : ℚ, c' ^ 2 - (t : ℚ) = x ^ 2 ∧ c' ^ 2 + (t : ℚ) = z ^ 2 := by
    intro t ht0 ⟨_, x, hx⟩ ⟨_, z, hz⟩
    refine ⟨ht0, (x : ℚ), (c : ℚ), (z : ℚ), ?_, ?_⟩
    · have h1 : c ^ 2 - t = x ^ 2 := by linarith
      exact_mod_cast h1
    · have h2 : c ^ 2 + t = z ^ 2 := by linarith
      exact_mod_cast h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
  rcases hs_mem with hs_eq | hs_eq | hs_eq | hs_eq <;> rw [hs_eq]
  · exact pair_to_rat u hu0
      (hpos (C - u) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + u) (by simp [Square3x3.toList, lucasSquare]))
  · exact pair_to_rat v hv0
      (hpos (C - v) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + v) (by simp [Square3x3.toList, lucasSquare]))
  · have hm : C - (u + v) = (lucasSquare C u v).a21 := by dsimp [lucasSquare]; ring
    have hp : C + (u + v) = (lucasSquare C u v).a01 := by dsimp [lucasSquare]; ring
    exact pair_to_rat (u + v) huv0
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList]))
  · have hm : C - (u - v) = (lucasSquare C u v).a12 := by dsimp [lucasSquare]; ring
    have hp : C + (u - v) = (lucasSquare C u v).a10 := by dsimp [lucasSquare]; ring
    exact pair_to_rat (u - v) hsub0
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList]))

/-- **Elliptic-Curve Proof of Rational Step Exclusion for Magic Squares of Squares.**
In any `3 × 3` magic square of squares `S = lucasSquare C u v`, none of the four steps
`s ∈ [u, v, u + v, u - v]` can equal `± k ^ 2` or `± 2 * k ^ 2` even for rational `k : ℚ`. -/
theorem no_lucas_step_rat_square_or_double_square (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (s : ℤ) (hs : s ∈ [u, v, u + v, u - v]) (k : ℚ) :
    (s : ℚ) ≠ k ^ 2 ∧ (s : ℚ) ≠ -(k ^ 2) ∧
      (s : ℚ) ≠ 2 * k ^ 2 ∧ (s : ℚ) ≠ -(2 * k ^ 2) := by
  rw [hL] at hS
  obtain ⟨hs0, x, c, z, hm, hp⟩ := rat_three_ap_of_lucas_step hS hs
  exact no_rat_three_ap_signed_square_or_double_square (Int.cast_ne_zero.mpr hs0) hm hp k

/-- **Elliptic-Curve Proof of `NoSquareStep` and `NoDoubleSquareStep`.**
In any `3 × 3` magic square of squares `S = lucasSquare C u v`, every step magnitude
`d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` avoids both `w ^ 2` and `2 * w ^ 2`
for all `w : ℕ`. -/
theorem no_step_is_square_or_double_square_elliptic (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 := by
  have hex_s : ∃ s : ℤ, s ∈ [u, v, u + v, u - v] ∧ d = s.natAbs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨u, by simp, rfl⟩
    · exact ⟨v, by simp, rfl⟩
    · exact ⟨u + v, by simp, rfl⟩
    · exact ⟨u - v, by simp, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hex_s
  have hrat := no_lucas_step_rat_square_or_double_square S C u v hS hL s hs (w : ℚ)
  have hsign : (s : ℚ) = (s.natAbs : ℚ) ∨ (s : ℚ) = -(s.natAbs : ℚ) := by
    rcases Int.natAbs_eq s with h | h
    · left; have hq : (s : ℚ) = ((s.natAbs : ℤ) : ℚ) := congrArg Int.cast h
      rwa [Int.cast_natCast] at hq
    · right; have hq : (s : ℚ) = (-(s.natAbs : ℤ) : ℚ) := congrArg Int.cast h
      rwa [Int.cast_natCast] at hq
  refine ⟨?_, ?_⟩
  · intro hsq
    have hq : (s.natAbs : ℚ) = (w : ℚ) ^ 2 := by exact_mod_cast hsq
    rcases hsign with hp | hn
    · exact hrat.1 (hp.trans hq)
    · exact hrat.2.1 (by linarith)
  · intro h2sq
    have hq : (s.natAbs : ℚ) = 2 * (w : ℚ) ^ 2 := by exact_mod_cast h2sq
    rcases hsign with hp | hn
    · exact hrat.2.2.1 (hp.trans hq)
    · exact hrat.2.2.2 (by linarith)

/-- Elliptic-curve proof of `NoSquareStep` (`d ≠ w ^ 2`). -/
theorem no_step_is_square_elliptic (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ w ^ 2 :=
  (no_step_is_square_or_double_square_elliptic S C u v hS hL d hd w).1

/-- Elliptic-curve proof of `NoDoubleSquareStep` (`d ≠ 2 * w ^ 2`). -/
theorem no_step_is_double_square_elliptic (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ 2 * w ^ 2 :=
  (no_step_is_square_or_double_square_elliptic S C u v hS hL d hd w).2

end MagicSquared.Elliptic.SquareAndDoubleSquareTwists
