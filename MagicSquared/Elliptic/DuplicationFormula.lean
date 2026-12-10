import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bachet–Fermat Duplication Formula on Congruent Number Curves

For the congruent number elliptic curve
$$E_d : Y^2 = X^3 - d^2 X$$
over `ℚ` at a non-2-torsion point `(X, Y)` (`Y ≠ 0`), this module defines the
Bachet–Fermat point-doubling coordinates `[2](X, Y) = (X2, Y2)`:
* `X2 d X Y = (X ^ 2 + d ^ 2) ^ 2 / (4 * Y ^ 2)`
* `Y2 d X Y = (X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4) / (8 * Y ^ 3)`

and proves:
1. `X2_eq_sq`: `X2 d X Y = ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2` (the doubled abscissa is always a square).
2. `Y2_sq_eq_X2_cube_sub` / `duplication_on_curve`:
   `Y2 d X Y ^ 2 = X2 d X Y ^ 3 - d ^ 2 * X2 d X Y`.
3. `X2_eq_chord_tangent` and `Y2_eq_chord_tangent`: agreement (including exact sign) with the
   standard Weierstrass tangent-line group law using slope `(3 * X ^ 2 - d ^ 2) / (2 * Y)`.
4. `X2_sub_eq_sq`, `X2_add_eq_sq`, and `Y2_eq_prod_roots`: `X2 ± d` are also rational squares
   `((X ^ 2 ∓ 2 * d * X - d ^ 2) / (2 * Y)) ^ 2`, forming a 3-term arithmetic progression of
   rational squares with common difference `d`.
5. Sign, negation, scaling equivariance, positivity (`0 < X2 d X Y`), and 4-torsion vanishing
   characterization (`Y2 d X Y = 0 ↔ X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4 = 0`).
-/

namespace MagicSquared.Elliptic.DuplicationFormula

/-- Predicate that `(X, Y) ∈ ℚ × ℚ` lies on the congruent number curve `E_d : Y^2 = X^3 - d^2 X`. -/
def OnCongruentCurveRat (d X Y : ℚ) : Prop :=
  Y ^ 2 = X ^ 3 - d ^ 2 * X

/-- Bachet–Fermat doubled `X`-coordinate on `E_d : Y^2 = X^3 - d^2 X`. -/
def X2 (d X Y : ℚ) : ℚ :=
  (X ^ 2 + d ^ 2) ^ 2 / (4 * Y ^ 2)

/-- Bachet–Fermat doubled `Y`-coordinate on `E_d : Y^2 = X^3 - d^2 X`. -/
def Y2 (d X Y : ℚ) : ℚ :=
  (X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4) / (8 * Y ^ 3)

/-- The canonical rational square root `(X^2 + d^2) / (2 * Y)` of `X2 d X Y`. -/
def dupRoot (d X Y : ℚ) : ℚ :=
  (X ^ 2 + d ^ 2) / (2 * Y)

/-- Lower 3-AP square root `(X^2 - 2*d*X - d^2) / (2 * Y)` associated with `X2 d X Y - d`. -/
def dupSubRoot (d X Y : ℚ) : ℚ :=
  (X ^ 2 - 2 * d * X - d ^ 2) / (2 * Y)

/-- Upper 3-AP square root `(X^2 + 2*d*X - d^2) / (2 * Y)` associated with `X2 d X Y + d`. -/
def dupAddRoot (d X Y : ℚ) : ℚ :=
  (X ^ 2 + 2 * d * X - d ^ 2) / (2 * Y)

/-- Weierstrass tangent slope `(3 * X^2 - d^2) / (2 * Y)` on `E_d : Y^2 = X^3 - d^2 X`. -/
def tangentSlope (d X Y : ℚ) : ℚ :=
  (3 * X ^ 2 - d ^ 2) / (2 * Y)

/-- Polynomial factorization of the quartic factor in `Y2` into the two 3-AP numerators. -/
theorem quartic_factor_eq_mul (d X : ℚ) :
    (X ^ 2 - 2 * d * X - d ^ 2) * (X ^ 2 + 2 * d * X - d ^ 2) =
      X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4 := by
  ring

/-- Integer polynomial factorization of the quartic factor in `Y2`. -/
theorem quartic_factor_eq_mul_int (d X : ℤ) :
    (X ^ 2 - 2 * d * X - d ^ 2) * (X ^ 2 + 2 * d * X - d ^ 2) =
      X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4 := by
  ring

/-- Completing-the-square identity for the 4-torsion quartic factor. -/
theorem quartic_complete_sq (d X : ℚ) :
    X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4 =
      (X ^ 2 - 3 * d ^ 2) ^ 2 - 2 * (2 * d ^ 2) ^ 2 := by
  ring

/-- Denominator-free lower 3-AP square identity over `ℤ`. -/
theorem duplication_sub_sq_int (d X Y : ℤ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    (X ^ 2 + d ^ 2) ^ 2 - d * (2 * Y) ^ 2 = (X ^ 2 - 2 * d * X - d ^ 2) ^ 2 := by
  calc
    (X ^ 2 + d ^ 2) ^ 2 - d * (2 * Y) ^ 2
        = (X ^ 2 + d ^ 2) ^ 2 - 4 * d * Y ^ 2 := by ring
    _ = (X ^ 2 + d ^ 2) ^ 2 - 4 * d * (X ^ 3 - d ^ 2 * X) := by rw [hcurve]
    _ = (X ^ 2 - 2 * d * X - d ^ 2) ^ 2 := by ring

/-- Denominator-free upper 3-AP square identity over `ℤ`. -/
theorem duplication_add_sq_int (d X Y : ℤ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    (X ^ 2 + d ^ 2) ^ 2 + d * (2 * Y) ^ 2 = (X ^ 2 + 2 * d * X - d ^ 2) ^ 2 := by
  calc
    (X ^ 2 + d ^ 2) ^ 2 + d * (2 * Y) ^ 2
        = (X ^ 2 + d ^ 2) ^ 2 + 4 * d * Y ^ 2 := by ring
    _ = (X ^ 2 + d ^ 2) ^ 2 + 4 * d * (X ^ 3 - d ^ 2 * X) := by rw [hcurve]
    _ = (X ^ 2 + 2 * d * X - d ^ 2) ^ 2 := by ring

/-- Denominator-free polynomial identity underlying `Y2^2 = X2^3 - d^2 * X2` over `ℤ`. -/
theorem duplication_numerator_identity_int (d X Y : ℤ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    ((X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4)) ^ 2 =
      (X ^ 2 + d ^ 2) ^ 6 - 16 * d ^ 2 * (Y ^ 2) ^ 2 * (X ^ 2 + d ^ 2) ^ 2 := by
  rw [hcurve]
  ring

/-- Denominator-free polynomial identity underlying `Y2^2 = X2^3 - d^2 * X2` over `ℚ`. -/
theorem duplication_numerator_identity (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    ((X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4)) ^ 2 =
      (X ^ 2 + d ^ 2) ^ 6 - 16 * d ^ 2 * (Y ^ 2) ^ 2 * (X ^ 2 + d ^ 2) ^ 2 := by
  rw [hcurve]
  ring

/-- The doubled `X`-coordinate is always the square of `(X^2 + d^2) / (2 * Y)`. -/
theorem X2_eq_sq (d X Y : ℚ) :
    X2 d X Y = ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2 := by
  unfold X2
  rw [div_pow, show (2 * Y) ^ 2 = 4 * Y ^ 2 by ring]

/-- Alias of `X2_eq_sq` expressed via `dupRoot`. -/
theorem X2_eq_dupRoot_sq (d X Y : ℚ) :
    X2 d X Y = (dupRoot d X Y) ^ 2 :=
  X2_eq_sq d X Y

/-- Main Bachet–Fermat duplication theorem: if `(X, Y)` satisfies `Y^2 = X^3 - d^2 * X`
with `Y ≠ 0`, then `(X2 d X Y, Y2 d X Y)` also satisfies `Y2^2 = X2^3 - d^2 * X2`. -/
theorem Y2_sq_eq_X2_cube_sub (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    Y2 d X Y ^ 2 = X2 d X Y ^ 3 - d ^ 2 * X2 d X Y := by
  unfold X2 Y2
  field_simp [hY]
  rw [show (8 * Y ^ 3) ^ 2 = 64 * (Y ^ 2) ^ 3 by ring, hcurve]
  ring

/-- Predicate-level statement that point-doubling preserves `OnCongruentCurveRat`. -/
theorem duplication_on_curve (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    OnCongruentCurveRat d (X2 d X Y) (Y2 d X Y) :=
  Y2_sq_eq_X2_cube_sub d X Y hcurve hY

/-- Agreement of `X2` with the standard Weierstrass chord-and-tangent formula `λ^2 - 2X`. -/
theorem X2_eq_chord_tangent (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    X2 d X Y = tangentSlope d X Y ^ 2 - 2 * X := by
  unfold X2 tangentSlope
  field_simp [hY]
  rw [show (2 * Y) ^ 2 = 4 * Y ^ 2 by ring, hcurve]
  ring

/-- Agreement of `Y2` (including sign) with the standard Weierstrass chord-and-tangent
formula `λ * (X - X2) - Y`. -/
theorem Y2_eq_chord_tangent (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    Y2 d X Y = tangentSlope d X Y * (X - X2 d X Y) - Y := by
  have hnum :
      (X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4) =
        (3 * X ^ 2 - d ^ 2) * (4 * X * Y ^ 2 - (X ^ 2 + d ^ 2) ^ 2) - 8 * (Y ^ 2) ^ 2 := by
    rw [hcurve]
    ring
  unfold Y2 X2 tangentSlope
  field_simp [hY]
  calc
    (X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4) * (2 * Y * (4 * Y ^ 2))
        = ((X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4)) * (8 * Y ^ 3) := by ring
    _ = ((3 * X ^ 2 - d ^ 2) * (4 * X * Y ^ 2 - (X ^ 2 + d ^ 2) ^ 2) - 8 * (Y ^ 2) ^ 2) *
          (8 * Y ^ 3) := by rw [hnum]
    _ = ((3 * X ^ 2 - d ^ 2) * (X * (4 * Y ^ 2) - (X ^ 2 + d ^ 2) ^ 2) -
          2 * Y * (4 * Y ^ 2) * Y) * (8 * Y ^ 3) := by ring

/-- `X2 - d` is a rational square on `E_d`: `X2 - d = ((X^2 - 2*d*X - d^2) / (2*Y))^2`. -/
theorem X2_sub_eq_sq (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    X2 d X Y - d = (dupSubRoot d X Y) ^ 2 := by
  unfold X2 dupSubRoot
  field_simp [hY]
  rw [show (2 * Y) ^ 2 = 4 * Y ^ 2 by ring, hcurve]
  ring

/-- `X2 + d` is a rational square on `E_d`: `X2 + d = ((X^2 + 2*d*X - d^2) / (2*Y))^2`. -/
theorem X2_add_eq_sq (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    X2 d X Y + d = (dupAddRoot d X Y) ^ 2 := by
  unfold X2 dupAddRoot
  field_simp [hY]
  rw [show (2 * Y) ^ 2 = 4 * Y ^ 2 by ring, hcurve]
  ring

/-- `Y2` factors as the product of the three 3-AP rational square roots `dupRoot`, `dupSubRoot`,
and `dupAddRoot`. -/
theorem Y2_eq_prod_roots (d X Y : ℚ) (hY : Y ≠ 0) :
    Y2 d X Y = dupRoot d X Y * dupSubRoot d X Y * dupAddRoot d X Y := by
  unfold Y2 dupRoot dupSubRoot dupAddRoot
  field_simp [hY]
  ring

/-- Duplicating any non-2-torsion rational point on `E_d` yields a 3-term arithmetic progression
of rational squares `(dupSubRoot^2, dupRoot^2, dupAddRoot^2)` with step `d`. -/
theorem X2_three_ap_squares (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    dupRoot d X Y ^ 2 - dupSubRoot d X Y ^ 2 = d ∧
    dupAddRoot d X Y ^ 2 - dupRoot d X Y ^ 2 = d ∧
    dupSubRoot d X Y ^ 2 + dupAddRoot d X Y ^ 2 = 2 * dupRoot d X Y ^ 2 := by
  rw [← X2_eq_dupRoot_sq, ← X2_sub_eq_sq d X Y hcurve hY, ← X2_add_eq_sq d X Y hcurve hY]
  refine ⟨by ring, by ring, by ring⟩

/-- Point negation `Y ↦ -Y` preserves `X2`. -/
theorem X2_neg_Y (d X Y : ℚ) :
    X2 d X (-Y) = X2 d X Y := by
  unfold X2
  rw [show 4 * (-Y) ^ 2 = 4 * Y ^ 2 by ring]

/-- Point negation `Y ↦ -Y` negates `Y2` (`[2](-P) = -[2]P`). -/
theorem Y2_neg_Y (d X Y : ℚ) (hY : Y ≠ 0) :
    Y2 d X (-Y) = -Y2 d X Y := by
  unfold Y2
  have hY' : -Y ≠ 0 := neg_ne_zero.mpr hY
  field_simp [hY, hY']
  ring

/-- Sign flip `d ↦ -d` preserves `X2`. -/
theorem X2_neg_d (d X Y : ℚ) :
    X2 (-d) X Y = X2 d X Y := by
  unfold X2
  rw [show X ^ 2 + (-d) ^ 2 = X ^ 2 + d ^ 2 by ring]

/-- Sign flip `d ↦ -d` preserves `Y2`. -/
theorem Y2_neg_d (d X Y : ℚ) :
    Y2 (-d) X Y = Y2 d X Y := by
  unfold Y2
  rw [show (X ^ 2 + (-d) ^ 2) * (X ^ 4 - 6 * (-d) ^ 2 * X ^ 2 + (-d) ^ 4) =
    (X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4) by ring]

/-- Duplication `X2` commutes with quadratic scaling `(d, X, Y) ↦ (k^2 * d, k^2 * X, k^3 * Y)`. -/
theorem X2_scale (k d X Y : ℚ) (hk : k ≠ 0) (hY : Y ≠ 0) :
    X2 (k ^ 2 * d) (k ^ 2 * X) (k ^ 3 * Y) = k ^ 2 * X2 d X Y := by
  unfold X2
  field_simp [hk, hY]
  ring

/-- Duplication `Y2` commutes with quadratic scaling `(d, X, Y) ↦ (k^2 * d, k^2 * X, k^3 * Y)`. -/
theorem Y2_scale (k d X Y : ℚ) (hk : k ≠ 0) (hY : Y ≠ 0) :
    Y2 (k ^ 2 * d) (k ^ 2 * X) (k ^ 3 * Y) = k ^ 3 * Y2 d X Y := by
  unfold Y2
  field_simp [hk, hY]
  ring

/-- A non-2-torsion point `(X, Y)` (`Y ≠ 0`) on `E_d` necessarily has `X ≠ 0`. -/
theorem X_ne_zero_of_curve (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    X ≠ 0 := by
  intro hX
  subst hX
  apply hY
  have h0 : Y ^ 2 = 0 := by
    rw [hcurve]
    ring
  nlinarith

/-- At any non-2-torsion point `(X, Y)` on `E_d`, `X^2 + d^2` is strictly positive. -/
theorem X_sq_add_d_sq_pos (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    0 < X ^ 2 + d ^ 2 := by
  have hX : X ≠ 0 := X_ne_zero_of_curve d X Y hcurve hY
  rcases lt_or_gt_of_ne hX with hlt | hgt
  · nlinarith
  · nlinarith

/-- At any non-2-torsion point `(X, Y)` on `E_d`, the doubled abscissa `X2 d X Y` is strictly
positive, and in particular nonzero. -/
theorem X2_pos (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    0 < X2 d X Y := by
  have hnum_pos : 0 < X ^ 2 + d ^ 2 := X_sq_add_d_sq_pos d X Y hcurve hY
  have hnum_ne : X ^ 2 + d ^ 2 ≠ 0 := ne_of_gt hnum_pos
  have hroot_ne : (X ^ 2 + d ^ 2) / (2 * Y) ≠ 0 :=
    div_ne_zero hnum_ne (mul_ne_zero two_ne_zero hY)
  rw [X2_eq_sq]
  rcases lt_or_gt_of_ne hroot_ne with hlt | hgt
  · nlinarith
  · nlinarith

/-- Corollary: `X2 d X Y ≠ 0` at any non-2-torsion point `(X, Y)` on `E_d`. -/
theorem X2_ne_zero (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    X2 d X Y ≠ 0 :=
  ne_of_gt (X2_pos d X Y hcurve hY)

/-- Characterization of when `[2](X, Y)` is a 2-torsion point (`Y2 = 0`): for `(X, Y)` on `E_d`
with `Y ≠ 0`, `Y2 d X Y = 0` iff `X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4 = 0`. -/
theorem Y2_eq_zero_iff (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    Y2 d X Y = 0 ↔ X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4 = 0 := by
  unfold Y2
  have hnum1 : X ^ 2 + d ^ 2 ≠ 0 := ne_of_gt (X_sq_add_d_sq_pos d X Y hcurve hY)
  have hden : 8 * Y ^ 3 ≠ 0 := mul_ne_zero (by linarith) (pow_ne_zero 3 hY)
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hmul | hden0
    · exact (mul_eq_zero.mp hmul).resolve_left hnum1
    · exact False.elim (hden hden0)
  · intro hq
    left
    rw [hq, mul_zero]

end MagicSquared.Elliptic.DuplicationFormula
