import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.TwoTorsion
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Descent.NonNegativeSquaresPrimePower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Absence of Rational 4-Torsion and Higher 2-Power Torsion on Congruent Number Curves

For any nonzero rational parameter `d ≠ 0`, the congruent number elliptic curve
$$E_d : Y^2 = X^3 - d^2 X$$
has rational 2-torsion subgroup `E_d(ℚ)[2] = {∞, (0, 0), (d, 0), (-d, 0)}`.

This module proves that `E_d(ℚ)` has **no rational 4-torsion** (and by iteration, no rational
`2^n`-torsion beyond 2-torsion, as well as no rational 3-torsion):

1. **Irrationality of `√2` and `√3` (`two_mul_sq_eq_sq_rat`, `three_mul_sq_eq_sq_rat`)**:
   Over `ℚ`, `2 * a^2 = b^2` forces `a = 0 ∧ b = 0`, and `3 * a^2 = b^2` forces `a = 0 ∧ b = 0`.
2. **Nonvanishing of 3-AP numerators and the 4-torsion quartic**:
   Since `X^2 ∓ 2*d*X - d^2 = (X ∓ d)^2 - 2*d^2`, neither quadratic factor of the duplication
   ordinate `Y2` can vanish over `ℚ` when `d ≠ 0`. Consequently `dupSubRoot d X Y ≠ 0`,
   `dupAddRoot d X Y ≠ 0`, and `X^4 - 6*d^2*X^2 + d^4 ≠ 0`.
3. **Absence of rational 4-torsion (`no_rational_four_torsion_on_congruent_curve`)**:
   For every `d ≠ 0` and every rational point `(X, Y)` on `E_d` with `Y ≠ 0`, the doubled point
   `[2](X, Y) = (X2 d X Y, Y2 d X Y)` satisfies `|d| < X2 d X Y` (`d < X2` and `-d < X2`),
   `X2 ∉ {0, d, -d}`, and `Y2 ≠ 0`, so `[2](X, Y)` is again a non-2-torsion rational point on `E_d`.
4. **Absence of rational 3-torsion (`X2_ne_X`, `no_rational_three_torsion_on_congruent_curve`)**:
   Since `4*X*Y^2 - (X^2 + d^2)^2 = 3*(X^2 - d^2)^2 - (2*d^2)^2`, we also have `X2 d X Y ≠ X`,
   so `[2]P ≠ ±P` for every non-2-torsion rational point `P` on `E_d`.
5. **Absence of higher 2-power torsion (`iterDup_not_two_torsion`,
   `no_higher_two_power_torsion_on_congruent_curve`)**:
   Iterating point duplication `n` times (`[2^n]P`) preserves `IsNonTwoTorsionPointRat` for all
   `n ≥ 0`, establishing `E_d(ℚ)[2^∞] = E_d(ℚ)[2]`.
-/

namespace MagicSquared.Elliptic.FourTorsionAbsence

open MagicSquared.Elliptic.DuplicationFormula
  (X2 Y2 dupRoot dupSubRoot dupAddRoot
   quartic_factor_eq_mul X2_eq_sq Y2_sq_eq_X2_cube_sub
   X2_sub_eq_sq X2_add_eq_sq X2_pos Y2_eq_zero_iff)
open MagicSquared.Elliptic.TwoTorsion (non_two_torsion_iff_rat)
open MagicSquared.Descent.NonNegativeSquaresPrimePower (two_mul_sq_eq_sq_int)

/-! ### 1. Irrationality of `√2` and `√3` over `ℚ` -/

private theorem mul_sq_eq_sq_rat_of_int {p : ℤ}
    (hp : ∀ u v : ℤ, p * u ^ 2 = v ^ 2 → u = 0 ∧ v = 0)
    (a b : ℚ) (h : (p : ℚ) * a ^ 2 = b ^ 2) : a = 0 ∧ b = 0 := by
  have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have h1 : (a.num : ℚ) = a * (a.den : ℚ) := (div_eq_iff had).mp a.num_div_den
  have h2 : (b.num : ℚ) = b * (b.den : ℚ) := (div_eq_iff hbd).mp b.num_div_den
  have hq : (p : ℚ) * ((a.num : ℚ) * (b.den : ℚ)) ^ 2 = ((b.num : ℚ) * (a.den : ℚ)) ^ 2 := by
    rw [h1, h2]
    calc
      (p : ℚ) * (a * (a.den : ℚ) * (b.den : ℚ)) ^ 2
          = ((p : ℚ) * a ^ 2) * ((a.den : ℚ) * (b.den : ℚ)) ^ 2 := by ring
      _ = b ^ 2 * ((a.den : ℚ) * (b.den : ℚ)) ^ 2 := by rw [h]
      _ = (b * (b.den : ℚ) * (a.den : ℚ)) ^ 2 := by ring
  have hz : p * (a.num * (b.den : ℤ)) ^ 2 = (b.num * (a.den : ℤ)) ^ 2 := by exact_mod_cast hq
  obtain ⟨hu0, hv0⟩ := hp (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ)) hz
  have hanum : a.num = 0 := (mul_eq_zero.mp hu0).resolve_right (Nat.cast_ne_zero.mpr b.den_nz)
  have hbnum : b.num = 0 := (mul_eq_zero.mp hv0).resolve_right (Nat.cast_ne_zero.mpr a.den_nz)
  exact ⟨by rw [← a.num_div_den, hanum]; simp, by rw [← b.num_div_den, hbnum]; simp⟩

/-- Over `ℚ`, `2 * a ^ 2 = b ^ 2` forces `a = 0` and `b = 0`. -/
theorem two_mul_sq_eq_sq_rat (a b : ℚ) (h : 2 * a ^ 2 = b ^ 2) : a = 0 ∧ b = 0 :=
  mul_sq_eq_sq_rat_of_int two_mul_sq_eq_sq_int a b (by exact_mod_cast h)

/-- Over `ℚ`, `b ^ 2 ≠ 2 * a ^ 2` whenever `a ≠ 0`. -/
theorem rat_sq_ne_two_mul_sq {a b : ℚ} (ha : a ≠ 0) : b ^ 2 ≠ 2 * a ^ 2 :=
  fun h => ha (two_mul_sq_eq_sq_rat a b h.symm).1

/-- `2` is not a square in `ℚ`. -/
theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 :=
  fun h => one_ne_zero (two_mul_sq_eq_sq_rat 1 q (by linarith)).1

/-- Infinite descent at `3` on `ℕ`: `3 * c ^ 2 = z ^ 2` forces `c = 0` and `z = 0`. -/
theorem three_mul_sq_eq_sq_nat (c z : ℕ) (h : 3 * c ^ 2 = z ^ 2) : c = 0 ∧ z = 0 := by
  have hp3 : Nat.Prime 3 := by decide
  induction' c using Nat.strong_induction_on with c ih generalizing z
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · exact ⟨rfl, pow_eq_zero (n := 2) (by omega)⟩
  · obtain ⟨z', rfl⟩ := hp3.dvd_of_dvd_pow ⟨c ^ 2, h.symm⟩
    have hc2_eq : c ^ 2 = 3 * z' ^ 2 := by
      have h9 : 3 * c ^ 2 = 3 * (3 * z' ^ 2) := by linear_combination h
      omega
    obtain ⟨c', rfl⟩ := hp3.dvd_of_dvd_pow ⟨z' ^ 2, hc2_eq⟩
    have hc'_eq : 3 * c' ^ 2 = z' ^ 2 := by
      have h9' : 3 * (3 * c' ^ 2) = 3 * z' ^ 2 := by linear_combination hc2_eq
      omega
    obtain ⟨hc'0, _⟩ := ih c' (by omega) z' hc'_eq
    omega

/-- Over `ℤ`, `3 * c ^ 2 = z ^ 2` forces `c = 0` and `z = 0`. -/
theorem three_mul_sq_eq_sq_int (c z : ℤ) (h : 3 * c ^ 2 = z ^ 2) : c = 0 ∧ z = 0 := by
  have hcast : ((3 * c.natAbs ^ 2 : ℕ) : ℤ) = ((z.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast; rw [sq_abs, sq_abs, h]
  obtain ⟨hc0, hz0⟩ := three_mul_sq_eq_sq_nat c.natAbs z.natAbs (by exact_mod_cast hcast)
  exact ⟨Int.natAbs_eq_zero.mp hc0, Int.natAbs_eq_zero.mp hz0⟩

/-- Over `ℚ`, `3 * a ^ 2 = b ^ 2` forces `a = 0` and `b = 0`. -/
theorem three_mul_sq_eq_sq_rat (a b : ℚ) (h : 3 * a ^ 2 = b ^ 2) : a = 0 ∧ b = 0 :=
  mul_sq_eq_sq_rat_of_int three_mul_sq_eq_sq_int a b (by exact_mod_cast h)

/-- `3` is not a square in `ℚ`. -/
theorem rat_sq_ne_three (q : ℚ) : q ^ 2 ≠ 3 :=
  fun h => one_ne_zero (three_mul_sq_eq_sq_rat 1 q (by linarith)).1

/-! ### 2. Nonvanishing of 3-AP Numerators and the 4-Torsion Quartic -/

/-- Completing the square in the lower 3-AP numerator `X^2 - 2*d*X - d^2`. -/
theorem sub_numerator_complete_sq (d X : ℚ) :
    X ^ 2 - 2 * d * X - d ^ 2 = (X - d) ^ 2 - 2 * d ^ 2 := by ring

/-- Completing the square in the upper 3-AP numerator `X^2 + 2*d*X - d^2`. -/
theorem add_numerator_complete_sq (d X : ℚ) :
    X ^ 2 + 2 * d * X - d ^ 2 = (X + d) ^ 2 - 2 * d ^ 2 := by ring

/-- For `d ≠ 0`, `X^2 - 2*d*X - d^2 ≠ 0` for every rational `X`. -/
theorem sub_numerator_ne_zero {d : ℚ} (hd : d ≠ 0) (X : ℚ) :
    X ^ 2 - 2 * d * X - d ^ 2 ≠ 0 := by
  intro h
  have hsq : (X - d) ^ 2 = 2 * d ^ 2 := by
    linear_combination h - sub_numerator_complete_sq d X
  exact rat_sq_ne_two_mul_sq hd hsq

/-- For `d ≠ 0`, `X^2 + 2*d*X - d^2 ≠ 0` for every rational `X`. -/
theorem add_numerator_ne_zero {d : ℚ} (hd : d ≠ 0) (X : ℚ) :
    X ^ 2 + 2 * d * X - d ^ 2 ≠ 0 := by
  intro h
  have hsq : (X + d) ^ 2 = 2 * d ^ 2 := by
    linear_combination h - add_numerator_complete_sq d X
  exact rat_sq_ne_two_mul_sq hd hsq

/-- For `d ≠ 0`, the 4-torsion quartic polynomial `X^4 - 6*d^2*X^2 + d^4` has no rational roots. -/
theorem quartic_factor_ne_zero {d : ℚ} (hd : d ≠ 0) (X : ℚ) :
    X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4 ≠ 0 := by
  rw [← quartic_factor_eq_mul]
  exact mul_ne_zero (sub_numerator_ne_zero hd X) (add_numerator_ne_zero hd X)

/-- For `d ≠ 0` and `Y ≠ 0`, the lower 3-AP root `dupSubRoot d X Y` is nonzero. -/
theorem dupSubRoot_ne_zero {d X Y : ℚ} (hd : d ≠ 0) (hY : Y ≠ 0) :
    dupSubRoot d X Y ≠ 0 := by
  unfold dupSubRoot
  exact div_ne_zero (sub_numerator_ne_zero hd X) (mul_ne_zero two_ne_zero hY)

/-- For `d ≠ 0` and `Y ≠ 0`, the upper 3-AP root `dupAddRoot d X Y` is nonzero. -/
theorem dupAddRoot_ne_zero {d X Y : ℚ} (hd : d ≠ 0) (hY : Y ≠ 0) :
    dupAddRoot d X Y ≠ 0 := by
  unfold dupAddRoot
  exact div_ne_zero (add_numerator_ne_zero hd X) (mul_ne_zero two_ne_zero hY)

/-! ### 3. Absence of Rational 4-Torsion on `E_d` -/

/-- For `d ≠ 0` and any non-2-torsion rational point `(X, Y)` on `E_d`, `d < X2 d X Y`. -/
theorem step_lt_X2 {d X Y : ℚ} (hd : d ≠ 0)
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    d < X2 d X Y := by
  have hsub : X2 d X Y - d = (dupSubRoot d X Y) ^ 2 := X2_sub_eq_sq d X Y hcurve hY
  have hpos : 0 < (dupSubRoot d X Y) ^ 2 := sq_pos_of_ne_zero (dupSubRoot_ne_zero hd hY)
  linarith

/-- For `d ≠ 0` and any non-2-torsion rational point `(X, Y)` on `E_d`, `-d < X2 d X Y`. -/
theorem neg_step_lt_X2 {d X Y : ℚ} (hd : d ≠ 0)
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    -d < X2 d X Y := by
  have hadd : X2 d X Y + d = (dupAddRoot d X Y) ^ 2 := X2_add_eq_sq d X Y hcurve hY
  have hpos : 0 < (dupAddRoot d X Y) ^ 2 := sq_pos_of_ne_zero (dupAddRoot_ne_zero hd hY)
  linarith

/-- Every doubled non-2-torsion rational point on `E_d` (`d ≠ 0`) lies strictly to the right of
`|d|` (`|d| < X2 d X Y`), i.e. on the unbounded connected component of `E_d(ℝ)`. -/
theorem abs_step_lt_X2 {d X Y : ℚ} (hd : d ≠ 0)
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    |d| < X2 d X Y :=
  abs_lt.mpr ⟨by linarith [neg_step_lt_X2 hd hcurve hY], step_lt_X2 hd hcurve hY⟩

/-- For `d ≠ 0` and `(X, Y)` on `E_d` with `Y ≠ 0`, the doubled ordinate `Y2 d X Y` is nonzero. -/
theorem Y2_ne_zero {d X Y : ℚ} (hd : d ≠ 0)
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    Y2 d X Y ≠ 0 := by
  rw [ne_eq, Y2_eq_zero_iff d X Y hcurve hY]
  exact quartic_factor_ne_zero hd X

/-- **Classical Absence of Rational 4-Torsion on Congruent Number Curves.**
For every nonzero `d : ℚ` (`d ≠ 0`) and every rational point `(X, Y)` on
`E_d : Y^2 = X^3 - d^2 * X` with `Y ≠ 0`, the doubled point `(X2 d X Y, Y2 d X Y)` avoids all
three 2-torsion abscissas (`X2 ≠ 0`, `X2 ≠ d`, `X2 ≠ -d`) and has nonzero ordinate `Y2 ≠ 0`. -/
theorem no_rational_four_torsion_on_congruent_curve (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    X2 d X Y ≠ 0 ∧ X2 d X Y ≠ d ∧ X2 d X Y ≠ -d ∧ Y2 d X Y ≠ 0 := by
  have hY2 : Y2 d X Y ≠ 0 := Y2_ne_zero hd hcurve hY
  have hcurve2 : Y2 d X Y ^ 2 = X2 d X Y ^ 3 - d ^ 2 * X2 d X Y :=
    Y2_sq_eq_X2_cube_sub d X Y hcurve hY
  obtain ⟨hne0, hned, hnenegd⟩ := (non_two_torsion_iff_rat hcurve2).mp hY2
  exact ⟨hne0, hned, hnenegd, hY2⟩

/-- List-membership formulation: `X2 d X Y ∉ [0, d, -d]` and `Y2 d X Y ≠ 0`. -/
theorem no_rational_four_torsion_not_mem_list (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    X2 d X Y ∉ [(0 : ℚ), d, -d] ∧ Y2 d X Y ≠ 0 := by
  obtain ⟨h0, hd1, hd2, hY2⟩ := no_rational_four_torsion_on_congruent_curve d X Y hd hcurve hY
  refine ⟨?_, hY2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h0, hd1, hd2⟩

/-- Point-doubling preserves `IsNonTwoTorsionPointRat` for every nonzero step `d ≠ 0`. -/
theorem doubled_point_isNonTwoTorsionRat (d X Y : ℚ)
    (hd : d ≠ 0) (h : IsNonTwoTorsionPointRat d X Y) :
    IsNonTwoTorsionPointRat d (X2 d X Y) (Y2 d X Y) :=
  ⟨Y2_sq_eq_X2_cube_sub d X Y h.1 h.2, Y2_ne_zero hd h.1 h.2⟩

/-- Negated existential statement: `E_d(ℚ)` (`d ≠ 0`) contains no point of exact order `4`. -/
theorem not_exists_rational_four_torsion (d : ℚ) (hd : d ≠ 0) :
    ¬ ∃ X Y : ℚ, OnCongruentCurveRat d X Y ∧ Y ≠ 0 ∧
      (X2 d X Y = 0 ∨ X2 d X Y = d ∨ X2 d X Y = -d ∨ Y2 d X Y = 0) := by
  rintro ⟨X, Y, hcurve, hY, h0 | hd1 | hd2 | hY2⟩
  · exact (no_rational_four_torsion_on_congruent_curve d X Y hd hcurve hY).1 h0
  · exact (no_rational_four_torsion_on_congruent_curve d X Y hd hcurve hY).2.1 hd1
  · exact (no_rational_four_torsion_on_congruent_curve d X Y hd hcurve hY).2.2.1 hd2
  · exact (no_rational_four_torsion_on_congruent_curve d X Y hd hcurve hY).2.2.2 hY2

/-- Integer-coordinate corollary: for any nonzero `d : ℤ` and any non-2-torsion integral point
`(X, Y)` on `E_d`, its rational double avoids `{0, d, -d}` and has `Y2 ≠ 0`. -/
theorem no_integral_four_torsion_on_congruent_curve (d X Y : ℤ)
    (hd : d ≠ 0) (h : IsNonTwoTorsionPoint d X Y) :
    X2 (d : ℚ) (X : ℚ) (Y : ℚ) ≠ 0 ∧ X2 (d : ℚ) (X : ℚ) (Y : ℚ) ≠ (d : ℚ) ∧
    X2 (d : ℚ) (X : ℚ) (Y : ℚ) ≠ -(d : ℚ) ∧ Y2 (d : ℚ) (X : ℚ) (Y : ℚ) ≠ 0 := by
  have hQ := CongruentCurve.isNonTwoTorsionPointRat_of_int h
  exact no_rational_four_torsion_on_congruent_curve (d : ℚ) (X : ℚ) (Y : ℚ)
    (Int.cast_ne_zero.mpr hd) hQ.1 hQ.2

/-! ### 4. Absence of Rational 3-Torsion (`[2]P ≠ ±P`) -/

/-- Exact polynomial identity governing `X2 d X Y = X` (3-torsion condition) on `E_d`. -/
theorem three_torsion_numerator_identity (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) :
    4 * X * Y ^ 2 - (X ^ 2 + d ^ 2) ^ 2 =
      3 * (X ^ 2 - d ^ 2) ^ 2 - (2 * d ^ 2) ^ 2 := by
  unfold OnCongruentCurveRat at hcurve
  rw [hcurve]
  ring

/-- For `d ≠ 0` and `(X, Y)` on `E_d(ℚ)` with `Y ≠ 0`, doubling never fixes the abscissa:
`X2 d X Y ≠ X`. -/
theorem X2_ne_X (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    X2 d X Y ≠ X := by
  intro hEq
  have hden : 4 * Y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hY)
  have hnum : (X ^ 2 + d ^ 2) ^ 2 = X * (4 * Y ^ 2) := by
    unfold X2 at hEq
    exact (div_eq_iff hden).mp hEq
  have hdiff : 4 * X * Y ^ 2 - (X ^ 2 + d ^ 2) ^ 2 = 0 := by linarith
  rw [three_torsion_numerator_identity d X Y hcurve] at hdiff
  have h3sq : 3 * (X ^ 2 - d ^ 2) ^ 2 = (2 * d ^ 2) ^ 2 := by linarith
  have h2d2_zero : 2 * d ^ 2 = 0 := (three_mul_sq_eq_sq_rat (X ^ 2 - d ^ 2) (2 * d ^ 2) h3sq).2
  have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  exact mul_ne_zero two_ne_zero hd2_ne h2d2_zero

/-- Absence of rational 3-torsion on `E_d(ℚ)` (`d ≠ 0`): `[2]P ≠ P` and `[2]P ≠ -P` for every
non-2-torsion rational point `P = (X, Y)`. -/
theorem no_rational_three_torsion_on_congruent_curve (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    (X2 d X Y, Y2 d X Y) ≠ (X, Y) ∧ (X2 d X Y, Y2 d X Y) ≠ (X, -Y) := by
  have hne : X2 d X Y ≠ X := X2_ne_X d X Y hd hcurve hY
  refine ⟨?_, ?_⟩ <;> (intro h; exact hne (congrArg Prod.fst h))

/-! ### 5. Iterated Duplication `[2^n]P` and Absence of Higher 2-Power Torsion -/

/-- Point-doubling map `P ↦ [2]P = (X2 d P.1 P.2, Y2 d P.1 P.2)` on `E_d(ℚ)`. -/
def dupPoint (d : ℚ) (P : ℚ × ℚ) : ℚ × ℚ :=
  (X2 d P.1 P.2, Y2 d P.1 P.2)

/-- `n`-fold iterated duplication `[2^n]P` on `E_d(ℚ)`. -/
def iterDup (d : ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, P => P
  | n + 1, P => dupPoint d (iterDup d n P)

@[simp] theorem iterDup_zero (d : ℚ) (P : ℚ × ℚ) : iterDup d 0 P = P := rfl

@[simp] theorem iterDup_succ (d : ℚ) (n : ℕ) (P : ℚ × ℚ) :
    iterDup d (n + 1) P = dupPoint d (iterDup d n P) := rfl

theorem iterDup_one (d : ℚ) (P : ℚ × ℚ) : iterDup d 1 P = dupPoint d P := rfl

theorem iterDup_add (d : ℚ) (m n : ℕ) (P : ℚ × ℚ) :
    iterDup d (m + n) P = iterDup d m (iterDup d n P) := by
  induction' m with m ih
  · simp only [Nat.zero_add, iterDup_zero]
  · simp only [Nat.succ_add, iterDup_succ, ih]

/-- Every iterate `[2^n]P` (`n : ℕ`) of a non-2-torsion rational point `P` on `E_d` (`d ≠ 0`)
remains a non-2-torsion rational point on `E_d`. -/
theorem iterDup_isNonTwoTorsionRat (d : ℚ) (hd : d ≠ 0) (n : ℕ) (P : ℚ × ℚ)
    (hP : IsNonTwoTorsionPointRat d P.1 P.2) :
    IsNonTwoTorsionPointRat d (iterDup d n P).1 (iterDup d n P).2 := by
  induction' n with n ih
  · exact hP
  · exact doubled_point_isNonTwoTorsionRat d _ _ hd ih

/-- For any `n : ℕ`, `d ≠ 0`, and non-2-torsion rational point `(X, Y)` on `E_d`, `[2^n](X, Y)`
avoids all three 2-torsion abscissas `{0, d, -d}` and has nonzero ordinate. -/
theorem iterDup_not_two_torsion (d : ℚ) (hd : d ≠ 0) (n : ℕ) (X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    (iterDup d n (X, Y)).1 ≠ 0 ∧ (iterDup d n (X, Y)).1 ≠ d ∧
    (iterDup d n (X, Y)).1 ≠ -d ∧ (iterDup d n (X, Y)).2 ≠ 0 := by
  have hiter := iterDup_isNonTwoTorsionRat d hd n (X, Y) ⟨hcurve, hY⟩
  obtain ⟨h0, hd1, hd2⟩ := (non_two_torsion_iff_rat hiter.1).mp hiter.2
  exact ⟨h0, hd1, hd2, hiter.2⟩

/-- For every `n ≥ 1`, `[2^n](X, Y)` has a nonzero rational square abscissa strictly greater
than `|d|`, and never coincides with the previous iterate `[2^(n-1)](X, Y)` (`X_{n} ≠ X_{n-1}`). -/
theorem iterDup_pos_iter_properties (d : ℚ) (hd : d ≠ 0) (n : ℕ) (hn : 1 ≤ n)
    (X Y : ℚ) (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    (∃ r : ℚ, r ≠ 0 ∧ (iterDup d n (X, Y)).1 = r ^ 2) ∧
    |d| < (iterDup d n (X, Y)).1 ∧ (iterDup d n (X, Y)).1 ≠ (iterDup d (n - 1) (X, Y)).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  set Q := iterDup d k (X, Y)
  have hQ := iterDup_isNonTwoTorsionRat d hd k (X, Y) ⟨hcurve, hY⟩
  have hXpos : 0 < X2 d Q.1 Q.2 := X2_pos d Q.1 Q.2 hQ.1 hQ.2
  have hsq : X2 d Q.1 Q.2 = (dupRoot d Q.1 Q.2) ^ 2 := X2_eq_sq d Q.1 Q.2
  have hr_ne : dupRoot d Q.1 Q.2 ≠ 0 := fun hr0 => by rw [hr0] at hsq; linarith
  exact ⟨⟨dupRoot d Q.1 Q.2, hr_ne, hsq⟩, abs_step_lt_X2 hd hQ.1 hQ.2, X2_ne_X d Q.1 Q.2 hd hQ.1 hQ.2⟩

/-- **`E_d(ℚ)[2^∞] = E_d(ℚ)[2]` (Zero 2-Power Torsion Beyond 2-Torsion).**
For `d ≠ 0`, there is no `n ≥ 1` and no non-2-torsion rational point `(X, Y)` on `E_d` whose
`2^n`-multiple `[2^n](X, Y)` lands in the 2-torsion subgroup. -/
theorem no_higher_two_power_torsion_on_congruent_curve (d : ℚ) (hd : d ≠ 0) :
    ¬ ∃ (n : ℕ) (X Y : ℚ), 1 ≤ n ∧ OnCongruentCurveRat d X Y ∧ Y ≠ 0 ∧
      ((iterDup d n (X, Y)).1 = 0 ∨ (iterDup d n (X, Y)).1 = d ∨
       (iterDup d n (X, Y)).1 = -d ∨ (iterDup d n (X, Y)).2 = 0) := by
  rintro ⟨n, X, Y, _hn, hcurve, hY, h0 | hd1 | hd2 | hYn⟩
  · exact (iterDup_not_two_torsion d hd n X Y hcurve hY).1 h0
  · exact (iterDup_not_two_torsion d hd n X Y hcurve hY).2.1 hd1
  · exact (iterDup_not_two_torsion d hd n X Y hcurve hY).2.2.1 hd2
  · exact (iterDup_not_two_torsion d hd n X Y hcurve hY).2.2.2 hYn

end MagicSquared.Elliptic.FourTorsionAbsence
