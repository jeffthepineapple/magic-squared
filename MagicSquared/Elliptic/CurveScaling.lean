import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic Twist and Scaling Invariance of Congruent Number Curves

For a step parameter `d`, the congruent number elliptic curve `E_d` is given in Weierstrass model by
`Y ^ 2 = X ^ 3 - d ^ 2 * X`.

Replacing `d` by `k ^ 2 * d` induces the scaling map `(X, Y) ↦ (k ^ 2 * X, k ^ 3 * Y)` from `E_d`
to `E_{k^2 * d}`:
1. Over `ℤ` and `ℚ`, `Y ^ 2 = X ^ 3 - d ^ 2 * X` implies
   `(k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X)`, and for `k ≠ 0` over `ℤ`
   the converse also holds by cancellation of `k ^ 6`.
2. Over `ℚ` for `k ≠ 0`, `(X, Y)` lies on `E_d` with `Y ≠ 0` if and only if
   `(k ^ 2 * X, k ^ 3 * Y)` lies on `E_{k^2 * d}` with `k ^ 3 * Y ≠ 0`, with explicit inverse map
   `(X', Y') ↦ (X' / k ^ 2, Y' / k ^ 3)`.
3. Scaling `X ↦ k ^ 2 * X` preserves (and over `ℚ` for `k ≠ 0`, reflects) squareness of the
   abscissa `X`, as well as shared-abscissa witnesses across Lucas quadruples `(u, v, u + v, u - v)`.
-/

namespace MagicSquared.Elliptic.CurveScaling

/-! ### 1. Curve, non-2-torsion, and square-abscissa predicates over `ℤ` and `ℚ` -/

/-- A point `(X, Y) : ℤ × ℤ` lies on the congruent number curve `E_d : Y^2 = X^3 - d^2 * X`. -/
def OnCongruentCurveInt (d X Y : ℤ) : Prop :=
  Y ^ 2 = X ^ 3 - d ^ 2 * X

/-- A non-2-torsion integral point on `E_d : Y^2 = X^3 - d^2 * X` (`Y ≠ 0`). -/
def IsNonTwoTorsionInt (d X Y : ℤ) : Prop :=
  OnCongruentCurveInt d X Y ∧ Y ≠ 0

/-- A point `(X, Y) : ℚ × ℚ` lies on the congruent number curve `E_d : Y^2 = X^3 - d^2 * X`. -/
def OnCongruentCurveRat (d X Y : ℚ) : Prop :=
  Y ^ 2 = X ^ 3 - d ^ 2 * X

/-- A non-2-torsion rational point on `E_d : Y^2 = X^3 - d^2 * X` (`Y ≠ 0`). -/
def IsNonTwoTorsionRat (d X Y : ℚ) : Prop :=
  OnCongruentCurveRat d X Y ∧ Y ≠ 0

/-- Squareness of an integer abscissa (`∃ r : ℤ, X = r ^ 2`). -/
def IsSquareAbscissaInt (X : ℤ) : Prop :=
  ∃ r : ℤ, X = r ^ 2

/-- Squareness of a rational abscissa (`∃ r : ℚ, X = r ^ 2`). -/
def IsSquareAbscissaRat (X : ℚ) : Prop :=
  ∃ r : ℚ, X = r ^ 2

/-! ### 2. Scaling invariance over arbitrary commutative rings and `ℤ` -/

/-- Over any commutative ring `R`, `Y ^ 2 = X ^ 3 - d ^ 2 * X` implies
`(k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X)`. -/
theorem congruent_curve_scale {R : Type*} [CommRing R] {d X Y : R} (k : R)
    (h : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    (k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by
  calc
    (k ^ 3 * Y) ^ 2 = k ^ 6 * Y ^ 2 := by ring
    _ = k ^ 6 * (X ^ 3 - d ^ 2 * X) := by rw [h]
    _ = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by ring

/-- Exact polynomial factorization of the scaled Weierstrass equation residual over `ℤ`. -/
theorem congruent_curve_scale_poly_int (d X Y k : ℤ) :
    (k ^ 3 * Y) ^ 2 - ((k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X)) =
      k ^ 6 * (Y ^ 2 - (X ^ 3 - d ^ 2 * X)) := by
  ring

/-- Over `ℤ`, if `Y ^ 2 = X ^ 3 - d ^ 2 * X`, then
`(k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X)`. -/
theorem congruent_curve_scale_int {d X Y : ℤ} (k : ℤ)
    (h : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    (k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by
  calc
    (k ^ 3 * Y) ^ 2 = k ^ 6 * Y ^ 2 := by ring
    _ = k ^ 6 * (X ^ 3 - d ^ 2 * X) := by rw [h]
    _ = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by ring

/-- Predicate form of forward scaling over `ℤ`. -/
theorem onCongruentCurveInt_scale {d X Y : ℤ} (k : ℤ)
    (h : OnCongruentCurveInt d X Y) :
    OnCongruentCurveInt (k ^ 2 * d) (k ^ 2 * X) (k ^ 3 * Y) :=
  congruent_curve_scale_int k h

/-- Over `ℤ`, for `k ≠ 0`, `(X, Y)` lies on `E_d` iff `(k^2 * X, k^3 * Y)` lies on `E_{k^2 * d}`. -/
theorem congruent_curve_scale_iff_int {d X Y k : ℤ} (hk : k ≠ 0) :
    Y ^ 2 = X ^ 3 - d ^ 2 * X ↔
      (k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by
  constructor
  · exact congruent_curve_scale_int k
  · intro h
    have hdiff : k ^ 6 * (Y ^ 2 - (X ^ 3 - d ^ 2 * X)) = 0 := by
      rw [← congruent_curve_scale_poly_int, sub_eq_zero]
      exact h
    have hk6 : k ^ 6 ≠ 0 := pow_ne_zero 6 hk
    rcases mul_eq_zero.mp hdiff with hk0 | hzero
    · exact absurd hk0 hk6
    · exact sub_eq_zero.mp hzero

/-- Over `ℤ`, for `k ≠ 0`, non-2-torsion points are preserved and reflected by scaling. -/
theorem isNonTwoTorsionInt_scale_iff {d X Y k : ℤ} (hk : k ≠ 0) :
    IsNonTwoTorsionInt d X Y ↔
      IsNonTwoTorsionInt (k ^ 2 * d) (k ^ 2 * X) (k ^ 3 * Y) := by
  unfold IsNonTwoTorsionInt OnCongruentCurveInt
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk
  constructor
  · rintro ⟨hcurve, hY⟩
    exact ⟨congruent_curve_scale_int k hcurve, mul_ne_zero hk3 hY⟩
  · rintro ⟨hcurve, hkY⟩
    refine ⟨(congruent_curve_scale_iff_int hk).mpr hcurve, ?_⟩
    intro hY
    apply hkY
    rw [hY, mul_zero]

/-- Scaling `X ↦ k^2 * X` over `ℤ` preserves squareness of the abscissa (`∃ r, X = r ^ 2`). -/
theorem isSquareAbscissaInt_scale {X : ℤ} (k : ℤ) (hX : IsSquareAbscissaInt X) :
    IsSquareAbscissaInt (k ^ 2 * X) := by
  rcases hX with ⟨r, rfl⟩
  exact ⟨k * r, by ring⟩

/-- Scaling `X ↦ k^2 * X` over `ℤ` preserves `IsSquare X`. -/
theorem isSquare_int_scale {X : ℤ} (k : ℤ) (hX : IsSquare X) :
    IsSquare (k ^ 2 * X) := by
  rcases hX with ⟨r, rfl⟩
  exact ⟨k * r, by ring⟩

/-! ### 3. Quadratic twist / scaling equivalence over `ℚ` -/

/-- Exact polynomial factorization of the scaled Weierstrass equation residual over `ℚ`. -/
theorem congruent_curve_scale_poly_rat (d X Y k : ℚ) :
    (k ^ 3 * Y) ^ 2 - ((k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X)) =
      k ^ 6 * (Y ^ 2 - (X ^ 3 - d ^ 2 * X)) := by
  ring

/-- Over `ℚ`, if `Y ^ 2 = X ^ 3 - d ^ 2 * X`, then
`(k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X)`. -/
theorem congruent_curve_scale_rat {d X Y : ℚ} (k : ℚ)
    (h : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    (k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by
  calc
    (k ^ 3 * Y) ^ 2 = k ^ 6 * Y ^ 2 := by ring
    _ = k ^ 6 * (X ^ 3 - d ^ 2 * X) := by rw [h]
    _ = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by ring

/-- Inverse scaling over `ℚ`: for `k ≠ 0`, if `(X', Y')` lies on `E_{k^2 * d}`, then
`(X' / k ^ 2, Y' / k ^ 3)` lies on `E_d`. -/
theorem congruent_curve_unscale_rat {d X' Y' k : ℚ} (hk : k ≠ 0)
    (h : Y' ^ 2 = X' ^ 3 - (k ^ 2 * d) ^ 2 * X') :
    (Y' / k ^ 3) ^ 2 = (X' / k ^ 2) ^ 3 - d ^ 2 * (X' / k ^ 2) := by
  field_simp [hk]
  rw [h]
  ring

/-- Over `ℚ`, for `k ≠ 0`, `(X, Y)` lies on `E_d` iff `(k^2 * X, k^3 * Y)` lies on `E_{k^2 * d}`. -/
theorem congruent_curve_scale_iff_rat {d X Y k : ℚ} (hk : k ≠ 0) :
    Y ^ 2 = X ^ 3 - d ^ 2 * X ↔
      (k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) := by
  constructor
  · exact congruent_curve_scale_rat k
  · intro h
    have hun := congruent_curve_unscale_rat hk h
    have hX : k ^ 2 * X / k ^ 2 = X := by field_simp [hk]
    have hY : k ^ 3 * Y / k ^ 3 = Y := by field_simp [hk]
    rw [hX, hY] at hun
    exact hun

/-- Predicate form of `congruent_curve_scale_iff_rat`. -/
theorem onCongruentCurveRat_scale_iff {d X Y k : ℚ} (hk : k ≠ 0) :
    OnCongruentCurveRat d X Y ↔
      OnCongruentCurveRat (k ^ 2 * d) (k ^ 2 * X) (k ^ 3 * Y) :=
  congruent_curve_scale_iff_rat hk

/-- Non-vanishing of `Y` under scaling by `k ^ 3` (`k ≠ 0`) over `ℚ`. -/
theorem ord_ne_zero_scale_iff_rat {Y k : ℚ} (hk : k ≠ 0) :
    Y ≠ 0 ↔ k ^ 3 * Y ≠ 0 := by
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk
  constructor
  · exact mul_ne_zero hk3
  · intro hkY hY
    apply hkY
    rw [hY, mul_zero]

/-- Over `ℚ`, for `k ≠ 0`, `(X, Y)` lies on `E_d` with `Y ≠ 0` iff `(k^2 * X, k^3 * Y)` lies on
`E_{k^2 * d}` with `k^3 * Y ≠ 0`. -/
theorem congruent_curve_non_two_torsion_scale_iff_rat {d X Y k : ℚ} (hk : k ≠ 0) :
    (Y ^ 2 = X ^ 3 - d ^ 2 * X ∧ Y ≠ 0) ↔
      ((k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) ∧ k ^ 3 * Y ≠ 0) :=
  and_congr (congruent_curve_scale_iff_rat hk) (ord_ne_zero_scale_iff_rat hk)

/-- Predicate form of `congruent_curve_non_two_torsion_scale_iff_rat`. -/
theorem isNonTwoTorsionRat_scale_iff {d X Y k : ℚ} (hk : k ≠ 0) :
    IsNonTwoTorsionRat d X Y ↔
      IsNonTwoTorsionRat (k ^ 2 * d) (k ^ 2 * X) (k ^ 3 * Y) :=
  congruent_curve_non_two_torsion_scale_iff_rat hk

/-! ### 4. Squareness of the abscissa under scaling over `ℚ` -/

/-- Over `ℚ`, for `k ≠ 0`, `X` is a rational square (`∃ r, X = r ^ 2`) iff `k ^ 2 * X` is a
rational square. -/
theorem isSquareAbscissaRat_scale_iff {X k : ℚ} (hk : k ≠ 0) :
    (∃ r : ℚ, X = r ^ 2) ↔ (∃ r' : ℚ, k ^ 2 * X = r' ^ 2) := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨k * r, by ring⟩
  · rintro ⟨r', hr'⟩
    refine ⟨r' / k, ?_⟩
    field_simp [hk]
    rw [← hr']
    ring

/-- Named-predicate version of `isSquareAbscissaRat_scale_iff`. -/
theorem isSquareAbscissaRat_iff {X k : ℚ} (hk : k ≠ 0) :
    IsSquareAbscissaRat X ↔ IsSquareAbscissaRat (k ^ 2 * X) :=
  isSquareAbscissaRat_scale_iff hk

/-- Mathlib `IsSquare` version of rational abscissa squareness invariance (`k ≠ 0`). -/
theorem isSquare_rat_scale_iff {X k : ℚ} (hk : k ≠ 0) :
    IsSquare X ↔ IsSquare (k ^ 2 * X) := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨k * r, by ring⟩
  · rintro ⟨r', hr'⟩
    refine ⟨r' / k, ?_⟩
    field_simp [hk]
    rw [← hr']
    ring

/-- Casting a non-2-torsion integral point on `E_d` (`d, X, Y : ℤ`) yields a non-2-torsion
rational point on `E_{(d : ℚ)}`, preserving squareness of the abscissa. -/
theorem isNonTwoTorsionInt_to_rat {d X Y : ℤ} (h : IsNonTwoTorsionInt d X Y) :
    IsNonTwoTorsionRat (d : ℚ) (X : ℚ) (Y : ℚ) := by
  rcases h with ⟨hcurve, hY⟩
  refine ⟨?_, Int.cast_ne_zero.mpr hY⟩
  unfold OnCongruentCurveRat
  unfold OnCongruentCurveInt at hcurve
  exact_mod_cast hcurve

/-- Casting a square integer abscissa to `ℚ` preserves squareness. -/
theorem isSquareAbscissaInt_to_rat {X : ℤ} (hX : IsSquareAbscissaInt X) :
    IsSquareAbscissaRat (X : ℚ) := by
  rcases hX with ⟨r, rfl⟩
  exact ⟨(r : ℚ), by push_cast; rfl⟩

/-- Combined scaling equivalence over `ℚ` (`k ≠ 0`) for non-2-torsion points with square abscissa:
`(X, Y)` lies on `E_d` (`Y ≠ 0`) with square abscissa `X` iff `(k^2 * X, k^3 * Y)` lies on
`E_{k^2 * d}` (`k^3 * Y ≠ 0`) with square abscissa `k^2 * X`. -/
theorem congruent_curve_scale_square_abscissa_iff_rat {d X Y k : ℚ} (hk : k ≠ 0) :
    (Y ^ 2 = X ^ 3 - d ^ 2 * X ∧ Y ≠ 0 ∧ (∃ r : ℚ, X = r ^ 2)) ↔
      ((k ^ 3 * Y) ^ 2 = (k ^ 2 * X) ^ 3 - (k ^ 2 * d) ^ 2 * (k ^ 2 * X) ∧
        k ^ 3 * Y ≠ 0 ∧ (∃ r' : ℚ, k ^ 2 * X = r' ^ 2)) :=
  and_congr (congruent_curve_scale_iff_rat hk)
    (and_congr (ord_ne_zero_scale_iff_rat hk) (isSquareAbscissaRat_scale_iff hk))

/-- Existential quadratic-twist invariance of non-2-torsion rational points (`k ≠ 0`):
`E_d(ℚ)` has a non-2-torsion point iff `E_{k^2 * d}(ℚ)` has a non-2-torsion point. -/
theorem exists_non_two_torsion_rat_scale_iff {d k : ℚ} (hk : k ≠ 0) :
    (∃ X Y : ℚ, IsNonTwoTorsionRat d X Y) ↔
      (∃ X' Y' : ℚ, IsNonTwoTorsionRat (k ^ 2 * d) X' Y') := by
  constructor
  · rintro ⟨X, Y, hXY⟩
    exact ⟨k ^ 2 * X, k ^ 3 * Y, (isNonTwoTorsionRat_scale_iff hk).mp hXY⟩
  · rintro ⟨X', Y', hXY'⟩
    refine ⟨X' / k ^ 2, Y' / k ^ 3, ?_⟩
    rcases hXY' with ⟨hcurve', hY'⟩
    refine ⟨congruent_curve_unscale_rat hk hcurve', ?_⟩
    exact div_ne_zero hY' (pow_ne_zero 3 hk)

/-- Existential quadratic-twist invariance of non-2-torsion rational points with square abscissa
(`k ≠ 0`). -/
theorem exists_square_abscissa_point_rat_scale_iff {d k : ℚ} (hk : k ≠ 0) :
    (∃ X Y : ℚ, IsNonTwoTorsionRat d X Y ∧ IsSquareAbscissaRat X) ↔
      (∃ X' Y' : ℚ, IsNonTwoTorsionRat (k ^ 2 * d) X' Y' ∧ IsSquareAbscissaRat X') := by
  constructor
  · rintro ⟨X, Y, hpt, hsq⟩
    exact ⟨k ^ 2 * X, k ^ 3 * Y,
      (isNonTwoTorsionRat_scale_iff hk).mp hpt,
      (isSquareAbscissaRat_iff hk).mp hsq⟩
  · rintro ⟨X', Y', hpt', hsq'⟩
    rcases hpt' with ⟨hcurve', hY'⟩
    rcases hsq' with ⟨r', hr'⟩
    refine ⟨X' / k ^ 2, Y' / k ^ 3,
      ⟨congruent_curve_unscale_rat hk hcurve', div_ne_zero hY' (pow_ne_zero 3 hk)⟩,
      ⟨r' / k, ?_⟩⟩
    rw [hr']
    field_simp [hk]

/-- Simultaneous quadratic-twist invariance across a Lucas step quadruple `(u, v, u + v, u - v)`
sharing a common rational abscissa `X` (`k ≠ 0`). -/
theorem lucas_quadruple_curves_scale_iff_rat {u v X Y₁ Y₂ Y₃ Y₄ k : ℚ} (hk : k ≠ 0) :
    (IsNonTwoTorsionRat u X Y₁ ∧
      IsNonTwoTorsionRat v X Y₂ ∧
      IsNonTwoTorsionRat (u + v) X Y₃ ∧
      IsNonTwoTorsionRat (u - v) X Y₄ ∧
      IsSquareAbscissaRat X) ↔
    (IsNonTwoTorsionRat (k ^ 2 * u) (k ^ 2 * X) (k ^ 3 * Y₁) ∧
      IsNonTwoTorsionRat (k ^ 2 * v) (k ^ 2 * X) (k ^ 3 * Y₂) ∧
      IsNonTwoTorsionRat (k ^ 2 * u + k ^ 2 * v) (k ^ 2 * X) (k ^ 3 * Y₃) ∧
      IsNonTwoTorsionRat (k ^ 2 * u - k ^ 2 * v) (k ^ 2 * X) (k ^ 3 * Y₄) ∧
      IsSquareAbscissaRat (k ^ 2 * X)) := by
  have hadd : k ^ 2 * u + k ^ 2 * v = k ^ 2 * (u + v) := by ring
  have hsub : k ^ 2 * u - k ^ 2 * v = k ^ 2 * (u - v) := by ring
  rw [hadd, hsub]
  exact and_congr (isNonTwoTorsionRat_scale_iff hk)
    (and_congr (isNonTwoTorsionRat_scale_iff hk)
      (and_congr (isNonTwoTorsionRat_scale_iff hk)
        (and_congr (isNonTwoTorsionRat_scale_iff hk) (isSquareAbscissaRat_iff hk))))

end MagicSquared.Elliptic.CurveScaling
