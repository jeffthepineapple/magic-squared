import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Congruent Number Elliptic Curves and 3-Term Arithmetic Progressions of Squares

For a step parameter `d`, the congruent number curve `E_d` is defined in Weierstrass form by
`Y ^ 2 = X ^ 3 - d ^ 2 * X`.

This module establishes the fundamental bridge between `3 × 3` magic squares of squares and
congruent number elliptic curves:
- `OnCongruentCurve` and `IsNonTwoTorsionPoint` over `ℤ` (plus `ℚ` counterparts),
- `three_ap_squares_to_congruent_curve`: a 3-term arithmetic progression of positive integer
  squares `(x ^ 2, c ^ 2, z ^ 2)` with common difference `d` produces the non-2-torsion integral
  point `(c ^ 2, c * x * z)` on `E_d`,
- `magic_square_to_four_congruent_curves`: any `IsMagicSquareOfSquares (lucasSquare ((c : ℤ)^2) u v)`
  with `0 < c` yields non-2-torsion integral points sharing the square abscissa `X = (c : ℤ) ^ 2`
  across the four distinct congruent number curves `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`,
- `congruent_curve_rat_to_three_ap`: conversely over `ℚ`, any point `(X, Y)` on `E_d` with `Y ≠ 0`
  yields the polynomial identity `(X^2 - 2*d*X - d^2)^2 + (X^2 + 2*d*X - d^2)^2 = 2*(X^2 + d^2)^2`
  and, upon scaling by `1 / (2 * Y)`, a 3-term arithmetic progression of rational squares with
  exact step `d`.
-/

namespace MagicSquared.Elliptic.CongruentCurve

/-- Integral point `(X, Y)` on the congruent number curve `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
def OnCongruentCurve (d X Y : ℤ) : Prop :=
  Y ^ 2 = X ^ 3 - d ^ 2 * X

/-- Non-2-torsion integral point `(X, Y)` on `E_d`, i.e., `Y ^ 2 = X ^ 3 - d ^ 2 * X` with `Y ≠ 0`. -/
def IsNonTwoTorsionPoint (d X Y : ℤ) : Prop :=
  OnCongruentCurve d X Y ∧ Y ≠ 0

/-- Rational point `(X, Y)` on the congruent number curve `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
def OnCongruentCurveRat (d X Y : ℚ) : Prop :=
  Y ^ 2 = X ^ 3 - d ^ 2 * X

/-- Non-2-torsion rational point `(X, Y)` on `E_d`, i.e., `Y ^ 2 = X ^ 3 - d ^ 2 * X` with `Y ≠ 0`. -/
def IsNonTwoTorsionPointRat (d X Y : ℚ) : Prop :=
  OnCongruentCurveRat d X Y ∧ Y ≠ 0

/-! ### Basic structural and symmetry properties -/

theorem onCongruentCurve_neg_d (d X Y : ℤ) :
    OnCongruentCurve (-d) X Y ↔ OnCongruentCurve d X Y := by
  unfold OnCongruentCurve
  rw [neg_sq]

theorem isNonTwoTorsionPoint_neg_d (d X Y : ℤ) :
    IsNonTwoTorsionPoint (-d) X Y ↔ IsNonTwoTorsionPoint d X Y := by
  unfold IsNonTwoTorsionPoint
  rw [onCongruentCurve_neg_d]

theorem onCongruentCurve_neg_y (d X Y : ℤ) :
    OnCongruentCurve d X (-Y) ↔ OnCongruentCurve d X Y := by
  unfold OnCongruentCurve
  rw [neg_sq]

theorem isNonTwoTorsionPoint_neg_y (d X Y : ℤ) :
    IsNonTwoTorsionPoint d X (-Y) ↔ IsNonTwoTorsionPoint d X Y := by
  unfold IsNonTwoTorsionPoint
  rw [onCongruentCurve_neg_y, neg_ne_zero]

theorem abscissa_ne_zero_of_nonTwoTorsion {d X Y : ℤ}
    (h : IsNonTwoTorsionPoint d X Y) : X ≠ 0 := by
  rcases h with ⟨hcurve, hY⟩
  intro hX
  apply hY
  unfold OnCongruentCurve at hcurve
  rw [hX] at hcurve
  have hY2 : Y ^ 2 = 0 := by linarith
  exact pow_eq_zero hY2

theorem abscissa_ne_step_of_nonTwoTorsion {d X Y : ℤ}
    (h : IsNonTwoTorsionPoint d X Y) : X ≠ d ∧ X ≠ -d := by
  rcases h with ⟨hcurve, hY⟩
  unfold OnCongruentCurve at hcurve
  refine ⟨?_, ?_⟩
  · intro hXd
    apply hY
    rw [hXd] at hcurve
    have hY2 : Y ^ 2 = 0 := by linear_combination hcurve
    exact pow_eq_zero hY2
  · intro hXnd
    apply hY
    rw [hXnd] at hcurve
    have hY2 : Y ^ 2 = 0 := by linear_combination hcurve
    exact pow_eq_zero hY2

theorem isNonTwoTorsionPointRat_of_int {d X Y : ℤ}
    (h : IsNonTwoTorsionPoint d X Y) :
    IsNonTwoTorsionPointRat (d : ℚ) (X : ℚ) (Y : ℚ) := by
  rcases h with ⟨hcurve, hY⟩
  refine ⟨?_, by exact_mod_cast hY⟩
  unfold OnCongruentCurveRat
  unfold OnCongruentCurve at hcurve
  exact_mod_cast hcurve

/-! ### From 3-term arithmetic progressions of squares and magic squares to `E_d` -/

/-- A 3-term arithmetic progression of positive squares `(x^2, c^2, z^2)` with step `d`
(`c^2 - x^2 = d` and `z^2 - c^2 = d`, `0 < x, c, z`) yields the non-2-torsion integral point
`(c^2, c * x * z)` on the congruent number curve `E_d`. -/
theorem three_ap_squares_to_congruent_curve (d x c z : ℤ)
    (hx : 0 < x) (hc : 0 < c) (hz : 0 < z)
    (h1 : c ^ 2 - x ^ 2 = d) (h2 : z ^ 2 - c ^ 2 = d) :
    IsNonTwoTorsionPoint d (c ^ 2) (c * x * z) := by
  have hx2 : x ^ 2 = c ^ 2 - d := by linarith
  have hz2 : z ^ 2 = c ^ 2 + d := by linarith
  refine ⟨?_, ?_⟩
  · unfold OnCongruentCurve
    calc
      (c * x * z) ^ 2 = c ^ 2 * x ^ 2 * z ^ 2 := by ring
      _ = c ^ 2 * (c ^ 2 - d) * (c ^ 2 + d) := by rw [hx2, hz2]
      _ = (c ^ 2) ^ 3 - d ^ 2 * c ^ 2 := by ring
  · exact ne_of_gt (mul_pos (mul_pos hc hx) hz)

/-- Helper: if `0 < c` and both `c^2 - d` and `c^2 + d` are positive integer squares, then `E_d`
admits a non-2-torsion integral point with abscissa `c^2` and positive ordinate. -/
theorem pos_squares_pair_to_congruent_curve (c d : ℤ) (hc : 0 < c)
    (hsub : IsPosSquare (c ^ 2 - d)) (hadd : IsPosSquare (c ^ 2 + d)) :
    ∃ Y : ℤ, 0 < Y ∧ IsNonTwoTorsionPoint d (c ^ 2) Y := by
  obtain ⟨x, hx, hx_eq⟩ := (isPosSquare_iff_exists_pos_root (c ^ 2 - d)).mp hsub
  obtain ⟨z, hz, hz_eq⟩ := (isPosSquare_iff_exists_pos_root (c ^ 2 + d)).mp hadd
  refine ⟨c * x * z, mul_pos (mul_pos hc hx) hz, ?_⟩
  exact three_ap_squares_to_congruent_curve d x c z hx hc hz (by linarith) (by linarith)

/-- Any magic square of squares in Lucas form `lucasSquare ((c : ℤ)^2) u v` (`0 < c`) yields
non-2-torsion integral points sharing the square abscissa `X = (c : ℤ)^2` on the four congruent
number curves `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`, with all four steps nonzero and pairwise
distinct in absolute value. -/
theorem magic_square_to_four_congruent_curves (c : ℕ) (hc : 0 < c) (u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    ∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
      IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
      IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
      IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄ ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
      u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
  rcases h with ⟨_hmagic, hdist, hpos⟩
  have hcZ : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  have hsteps := lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hdist
  have ha00 : IsPosSquare ((c : ℤ) ^ 2 - u) :=
    hpos ((lucasSquare ((c : ℤ) ^ 2) u v).a00) (by simp [Square3x3.toList, lucasSquare])
  have ha22 : IsPosSquare ((c : ℤ) ^ 2 + u) :=
    hpos ((lucasSquare ((c : ℤ) ^ 2) u v).a22) (by simp [Square3x3.toList, lucasSquare])
  have ha02 : IsPosSquare ((c : ℤ) ^ 2 - v) :=
    hpos ((lucasSquare ((c : ℤ) ^ 2) u v).a02) (by simp [Square3x3.toList, lucasSquare])
  have ha20 : IsPosSquare ((c : ℤ) ^ 2 + v) :=
    hpos ((lucasSquare ((c : ℤ) ^ 2) u v).a20) (by simp [Square3x3.toList, lucasSquare])
  have ha21 : IsPosSquare ((c : ℤ) ^ 2 - (u + v)) := by
    have hmem : (lucasSquare ((c : ℤ) ^ 2) u v).a21 ∈ (lucasSquare ((c : ℤ) ^ 2) u v).toList := by
      simp [Square3x3.toList]
    have hp := hpos _ hmem
    dsimp [lucasSquare] at hp
    have heq : (c : ℤ) ^ 2 - u - v = (c : ℤ) ^ 2 - (u + v) := by ring
    rwa [heq] at hp
  have ha01 : IsPosSquare ((c : ℤ) ^ 2 + (u + v)) := by
    have hmem : (lucasSquare ((c : ℤ) ^ 2) u v).a01 ∈ (lucasSquare ((c : ℤ) ^ 2) u v).toList := by
      simp [Square3x3.toList]
    have hp := hpos _ hmem
    dsimp [lucasSquare] at hp
    have heq : (c : ℤ) ^ 2 + u + v = (c : ℤ) ^ 2 + (u + v) := by ring
    rwa [heq] at hp
  have ha12 : IsPosSquare ((c : ℤ) ^ 2 - (u - v)) := by
    have hmem : (lucasSquare ((c : ℤ) ^ 2) u v).a12 ∈ (lucasSquare ((c : ℤ) ^ 2) u v).toList := by
      simp [Square3x3.toList]
    have hp := hpos _ hmem
    dsimp [lucasSquare] at hp
    have heq : (c : ℤ) ^ 2 - u + v = (c : ℤ) ^ 2 - (u - v) := by ring
    rwa [heq] at hp
  have ha10 : IsPosSquare ((c : ℤ) ^ 2 + (u - v)) := by
    have hmem : (lucasSquare ((c : ℤ) ^ 2) u v).a10 ∈ (lucasSquare ((c : ℤ) ^ 2) u v).toList := by
      simp [Square3x3.toList]
    have hp := hpos _ hmem
    dsimp [lucasSquare] at hp
    have heq : (c : ℤ) ^ 2 + u - v = (c : ℤ) ^ 2 + (u - v) := by ring
    rwa [heq] at hp
  obtain ⟨Y₁, _hY₁pos, hY₁⟩ := pos_squares_pair_to_congruent_curve (c : ℤ) u hcZ ha00 ha22
  obtain ⟨Y₂, _hY₂pos, hY₂⟩ := pos_squares_pair_to_congruent_curve (c : ℤ) v hcZ ha02 ha20
  obtain ⟨Y₃, _hY₃pos, hY₃⟩ := pos_squares_pair_to_congruent_curve (c : ℤ) (u + v) hcZ ha21 ha01
  obtain ⟨Y₄, _hY₄pos, hY₄⟩ := pos_squares_pair_to_congruent_curve (c : ℤ) (u - v) hcZ ha12 ha10
  exact ⟨Y₁, Y₂, Y₃, Y₄, hY₁, hY₂, hY₃, hY₄,
    hsteps.1, hsteps.2.1, hsteps.2.2.1, hsteps.2.2.2.1, hsteps.2.2.2.2⟩

/-- Explicit root-grid version: for a positive root grid `R` with `R.toSquare = lucasSquare C u v`,
the products of `R.r11` with each opposite root pair give explicit non-2-torsion integral points
sharing abscissa `(R.r11 : ℤ)^2` on `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`. -/
theorem rootSquare_to_four_congruent_curves (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hluc : R.toSquare = lucasSquare C u v) :
    C = (R.r11 : ℤ) ^ 2 ∧
    IsNonTwoTorsionPoint u ((R.r11 : ℤ) ^ 2) ((R.r11 : ℤ) * (R.r00 : ℤ) * (R.r22 : ℤ)) ∧
    IsNonTwoTorsionPoint v ((R.r11 : ℤ) ^ 2) ((R.r11 : ℤ) * (R.r02 : ℤ) * (R.r20 : ℤ)) ∧
    IsNonTwoTorsionPoint (u + v) ((R.r11 : ℤ) ^ 2) ((R.r11 : ℤ) * (R.r21 : ℤ) * (R.r01 : ℤ)) ∧
    IsNonTwoTorsionPoint (u - v) ((R.r11 : ℤ) ^ 2) ((R.r11 : ℤ) * (R.r12 : ℤ) * (R.r10 : ℤ)) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := hpos
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := congrArg Square3x3.a00 hluc
  have e01 : (R.r01 : ℤ) ^ 2 = C + u + v := congrArg Square3x3.a01 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := congrArg Square3x3.a02 hluc
  have e10 : (R.r10 : ℤ) ^ 2 = C + u - v := congrArg Square3x3.a10 hluc
  have e11 : (R.r11 : ℤ) ^ 2 = C := congrArg Square3x3.a11 hluc
  have e12 : (R.r12 : ℤ) ^ 2 = C - u + v := congrArg Square3x3.a12 hluc
  have e20 : (R.r20 : ℤ) ^ 2 = C + v := congrArg Square3x3.a20 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = C - u - v := congrArg Square3x3.a21 hluc
  have e22 : (R.r22 : ℤ) ^ 2 = C + u := congrArg Square3x3.a22 hluc
  refine ⟨e11.symm, ?_, ?_, ?_, ?_⟩
  · exact three_ap_squares_to_congruent_curve u (R.r00 : ℤ) (R.r11 : ℤ) (R.r22 : ℤ)
      (by exact_mod_cast h00) (by exact_mod_cast h11) (by exact_mod_cast h22)
      (by linarith) (by linarith)
  · exact three_ap_squares_to_congruent_curve v (R.r02 : ℤ) (R.r11 : ℤ) (R.r20 : ℤ)
      (by exact_mod_cast h02) (by exact_mod_cast h11) (by exact_mod_cast h20)
      (by linarith) (by linarith)
  · exact three_ap_squares_to_congruent_curve (u + v) (R.r21 : ℤ) (R.r11 : ℤ) (R.r01 : ℤ)
      (by exact_mod_cast h21) (by exact_mod_cast h11) (by exact_mod_cast h01)
      (by linarith) (by linarith)
  · exact three_ap_squares_to_congruent_curve (u - v) (R.r12 : ℤ) (R.r11 : ℤ) (R.r10 : ℤ)
      (by exact_mod_cast h12) (by exact_mod_cast h11) (by exact_mod_cast h10)
      (by linarith) (by linarith)

/-- From any `3 × 3` magic square of squares `S` (via primitive and `D₄` Lucas normalization),
one obtains `0 < c` and normalized parameters `0 < v < u` (`u ≠ 2 * v`) together with
non-2-torsion integral points sharing abscissa `(c : ℤ)^2` on `E_u`, `E_v`, `E_{u+v}`, `E_{u-v}`. -/
theorem exists_normalized_four_congruent_curves_of_magic (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) :
    ∃ (c : ℕ) (u v Y₁ Y₂ Y₃ Y₄ : ℤ),
      0 < c ∧ 0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
      IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
      IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
      IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄ := by
  obtain ⟨R, hRpos, _hRprim, hRmag, _⟩ := exists_primitive_divisor_of_magic S hS
  obtain ⟨C, u, v, hv, hvu, hu2v, hluc_mag, hcen⟩ :=
    exists_normalized_lucas_of_magic R.toSquare hRmag
  have hC : C = (R.r11 : ℤ) ^ 2 := hcen
  rw [hC] at hluc_mag
  have hc : 0 < R.r11 := hRpos.2.2.2.2.1
  obtain ⟨Y₁, Y₂, Y₃, Y₄, h1, h2, h3, h4, _⟩ :=
    magic_square_to_four_congruent_curves R.r11 hc u v hluc_mag
  exact ⟨R.r11, u, v, Y₁, Y₂, Y₃, Y₄, hc, hv, hvu, hu2v, h1, h2, h3, h4⟩

/-! ### Over `ℚ`: from non-2-torsion points on `E_d` to 3-APs of rational squares -/

/-- Exact polynomial identity underlying the 3-AP numerators on `E_d`. -/
theorem three_ap_numerator_sum_sq (d X : ℚ) :
    (X ^ 2 - 2 * d * X - d ^ 2) ^ 2 + (X ^ 2 + 2 * d * X - d ^ 2) ^ 2 =
      2 * (X ^ 2 + d ^ 2) ^ 2 := by
  ring

/-- Lower-step polynomial identity: `(X^2 + d^2)^2 - (X^2 - 2*d*X - d^2)^2 = 4*d*(X^3 - d^2*X)`. -/
theorem three_ap_numerator_diff_low (d X : ℚ) :
    (X ^ 2 + d ^ 2) ^ 2 - (X ^ 2 - 2 * d * X - d ^ 2) ^ 2 =
      4 * d * (X ^ 3 - d ^ 2 * X) := by
  ring

/-- Upper-step polynomial identity: `(X^2 + 2*d*X - d^2)^2 - (X^2 + d^2)^2 = 4*d*(X^3 - d^2*X)`. -/
theorem three_ap_numerator_diff_high (d X : ℚ) :
    (X ^ 2 + 2 * d * X - d ^ 2) ^ 2 - (X ^ 2 + d ^ 2) ^ 2 =
      4 * d * (X ^ 3 - d ^ 2 * X) := by
  ring

/-- Over `ℚ`, any point `(X, Y)` satisfying `Y^2 = X^3 - d^2 * X` with `Y ≠ 0` satisfies the
numerator 3-AP identity `(X^2 - 2*d*X - d^2)^2 + (X^2 + 2*d*X - d^2)^2 = 2 * (X^2 + d^2)^2`
and yields the scaled 3-term arithmetic progression of rational squares
`(((X^2 - 2*d*X - d^2) / (2*Y))^2, ((X^2 + d^2) / (2*Y))^2, ((X^2 + 2*d*X - d^2) / (2*Y))^2)`
with exact common difference `d` and nonzero middle root. -/
theorem congruent_curve_rat_to_three_ap (d X Y : ℚ)
    (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) (hY : Y ≠ 0) :
    (X ^ 2 - 2 * d * X - d ^ 2) ^ 2 + (X ^ 2 + 2 * d * X - d ^ 2) ^ 2 =
      2 * (X ^ 2 + d ^ 2) ^ 2 ∧
    ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2 - ((X ^ 2 - 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 = d ∧
    ((X ^ 2 + 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 - ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2 = d ∧
    ((X ^ 2 - 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 +
      ((X ^ 2 + 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 =
      2 * ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2 ∧
    (X ^ 2 + d ^ 2) / (2 * Y) ≠ 0 := by
  have h2Y : (2 : ℚ) * Y ≠ 0 := mul_ne_zero two_ne_zero hY
  have hX : X ≠ 0 := by
    intro hX0
    apply hY
    rw [hX0] at hcurve
    have hY2 : Y ^ 2 = 0 := by linarith
    exact pow_eq_zero hY2
  have hnum_ne : X ^ 2 + d ^ 2 ≠ 0 := by
    have hX2 : 0 < X ^ 2 := sq_pos_of_ne_zero hX
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    linarith
  refine ⟨by ring, ?_, ?_, ?_, div_ne_zero hnum_ne h2Y⟩
  · field_simp [h2Y]
    rw [mul_pow, hcurve]
    ring
  · field_simp [h2Y]
    rw [mul_pow, hcurve]
    ring
  · field_simp [h2Y]
    ring

/-- Existential summary over `ℚ`: every non-2-torsion rational point on `E_d` produces a 3-term
arithmetic progression of rational squares `(x^2, c^2, z^2)` with step `d` and `c ≠ 0`. -/
theorem exists_rat_three_ap_of_nonTwoTorsion (d X Y : ℚ)
    (h : IsNonTwoTorsionPointRat d X Y) :
    ∃ x c z : ℚ, c ≠ 0 ∧ c ^ 2 - x ^ 2 = d ∧ z ^ 2 - c ^ 2 = d ∧ x ^ 2 + z ^ 2 = 2 * c ^ 2 := by
  rcases h with ⟨hcurve, hY⟩
  obtain ⟨_hpoly, hlow, hhigh, hsum, hc_ne⟩ := congruent_curve_rat_to_three_ap d X Y hcurve hY
  exact ⟨(X ^ 2 - 2 * d * X - d ^ 2) / (2 * Y),
    (X ^ 2 + d ^ 2) / (2 * Y),
    (X ^ 2 + 2 * d * X - d ^ 2) / (2 * Y),
    hc_ne, hlow, hhigh, hsum⟩

/-- Rational converse: any 3-AP of rational squares `(x^2, c^2, z^2)` with step `d` and
`x, c, z ≠ 0` gives a non-2-torsion rational point `(c^2, c * x * z)` on `E_d`. -/
theorem three_ap_squares_rat_to_congruent_curve (d x c z : ℚ)
    (hx : x ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0)
    (h1 : c ^ 2 - x ^ 2 = d) (h2 : z ^ 2 - c ^ 2 = d) :
    IsNonTwoTorsionPointRat d (c ^ 2) (c * x * z) := by
  have hx2 : x ^ 2 = c ^ 2 - d := by linarith
  have hz2 : z ^ 2 = c ^ 2 + d := by linarith
  refine ⟨?_, mul_ne_zero (mul_ne_zero hc hx) hz⟩
  unfold OnCongruentCurveRat
  calc
    (c * x * z) ^ 2 = c ^ 2 * x ^ 2 * z ^ 2 := by ring
    _ = c ^ 2 * (c ^ 2 - d) * (c ^ 2 + d) := by rw [hx2, hz2]
    _ = (c ^ 2) ^ 3 - d ^ 2 * c ^ 2 := by ring

end MagicSquared.Elliptic.CongruentCurve

namespace MagicSquared.Elliptic
export CongruentCurve (
  OnCongruentCurve
  IsNonTwoTorsionPoint
  OnCongruentCurveRat
  IsNonTwoTorsionPointRat
  three_ap_squares_to_congruent_curve
  pos_squares_pair_to_congruent_curve
  magic_square_to_four_congruent_curves
  rootSquare_to_four_congruent_curves
  exists_normalized_four_congruent_curves_of_magic
  congruent_curve_rat_to_three_ap
  exists_rat_three_ap_of_nonTwoTorsion
  three_ap_squares_rat_to_congruent_curve
)
end MagicSquared.Elliptic
