import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Linked Genus-Five / Coupled Congruent Curve System of a Magic Square of Squares

In Lucas coordinates `lucasSquare (c ^ 2) u v`, a `3 × 3` magic square of squares consists of four
`3`-term arithmetic progressions of squares centered at `c ^ 2` with steps
`d₁ = u`, `d₂ = v`, `d₃ = u + v`, `d₄ = u - v`, satisfying `x_k ^ 2 = c ^ 2 - d_k` and
`z_k ^ 2 = c ^ 2 + d_k` (`k = 1..4`). With `y_k = c * x_k * z_k`, each `(c ^ 2, y_k)` lies on
`E_{d_k} : Y ^ 2 = X ^ 3 - d_k ^ 2 * X` sharing square abscissa `X = c ^ 2`.

This module proves:
1. Opposite-root sum and step-syzygy quadrics (`x_k ^ 2 + z_k ^ 2 = 2 * c ^ 2` for `k = 1..4`).
2. Center-`c ^ 6` eliminations `y_i ^ 2 - y_j ^ 2 = (d_j ^ 2 - d_i ^ 2) * c ^ 2`.
3. Linear eliminations of `c ^ 2` such as
   `(d₃ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₂ ^ 2) = (d₂ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₃ ^ 2)`,
   plus the pure ordinate quartic syzygy eliminating `c`, `u`, and `v` simultaneously.
4. Full equivalence between `IsMagicSquareOfSquares` and positive non-degenerate `LinkedCurveSystem`
   witnesses, together with non-vanishing of all elimination coefficients `d_j ^ 2 - d_i ^ 2`.
-/

namespace MagicSquared.Elliptic.LinkedGenusFiveSystem

/-! ### 1. General 2-covering, center-elimination, and `c ^ 2`-elimination identities -/

/-- Adding `x ^ 2 = c ^ 2 - d` and `z ^ 2 = c ^ 2 + d` eliminates the step `d`. -/
theorem two_cover_sum_sq {c d x z : ℤ}
    (hx : x ^ 2 = c ^ 2 - d) (hz : z ^ 2 = c ^ 2 + d) :
    x ^ 2 + z ^ 2 = 2 * c ^ 2 := by linarith

/-- Subtracting `x ^ 2 = c ^ 2 - d` from `z ^ 2 = c ^ 2 + d` eliminates `c ^ 2`. -/
theorem two_cover_diff_sq {c d x z : ℤ}
    (hx : x ^ 2 = c ^ 2 - d) (hz : z ^ 2 = c ^ 2 + d) :
    z ^ 2 - x ^ 2 = 2 * d := by linarith

/-- Multiplying `x ^ 2 = c ^ 2 - d` and `z ^ 2 = c ^ 2 + d` yields `x ^ 2 * z ^ 2 = c ^ 4 - d ^ 2`. -/
theorem two_cover_prod_sq {c d x z : ℤ}
    (hx : x ^ 2 = c ^ 2 - d) (hz : z ^ 2 = c ^ 2 + d) :
    x ^ 2 * z ^ 2 = c ^ 4 - d ^ 2 := by rw [hx, hz]; ring

/-- From `x ^ 2 = c ^ 2 - d`, `z ^ 2 = c ^ 2 + d`, and `y = c * x * z`, the point `(c ^ 2, y)`
satisfies the congruent number curve equation `y ^ 2 = (c ^ 2) ^ 3 - d ^ 2 * c ^ 2`. -/
theorem two_cover_curve_eq {c d x z y : ℤ}
    (hx : x ^ 2 = c ^ 2 - d) (hz : z ^ 2 = c ^ 2 + d) (hy : y = c * x * z) :
    y ^ 2 = (c ^ 2) ^ 3 - d ^ 2 * c ^ 2 := by
  have hprod : x ^ 2 * z ^ 2 = c ^ 4 - d ^ 2 := two_cover_prod_sq hx hz
  calc
    y ^ 2 = c ^ 2 * (x ^ 2 * z ^ 2) := by rw [hy]; ring
    _ = c ^ 2 * (c ^ 4 - d ^ 2) := by rw [hprod]
    _ = (c ^ 2) ^ 3 - d ^ 2 * c ^ 2 := by ring

/-- Subtracting two congruent curve equations with shared abscissa `X = c ^ 2` eliminates the
cubic center term `c ^ 6`: `y_i ^ 2 - y_j ^ 2 = (d_j ^ 2 - d_i ^ 2) * c ^ 2`. -/
theorem center_elimination {c d_i d_j y_i y_j : ℤ}
    (hi : y_i ^ 2 = (c ^ 2) ^ 3 - d_i ^ 2 * c ^ 2)
    (hj : y_j ^ 2 = (c ^ 2) ^ 3 - d_j ^ 2 * c ^ 2) :
    y_i ^ 2 - y_j ^ 2 = (d_j ^ 2 - d_i ^ 2) * c ^ 2 := by rw [hi, hj]; ring

/-- Center-elimination directly from two 2-coverings sharing `c`. -/
theorem center_elimination_of_two_cover {c d_i d_j x_i z_i y_i x_j z_j y_j : ℤ}
    (hxi : x_i ^ 2 = c ^ 2 - d_i) (hzi : z_i ^ 2 = c ^ 2 + d_i) (hyi : y_i = c * x_i * z_i)
    (hxj : x_j ^ 2 = c ^ 2 - d_j) (hzj : z_j ^ 2 = c ^ 2 + d_j) (hyj : y_j = c * x_j * z_j) :
    y_i ^ 2 - y_j ^ 2 = (d_j ^ 2 - d_i ^ 2) * c ^ 2 :=
  center_elimination (two_cover_curve_eq hxi hzi hyi) (two_cover_curve_eq hxj hzj hyj)

/-- Complete linear elimination of `c ^ 2` across three congruent curves sharing abscissa `c ^ 2`:
`(d₃ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₂ ^ 2) = (d₂ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₃ ^ 2)`. -/
theorem linear_center_sq_elimination {c d₁ d₂ d₃ y₁ y₂ y₃ : ℤ}
    (h₁ : y₁ ^ 2 = (c ^ 2) ^ 3 - d₁ ^ 2 * c ^ 2)
    (h₂ : y₂ ^ 2 = (c ^ 2) ^ 3 - d₂ ^ 2 * c ^ 2)
    (h₃ : y₃ ^ 2 = (c ^ 2) ^ 3 - d₃ ^ 2 * c ^ 2) :
    (d₃ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₂ ^ 2) = (d₂ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₃ ^ 2) := by
  rw [center_elimination h₁ h₂, center_elimination h₁ h₃]; ring

/-- Symmetric cyclic form of `c ^ 2`-elimination across three shared-abscissa curves:
`(d₂ ^ 2 - d₃ ^ 2) * y₁ ^ 2 + (d₃ ^ 2 - d₁ ^ 2) * y₂ ^ 2 + (d₁ ^ 2 - d₂ ^ 2) * y₃ ^ 2 = 0`. -/
theorem linear_center_sq_elimination_cyclic {c d₁ d₂ d₃ y₁ y₂ y₃ : ℤ}
    (h₁ : y₁ ^ 2 = (c ^ 2) ^ 3 - d₁ ^ 2 * c ^ 2)
    (h₂ : y₂ ^ 2 = (c ^ 2) ^ 3 - d₂ ^ 2 * c ^ 2)
    (h₃ : y₃ ^ 2 = (c ^ 2) ^ 3 - d₃ ^ 2 * c ^ 2) :
    (d₂ ^ 2 - d₃ ^ 2) * y₁ ^ 2 + (d₃ ^ 2 - d₁ ^ 2) * y₂ ^ 2 + (d₁ ^ 2 - d₂ ^ 2) * y₃ ^ 2 = 0 := by
  rw [h₁, h₂, h₃]; ring

/-- Complete linear elimination of `c ^ 2` directly from three 2-coverings sharing `c`. -/
theorem linear_center_sq_elimination_of_two_cover
    {c d₁ d₂ d₃ x₁ z₁ y₁ x₂ z₂ y₂ x₃ z₃ y₃ : ℤ}
    (hx₁ : x₁ ^ 2 = c ^ 2 - d₁) (hz₁ : z₁ ^ 2 = c ^ 2 + d₁) (hy₁ : y₁ = c * x₁ * z₁)
    (hx₂ : x₂ ^ 2 = c ^ 2 - d₂) (hz₂ : z₂ ^ 2 = c ^ 2 + d₂) (hy₂ : y₂ = c * x₂ * z₂)
    (hx₃ : x₃ ^ 2 = c ^ 2 - d₃) (hz₃ : z₃ ^ 2 = c ^ 2 + d₃) (hy₃ : y₃ = c * x₃ * z₃) :
    (d₃ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₂ ^ 2) = (d₂ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₃ ^ 2) :=
  linear_center_sq_elimination
    (two_cover_curve_eq hx₁ hz₁ hy₁)
    (two_cover_curve_eq hx₂ hz₂ hy₂)
    (two_cover_curve_eq hx₃ hz₃ hy₃)

/-- Four 2-coverings sharing center root `c` satisfy
`x₁ ^ 2 + z₁ ^ 2 = x₂ ^ 2 + z₂ ^ 2 = x₃ ^ 2 + z₃ ^ 2 = x₄ ^ 2 + z₄ ^ 2 = 2 * c ^ 2`. -/
theorem four_two_cover_sums_eq_two_center_sq
    {c d₁ d₂ d₃ d₄ x₁ z₁ x₂ z₂ x₃ z₃ x₄ z₄ : ℤ}
    (hx₁ : x₁ ^ 2 = c ^ 2 - d₁) (hz₁ : z₁ ^ 2 = c ^ 2 + d₁)
    (hx₂ : x₂ ^ 2 = c ^ 2 - d₂) (hz₂ : z₂ ^ 2 = c ^ 2 + d₂)
    (hx₃ : x₃ ^ 2 = c ^ 2 - d₃) (hz₃ : z₃ ^ 2 = c ^ 2 + d₃)
    (hx₄ : x₄ ^ 2 = c ^ 2 - d₄) (hz₄ : z₄ ^ 2 = c ^ 2 + d₄) :
    x₁ ^ 2 + z₁ ^ 2 = 2 * c ^ 2 ∧ x₂ ^ 2 + z₂ ^ 2 = 2 * c ^ 2 ∧
    x₃ ^ 2 + z₃ ^ 2 = 2 * c ^ 2 ∧ x₄ ^ 2 + z₄ ^ 2 = 2 * c ^ 2 :=
  ⟨two_cover_sum_sq hx₁ hz₁, two_cover_sum_sq hx₂ hz₂,
   two_cover_sum_sq hx₃ hz₃, two_cover_sum_sq hx₄ hz₄⟩

/-! ### 2. Coupled curve system of a Lucas square (`LinkedCurveSystem`) -/

/-- The coupled 2-covering system attached to `lucasSquare (c ^ 2) u v` with steps
`d₁ = u`, `d₂ = v`, `d₃ = u + v`, `d₄ = u - v`. -/
structure LinkedCurveSystem where
  c : ℤ
  u : ℤ
  v : ℤ
  x₁ : ℤ
  z₁ : ℤ
  x₂ : ℤ
  z₂ : ℤ
  x₃ : ℤ
  z₃ : ℤ
  x₄ : ℤ
  z₄ : ℤ
  hx₁ : x₁ ^ 2 = c ^ 2 - u
  hz₁ : z₁ ^ 2 = c ^ 2 + u
  hx₂ : x₂ ^ 2 = c ^ 2 - v
  hz₂ : z₂ ^ 2 = c ^ 2 + v
  hx₃ : x₃ ^ 2 = c ^ 2 - (u + v)
  hz₃ : z₃ ^ 2 = c ^ 2 + (u + v)
  hx₄ : x₄ ^ 2 = c ^ 2 - (u - v)
  hz₄ : z₄ ^ 2 = c ^ 2 + (u - v)

namespace LinkedCurveSystem

/-- First step `d₁ = u`. -/
def d₁ (L : LinkedCurveSystem) : ℤ := L.u
/-- Second step `d₂ = v`. -/
def d₂ (L : LinkedCurveSystem) : ℤ := L.v
/-- Third step `d₃ = u + v`. -/
def d₃ (L : LinkedCurveSystem) : ℤ := L.u + L.v
/-- Fourth step `d₄ = u - v`. -/
def d₄ (L : LinkedCurveSystem) : ℤ := L.u - L.v

/-- Elliptic ordinate `y₁ = c * x₁ * z₁` on `E_{d₁}`. -/
def y₁ (L : LinkedCurveSystem) : ℤ := L.c * L.x₁ * L.z₁
/-- Elliptic ordinate `y₂ = c * x₂ * z₂` on `E_{d₂}`. -/
def y₂ (L : LinkedCurveSystem) : ℤ := L.c * L.x₂ * L.z₂
/-- Elliptic ordinate `y₃ = c * x₃ * z₃` on `E_{d₃}`. -/
def y₃ (L : LinkedCurveSystem) : ℤ := L.c * L.x₃ * L.z₃
/-- Elliptic ordinate `y₄ = c * x₄ * z₄` on `E_{d₄}`. -/
def y₄ (L : LinkedCurveSystem) : ℤ := L.c * L.x₄ * L.z₄

/-- The underlying `3 × 3` Lucas square `lucasSquare (c ^ 2) u v`. -/
def toSquare (L : LinkedCurveSystem) : Square3x3 := lucasSquare (L.c ^ 2) L.u L.v

/-- Strict positivity of all 9 square-root coordinates `(c, x₁..x₄, z₁..z₄)`. -/
def AllPos (L : LinkedCurveSystem) : Prop :=
  0 < L.c ∧ 0 < L.x₁ ∧ 0 < L.z₁ ∧ 0 < L.x₂ ∧ 0 < L.z₂ ∧
    0 < L.x₃ ∧ 0 < L.z₃ ∧ 0 < L.x₄ ∧ 0 < L.z₄

/-- Non-degeneracy of the Lucas parameters `(u, v)` ensuring all 9 entries of `toSquare` are
pairwise distinct. -/
def NonDegenerate (L : LinkedCurveSystem) : Prop :=
  L.u ≠ 0 ∧ L.v ≠ 0 ∧ L.u ≠ L.v ∧ L.u ≠ -L.v ∧
    L.u ≠ 2 * L.v ∧ L.u ≠ -2 * L.v ∧ L.v ≠ 2 * L.u ∧ L.v ≠ -2 * L.u

/-! ### 3. Opposite-root quadrics, curve equations, and center eliminations -/

/-- All four opposite root pairs sum in squares to `2 * c ^ 2`:
`x₁^2 + z₁^2 = x₂^2 + z₂^2 = x₃^2 + z₃^2 = x₄^2 + z₄^2 = 2 * c^2`. -/
theorem opposite_squares_eq_two_center_sq (L : LinkedCurveSystem) :
    L.x₁ ^ 2 + L.z₁ ^ 2 = 2 * L.c ^ 2 ∧ L.x₂ ^ 2 + L.z₂ ^ 2 = 2 * L.c ^ 2 ∧
    L.x₃ ^ 2 + L.z₃ ^ 2 = 2 * L.c ^ 2 ∧ L.x₄ ^ 2 + L.z₄ ^ 2 = 2 * L.c ^ 2 :=
  four_two_cover_sums_eq_two_center_sq L.hx₁ L.hz₁ L.hx₂ L.hz₂ L.hx₃ L.hz₃ L.hx₄ L.hz₄

/-- Chained equality of the four opposite-root square sums. -/
theorem opposite_squares_all_equal (L : LinkedCurveSystem) :
    L.x₁ ^ 2 + L.z₁ ^ 2 = L.x₂ ^ 2 + L.z₂ ^ 2 ∧
    L.x₂ ^ 2 + L.z₂ ^ 2 = L.x₃ ^ 2 + L.z₃ ^ 2 ∧
    L.x₃ ^ 2 + L.z₃ ^ 2 = L.x₄ ^ 2 + L.z₄ ^ 2 := by
  rcases L.opposite_squares_eq_two_center_sq with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Step-eliminating homogeneous quadrics among `(x₁..x₄, z₁..z₄)` reflecting `d₃ = d₁ + d₂`
and `d₄ = d₁ - d₂`. -/
theorem step_quadric_syzygies (L : LinkedCurveSystem) :
    L.z₃ ^ 2 - L.x₃ ^ 2 = (L.z₁ ^ 2 - L.x₁ ^ 2) + (L.z₂ ^ 2 - L.x₂ ^ 2) ∧
    L.z₄ ^ 2 - L.x₄ ^ 2 = (L.z₁ ^ 2 - L.x₁ ^ 2) - (L.z₂ ^ 2 - L.x₂ ^ 2) := by
  have h₁ := two_cover_diff_sq L.hx₁ L.hz₁
  have h₂ := two_cover_diff_sq L.hx₂ L.hz₂
  have h₃ := two_cover_diff_sq L.hx₃ L.hz₃
  have h₄ := two_cover_diff_sq L.hx₄ L.hz₄
  exact ⟨by linarith, by linarith⟩

/-- Each `(c ^ 2, y_k)` lies on the congruent number curve `Y ^ 2 = X ^ 3 - d_k ^ 2 * X`. -/
theorem four_congruent_curves (L : LinkedCurveSystem) :
    L.y₁ ^ 2 = (L.c ^ 2) ^ 3 - L.d₁ ^ 2 * L.c ^ 2 ∧
    L.y₂ ^ 2 = (L.c ^ 2) ^ 3 - L.d₂ ^ 2 * L.c ^ 2 ∧
    L.y₃ ^ 2 = (L.c ^ 2) ^ 3 - L.d₃ ^ 2 * L.c ^ 2 ∧
    L.y₄ ^ 2 = (L.c ^ 2) ^ 3 - L.d₄ ^ 2 * L.c ^ 2 :=
  ⟨two_cover_curve_eq L.hx₁ L.hz₁ rfl, two_cover_curve_eq L.hx₂ L.hz₂ rfl,
   two_cover_curve_eq L.hx₃ L.hz₃ rfl, two_cover_curve_eq L.hx₄ L.hz₄ rfl⟩

/-- All six pairwise center-elimination equations `y_i ^ 2 - y_j ^ 2 = (d_j ^ 2 - d_i ^ 2) * c ^ 2`. -/
theorem center_eliminations (L : LinkedCurveSystem) :
    L.y₁ ^ 2 - L.y₂ ^ 2 = (L.d₂ ^ 2 - L.d₁ ^ 2) * L.c ^ 2 ∧
    L.y₁ ^ 2 - L.y₃ ^ 2 = (L.d₃ ^ 2 - L.d₁ ^ 2) * L.c ^ 2 ∧
    L.y₁ ^ 2 - L.y₄ ^ 2 = (L.d₄ ^ 2 - L.d₁ ^ 2) * L.c ^ 2 ∧
    L.y₂ ^ 2 - L.y₃ ^ 2 = (L.d₃ ^ 2 - L.d₂ ^ 2) * L.c ^ 2 ∧
    L.y₂ ^ 2 - L.y₄ ^ 2 = (L.d₄ ^ 2 - L.d₂ ^ 2) * L.c ^ 2 ∧
    L.y₃ ^ 2 - L.y₄ ^ 2 = (L.d₄ ^ 2 - L.d₃ ^ 2) * L.c ^ 2 := by
  rcases L.four_congruent_curves with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨center_elimination h₁ h₂, center_elimination h₁ h₃, center_elimination h₁ h₄,
         center_elimination h₂ h₃, center_elimination h₂ h₄, center_elimination h₃ h₄⟩

/-- Explicit `(u, v)`-expanded center-elimination identities isolating `v ^ 2 * c ^ 2`,
`u ^ 2 * c ^ 2`, `u * v * c ^ 2`, and `(u ^ 2 + v ^ 2) * c ^ 2`. -/
theorem center_eliminations_uv (L : LinkedCurveSystem) :
    L.y₄ ^ 2 - L.y₃ ^ 2 = 4 * L.u * L.v * L.c ^ 2 ∧
    2 * L.y₁ ^ 2 - L.y₃ ^ 2 - L.y₄ ^ 2 = 2 * L.v ^ 2 * L.c ^ 2 ∧
    2 * L.y₂ ^ 2 - L.y₃ ^ 2 - L.y₄ ^ 2 = 2 * L.u ^ 2 * L.c ^ 2 ∧
    L.y₁ ^ 2 + L.y₂ ^ 2 - L.y₃ ^ 2 - L.y₄ ^ 2 = (L.u ^ 2 + L.v ^ 2) * L.c ^ 2 := by
  rcases L.four_congruent_curves with ⟨h₁, h₂, h₃, h₄⟩
  dsimp [d₁, d₂, d₃, d₄] at h₁ h₂ h₃ h₄
  exact ⟨by rw [h₃, h₄]; ring, by rw [h₁, h₃, h₄]; ring,
         by rw [h₂, h₃, h₄]; ring, by rw [h₁, h₂, h₃, h₄]; ring⟩

/-! ### 4. Linear `c ^ 2`-eliminations and complete `(c, u, v)`-elimination -/

/-- Linear `c ^ 2`-elimination across `(y₁, y₂, y₃)`:
`(d₃ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₂ ^ 2) = (d₂ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₃ ^ 2)`. -/
theorem linear_elim_123 (L : LinkedCurveSystem) :
    (L.d₃ ^ 2 - L.d₁ ^ 2) * (L.y₁ ^ 2 - L.y₂ ^ 2) =
      (L.d₂ ^ 2 - L.d₁ ^ 2) * (L.y₁ ^ 2 - L.y₃ ^ 2) := by
  rcases L.four_congruent_curves with ⟨h₁, h₂, h₃, _⟩
  exact linear_center_sq_elimination h₁ h₂ h₃

/-- Linear `c ^ 2`-elimination across `(y₁, y₂, y₄)`:
`(d₄ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₂ ^ 2) = (d₂ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₄ ^ 2)`. -/
theorem linear_elim_124 (L : LinkedCurveSystem) :
    (L.d₄ ^ 2 - L.d₁ ^ 2) * (L.y₁ ^ 2 - L.y₂ ^ 2) =
      (L.d₂ ^ 2 - L.d₁ ^ 2) * (L.y₁ ^ 2 - L.y₄ ^ 2) := by
  rcases L.four_congruent_curves with ⟨h₁, h₂, _, h₄⟩
  exact linear_center_sq_elimination h₁ h₂ h₄

/-- Linear `c ^ 2`-elimination across `(y₁, y₃, y₄)`:
`(d₄ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₃ ^ 2) = (d₃ ^ 2 - d₁ ^ 2) * (y₁ ^ 2 - y₄ ^ 2)`. -/
theorem linear_elim_134 (L : LinkedCurveSystem) :
    (L.d₄ ^ 2 - L.d₁ ^ 2) * (L.y₁ ^ 2 - L.y₃ ^ 2) =
      (L.d₃ ^ 2 - L.d₁ ^ 2) * (L.y₁ ^ 2 - L.y₄ ^ 2) := by
  rcases L.four_congruent_curves with ⟨h₁, _, h₃, h₄⟩
  exact linear_center_sq_elimination h₁ h₃ h₄

/-- Linear `c ^ 2`-elimination across `(y₂, y₃, y₄)`:
`(d₄ ^ 2 - d₂ ^ 2) * (y₂ ^ 2 - y₃ ^ 2) = (d₃ ^ 2 - d₂ ^ 2) * (y₂ ^ 2 - y₄ ^ 2)`. -/
theorem linear_elim_234 (L : LinkedCurveSystem) :
    (L.d₄ ^ 2 - L.d₂ ^ 2) * (L.y₂ ^ 2 - L.y₃ ^ 2) =
      (L.d₃ ^ 2 - L.d₂ ^ 2) * (L.y₂ ^ 2 - L.y₄ ^ 2) := by
  rcases L.four_congruent_curves with ⟨_, h₂, h₃, h₄⟩
  exact linear_center_sq_elimination h₂ h₃ h₄

/-- Explicit `(u, v)`-expanded `c ^ 2`-eliminations linear in `u : v` (first two equations) and
quadratic in `(u, v)` (third equation). -/
theorem linear_elim_uv (L : LinkedCurveSystem) :
    2 * L.u * (2 * L.y₁ ^ 2 - L.y₃ ^ 2 - L.y₄ ^ 2) = L.v * (L.y₄ ^ 2 - L.y₃ ^ 2) ∧
    2 * L.v * (2 * L.y₂ ^ 2 - L.y₃ ^ 2 - L.y₄ ^ 2) = L.u * (L.y₄ ^ 2 - L.y₃ ^ 2) ∧
    4 * L.u * L.v * (L.y₁ ^ 2 - L.y₂ ^ 2) = (L.v ^ 2 - L.u ^ 2) * (L.y₄ ^ 2 - L.y₃ ^ 2) := by
  rcases L.center_eliminations_uv with ⟨h34, hv, hu, _⟩
  have h12 : L.y₁ ^ 2 - L.y₂ ^ 2 = (L.v ^ 2 - L.u ^ 2) * L.c ^ 2 := L.center_eliminations.1
  exact ⟨by rw [hv, h34]; ring, by rw [hu, h34]; ring, by rw [h12, h34]; ring⟩

/-- Quartic syzygy among `(y₁, y₂, y₃, y₄)` eliminating `c`, `u`, and `v` completely:
`4 * (2 * y₁ ^ 2 - y₃ ^ 2 - y₄ ^ 2) * (2 * y₂ ^ 2 - y₃ ^ 2 - y₄ ^ 2) = (y₄ ^ 2 - y₃ ^ 2) ^ 2`. -/
theorem quartic_ordinate_syzygy (L : LinkedCurveSystem) :
    4 * (2 * L.y₁ ^ 2 - L.y₃ ^ 2 - L.y₄ ^ 2) * (2 * L.y₂ ^ 2 - L.y₃ ^ 2 - L.y₄ ^ 2) =
      (L.y₄ ^ 2 - L.y₃ ^ 2) ^ 2 := by
  rcases L.center_eliminations_uv with ⟨h34, hv, hu, _⟩
  rw [hv, hu, h34]; ring

/-! ### 5. Non-degeneracy and equivalence with `IsMagicSquareOfSquares` -/

private theorem ne_sq_of_ne_and_ne_neg {a b : ℤ} (h1 : a ≠ b) (h2 : a ≠ -b) :
    a ^ 2 ≠ b ^ 2 := by
  intro hsq
  have h0 : (a - b) * (a + b) = 0 := by
    calc (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp h0 with hsub | hadd
  · exact h1 (by omega)
  · exact h2 (by omega)

/-- Under `L.NonDegenerate`, all six step-square differences `d_j ^ 2 - d_i ^ 2` are nonzero, so
every center-elimination and `c ^ 2`-elimination equation has nonzero coefficients. -/
theorem step_squares_diff_ne_zero (L : LinkedCurveSystem) (hnd : L.NonDegenerate) :
    L.d₂ ^ 2 - L.d₁ ^ 2 ≠ 0 ∧ L.d₃ ^ 2 - L.d₁ ^ 2 ≠ 0 ∧ L.d₄ ^ 2 - L.d₁ ^ 2 ≠ 0 ∧
    L.d₃ ^ 2 - L.d₂ ^ 2 ≠ 0 ∧ L.d₄ ^ 2 - L.d₂ ^ 2 ≠ 0 ∧ L.d₄ ^ 2 - L.d₃ ^ 2 ≠ 0 := by
  rcases hnd with ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
  dsimp [d₁, d₂, d₃, d₄]
  refine ⟨sub_ne_zero.mpr (ne_sq_of_ne_and_ne_neg (by omega) (by omega)),
          sub_ne_zero.mpr (ne_sq_of_ne_and_ne_neg (by omega) (by omega)),
          sub_ne_zero.mpr (ne_sq_of_ne_and_ne_neg (by omega) (by omega)),
          sub_ne_zero.mpr (ne_sq_of_ne_and_ne_neg (by omega) (by omega)),
          sub_ne_zero.mpr (ne_sq_of_ne_and_ne_neg (by omega) (by omega)),
          sub_ne_zero.mpr (ne_sq_of_ne_and_ne_neg (by omega) (by omega))⟩

/-- Under `L.AllPos` and `L.NonDegenerate`, all four elliptic ordinates `y₁, y₂, y₃, y₄` are
strictly positive (hence non-2-torsion) and their squares `[y₁^2, y₂^2, y₃^2, y₄^2]` are pairwise
distinct. -/
theorem ordinates_pos_and_sq_nodup (L : LinkedCurveSystem)
    (hpos : L.AllPos) (hnd : L.NonDegenerate) :
    (0 < L.y₁ ∧ 0 < L.y₂ ∧ 0 < L.y₃ ∧ 0 < L.y₄) ∧
    [L.y₁ ^ 2, L.y₂ ^ 2, L.y₃ ^ 2, L.y₄ ^ 2].Nodup := by
  rcases hpos with ⟨hc, hx₁, hz₁, hx₂, hz₂, hx₃, hz₃, hx₄, hz₄⟩
  have hy₁ : 0 < L.y₁ := mul_pos (mul_pos hc hx₁) hz₁
  have hy₂ : 0 < L.y₂ := mul_pos (mul_pos hc hx₂) hz₂
  have hy₃ : 0 < L.y₃ := mul_pos (mul_pos hc hx₃) hz₃
  have hy₄ : 0 < L.y₄ := mul_pos (mul_pos hc hx₄) hz₄
  have hc2 : L.c ^ 2 ≠ 0 := ne_of_gt (mul_pos hc hc |>.trans_eq (by ring))
  rcases L.step_squares_diff_ne_zero hnd with ⟨d12, d13, d14, d23, d24, d34⟩
  rcases L.center_eliminations with ⟨e12, e13, e14, e23, e24, e34⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  exact ⟨⟨hy₁, hy₂, hy₃, hy₄⟩,
    ⟨sub_ne_zero.mp (e12.symm ▸ mul_ne_zero d12 hc2),
     sub_ne_zero.mp (e13.symm ▸ mul_ne_zero d13 hc2),
     sub_ne_zero.mp (e14.symm ▸ mul_ne_zero d14 hc2)⟩,
    ⟨sub_ne_zero.mp (e23.symm ▸ mul_ne_zero d23 hc2),
     sub_ne_zero.mp (e24.symm ▸ mul_ne_zero d24 hc2)⟩,
    sub_ne_zero.mp (e34.symm ▸ mul_ne_zero d34 hc2)⟩

/-- Any positive non-degenerate `LinkedCurveSystem` yields a `3 × 3` magic square of squares. -/
theorem isMagicSquareOfSquares_toSquare (L : LinkedCurveSystem)
    (hpos : L.AllPos) (hnd : L.NonDegenerate) :
    IsMagicSquareOfSquares L.toSquare := by
  refine ⟨⟨3 * L.c ^ 2, lucasSquare_isMagicSum (L.c ^ 2) L.u L.v⟩,
    (distinct_lucas_iff (L.c ^ 2) L.u L.v).mpr hnd, ?_⟩
  rcases hpos with ⟨hc, hx₁, hz₁, hx₂, hz₂, hx₃, hz₃, hx₄, hz₄⟩
  intro x hx
  simp only [toSquare, Square3x3.toList, lucasSquare,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.x₁, hx₁, L.hx₁.symm⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.z₃, hz₃, by linarith [L.hz₃]⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.x₂, hx₂, L.hx₂.symm⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.z₄, hz₄, by linarith [L.hz₄]⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.c, hc, rfl⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.x₄, hx₄, by linarith [L.hx₄]⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.z₂, hz₂, L.hz₂.symm⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.x₃, hx₃, by linarith [L.hx₃]⟩
  · exact (isPosSquare_iff_exists_pos_root _).mpr ⟨L.z₁, hz₁, L.hz₁.symm⟩

end LinkedCurveSystem

/-- Every `IsMagicSquareOfSquares (lucasSquare C u v)` lifts to a positive non-degenerate
`LinkedCurveSystem` with `L.c ^ 2 = C`, `L.u = u`, and `L.v = v`. -/
theorem exists_linked_system_of_magic_lucas {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∃ L : LinkedCurveSystem,
      L.c ^ 2 = C ∧ L.u = u ∧ L.v = v ∧
      L.AllPos ∧ L.NonDegenerate ∧ L.toSquare = lucasSquare C u v := by
  rcases h with ⟨_, hdist, hpos⟩
  have hnd := (distinct_lucas_iff C u v).mp hdist
  have hp : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ℤ, 0 < r ∧ x = r ^ 2 :=
    fun x hx => (isPosSquare_iff_exists_pos_root x).mp (hpos x hx)
  rcases hp C (by simp [Square3x3.toList, lucasSquare]) with ⟨c, hc, hC⟩
  rcases hp (C - u) (by simp [Square3x3.toList, lucasSquare]) with ⟨x₁, hx₁p, hx₁⟩
  rcases hp (C + u) (by simp [Square3x3.toList, lucasSquare]) with ⟨z₁, hz₁p, hz₁⟩
  rcases hp (C - v) (by simp [Square3x3.toList, lucasSquare]) with ⟨x₂, hx₂p, hx₂⟩
  rcases hp (C + v) (by simp [Square3x3.toList, lucasSquare]) with ⟨z₂, hz₂p, hz₂⟩
  rcases hp (C - u - v) (by simp [Square3x3.toList, lucasSquare]) with ⟨x₃, hx₃p, hx₃⟩
  rcases hp (C + u + v) (by simp [Square3x3.toList, lucasSquare]) with ⟨z₃, hz₃p, hz₃⟩
  rcases hp (C - u + v) (by simp [Square3x3.toList, lucasSquare]) with ⟨x₄, hx₄p, hx₄⟩
  rcases hp (C + u - v) (by simp [Square3x3.toList, lucasSquare]) with ⟨z₄, hz₄p, hz₄⟩
  refine ⟨{
    c := c, u := u, v := v,
    x₁ := x₁, z₁ := z₁, x₂ := x₂, z₂ := z₂, x₃ := x₃, z₃ := z₃, x₄ := x₄, z₄ := z₄,
    hx₁ := by linarith, hz₁ := by linarith, hx₂ := by linarith, hz₂ := by linarith,
    hx₃ := by linarith, hz₃ := by linarith, hx₄ := by linarith, hz₄ := by linarith
  }, hC.symm, rfl, rfl, ⟨hc, hx₁p, hz₁p, hx₂p, hz₂p, hx₃p, hz₃p, hx₄p, hz₄p⟩, hnd, ?_⟩
  simp [LinkedCurveSystem.toSquare, hC]

/-- Every `3 × 3` magic square of squares `S` normalizes (preserving the center entry) to a
positive non-degenerate `LinkedCurveSystem` with `0 < v < u` and `u ≠ 2 * v`. -/
theorem exists_normalized_linked_system_of_magic (S : Square3x3)
    (h : IsMagicSquareOfSquares S) :
    ∃ L : LinkedCurveSystem,
      0 < L.v ∧ L.v < L.u ∧ L.u ≠ 2 * L.v ∧
      L.AllPos ∧ L.NonDegenerate ∧ L.c ^ 2 = S.a11 ∧ IsMagicSquareOfSquares L.toSquare := by
  rcases exists_normalized_lucas_of_magic S h with ⟨C, u, v, hv, hvu, hu2v, hluc, hcen⟩
  rcases exists_linked_system_of_magic_lucas hluc with ⟨L, _, rfl, rfl, hpos, hnd, hsq⟩
  refine ⟨L, hv, hvu, hu2v, hpos, hnd, ?_, hsq ▸ hluc⟩
  dsimp [lucasSquare] at hcen; linarith

/-- Existence of a `3 × 3` magic square of distinct positive squares is equivalent to existence
of a positive non-degenerate `LinkedCurveSystem`. -/
theorem exists_magicSquareOfSquares_iff_linked_system :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      ∃ L : LinkedCurveSystem, L.AllPos ∧ L.NonDegenerate := by
  constructor
  · rintro ⟨S, hS⟩
    rcases exists_normalized_linked_system_of_magic S hS with ⟨L, _, _, _, hpos, hnd, _, _⟩
    exact ⟨L, hpos, hnd⟩
  · rintro ⟨L, hpos, hnd⟩
    exact ⟨L.toSquare, L.isMagicSquareOfSquares_toSquare hpos hnd⟩

end MagicSquared.Elliptic.LinkedGenusFiveSystem
