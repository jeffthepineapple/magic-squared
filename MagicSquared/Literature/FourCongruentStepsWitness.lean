import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.TwoTorsion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous Four-Congruent-Step Lucas Quadruples (`FourCongruentStepsWitness`)

By `MagicSquared.Elliptic.exists_normalized_four_congruent_curves_of_magic`, any `3 × 3` magic
square of distinct positive squares normalizes to Lucas parameters `(u, v)` with `0 < v < u` and
`u ≠ 2 * v` (`AllDistinct (lucasSquare C u v)` for every center `C`) such that all four congruent
number elliptic curves `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}` possess non-2-torsion points
**sharing a single square abscissa** `X = c ^ 2`.

This module isolates the **shared-abscissa coupling** as the exact arithmetic barrier separating
individual congruent-number solvability of the four Lucas steps from `IsMagicSquareOfSquares`:

1. **Right-triangle to square-abscissa bridge (`rat_right_triangle_to_congruent_curve`)**: any
   rational right triangle `(a, b, h)` of area `d` (`a ^ 2 + b ^ 2 = h ^ 2`, `a * b = 2 * d`,
   `0 < a < b`) yields a 3-term arithmetic progression of positive rational squares centered at
   `(h / 2) ^ 2` with step `d`, and hence the non-2-torsion square-abscissa point
   `((h / 2) ^ 2, h * (b ^ 2 - a ^ 2) / 8)` on `E_d` avoiding all three 2-torsion abscissas
   `0, d, -d`.
2. **Minimal normalized quadruple `(u, v) = (13, 7)` (`four_congruent_steps_13_7`)**: the smallest
   normalized pair `(0 < v < u, u ≠ 2 * v)` for which `(u, v, u + v, u - v) = (13, 7, 20, 6)` are
   all congruent numbers, witnessed by explicit rational right triangles and explicit rational
   square-abscissa points `(X_k, Y_k) : ℚ × ℚ` (`X_k = α_k ^ 2`, `Y_k ≠ 0`) on `E_{13}`, `E_7`,
   `E_{20}`, and `E_6`.
3. **Small-height normalized quadruple `(u, v) = (20, 14)` (`four_congruent_steps_20_14`) and
   integral scaling `(2880, 2016)` (`exists_normalized_four_congruent_steps_quadruple_int`)**:
   explicit rational points on `E_{20}`, `E_{14}`, `E_{34}`, `E_6` whose square-root denominators
   all divide `12`, clearing to four explicit integer 3-APs of positive squares and integral
   non-2-torsion square-abscissa points on `E_{2880}`, `E_{2016}`, `E_{4896}`, `E_{864}`.
4. **Headline theorem (`exists_normalized_four_congruent_steps_quadruple`)**: there exist
   normalized Lucas steps `0 < v < u` with `u ≠ 2 * v` (`∀ C, AllDistinct (lucasSquare C u v)`)
   such that all four curves `E_u`, `E_v`, `E_{u + v}`, `E_{u - v}` simultaneously possess
   non-2-torsion rational square-abscissa points `(α_k ^ 2, Y_k)`.
-/

namespace MagicSquared.Literature.FourCongruentStepsWitness

open MagicSquared.Elliptic
open MagicSquared.Elliptic.TwoTorsion

/-! ## 1. Rational Right Triangles and Square-Abscissa Points on `E_d` -/

/-- `(a, b, h)` is a positive rational right triangle of area `d`: `a ^ 2 + b ^ 2 = h ^ 2` and
`(1 / 2) * a * b = d` (written denominator-free as `a * b = 2 * d`). -/
def IsRatRightTriangleOfArea (d a b h : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < h ∧ a ^ 2 + b ^ 2 = h ^ 2 ∧ a * b = 2 * d

/-- Every positive rational right triangle `(a, b, h)` of area `d` with `a < b` produces an
explicit 3-term arithmetic progression of positive rational squares
`(((b - a) / 2) ^ 2, (h / 2) ^ 2, ((a + b) / 2) ^ 2)` with common difference `d`, and the
non-2-torsion square-abscissa rational point `((h / 2) ^ 2, h * (b ^ 2 - a ^ 2) / 8)` on `E_d`,
whose abscissa avoids all three 2-torsion points `0, d, -d`. -/
theorem rat_right_triangle_to_congruent_curve {d a b h : ℚ}
    (htri : IsRatRightTriangleOfArea d a b h) (hab : a < b) :
    0 < h / 2 ∧
    0 < h * (b ^ 2 - a ^ 2) / 8 ∧
    (h / 2) ^ 2 - ((b - a) / 2) ^ 2 = d ∧
    ((a + b) / 2) ^ 2 - (h / 2) ^ 2 = d ∧
    IsNonTwoTorsionPointRat d ((h / 2) ^ 2) (h * (b ^ 2 - a ^ 2) / 8) ∧
    ((h / 2) ^ 2 ≠ 0 ∧ (h / 2) ^ 2 ≠ d ∧ (h / 2) ^ 2 ≠ -d) := by
  rcases htri with ⟨ha, hb, hh, hpyth, harea⟩
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hadd_pos : 0 < a + b := add_pos ha hb
  have hdiff_sq_pos : 0 < b ^ 2 - a ^ 2 := by
    have hfac : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
    rw [hfac]
    exact mul_pos hsub_pos hadd_pos
  have hY_pos : 0 < h * (b ^ 2 - a ^ 2) / 8 :=
    div_pos (mul_pos hh hdiff_sq_pos) (by norm_num)
  have hap_low : (h / 2) ^ 2 - ((b - a) / 2) ^ 2 = d := by
    calc
      (h / 2) ^ 2 - ((b - a) / 2) ^ 2 = (h ^ 2 - (a ^ 2 + b ^ 2) + 2 * (a * b)) / 4 := by ring
      _ = (h ^ 2 - h ^ 2 + 2 * (2 * d)) / 4 := by rw [hpyth, harea]
      _ = d := by ring
  have hap_high : ((a + b) / 2) ^ 2 - (h / 2) ^ 2 = d := by
    calc
      ((a + b) / 2) ^ 2 - (h / 2) ^ 2 = ((a ^ 2 + b ^ 2) - h ^ 2 + 2 * (a * b)) / 4 := by ring
      _ = (h ^ 2 - h ^ 2 + 2 * (2 * d)) / 4 := by rw [hpyth, harea]
      _ = d := by ring
  have hY_eq : h * (b ^ 2 - a ^ 2) / 8 = (h / 2) * ((b - a) / 2) * ((a + b) / 2) := by ring
  have hpt : IsNonTwoTorsionPointRat d ((h / 2) ^ 2) (h * (b ^ 2 - a ^ 2) / 8) := by
    rw [hY_eq]
    exact three_ap_squares_rat_to_congruent_curve d ((b - a) / 2) (h / 2) ((a + b) / 2)
      (ne_of_gt (div_pos hsub_pos (by norm_num)))
      (ne_of_gt (div_pos hh (by norm_num)))
      (ne_of_gt (div_pos hadd_pos (by norm_num)))
      hap_low hap_high
  have hno2 : (h / 2) ^ 2 ≠ 0 ∧ (h / 2) ^ 2 ≠ d ∧ (h / 2) ^ 2 ≠ -d :=
    (non_two_torsion_iff_rat hpt.1).mp hpt.2
  exact ⟨div_pos hh (by norm_num), hY_pos, hap_low, hap_high, hpt, hno2⟩

/-- Any normalized Lucas step pair `(u, v)` (`0 < v < u`, `u ≠ 2 * v`) satisfies
`AllDistinct (lucasSquare C u v)` for every center `C : ℤ`, with all four step magnitudes
`|u|, |v|, |u + v|, |u - v|` nonzero and pairwise distinct. -/
theorem normalized_lucas_allDistinct {u v : ℤ} (hv : 0 < v) (hvu : v < u) (hu2v : u ≠ 2 * v) :
    (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
    [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
  have hall : ∀ C : ℤ, AllDistinct (lucasSquare C u v) := fun C => by
    rw [distinct_lucas_iff]
    exact ⟨by omega, by omega, by omega, by omega, hu2v, by omega, by omega, by omega⟩
  exact ⟨hall, lucas_four_steps_distinct 0 u v (hall 0)⟩

/-! ## 2. Six Explicit Rational Right Triangles and Square-Abscissa Curve Points -/

/-- Square root `α = 5 / 2` of the abscissa of `point6` on `E_6` (from `(3, 4, 5)`). -/
def alpha6 : ℚ := 5 / 2

/-- Non-2-torsion square-abscissa point `(25 / 4, 35 / 8)` on `E_6 : Y ^ 2 = X ^ 3 - 36 * X`. -/
def point6 : ℚ × ℚ := (25 / 4, 35 / 8)

/-- Square root `α = 337 / 120` of the abscissa of `point7` on `E_7`
(from `(35 / 12, 24 / 5, 337 / 60)`). -/
def alpha7 : ℚ := 337 / 120

/-- Non-2-torsion square-abscissa point `(113569 / 14400, 17631503 / 1728000)` on `E_7`. -/
def point7 : ℚ × ℚ := (113569 / 14400, 17631503 / 1728000)

/-- Square root `α = 106921 / 19380` of the abscissa of `point13` on `E_{13}`
(from `(780 / 323, 323 / 30, 106921 / 9690)`). -/
def alpha13 : ℚ := 106921 / 19380

/-- Non-2-torsion square-abscissa point
`(11432100241 / 375584400, 1105240264347961 / 7278825672000)` on `E_{13}`. -/
def point13 : ℚ × ℚ := (11432100241 / 375584400, 1105240264347961 / 7278825672000)

/-- Square root `α = 65 / 12` of the abscissa of `point14` on `E_{14}`
(from `(8 / 3, 21 / 2, 65 / 6)`). -/
def alpha14 : ℚ := 65 / 12

/-- Non-2-torsion square-abscissa point `(4225 / 144, 241345 / 1728)` on `E_{14}`. -/
def point14 : ℚ × ℚ := (4225 / 144, 241345 / 1728)

/-- Square root `α = 41 / 6` of the abscissa of `point20` on `E_{20}`
(from `(3, 40 / 3, 41 / 3)`). -/
def alpha20 : ℚ := 41 / 6

/-- Non-2-torsion square-abscissa point `(1681 / 36, 62279 / 216)` on `E_{20}`. -/
def point20 : ℚ × ℚ := (1681 / 36, 62279 / 216)

/-- Square root `α = 145 / 12` of the abscissa of `point34` on `E_{34}`
(from `(17 / 6, 24, 145 / 6)`). -/
def alpha34 : ℚ := 145 / 12

/-- Non-2-torsion square-abscissa point `(21025 / 144, 2964815 / 1728)` on `E_{34}`. -/
def point34 : ℚ × ℚ := (21025 / 144, 2964815 / 1728)

/-- Verification of the six underlying rational right triangles for `d ∈ {6, 7, 13, 14, 20, 34}`. -/
theorem six_congruent_step_right_triangles :
    IsRatRightTriangleOfArea 6 3 4 5 ∧
    IsRatRightTriangleOfArea 7 (35 / 12) (24 / 5) (337 / 60) ∧
    IsRatRightTriangleOfArea 13 (780 / 323) (323 / 30) (106921 / 9690) ∧
    IsRatRightTriangleOfArea 14 (8 / 3) (21 / 2) (65 / 6) ∧
    IsRatRightTriangleOfArea 20 3 (40 / 3) (41 / 3) ∧
    IsRatRightTriangleOfArea 34 (17 / 6) 24 (145 / 6) := by
  unfold IsRatRightTriangleOfArea
  norm_num

/-- `point6` is a non-2-torsion rational point on `E_6` with square abscissa `alpha6 ^ 2`. -/
theorem point6_spec :
    0 < alpha6 ∧ point6.1 = alpha6 ^ 2 ∧ 0 < point6.2 ∧
    IsNonTwoTorsionPointRat 6 point6.1 point6.2 := by
  unfold alpha6 point6 IsNonTwoTorsionPointRat OnCongruentCurveRat
  norm_num

/-- `point7` is a non-2-torsion rational point on `E_7` with square abscissa `alpha7 ^ 2`. -/
theorem point7_spec :
    0 < alpha7 ∧ point7.1 = alpha7 ^ 2 ∧ 0 < point7.2 ∧
    IsNonTwoTorsionPointRat 7 point7.1 point7.2 := by
  unfold alpha7 point7 IsNonTwoTorsionPointRat OnCongruentCurveRat
  norm_num

/-- `point13` is a non-2-torsion rational point on `E_{13}` with square abscissa `alpha13 ^ 2`. -/
theorem point13_spec :
    0 < alpha13 ∧ point13.1 = alpha13 ^ 2 ∧ 0 < point13.2 ∧
    IsNonTwoTorsionPointRat 13 point13.1 point13.2 := by
  unfold alpha13 point13 IsNonTwoTorsionPointRat OnCongruentCurveRat
  norm_num

/-- `point14` is a non-2-torsion rational point on `E_{14}` with square abscissa `alpha14 ^ 2`. -/
theorem point14_spec :
    0 < alpha14 ∧ point14.1 = alpha14 ^ 2 ∧ 0 < point14.2 ∧
    IsNonTwoTorsionPointRat 14 point14.1 point14.2 := by
  unfold alpha14 point14 IsNonTwoTorsionPointRat OnCongruentCurveRat
  norm_num

/-- `point20` is a non-2-torsion rational point on `E_{20}` with square abscissa `alpha20 ^ 2`. -/
theorem point20_spec :
    0 < alpha20 ∧ point20.1 = alpha20 ^ 2 ∧ 0 < point20.2 ∧
    IsNonTwoTorsionPointRat 20 point20.1 point20.2 := by
  unfold alpha20 point20 IsNonTwoTorsionPointRat OnCongruentCurveRat
  norm_num

/-- `point34` is a non-2-torsion rational point on `E_{34}` with square abscissa `alpha34 ^ 2`. -/
theorem point34_spec :
    0 < alpha34 ∧ point34.1 = alpha34 ^ 2 ∧ 0 < point34.2 ∧
    IsNonTwoTorsionPointRat 34 point34.1 point34.2 := by
  unfold alpha34 point34 IsNonTwoTorsionPointRat OnCongruentCurveRat
  norm_num

/-! ## 3. Minimal Witness `(13, 7)` and Small-Height Witness `(20, 14)` -/

/-- **Minimal Normalized Four-Congruent-Step Witness `(u, v) = (13, 7)`**:
`(13, 7)` satisfies `0 < 7 < 13`, `13 ≠ 2 * 7`, and `AllDistinct (lucasSquare C 13 7)` for all
`C : ℤ`, while `(point13, point7, point20, point6)` are explicit non-2-torsion rational points with
square abscissas `(alpha13 ^ 2, alpha7 ^ 2, alpha20 ^ 2, alpha6 ^ 2)` on
`E_{13}`, `E_7`, `E_{20}`, and `E_6` (`13 + 7 = 20`, `13 - 7 = 6`), with pairwise distinct
abscissas. -/
theorem four_congruent_steps_13_7 :
    (0 : ℤ) < 7 ∧ (7 : ℤ) < 13 ∧ (13 : ℤ) ≠ 2 * 7 ∧
    (∀ C : ℤ, AllDistinct (lucasSquare C 13 7)) ∧
    IsNonTwoTorsionPointRat ((13 : ℤ) : ℚ) (alpha13 ^ 2) point13.2 ∧
    IsNonTwoTorsionPointRat ((7 : ℤ) : ℚ) (alpha7 ^ 2) point7.2 ∧
    IsNonTwoTorsionPointRat (((13 : ℤ) + 7 : ℤ) : ℚ) (alpha20 ^ 2) point20.2 ∧
    IsNonTwoTorsionPointRat (((13 : ℤ) - 7 : ℤ) : ℚ) (alpha6 ^ 2) point6.2 ∧
    [point13.1, point7.1, point20.1, point6.1].Nodup := by
  have hdist := (normalized_lucas_allDistinct (u := 13) (v := 7)
    (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨by norm_num, by norm_num, by norm_num, hdist, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [point13_spec.2.1] using point13_spec.2.2.2
  · simpa [point7_spec.2.1] using point7_spec.2.2.2
  · have h20 : (((13 : ℤ) + 7 : ℤ) : ℚ) = 20 := by norm_num
    rw [h20, ← point20_spec.2.1]
    exact point20_spec.2.2.2
  · have h6 : (((13 : ℤ) - 7 : ℤ) : ℚ) = 6 := by norm_num
    rw [h6, ← point6_spec.2.1]
    exact point6_spec.2.2.2
  · unfold point13 point7 point20 point6
    norm_num

/-- **Small-Denominator Four-Congruent-Step Witness `(u, v) = (20, 14)`**:
`(20, 14)` satisfies `0 < 14 < 20`, `20 ≠ 2 * 14`, and `AllDistinct (lucasSquare C 20 14)` for all
`C : ℤ`, while `(point20, point14, point34, point6)` are explicit non-2-torsion rational points
with square abscissas `(alpha20 ^ 2, alpha14 ^ 2, alpha34 ^ 2, alpha6 ^ 2)` on
`E_{20}`, `E_{14}`, `E_{34}`, and `E_6` (`20 + 14 = 34`, `20 - 14 = 6`), with pairwise distinct
abscissas and denominators dividing `12`. -/
theorem four_congruent_steps_20_14 :
    (0 : ℤ) < 14 ∧ (14 : ℤ) < 20 ∧ (20 : ℤ) ≠ 2 * 14 ∧
    (∀ C : ℤ, AllDistinct (lucasSquare C 20 14)) ∧
    IsNonTwoTorsionPointRat ((20 : ℤ) : ℚ) (alpha20 ^ 2) point20.2 ∧
    IsNonTwoTorsionPointRat ((14 : ℤ) : ℚ) (alpha14 ^ 2) point14.2 ∧
    IsNonTwoTorsionPointRat (((20 : ℤ) + 14 : ℤ) : ℚ) (alpha34 ^ 2) point34.2 ∧
    IsNonTwoTorsionPointRat (((20 : ℤ) - 14 : ℤ) : ℚ) (alpha6 ^ 2) point6.2 ∧
    [point20.1, point14.1, point34.1, point6.1].Nodup := by
  have hdist := (normalized_lucas_allDistinct (u := 20) (v := 14)
    (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨by norm_num, by norm_num, by norm_num, hdist, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [point20_spec.2.1] using point20_spec.2.2.2
  · simpa [point14_spec.2.1] using point14_spec.2.2.2
  · have h34 : (((20 : ℤ) + 14 : ℤ) : ℚ) = 34 := by norm_num
    rw [h34, ← point34_spec.2.1]
    exact point34_spec.2.2.2
  · have h6 : (((20 : ℤ) - 14 : ℤ) : ℚ) = 6 := by norm_num
    rw [h6, ← point6_spec.2.1]
    exact point6_spec.2.2.2
  · unfold point20 point14 point34 point6
    norm_num

/-! ## 4. Headline Existence Theorems and Shared-Abscissa Contrast -/

/-- **Headline Theorem (`exists_normalized_four_congruent_steps_quadruple`)**:
There exist normalized Lucas parameters `0 < v < u` with `u ≠ 2 * v`
(`AllDistinct (lucasSquare C u v)` for every `C : ℤ`) such that all four congruent number curves
`E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}` simultaneously possess non-2-torsion rational points
`(α_k ^ 2, Y_k)` (`0 < α_k`, `Y_k ≠ 0`) with square abscissas. -/
theorem exists_normalized_four_congruent_steps_quadruple :
    ∃ (u v : ℤ) (α₁ Y₁ α₂ Y₂ α₃ Y₃ α₄ Y₄ : ℚ),
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
      0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < α₄ ∧
      IsNonTwoTorsionPointRat (u : ℚ) (α₁ ^ 2) Y₁ ∧
      IsNonTwoTorsionPointRat (v : ℚ) (α₂ ^ 2) Y₂ ∧
      IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) (α₃ ^ 2) Y₃ ∧
      IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) (α₄ ^ 2) Y₄ := by
  rcases four_congruent_steps_13_7 with ⟨hv, hvu, hu2v, hdist, h1, h2, h3, h4, _⟩
  exact ⟨13, 7,
    alpha13, point13.2, alpha7, point7.2, alpha20, point20.2, alpha6, point6.2,
    hv, hvu, hu2v, hdist,
    point13_spec.1, point7_spec.1, point20_spec.1, point6_spec.1,
    h1, h2, h3, h4⟩

/-- Bundled `ℚ × ℚ` point version of `exists_normalized_four_congruent_steps_quadruple`,
exhibiting four explicit rational points `P₁, P₂, P₃, P₄ : ℚ × ℚ` with `P_k.1 = α_k ^ 2` and
`P_k.2 ≠ 0` on `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`. -/
theorem exists_normalized_four_congruent_steps_points :
    ∃ (u v : ℤ) (P₁ P₂ P₃ P₄ : ℚ × ℚ) (α₁ α₂ α₃ α₄ : ℚ),
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
      P₁.1 = α₁ ^ 2 ∧ P₁.2 ≠ 0 ∧ OnCongruentCurveRat (u : ℚ) P₁.1 P₁.2 ∧
      P₂.1 = α₂ ^ 2 ∧ P₂.2 ≠ 0 ∧ OnCongruentCurveRat (v : ℚ) P₂.1 P₂.2 ∧
      P₃.1 = α₃ ^ 2 ∧ P₃.2 ≠ 0 ∧ OnCongruentCurveRat ((u + v : ℤ) : ℚ) P₃.1 P₃.2 ∧
      P₄.1 = α₄ ^ 2 ∧ P₄.2 ≠ 0 ∧ OnCongruentCurveRat ((u - v : ℤ) : ℚ) P₄.1 P₄.2 := by
  rcases four_congruent_steps_20_14 with ⟨hv, hvu, hu2v, hdist, h1, h2, h3, h4, _⟩
  rw [← point20_spec.2.1] at h1
  rw [← point14_spec.2.1] at h2
  rw [← point34_spec.2.1] at h3
  rw [← point6_spec.2.1] at h4
  exact ⟨20, 14, point20, point14, point34, point6, alpha20, alpha14, alpha34, alpha6,
    hv, hvu, hu2v, hdist,
    point20_spec.2.1, h1.2, h1.1,
    point14_spec.2.1, h2.2, h2.1,
    point34_spec.2.1, h3.2, h3.1,
    point6_spec.2.1, h4.2, h4.1⟩

/-- **Integral Clearing Corollary (`(u, v) = (2880, 2016) = 12² · (20, 14)`)**:
Clearing denominators of `(20, 14)` by `12 ^ 2 = 144` produces normalized integer steps
`(u, v) = (2880, 2016)` (`u + v = 4896`, `u - v = 864`) for which all four curves
`E_{2880}`, `E_{2016}`, `E_{4896}`, `E_{864}` possess **integral** non-2-torsion square-abscissa
points `(c_k ^ 2, Y_k)` coming from four explicit 3-APs of positive integer squares
`(62², 82², 98²)`, `(47², 65², 79²)`, `(127², 145², 161²)`, and `(6², 30², 42²)`, differing from a
full `IsMagicSquareOfSquares` solely in having uncoupled centers `[82², 65², 145², 30²].Nodup`. -/
theorem exists_normalized_four_congruent_steps_quadruple_int :
    ∃ (u v c₁ Y₁ c₂ Y₂ c₃ Y₃ c₄ Y₄ : ℤ),
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      [c₁ ^ 2, c₂ ^ 2, c₃ ^ 2, c₄ ^ 2].Nodup ∧
      IsNonTwoTorsionPoint u (c₁ ^ 2) Y₁ ∧
      IsNonTwoTorsionPoint v (c₂ ^ 2) Y₂ ∧
      IsNonTwoTorsionPoint (u + v) (c₃ ^ 2) Y₃ ∧
      IsNonTwoTorsionPoint (u - v) (c₄ ^ 2) Y₄ := by
  have hdist := (normalized_lucas_allDistinct (u := 2880) (v := 2016)
    (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨2880, 2016,
    82, 82 * 62 * 98,
    65, 65 * 47 * 79,
    145, 145 * 127 * 161,
    30, 30 * 6 * 42,
    by norm_num, by norm_num, by norm_num, hdist,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    three_ap_squares_to_congruent_curve 2880 62 82 98
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    three_ap_squares_to_congruent_curve 2016 47 65 79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    three_ap_squares_to_congruent_curve (2880 + 2016) 127 145 161
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    three_ap_squares_to_congruent_curve (2880 - 2016) 6 30 42
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end MagicSquared.Literature.FourCongruentStepsWitness

export MagicSquared.Literature.FourCongruentStepsWitness (
  exists_normalized_four_congruent_steps_quadruple
  exists_normalized_four_congruent_steps_points
  exists_normalized_four_congruent_steps_quadruple_int
  four_congruent_steps_13_7
  four_congruent_steps_20_14
)
