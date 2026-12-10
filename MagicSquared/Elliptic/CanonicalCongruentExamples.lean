import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.TwoTorsion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Congruent Number Examples and Explicit Square-Abscissa Curve Points

This module proves constructively that each of the ten canonical parameters
`d ∈ {5, 6, 7, 14, 15, 20, 21, 24, 30, 34}`
is a congruent number by:
1. Exhibiting an explicit scaled integer 3-term arithmetic progression of positive squares
   `(x ^ 2, c ^ 2, z ^ 2)` satisfying `c ^ 2 - d * k ^ 2 = x ^ 2` and `c ^ 2 + d * k ^ 2 = z ^ 2`
   with `0 < x, c, z, k` (`IsScaledThreeAPOfPosSquares`),
2. Constructing from every such scaled 3-AP:
   - a rational 3-AP of positive squares `((x / k) ^ 2, (c / k) ^ 2, (z / k) ^ 2)` of step `d`,
   - a rational right triangle `(a, b, h)` of area `a * b / 2 = d` (`IsCongruentNumber`), and
   - an explicit non-2-torsion rational point `(X, Y) = ((c / k) ^ 2, c * x * z / k ^ 3)` on
     `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X` with rational square abscissa avoiding `{0, d, -d}`
     (`IsSquareAbscissaNonTwoTorsionRat`),
3. Specializing to minimal primitive witnesses for `d = 5, 6, 7, 14, 15, 20, 21, 24, 30, 34`
   (including the integral square-abscissa point `(25, 35)` on `E_{24}`) and packaging unified
   list-quantified theorems across all ten values.
-/

namespace MagicSquared.Elliptic.CanonicalCongruentExamples

open MagicSquared.Elliptic
open MagicSquared.Elliptic.CongruentCurve
open MagicSquared.Elliptic.TwoTorsion

/-! ## 1. Predicates for Scaled 3-APs, Congruent Numbers, and Square-Abscissa Points -/

/-- Explicit scaled integer 3-term arithmetic progression of positive squares `(x^2, c^2, z^2)`
with scaled step `d * k^2`: `c^2 - d * k^2 = x^2` and `c^2 + d * k^2 = z^2` with `0 < x, c, z, k`. -/
def IsScaledThreeAPOfPosSquares (d x c z k : ℤ) : Prop :=
  0 < x ∧ 0 < c ∧ 0 < z ∧ 0 < k ∧
    c ^ 2 - d * k ^ 2 = x ^ 2 ∧ c ^ 2 + d * k ^ 2 = z ^ 2

/-- Existence of a scaled integer 3-AP of positive squares for `d`. -/
def HasScaledThreeAPOfPosSquares (d : ℤ) : Prop :=
  ∃ x c z k : ℤ, IsScaledThreeAPOfPosSquares d x c z k

/-- Classical geometric congruent-number predicate: `d > 0` is the area `a * b / 2` of a
right triangle with positive rational side lengths `(a, b, h)` satisfying `a^2 + b^2 = h^2`. -/
def IsCongruentNumber (d : ℤ) : Prop :=
  0 < d ∧ ∃ a b h : ℚ, 0 < a ∧ 0 < b ∧ 0 < h ∧ a ^ 2 + b ^ 2 = h ^ 2 ∧ a * b / 2 = (d : ℚ)

/-- A rational point `(X, Y)` on `E_d : Y^2 = X^3 - d^2 * X` that is non-2-torsion (`Y ≠ 0`),
has positive-root rational square abscissa `X = r^2` (`0 < r`), and explicitly avoids all three
2-torsion abscissas `0, d, -d`. -/
def IsSquareAbscissaNonTwoTorsionRat (d X Y : ℚ) : Prop :=
  IsNonTwoTorsionPointRat d X Y ∧ (∃ r : ℚ, 0 < r ∧ X = r ^ 2) ∧ X ≠ 0 ∧ X ≠ d ∧ X ≠ -d

/-! ## 2. General Constructive Bridges from Scaled Integer 3-APs -/

/-- Every scaled integer 3-AP `(x, c, z, k)` for `d` divides by `k` over `ℚ` to yield a 3-AP
of strictly positive rational squares `((x / k)^2, (c / k)^2, (z / k)^2)` with exact step `d`. -/
theorem scaled_three_ap_to_rat_three_ap {d x c z k : ℤ}
    (h : IsScaledThreeAPOfPosSquares d x c z k) :
    0 < (x : ℚ) / (k : ℚ) ∧
    0 < (c : ℚ) / (k : ℚ) ∧
    0 < (z : ℚ) / (k : ℚ) ∧
    ((c : ℚ) / (k : ℚ)) ^ 2 - ((x : ℚ) / (k : ℚ)) ^ 2 = (d : ℚ) ∧
    ((z : ℚ) / (k : ℚ)) ^ 2 - ((c : ℚ) / (k : ℚ)) ^ 2 = (d : ℚ) := by
  rcases h with ⟨hx, hc, hz, hk, hsub, hadd⟩
  have hxQ : (0 : ℚ) < (x : ℚ) := Int.cast_pos.mpr hx
  have hcQ : (0 : ℚ) < (c : ℚ) := Int.cast_pos.mpr hc
  have hzQ : (0 : ℚ) < (z : ℚ) := Int.cast_pos.mpr hz
  have hkQ : (0 : ℚ) < (k : ℚ) := Int.cast_pos.mpr hk
  have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hkQ
  have hsubQ : (c : ℚ) ^ 2 - (d : ℚ) * (k : ℚ) ^ 2 = (x : ℚ) ^ 2 := by exact_mod_cast hsub
  have haddQ : (c : ℚ) ^ 2 + (d : ℚ) * (k : ℚ) ^ 2 = (z : ℚ) ^ 2 := by exact_mod_cast hadd
  refine ⟨div_pos hxQ hkQ, div_pos hcQ hkQ, div_pos hzQ hkQ, ?_, ?_⟩
  · have hdiff : (c : ℚ) ^ 2 - (x : ℚ) ^ 2 = (d : ℚ) * (k : ℚ) ^ 2 := by linarith
    calc
      ((c : ℚ) / (k : ℚ)) ^ 2 - ((x : ℚ) / (k : ℚ)) ^ 2
          = ((c : ℚ) ^ 2 - (x : ℚ) ^ 2) / (k : ℚ) ^ 2 := by ring
      _ = ((d : ℚ) * (k : ℚ) ^ 2) / (k : ℚ) ^ 2 := by rw [hdiff]
      _ = (d : ℚ) := by field_simp [hk_ne]
  · have hdiff : (z : ℚ) ^ 2 - (c : ℚ) ^ 2 = (d : ℚ) * (k : ℚ) ^ 2 := by linarith
    calc
      ((z : ℚ) / (k : ℚ)) ^ 2 - ((c : ℚ) / (k : ℚ)) ^ 2
          = ((z : ℚ) ^ 2 - (c : ℚ) ^ 2) / (k : ℚ) ^ 2 := by ring
      _ = ((d : ℚ) * (k : ℚ) ^ 2) / (k : ℚ) ^ 2 := by rw [hdiff]
      _ = (d : ℚ) := by field_simp [hk_ne]

/-- Constructive bridge from a scaled integer 3-AP `(x, c, z, k)` (`d ≠ 0`) to the explicit
non-2-torsion rational square-abscissa point `((c / k)^2, c * x * z / k^3)` on `E_d`. -/
theorem scaled_three_ap_to_congruent_curve_rat {d x c z k : ℤ}
    (hd : d ≠ 0) (h : IsScaledThreeAPOfPosSquares d x c z k) :
    IsSquareAbscissaNonTwoTorsionRat (d : ℚ)
      (((c : ℚ) / (k : ℚ)) ^ 2)
      (((c : ℚ) * (x : ℚ) * (z : ℚ)) / (k : ℚ) ^ 3) ∧
    0 < ((c : ℚ) * (x : ℚ) * (z : ℚ)) / (k : ℚ) ^ 3 ∧
    [(((x : ℚ) / (k : ℚ)) ^ 2), (((c : ℚ) / (k : ℚ)) ^ 2), (((z : ℚ) / (k : ℚ)) ^ 2)].Nodup := by
  obtain ⟨hxq, hcq, hzq, h1, h2⟩ := scaled_three_ap_to_rat_three_ap h
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hpt0 : IsNonTwoTorsionPointRat (d : ℚ) (((c : ℚ) / (k : ℚ)) ^ 2)
      (((c : ℚ) / (k : ℚ)) * ((x : ℚ) / (k : ℚ)) * ((z : ℚ) / (k : ℚ))) :=
    three_ap_squares_rat_to_congruent_curve (d : ℚ)
      ((x : ℚ) / (k : ℚ)) ((c : ℚ) / (k : ℚ)) ((z : ℚ) / (k : ℚ))
      (ne_of_gt hxq) (ne_of_gt hcq) (ne_of_gt hzq) h1 h2
  have hY_eq : ((c : ℚ) / (k : ℚ)) * ((x : ℚ) / (k : ℚ)) * ((z : ℚ) / (k : ℚ)) =
      ((c : ℚ) * (x : ℚ) * (z : ℚ)) / (k : ℚ) ^ 3 := by ring
  have hpt : IsNonTwoTorsionPointRat (d : ℚ) (((c : ℚ) / (k : ℚ)) ^ 2)
      (((c : ℚ) * (x : ℚ) * (z : ℚ)) / (k : ℚ) ^ 3) := by
    rwa [hY_eq] at hpt0
  have hx_sq : ((x : ℚ) / (k : ℚ)) ^ 2 = ((c : ℚ) / (k : ℚ)) ^ 2 - (d : ℚ) := by linarith
  have hz_sq : ((z : ℚ) / (k : ℚ)) ^ 2 = ((c : ℚ) / (k : ℚ)) ^ 2 + (d : ℚ) := by linarith
  have hx_pos : 0 < ((c : ℚ) / (k : ℚ)) ^ 2 - (d : ℚ) := by
    rw [← hx_sq]; exact sq_pos_of_pos hxq
  have hz_pos : 0 < ((c : ℚ) / (k : ℚ)) ^ 2 + (d : ℚ) := by
    rw [← hz_sq]; exact sq_pos_of_pos hzq
  obtain ⟨hne0, hned, hnenegd, _hcub, _hsq, hnodup⟩ :=
    three_ap_pos_squares_non_two_torsion_rat hcq hdQ rfl hx_sq hx_pos hz_sq hz_pos
  have hY_pos : 0 < ((c : ℚ) * (x : ℚ) * (z : ℚ)) / (k : ℚ) ^ 3 := by
    rw [← hY_eq]
    exact mul_pos (mul_pos hcq hxq) hzq
  exact ⟨⟨hpt, ⟨(c : ℚ) / (k : ℚ), hcq, rfl⟩, hne0, hned, hnenegd⟩, hY_pos, hnodup⟩

/-- Constructive bridge from a scaled integer 3-AP `(x, c, z, k)` with `0 < d` to an explicit
rational right triangle `((z - x) / k, (z + x) / k, 2 * c / k)` of area `d`, establishing
`IsCongruentNumber d`. -/
theorem isCongruentNumber_of_scaled_three_ap {d x c z k : ℤ}
    (hd : 0 < d) (h : IsScaledThreeAPOfPosSquares d x c z k) :
    IsCongruentNumber d := by
  rcases h with ⟨hx, hc, hz, hk, hsub, hadd⟩
  have hxz_diff : z ^ 2 - x ^ 2 = 2 * d * k ^ 2 := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk
  have hdiff_pos : 0 < z ^ 2 - x ^ 2 := by
    rw [hxz_diff]
    exact mul_pos (mul_pos (by norm_num) hd) hk2_pos
  have hxz_lt : x < z := by
    by_contra hle
    push_neg at hle
    have hfac : (z - x) * (z + x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith [show z ^ 2 - x ^ 2 = (z - x) * (z + x) by ring]
  have hkQ : (0 : ℚ) < (k : ℚ) := Int.cast_pos.mpr hk
  have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hkQ
  have ha_pos : (0 : ℚ) < ((z : ℚ) - (x : ℚ)) / (k : ℚ) :=
    div_pos (by exact_mod_cast sub_pos.mpr hxz_lt) hkQ
  have hb_pos : (0 : ℚ) < ((z : ℚ) + (x : ℚ)) / (k : ℚ) :=
    div_pos (by exact_mod_cast add_pos hz hx) hkQ
  have hh_pos : (0 : ℚ) < (2 * (c : ℚ)) / (k : ℚ) :=
    div_pos (mul_pos (by norm_num) (Int.cast_pos.mpr hc)) hkQ
  have hsumQ : (x : ℚ) ^ 2 + (z : ℚ) ^ 2 = 2 * (c : ℚ) ^ 2 := by
    have hsumZ : x ^ 2 + z ^ 2 = 2 * c ^ 2 := by linarith
    exact_mod_cast hsumZ
  have hdiffQ : (z : ℚ) ^ 2 - (x : ℚ) ^ 2 = 2 * (d : ℚ) * (k : ℚ) ^ 2 := by
    exact_mod_cast hxz_diff
  refine ⟨hd, ((z : ℚ) - (x : ℚ)) / (k : ℚ), ((z : ℚ) + (x : ℚ)) / (k : ℚ),
    (2 * (c : ℚ)) / (k : ℚ), ha_pos, hb_pos, hh_pos, ?_, ?_⟩
  · calc
      (((z : ℚ) - (x : ℚ)) / (k : ℚ)) ^ 2 + (((z : ℚ) + (x : ℚ)) / (k : ℚ)) ^ 2
          = (2 * ((x : ℚ) ^ 2 + (z : ℚ) ^ 2)) / (k : ℚ) ^ 2 := by ring
      _ = (2 * (2 * (c : ℚ) ^ 2)) / (k : ℚ) ^ 2 := by rw [hsumQ]
      _ = ((2 * (c : ℚ)) / (k : ℚ)) ^ 2 := by ring
  · calc
      (((z : ℚ) - (x : ℚ)) / (k : ℚ)) * (((z : ℚ) + (x : ℚ)) / (k : ℚ)) / 2
          = ((z : ℚ) ^ 2 - (x : ℚ) ^ 2) / (2 * (k : ℚ) ^ 2) := by ring
      _ = (2 * (d : ℚ) * (k : ℚ) ^ 2) / (2 * (k : ℚ) ^ 2) := by rw [hdiffQ]
      _ = (d : ℚ) := by field_simp [hk_ne]; ring

/-! ## 3. Explicit Scaled 3-APs of Positive Squares for `d = 5, 6, 7, 14, 15, 20, 21, 24, 30, 34` -/

/-- `d = 5`: `41^2 - 5 * 12^2 = 31^2` and `41^2 + 5 * 12^2 = 49^2`. -/
theorem congruent_three_ap_5 : IsScaledThreeAPOfPosSquares 5 31 41 49 12 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 6`: `5^2 - 6 * 2^2 = 1^2` and `5^2 + 6 * 2^2 = 7^2`. -/
theorem congruent_three_ap_6 : IsScaledThreeAPOfPosSquares 6 1 5 7 2 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 7`: `337^2 - 7 * 120^2 = 113^2` and `337^2 + 7 * 120^2 = 463^2` (Fibonacci). -/
theorem congruent_three_ap_7 : IsScaledThreeAPOfPosSquares 7 113 337 463 120 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 14`: `65^2 - 14 * 12^2 = 47^2` and `65^2 + 14 * 12^2 = 79^2`. -/
theorem congruent_three_ap_14 : IsScaledThreeAPOfPosSquares 14 47 65 79 12 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 15`: `17^2 - 15 * 4^2 = 7^2` and `17^2 + 15 * 4^2 = 23^2`. -/
theorem congruent_three_ap_15 : IsScaledThreeAPOfPosSquares 15 7 17 23 4 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 20`: `41^2 - 20 * 6^2 = 31^2` and `41^2 + 20 * 6^2 = 49^2`. -/
theorem congruent_three_ap_20 : IsScaledThreeAPOfPosSquares 20 31 41 49 6 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 21`: `25^2 - 21 * 4^2 = 17^2` and `25^2 + 21 * 4^2 = 31^2`. -/
theorem congruent_three_ap_21 : IsScaledThreeAPOfPosSquares 21 17 25 31 4 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 24`: `5^2 - 24 * 1^2 = 1^2` and `5^2 + 24 * 1^2 = 7^2` (unit scale `k = 1`). -/
theorem congruent_three_ap_24 : IsScaledThreeAPOfPosSquares 24 1 5 7 1 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 30`: `13^2 - 30 * 2^2 = 7^2` and `13^2 + 30 * 2^2 = 17^2`. -/
theorem congruent_three_ap_30 : IsScaledThreeAPOfPosSquares 30 7 13 17 2 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-- `d = 34`: `145^2 - 34 * 12^2 = 127^2` and `145^2 + 34 * 12^2 = 161^2`. -/
theorem congruent_three_ap_34 : IsScaledThreeAPOfPosSquares 34 127 145 161 12 := by
  unfold IsScaledThreeAPOfPosSquares; norm_num

/-! ## 4. Explicit Non-2-Torsion Square-Abscissa Curve Points on `E_d` -/

/-- Non-2-torsion square-abscissa point `((41/12)^2, 62279/1728)` on `E_5`. -/
theorem congruent_curve_point_5 :
    IsSquareAbscissaNonTwoTorsionRat 5 (1681 / 144) (62279 / 1728) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_5).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `((5/2)^2, 35/8)` on `E_6`. -/
theorem congruent_curve_point_6 :
    IsSquareAbscissaNonTwoTorsionRat 6 (25 / 4) (35 / 8) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_6).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `((337/120)^2, 17631503/1728000)` on `E_7`. -/
theorem congruent_curve_point_7 :
    IsSquareAbscissaNonTwoTorsionRat 7 (113569 / 14400) (17631503 / 1728000) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_7).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `((65/12)^2, 241345/1728)` on `E_{14}`. -/
theorem congruent_curve_point_14 :
    IsSquareAbscissaNonTwoTorsionRat 14 (4225 / 144) (241345 / 1728) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_14).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `((17/4)^2, 2737/64)` on `E_{15}`. -/
theorem congruent_curve_point_15 :
    IsSquareAbscissaNonTwoTorsionRat 15 (289 / 16) (2737 / 64) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_15).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `((41/6)^2, 62279/216)` on `E_{20}`. -/
theorem congruent_curve_point_20 :
    IsSquareAbscissaNonTwoTorsionRat 20 (1681 / 36) (62279 / 216) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_20).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `((25/4)^2, 13175/64)` on `E_{21}`. -/
theorem congruent_curve_point_21 :
    IsSquareAbscissaNonTwoTorsionRat 21 (625 / 16) (13175 / 64) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_21).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `(25, 35)` on `E_{24}` over `ℚ`. -/
theorem congruent_curve_point_24 :
    IsSquareAbscissaNonTwoTorsionRat 24 25 35 := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_24).1
  convert h using 1 <;> norm_num

/-- Integral non-2-torsion square-abscissa point `(5^2, 35)` on `E_{24}` over `ℤ`
from the classic unscaled 3-AP of squares `(1, 25, 49)` of step `24`. -/
theorem congruent_curve_int_point_24 :
    IsNonTwoTorsionPoint 24 (5 ^ 2) 35 :=
  three_ap_squares_to_congruent_curve 24 1 5 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-2-torsion square-abscissa point `((13/2)^2, 1547/8)` on `E_{30}`. -/
theorem congruent_curve_point_30 :
    IsSquareAbscissaNonTwoTorsionRat 30 (169 / 4) (1547 / 8) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_30).1
  convert h using 1 <;> norm_num

/-- Non-2-torsion square-abscissa point `((145/12)^2, 2964815/1728)` on `E_{34}`. -/
theorem congruent_curve_point_34 :
    IsSquareAbscissaNonTwoTorsionRat 34 (21025 / 144) (2964815 / 1728) := by
  have h := (scaled_three_ap_to_congruent_curve_rat (by norm_num) congruent_three_ap_34).1
  convert h using 1 <;> norm_num

/-! ## 5. Individual and Unified Canonical Congruent Number Theorems -/

theorem isCongruentNumber_5 : IsCongruentNumber 5 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_5

theorem isCongruentNumber_6 : IsCongruentNumber 6 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_6

theorem isCongruentNumber_7 : IsCongruentNumber 7 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_7

theorem isCongruentNumber_14 : IsCongruentNumber 14 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_14

theorem isCongruentNumber_15 : IsCongruentNumber 15 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_15

theorem isCongruentNumber_20 : IsCongruentNumber 20 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_20

theorem isCongruentNumber_21 : IsCongruentNumber 21 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_21

theorem isCongruentNumber_24 : IsCongruentNumber 24 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_24

theorem isCongruentNumber_30 : IsCongruentNumber 30 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_30

theorem isCongruentNumber_34 : IsCongruentNumber 34 :=
  isCongruentNumber_of_scaled_three_ap (by norm_num) congruent_three_ap_34

/-- Canonical list of ten congruent numbers proved constructively in this module. -/
def canonicalCongruentList : List ℤ :=
  [5, 6, 7, 14, 15, 20, 21, 24, 30, 34]

/-- Every `d ∈ [5, 6, 7, 14, 15, 20, 21, 24, 30, 34]` admits an explicit scaled integer 3-AP
of positive squares `c^2 - d * k^2 = x^2` and `c^2 + d * k^2 = z^2`. -/
theorem canonical_congruent_has_scaled_three_ap (d : ℤ)
    (hd : d ∈ ([5, 6, 7, 14, 15, 20, 21, 24, 30, 34] : List ℤ)) :
    HasScaledThreeAPOfPosSquares d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨31, 41, 49, 12, congruent_three_ap_5⟩
  · exact ⟨1, 5, 7, 2, congruent_three_ap_6⟩
  · exact ⟨113, 337, 463, 120, congruent_three_ap_7⟩
  · exact ⟨47, 65, 79, 12, congruent_three_ap_14⟩
  · exact ⟨7, 17, 23, 4, congruent_three_ap_15⟩
  · exact ⟨31, 41, 49, 6, congruent_three_ap_20⟩
  · exact ⟨17, 25, 31, 4, congruent_three_ap_21⟩
  · exact ⟨1, 5, 7, 1, congruent_three_ap_24⟩
  · exact ⟨7, 13, 17, 2, congruent_three_ap_30⟩
  · exact ⟨127, 145, 161, 12, congruent_three_ap_34⟩

/-- Every `d ∈ [5, 6, 7, 14, 15, 20, 21, 24, 30, 34]` admits a non-2-torsion rational point
`(X, Y)` on `E_d : Y^2 = X^3 - d^2 * X` with positive-root rational square abscissa `X = r^2`
avoiding `{0, d, -d}`. -/
theorem canonical_congruent_square_abscissa_point (d : ℤ)
    (hd : d ∈ ([5, 6, 7, 14, 15, 20, 21, 24, 30, 34] : List ℤ)) :
    ∃ X Y : ℚ, IsSquareAbscissaNonTwoTorsionRat (d : ℚ) X Y := by
  have hd_pos : 0 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨x, c, z, k, hap⟩ := canonical_congruent_has_scaled_three_ap d hd
  exact ⟨((c : ℚ) / (k : ℚ)) ^ 2, ((c : ℚ) * (x : ℚ) * (z : ℚ)) / (k : ℚ) ^ 3,
    (scaled_three_ap_to_congruent_curve_rat (ne_of_gt hd_pos) hap).1⟩

/-- Every `d ∈ [5, 6, 7, 14, 15, 20, 21, 24, 30, 34]` is a congruent number (area of a
rational right triangle). -/
theorem canonical_congruent_isCongruentNumber (d : ℤ)
    (hd : d ∈ ([5, 6, 7, 14, 15, 20, 21, 24, 30, 34] : List ℤ)) :
    IsCongruentNumber d := by
  have hd_pos : 0 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨x, c, z, k, hap⟩ := canonical_congruent_has_scaled_three_ap d hd
  exact isCongruentNumber_of_scaled_three_ap hd_pos hap

end MagicSquared.Elliptic.CanonicalCongruentExamples
