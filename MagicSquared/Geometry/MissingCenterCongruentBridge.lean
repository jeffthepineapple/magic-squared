import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Geometry.MissingCenterEightSquares
import MagicSquared.Modular.QuadraticResidueObstruction8of9
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.TwoIsogenyDescent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Missing-Center 8-of-9 Congruent-Curve Kummer Bridge & Universal Step Divisor

This module unites `MissingCenterEightSquares`, `QuadraticResidueObstruction8of9`, and
`TwoIsogenyDescent` on **Orbit (a)** of the `3 × 3` 8-of-9 magic square problem (`AllPerimeterPositiveSquares`
without requiring the center `a11 = C` to be a square):

1. **Twisted Congruent-Curve First-Descent Realization (`twisted_dualPhi_lift`,
   `four_twisted_dual_lifts_of_8of9`)**: Every missing-center antipodal square pair `C - d = s^2`,
   `C + d = r^2` (`d ≠ 0`) yields a non-2-torsion square-abscissa point `P = (C^2, C^2 * r * s)` on
   the twisted curve `E_{C * d}` AND an explicit integral dual preimage
   `Q = (C * (r + s)^2, 2 * C^2 * (r + s)^2)` on `E'_{C * d}` satisfying `dualPhi (C * d) Q = P`.

2. **Exact 2-Isogeny Kummer Separation (`kummer_phi_lift_iff_nine_of_nine`)**: Any one of the four
   dual preimages `Q_k ∈ E'_{C * d_k}(ℚ)` lifts further under `phi : E_{C * d_k} → E'_{C * d_k}`
   **if and only if** the missing center `C` is a positive square (`IsPosSquare C`, upgrading the
   8-of-9 grid to a full 9-of-9 `IsMagicSquareOfSquares`)! Explicitly verified to fail on
   `missingCenter145` (`C = 145`) and `missingCenter1105` (`C = 1105`).

3. **2.29-Trillion Universal Step Divisor & Pure Center Bound `C ≥ 12,433` (`universal_step_divisor_8of9`,
   `primitive_missing_center_ge_12433`)**: On any primitive `(C, u, v)` with 8 positive perimeter
   squares, `2,294,522,661,150,720 ∣ u * v * (u + v) * (u - v)` (`2^13 * 3^5 * 5 * 7 * 11 * 13 *
   17 * 19 * 23 * 31`) and `2,728,187,444,108,206,080 ∣ C * u * v * (u + v) * (u - v)`. Under
   `AllDistinct`, SOS envelope `108 * prod^2 ≤ (u + v)^8 ≤ (C - 1)^8` forces `12,433 ≤ C` and
   magic sum `37,299 ≤ 3 * C` by pure algebra!
-/

namespace MagicSquared.Geometry.MissingCenterCongruentBridge

open MagicSquared.Geometry.MissingCenterEightSquares
  (AllPerimeterPositiveSquares allPositiveSquares_iff_center_and_perimeter
   reflectH_preserves_perimeterSquares transpose_preserves_perimeterSquares
   center_pos_of_allPerimeterPositiveSquares_lucas
   allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps
   missingCenter145 missingCenter145_spec missingCenter1105 missingCenter1105_center_not_square)
open MagicSquared.Modular.QuadraticResidueObstruction8of9
  (primitive_perimeter_mod24 not_distinct_mod_and_dvd_step_prod_8of9
   mod29_and_mod41_dichotomy_and_center_zero_distinct_8of9)
open MagicSquared.Elliptic.CongruentCurve (OnCongruentCurveRat)
open MagicSquared.Elliptic.TwoIsogenyDescent
  (OnDualCurveRat phi dualPhi mem_image_phi_iff_sq_abscissa)

/-! ## 1. Definitional Alignment, `D₄` Step Normalization, and SOS Envelope -/

/-- `MissingCenterEightSquares.AllPerimeterPositiveSquares` and
`QuadraticResidueObstruction8of9.AllPerimeterPositiveSquares` are definitionally identical. -/
theorem allPerimeterPositiveSquares_def_eq :
    MagicSquared.Geometry.MissingCenterEightSquares.AllPerimeterPositiveSquares =
      MagicSquared.Modular.QuadraticResidueObstruction8of9.AllPerimeterPositiveSquares := rfl

/-- A `3 × 3` magic square of 9 distinct entries whose 8 perimeter entries are positive squares. -/
def IsMissingCenterMagic8of9 (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPerimeterPositiveSquares S

theorem isMagicSquareOfSquares_iff_missingCenter_and_center_sq (S : Square3x3) :
    IsMagicSquareOfSquares S ↔ IsMissingCenterMagic8of9 S ∧ IsPosSquare S.a11 := by
  unfold IsMagicSquareOfSquares IsMissingCenterMagic8of9
  rw [allPositiveSquares_iff_center_and_perimeter]
  tauto

/-- `D₄` normalization of any distinct 8-of-9 missing-center Lucas square to `0 < v' < u'`,
preserving `C` and the absolute step product `|u * v * (u + v) * (u - v)|`. -/
theorem exists_normalized_steps_of_distinct_perimeter {C u v : ℤ}
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∃ u' v' : ℤ, 0 < v' ∧ v' < u' ∧ u' ≠ 2 * v' ∧
      AllDistinct (lucasSquare C u' v') ∧
      AllPerimeterPositiveSquares (lucasSquare C u' v') ∧
      (u' * v' * (u' + v') * (u' - v') = u * v * (u + v) * (u - v) ∨
       u' * v' * (u' + v') * (u' - v') = -(u * v * (u + v) * (u - v))) := by
  have h1 : ∃ u1 : ℤ, 0 < u1 ∧ AllDistinct (lucasSquare C u1 v) ∧
      AllPerimeterPositiveSquares (lucasSquare C u1 v) ∧ (u1 = u ∨ u1 = -u) := by
    have hu0 : u ≠ 0 := ((distinct_lucas_iff C u v).mp hdist).1
    by_cases hp : 0 < u
    · exact ⟨u, hp, hdist, hperim, Or.inl rfl⟩
    · refine ⟨-u, by omega, ?_, ?_, Or.inr rfl⟩
      · rw [← negate_u_lucasSquare]
        exact (reflectH_toList_perm _).nodup_iff.mpr
          ((transpose_toList_perm _).nodup_iff.mpr ((reflectH_toList_perm _).nodup_iff.mpr hdist))
      · rw [← negate_u_lucasSquare, reflectH_preserves_perimeterSquares,
          transpose_preserves_perimeterSquares, reflectH_preserves_perimeterSquares]
        exact hperim
  rcases h1 with ⟨u1, hu1_pos, hd1, hp1, hu1_eq⟩
  have h2 : ∃ v1 : ℤ, 0 < v1 ∧ AllDistinct (lucasSquare C u1 v1) ∧
      AllPerimeterPositiveSquares (lucasSquare C u1 v1) ∧ (v1 = v ∨ v1 = -v) := by
    have hv0 : v ≠ 0 := ((distinct_lucas_iff C u1 v).mp hd1).2.1
    by_cases hp : 0 < v
    · exact ⟨v, hp, hd1, hp1, Or.inl rfl⟩
    · refine ⟨-v, by omega, ?_, ?_, Or.inr rfl⟩
      · rw [← transpose_lucasSquare]; exact (transpose_toList_perm _).nodup_iff.mpr hd1
      · rw [← transpose_lucasSquare, transpose_preserves_perimeterSquares]; exact hp1
  rcases h2 with ⟨v1, hv1_pos, hd2, hp2, hv1_eq⟩
  have huv1 : u1 ≠ v1 := ((distinct_lucas_iff C u1 v1).mp hd2).2.2.1
  by_cases hlt : v1 < u1
  · refine ⟨u1, v1, hv1_pos, hlt, ((distinct_lucas_iff C u1 v1).mp hd2).2.2.2.2.1, hd2, hp2, ?_⟩
    rcases hu1_eq with rfl | rfl <;> rcases hv1_eq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by ring)
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)
  · have hd_sw : AllDistinct (lucasSquare C v1 u1) := by
      rw [← reflectH_lucasSquare]; exact (reflectH_toList_perm _).nodup_iff.mpr hd2
    have hp_sw : AllPerimeterPositiveSquares (lucasSquare C v1 u1) := by
      rw [← reflectH_lucasSquare, reflectH_preserves_perimeterSquares]; exact hp2
    refine ⟨v1, u1, hu1_pos, by omega, ((distinct_lucas_iff C v1 u1).mp hd_sw).2.2.2.2.1,
      hd_sw, hp_sw, ?_⟩
    rcases hu1_eq with rfl | rfl <;> rcases hv1_eq with rfl | rfl
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)

/-- Sharp SOS polynomial envelope on normalized `0 < v < u` under `AllPerimeterPositiveSquares`:
`108 * (u * v * (u + v) * (u - v))^2 ≤ (u + v)^8 ≤ (C - 1)^8` and `4 * prod < C^4`. -/
theorem sos_step_prod_le_center_sub_one_pow_eight {C u v : ℤ}
    (hv : 0 < v) (hvu : v < u)
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    u + v ≤ C - 1 ∧ 0 < u * v * (u + v) * (u - v) ∧
    4 * (u * v * (u + v) * (u - v)) < C ^ 4 ∧
    108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (C - 1) ^ 8 := by
  have ha21 : 0 < C - u - v := hperim.2.2.2.2.2.2.1.1
  have huv_le : u + v ≤ C - 1 := by omega
  have hu : 0 < u := by omega
  have huv_pos : 0 < u + v := by omega
  have hmuv_pos : 0 < u - v := by omega
  have hprod_pos : 0 < u * v * (u + v) * (u - v) := by positivity
  have h_sos4 : (u ^ 2 + v ^ 2) ^ 2 - 4 * (u * v * (u + v) * (u - v)) =
      (2 * u * v - (u ^ 2 - v ^ 2)) ^ 2 := by ring
  have h4_le : 4 * (u * v * (u + v) * (u - v)) ≤ (u ^ 2 + v ^ 2) ^ 2 := by
    have : 0 ≤ (2 * u * v - (u ^ 2 - v ^ 2)) ^ 2 := by positivity
    linarith
  have huv_sq : u ^ 2 + v ^ 2 < C ^ 2 := by
    have h1 : u ^ 2 + v ^ 2 < (u + v) ^ 2 := by nlinarith
    have h2 : (u + v) ^ 2 < C ^ 2 := by nlinarith
    omega
  have h4_lt : 4 * (u * v * (u + v) * (u - v)) < C ^ 4 := by
    have hsq_pos : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    have hpow : (u ^ 2 + v ^ 2) ^ 2 < (C ^ 2) ^ 2 := by nlinarith
    linarith [show (C ^ 2) ^ 2 = C ^ 4 by ring]
  have h_sos8 : (u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by ring
  have hrhs_nonneg : 0 ≤ (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 *
      (u ^ 2 + 14 * u * v + v ^ 2) := by positivity
  have hpow8 : (u + v) ^ 8 ≤ (C - 1) ^ 8 := by
    exact pow_le_pow_left₀ (by omega) huv_le 8
  exact ⟨huv_le, hprod_pos, h4_lt, by linarith⟩

/-! ## 2. Universal 2.29-Trillion Step Divisor & Pure Algebraic Center Bound `C ≥ 12,433` -/

private theorem two_dvd_step_form (a b : ℤ) : (2 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  have ha := Int.ediv_add_emod a 2; have hb := Int.ediv_add_emod b 2
  rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
  · refine ⟨(a / 2) * b * (a + b) * (a - b), ?_⟩
    have : a = 2 * (a / 2) := by omega
    conv_lhs => lhs; lhs; lhs; rw [this]
    ring
  · rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
    · refine ⟨a * (b / 2) * (a + b) * (a - b), ?_⟩
      have : b = 2 * (b / 2) := by omega
      conv_lhs => lhs; lhs; rhs; rw [this]
      ring
    · refine ⟨a * b * (a / 2 + b / 2 + 1) * (a - b), ?_⟩
      have : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
      conv_lhs => lhs; rhs; rw [this]
      ring

private theorem three_dvd_step_form (a b : ℤ) : (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  have ha_eq := Int.ediv_add_emod a 3; have hb_eq := Int.ediv_add_emod b 3
  have ha_m : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by
    have := Int.emod_nonneg a (by omega : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < 3); omega
  have hb_m : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by
    have := Int.emod_nonneg b (by omega : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < 3); omega
  rcases ha_m with ha0 | ha1 | ha2
  · refine ⟨(a / 3) * b * (a + b) * (a - b), ?_⟩
    have h : a = 3 * (a / 3) := by omega
    conv_lhs => lhs; lhs; lhs; rw [h]
    ring
  · rcases hb_m with hb0 | hb1 | hb2
    · refine ⟨a * (b / 3) * (a + b) * (a - b), ?_⟩
      have h : b = 3 * (b / 3) := by omega
      conv_lhs => lhs; lhs; rhs; rw [h]
      ring
    · refine ⟨a * b * (a + b) * (a / 3 - b / 3), ?_⟩
      have h : a - b = 3 * (a / 3 - b / 3) := by omega
      conv_lhs => rhs; rw [h]
      ring
    · refine ⟨a * b * (a / 3 + b / 3 + 1) * (a - b), ?_⟩
      have h : a + b = 3 * (a / 3 + b / 3 + 1) := by omega
      conv_lhs => lhs; rhs; rw [h]
      ring
  · rcases hb_m with hb0 | hb1 | hb2
    · refine ⟨a * (b / 3) * (a + b) * (a - b), ?_⟩
      have h : b = 3 * (b / 3) := by omega
      conv_lhs => lhs; lhs; rhs; rw [h]
      ring
    · refine ⟨a * b * (a / 3 + b / 3 + 1) * (a - b), ?_⟩
      have h : a + b = 3 * (a / 3 + b / 3 + 1) := by omega
      conv_lhs => lhs; rhs; rw [h]
      ring
    · refine ⟨a * b * (a + b) * (a / 3 - b / 3), ?_⟩
      have h : a - b = 3 * (a / 3 - b / 3) := by omega
      conv_lhs => rhs; rw [h]
      ring

private theorem mul_dvd_of_bezout {a b n : ℤ} (x y : ℤ) (hbez : a * x + b * y = 1)
    (ha : a ∣ n) (hb : b ∣ n) : (a * b) ∣ n := by
  rcases ha with ⟨ka, hka⟩; rcases hb with ⟨kb, hkb⟩
  refine ⟨kb * x + ka * y, ?_⟩
  calc n = n * 1 := (mul_one n).symm
    _ = n * (a * x + b * y) := by rw [← hbez]
    _ = n * (a * x) + n * (b * y) := by ring
    _ = (b * kb) * (a * x) + (a * ka) * (b * y) := by rw [← hkb, ← hka]
    _ = a * b * (kb * x + ka * y) := by ring

/-- **Universal 8-of-9 Step Divisor (`2,294,522,661,150,720 ∣ prod`)**: On ANY primitive `(C, u, v)`
with `AllPerimeterPositiveSquares (lucasSquare C u v)` (without `a11 = C` being a square!),
`2^13 * 3^5 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 31 = 2,294,522,661,150,720` divides
`u * v * (u + v) * (u - v)`, and `2,728,187,444,108,206,080` divides `C * prod`. -/
theorem universal_step_divisor_8of9 {C u v : ℤ}
    (hprim : Int.gcd C (Int.gcd u v) = 1)
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    (2294522661150720 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (2728187444108206080 : ℤ) ∣ C * (u * v * (u + v) * (u - v)) := by
  rcases primitive_perimeter_mod24 hprim hperim with ⟨_, ⟨k24u, hu24⟩, ⟨k24v, hv24⟩, _, _⟩
  have h8192 : (8192 : ℤ) ∣ u * v * (u + v) * (u - v) := by
    rcases two_dvd_step_form (3 * k24u) (3 * k24v) with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc u * v * (u + v) * (u - v)
        = (8 * (3 * k24u)) * (8 * (3 * k24v)) * (8 * (3 * k24u) + 8 * (3 * k24v)) *
            (8 * (3 * k24u) - 8 * (3 * k24v)) := by rw [hu24, hv24]; ring
      _ = 4096 * ((3 * k24u) * (3 * k24v) * (3 * k24u + 3 * k24v) * (3 * k24u - 3 * k24v)) := by ring
      _ = 4096 * (2 * t) := by rw [ht]
      _ = 8192 * t := by ring
  have h243 : (243 : ℤ) ∣ u * v * (u + v) * (u - v) := by
    rcases three_dvd_step_form (8 * k24u) (8 * k24v) with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    calc u * v * (u + v) * (u - v)
        = (3 * (8 * k24u)) * (3 * (8 * k24v)) * (3 * (8 * k24u) + 3 * (8 * k24v)) *
            (3 * (8 * k24u) - 3 * (8 * k24v)) := by rw [hu24, hv24]; ring
      _ = 81 * ((8 * k24u) * (8 * k24v) * (8 * k24u + 8 * k24v) * (8 * k24u - 8 * k24v)) := by ring
      _ = 81 * (3 * t) := by rw [ht]
      _ = 243 * t := by ring
  have hp : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 31] : List ℕ),
      (p : ℤ) ∣ u * v * (u + v) * (u - v) := fun p hmem =>
    (not_distinct_mod_and_dvd_step_prod_8of9 hmem hperim).2.2
  have d1 : (1990656 : ℤ) ∣ _ := mul_dvd_of_bezout 59 (-1989) (by norm_num) h8192 h243
  have d2 : (9953280 : ℤ) ∣ _ := mul_dvd_of_bezout 1 (-398131) (by norm_num) d1 (hp 5 (by simp))
  have d3 : (69672960 : ℤ) ∣ _ := mul_dvd_of_bezout 1 (-1421897) (by norm_num) d2 (hp 7 (by simp))
  have d4 : (766402560 : ℤ) ∣ _ := mul_dvd_of_bezout 9 (-57005149) (by norm_num) d3 (hp 11 (by simp))
  have d5 : (9963233280 : ℤ) ∣ _ := mul_dvd_of_bezout 1 (-58954043) (by norm_num) d4 (hp 13 (by simp))
  have d6 : (169374965760 : ℤ) ∣ _ := mul_dvd_of_bezout 8 (-4688580367) (by norm_num) d5 (hp 17 (by simp))
  have d7 : (3218124349440 : ℤ) ∣ _ := mul_dvd_of_bezout 10 (-89144718821) (by norm_num) d6 (hp 19 (by simp))
  have d8 : (74016860037120 : ℤ) ∣ _ := mul_dvd_of_bezout 20 (-2798368999513) (by norm_num) d7 (hp 23 (by simp))
  have d9 : (2294522661150720 : ℤ) ∣ _ := mul_dvd_of_bezout 24 (-57303375512609) (by norm_num) d8 (hp 31 (by simp))
  have h29 : (29 : ℤ) ∣ C * (u * v * (u + v) * (u - v)) := by
    rcases mod29_and_mod41_dichotomy_and_center_zero_distinct_8of9.1 (p := 29) (by simp) hperim
      with hC | ⟨_, hpr⟩
    · exact dvd_mul_of_dvd_left hC _
    · exact dvd_mul_of_dvd_right hpr C
  have h41 : (41 : ℤ) ∣ C * (u * v * (u + v) * (u - v)) := by
    rcases mod29_and_mod41_dichotomy_and_center_zero_distinct_8of9.1 (p := 41) (by simp) hperim
      with hC | ⟨_, hpr⟩
    · exact dvd_mul_of_dvd_left hC _
    · exact dvd_mul_of_dvd_right hpr C
  have dc1 : (66541157173370880 : ℤ) ∣ C * (u * v * (u + v) * (u - v)) :=
    mul_dvd_of_bezout 4 (-316485884296651) (by norm_num) (dvd_mul_of_dvd_right d9 C) h29
  have dc2 : (2728187444108206080 : ℤ) ∣ C * (u * v * (u + v) * (u - v)) :=
    mul_dvd_of_bezout 34 (-55180471802307559) (by norm_num) dc1 h41
  exact ⟨d9, dc2⟩

/-- **Pure Algebraic Lower Bound on Primitive 8-of-9 Missing-Center Squares (`C ≥ 12,433`)**:
Every primitive distinct 8-of-9 missing-center square has `12,433 ≤ C` and magic sum `37,299 ≤ 3 * C`. -/
theorem primitive_missing_center_ge_12433 {C u v : ℤ}
    (hprim : Int.gcd C (Int.gcd u v) = 1)
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    12433 ≤ C ∧ 37299 ≤ 3 * C := by
  have hC24 := (primitive_perimeter_mod24 hprim hperim).1
  have hdvd := (universal_step_divisor_8of9 hprim hperim).1
  rcases exists_normalized_steps_of_distinct_perimeter hdist hperim with
    ⟨u', v', hv', hvu', _, _, hp', hsign⟩
  have hdvd' : (2294522661150720 : ℤ) ∣ u' * v' * (u' + v') * (u' - v') := by
    rcases hsign with heq | hneg
    · rwa [heq]
    · rw [hneg]; exact dvd_neg.mpr hdvd
  rcases sos_step_prod_le_center_sub_one_pow_eight hv' hvu' hp' with ⟨huv_le, hpos', _, hsos⟩
  have hge_D : 2294522661150720 ≤ u' * v' * (u' + v') * (u' - v') :=
    Int.le_of_dvd hpos' hdvd'
  have hpow_gt : (12426 : ℤ) ^ 8 < (C - 1) ^ 8 := by
    have h1 : (12426 : ℤ) ^ 8 < 108 * (2294522661150720 : ℤ) ^ 2 := by norm_num
    have h2 : 108 * (2294522661150720 : ℤ) ^ 2 ≤
        108 * (u' * v' * (u' + v') * (u' - v')) ^ 2 := by nlinarith
    omega
  have hC1_gt : 12426 < C - 1 := by
    by_contra hle
    have hC_pos : 0 < C := center_pos_of_allPerimeterPositiveSquares_lucas hperim
    have hp_le : (C - 1) ^ 8 ≤ (12426 : ℤ) ^ 8 :=
      pow_le_pow_left₀ (by omega) (by omega) 8
    omega
  exact ⟨by omega, by omega⟩

/-- Neither `C = 145` nor `C = 1105` (the primitive 6-of-9 witnesses) nor `C = 4225 = 65^2` can
support a primitive 8-of-9 missing-center magic square! -/
theorem no_primitive_8of9_for_145_1105_4225 :
    (∀ C ∈ ([145, 1105, 4225] : List ℤ),
      ¬ ∃ u v : ℤ, Int.gcd C (Int.gcd u v) = 1 ∧
        AllDistinct (lucasSquare C u v) ∧ AllPerimeterPositiveSquares (lucasSquare C u v)) := by
  rintro C hmem ⟨u, v, hprim, hdist, hperim⟩
  have hge := (primitive_missing_center_ge_12433 hprim hdist hperim).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> omega

/-! ## 3. Twisted Congruent-Curve Lift & Exact 2-Isogeny Kummer Separation (`8-of-9` vs `9-of-9`) -/

private theorem isSquareInt_of_rat_sq {C : ℤ} (hq : ∃ q : ℚ, (C : ℚ) = q ^ 2) : IsSquareInt C := by
  rcases hq with ⟨q, hq_eq⟩
  have hden_pos : 0 < q.den := q.den_pos
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
  have hq_div : ((q.num : ℚ) / (q.den : ℚ)) = q := Rat.num_div_den q
  have hclear_q : (q.den : ℚ) ^ 2 * (C : ℚ) = (q.num : ℚ) ^ 2 := by
    rw [← hq_div] at hq_eq; field_simp [hden_ne] at hq_eq ⊢; linarith
  have hclear_z : (q.den : ℤ) ^ 2 * C = q.num ^ 2 := by
    exact_mod_cast hclear_q
  have hdvd_nat : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
    have hdvd_z : ((q.den ^ 2 : ℕ) : ℤ) ∣ (q.num ^ 2 : ℤ) := ⟨C, by push_cast; exact hclear_z.symm⟩
    have hna : (q.num ^ 2).natAbs = q.num.natAbs ^ 2 := Int.natAbs_pow q.num 2
    rw [← hna]
    exact Int.ofNat_dvd_left.mp hdvd_z
  have hden_eq_one : q.den = 1 := by
    have hsq1 : q.den ^ 2 = 1 :=
      Nat.eq_one_of_dvd_coprimes (q.reduced.pow 2 2) hdvd_nat (dvd_refl _)
    exact Nat.eq_one_of_dvd_one ⟨q.den, by linarith [show q.den * q.den = q.den ^ 2 by ring]⟩
  rw [hden_eq_one] at hclear_z
  push_cast at hclear_z
  exact ⟨q.num, by linarith⟩

/-- **Twisted First-Descent Realization**: Any missing-center antipodal square pair
`C - d = s^2`, `C + d = r^2` (`0 < C`, `d ≠ 0`, `0 < r`, `0 < s`) yields a non-2-torsion point
`P = (C^2, C^2 * r * s)` on `E_{C * d}` AND an explicit integral dual point
`Q = (C * (r + s)^2, 2 * C^2 * (r + s)^2)` on `E'_{C * d}` mapping via `dualPhi` to `P`. -/
theorem twisted_dualPhi_lift {C d r s : ℤ}
    (hC : 0 < C) (_hd : d ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hm : C - d = s ^ 2) (hp : C + d = r ^ 2) :
    let d_tw : ℚ := (C * d : ℤ)
    let P : ℚ × ℚ := ((C : ℚ) ^ 2, (C : ℚ) ^ 2 * r * s)
    let Q : ℚ × ℚ := ((C : ℚ) * ((r : ℚ) + s) ^ 2, 2 * (C : ℚ) ^ 2 * ((r : ℚ) + s) ^ 2)
    OnCongruentCurveRat d_tw P.1 P.2 ∧ P.2 ≠ 0 ∧
      OnDualCurveRat d_tw Q.1 Q.2 ∧ Q.1 ≠ 0 ∧ Q.2 ≠ 0 ∧
      dualPhi d_tw Q.1 Q.2 = P := by
  intro d_tw P Q
  have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
  have hrsq : (r : ℚ) + s ≠ 0 := by exact_mod_cast (by omega : r + s ≠ 0)
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hsq : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hm_q : (C : ℚ) - d = (s : ℚ) ^ 2 := by exact_mod_cast hm
  have hp_q : (C : ℚ) + d = (r : ℚ) ^ 2 := by exact_mod_cast hp
  have h2C : 2 * (C : ℚ) = (r : ℚ) ^ 2 + (s : ℚ) ^ 2 := by linarith
  have h2d : 2 * (d : ℚ) = (r : ℚ) ^ 2 - (s : ℚ) ^ 2 := by linarith
  have hd_tw : d_tw = (C : ℚ) * d := by dsimp [d_tw]; push_cast; rfl
  have hP_curve : OnCongruentCurveRat d_tw P.1 P.2 := by
    unfold OnCongruentCurveRat; dsimp [P]; rw [hd_tw]
    calc ((C : ℚ) ^ 2 * r * s) ^ 2
        = (C : ℚ) ^ 4 * (s : ℚ) ^ 2 * (r : ℚ) ^ 2 := by ring
      _ = (C : ℚ) ^ 4 * ((C : ℚ) - d) * ((C : ℚ) + d) := by rw [← hm_q, ← hp_q]
      _ = ((C : ℚ) ^ 2) ^ 3 - ((C : ℚ) * d) ^ 2 * (C : ℚ) ^ 2 := by ring
  have hQ_curve : OnDualCurveRat d_tw Q.1 Q.2 := by
    unfold OnDualCurveRat; dsimp [Q]; rw [hd_tw]
    have h4d2 : 4 * ((C : ℚ) * d) ^ 2 = (C : ℚ) ^ 2 * (2 * (d : ℚ)) ^ 2 := by ring
    rw [h4d2, h2d]
    have h4C : 4 * (C : ℚ) = 2 * (2 * (C : ℚ)) := by ring
    calc (2 * (C : ℚ) ^ 2 * ((r : ℚ) + s) ^ 2) ^ 2
        = (C : ℚ) ^ 3 * (4 * (C : ℚ)) * ((r : ℚ) + s) ^ 4 := by ring
      _ = (C : ℚ) ^ 3 * (2 * ((r : ℚ) ^ 2 + (s : ℚ) ^ 2)) * ((r : ℚ) + s) ^ 4 := by
          rw [h4C, h2C]
      _ = ((C : ℚ) * ((r : ℚ) + s) ^ 2) ^ 3 +
            (C : ℚ) ^ 2 * ((r : ℚ) ^ 2 - (s : ℚ) ^ 2) ^ 2 * ((C : ℚ) * ((r : ℚ) + s) ^ 2) := by ring
  have hQ1_ne : Q.1 ≠ 0 := mul_ne_zero hCq (pow_ne_zero 2 hrsq)
  have hQ2_ne : Q.2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hCq)) (pow_ne_zero 2 hrsq)
  have hP2_ne : P.2 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hCq) hrq) hsq
  refine ⟨hP_curve, hP2_ne, hQ_curve, hQ1_ne, hQ2_ne, ?_⟩
  unfold dualPhi MagicSquared.Elliptic.TwoIsogenyDescent.dualPhiX
    MagicSquared.Elliptic.TwoIsogenyDescent.dualPhiY
  dsimp [Q, P]; rw [hd_tw]
  ext
  · dsimp; field_simp [hCq, hrsq]; ring
  · dsimp; field_simp [hCq, hrsq]
    have hdiff : ((r : ℚ) + s) ^ 4 - 4 * (d : ℚ) ^ 2 = 4 * r * s * ((r : ℚ) + s) ^ 2 := by
      have hd4 : 4 * (d : ℚ) ^ 2 = (2 * (d : ℚ)) ^ 2 := by ring
      rw [hd4, h2d]; ring
    calc 2 * (C : ℚ) ^ 2 * ((r : ℚ) + s) ^ 2 *
          (((C : ℚ) * ((r : ℚ) + s) ^ 2) ^ 2 - 4 * ((C : ℚ) * d) ^ 2)
        = 2 * (C : ℚ) ^ 4 * ((r : ℚ) + s) ^ 2 * (((r : ℚ) + s) ^ 4 - 4 * (d : ℚ) ^ 2) := by ring
      _ = 2 * (C : ℚ) ^ 4 * ((r : ℚ) + s) ^ 2 * (4 * r * s * ((r : ℚ) + s) ^ 2) := by rw [hdiff]
      _ = (C : ℚ) ^ 2 * r * s * (8 * ((C : ℚ) * ((r : ℚ) + s) ^ 2) ^ 2) := by ring

/-- **Simultaneous 4-Curve Dual-Isogeny Realization**: Every distinct 8-of-9 missing-center Lucas
grid yields 4 non-2-torsion integral dual points `Q_k = (C * (r_k + s_k)^2, 2 * C^2 * (r_k + s_k)^2)`
on `E'_{C*u}, E'_{C*v}, E'_{C*(u+v)}, E'_{C*(u-v)}` mapping via `dualPhi` to `(C^2, C^2 * r_k * s_k)`. -/
theorem four_twisted_dual_lifts_of_8of9 {C u v : ℤ}
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∃ r₁ s₁ r₂ s₂ r₃ s₃ r₄ s₄ : ℤ,
      0 < r₁ ∧ 0 < s₁ ∧ 0 < r₂ ∧ 0 < s₂ ∧ 0 < r₃ ∧ 0 < s₃ ∧ 0 < r₄ ∧ 0 < s₄ ∧
      (OnDualCurveRat ((C * u : ℤ)) ((C : ℚ) * ((r₁ : ℚ) + s₁) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₁ : ℚ) + s₁) ^ 2) ∧
        dualPhi ((C * u : ℤ)) ((C : ℚ) * ((r₁ : ℚ) + s₁) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₁ : ℚ) + s₁) ^ 2) = ((C : ℚ) ^ 2, (C : ℚ) ^ 2 * r₁ * s₁)) ∧
      (OnDualCurveRat ((C * v : ℤ)) ((C : ℚ) * ((r₂ : ℚ) + s₂) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₂ : ℚ) + s₂) ^ 2) ∧
        dualPhi ((C * v : ℤ)) ((C : ℚ) * ((r₂ : ℚ) + s₂) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₂ : ℚ) + s₂) ^ 2) = ((C : ℚ) ^ 2, (C : ℚ) ^ 2 * r₂ * s₂)) ∧
      (OnDualCurveRat ((C * (u + v) : ℤ)) ((C : ℚ) * ((r₃ : ℚ) + s₃) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₃ : ℚ) + s₃) ^ 2) ∧
        dualPhi ((C * (u + v) : ℤ)) ((C : ℚ) * ((r₃ : ℚ) + s₃) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₃ : ℚ) + s₃) ^ 2) = ((C : ℚ) ^ 2, (C : ℚ) ^ 2 * r₃ * s₃)) ∧
      (OnDualCurveRat ((C * (u - v) : ℤ)) ((C : ℚ) * ((r₄ : ℚ) + s₄) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₄ : ℚ) + s₄) ^ 2) ∧
        dualPhi ((C * (u - v) : ℤ)) ((C : ℚ) * ((r₄ : ℚ) + s₄) ^ 2)
          (2 * (C : ℚ) ^ 2 * ((r₄ : ℚ) + s₄) ^ 2) = ((C : ℚ) ^ 2, (C : ℚ) ^ 2 * r₄ * s₄)) := by
  have hC : 0 < C := center_pos_of_allPerimeterPositiveSquares_lucas hperim
  rcases (lucas_four_steps_distinct C u v hdist).2 with ⟨hu, hv, huv, hmuv⟩
  rcases (allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps C u v).mp hperim with
    ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄, hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
     hc₁, hc₂, hc₃, hc₄, hd₁, hd₂, hsum, hdiff⟩
  have l₁ := twisted_dualPhi_lift hC hu hr₁ hs₁ (by linarith) (by linarith)
  have l₂ := twisted_dualPhi_lift hC hv hr₂ hs₂ (by linarith) (by linarith)
  have l₃ := twisted_dualPhi_lift hC huv hr₃ hs₃ (by linarith) (by linarith)
  have l₄ := twisted_dualPhi_lift hC hmuv hr₄ hs₄ (by linarith) (by linarith)
  exact ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄, hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
    ⟨l₁.2.2.1, l₁.2.2.2.2.2⟩, ⟨l₂.2.2.1, l₂.2.2.2.2.2⟩,
    ⟨l₃.2.2.1, l₃.2.2.2.2.2⟩, ⟨l₄.2.2.1, l₄.2.2.2.2.2⟩⟩

/-- **Exact 2-Isogeny Kummer Separation (`8-of-9` vs `9-of-9`)**: Given a distinct 8-of-9
missing-center grid `lucasSquare C u v` and ANY antipodal pair `C - d = s^2`, `C + d = r^2`
(`d ≠ 0`, `0 < r`, `0 < s`), the dual preimage `Q = (C * (r + s)^2, 2 * C^2 * (r + s)^2)` lifts
further under `phi : E_{C * d} → E'_{C * d}` **iff `IsPosSquare C`, iff `lucasSquare C u v` is a
full 9-of-9 `IsMagicSquareOfSquares`**! -/
theorem kummer_phi_lift_iff_nine_of_nine {C u v d r s : ℤ}
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v))
    (hd : d ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hm : C - d = s ^ 2) (hp : C + d = r ^ 2) :
    let d_tw : ℚ := (C * d : ℤ)
    let Q : ℚ × ℚ := ((C : ℚ) * ((r : ℚ) + s) ^ 2, 2 * (C : ℚ) ^ 2 * ((r : ℚ) + s) ^ 2)
    ((∃ X Y : ℚ, OnCongruentCurveRat d_tw X Y ∧ X ≠ 0 ∧ phi d_tw X Y = Q) ↔ IsPosSquare C) ∧
    (IsPosSquare C ↔ IsMagicSquareOfSquares (lucasSquare C u v)) := by
  intro d_tw Q
  have hC : 0 < C := center_pos_of_allPerimeterPositiveSquares_lucas hperim
  have hd_tw_ne : d_tw ≠ 0 := by
    dsimp [d_tw]; exact_mod_cast mul_ne_zero (by omega : C ≠ 0) hd
  have hrs_ne : (r : ℚ) + s ≠ 0 := by exact_mod_cast (by omega : r + s ≠ 0)
  rcases twisted_dualPhi_lift hC hd hr hs hm hp with ⟨_, _, hQ_curve, hQ1_ne, _, _⟩
  refine ⟨?_, ?_⟩
  · rw [mem_image_phi_iff_sq_abscissa hd_tw_ne hQ_curve hQ1_ne]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨hC, isSquareInt_of_rat_sq ⟨t / ((r : ℚ) + s), ?_⟩⟩
      dsimp [Q] at ht
      field_simp [hrs_ne]; linarith
    · rintro ⟨_, c, rfl⟩
      exact ⟨(c : ℚ) * ((r : ℚ) + s), by dsimp [Q]; push_cast; ring⟩
  · rw [isMagicSquareOfSquares_iff_missingCenter_and_center_sq]
    have hm8 : IsMissingCenterMagic8of9 (lucasSquare C u v) :=
      ⟨⟨3 * C, lucasSquare_isMagicSum C u v⟩, hdist, hperim⟩
    dsimp [lucasSquare]
    exact ⟨fun hc => ⟨hm8, hc⟩, fun h => h.2⟩

/-- Explicit Kummer obstruction on `missingCenter145` (`C = 145`, `d = 24`, `r = 13`, `s = 11`) and
`missingCenter1105` (`C = 1105`, `d = 264`, `r = 37`, `s = 29`): both pass `dualPhi` on `E'_{C*d}`
yet are obstructed at `phi` because `145` and `1105` are non-squares! -/
theorem kummer_obstruction_on_145_and_1105 :
    (OnDualCurveRat (145 * 24) (145 * 24 ^ 2) (2 * 145 ^ 2 * 24 ^ 2) ∧
     dualPhi (145 * 24) (145 * 24 ^ 2) (2 * 145 ^ 2 * 24 ^ 2) = (145 ^ 2, 145 ^ 2 * 13 * 11) ∧
     ¬ ∃ X Y : ℚ, OnCongruentCurveRat (145 * 24) X Y ∧ X ≠ 0 ∧
         phi (145 * 24) X Y = (145 * 24 ^ 2, 2 * 145 ^ 2 * 24 ^ 2)) ∧
    (OnDualCurveRat (1105 * 264) (1105 * 66 ^ 2) (2 * 1105 ^ 2 * 66 ^ 2) ∧
     dualPhi (1105 * 264) (1105 * 66 ^ 2) (2 * 1105 ^ 2 * 66 ^ 2) = (1105 ^ 2, 1105 ^ 2 * 37 * 29) ∧
     ¬ ∃ X Y : ℚ, OnCongruentCurveRat (1105 * 264) X Y ∧ X ≠ 0 ∧
         phi (1105 * 264) X Y = (1105 * 66 ^ 2, 2 * 1105 ^ 2 * 66 ^ 2)) := by
  rcases twisted_dualPhi_lift (C := 145) (d := 24) (r := 13) (s := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨_, _, hQ145, _, _, hd145⟩
  rcases twisted_dualPhi_lift (C := 1105) (d := 264) (r := 37) (s := 29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨_, _, hQ1105, _, _, hd1105⟩
  have hQ145' : OnDualCurveRat (145 * 24) (145 * 24 ^ 2) (2 * 145 ^ 2 * 24 ^ 2) := by
    convert hQ145 using 2 <;> norm_num
  have hd145' : dualPhi (145 * 24) (145 * 24 ^ 2) (2 * 145 ^ 2 * 24 ^ 2) =
      (145 ^ 2, 145 ^ 2 * 13 * 11) := by
    convert hd145 using 2 <;> norm_num
  have hQ1105' : OnDualCurveRat (1105 * 264) (1105 * 66 ^ 2) (2 * 1105 ^ 2 * 66 ^ 2) := by
    convert hQ1105 using 2 <;> norm_num
  have hd1105' : dualPhi (1105 * 264) (1105 * 66 ^ 2) (2 * 1105 ^ 2 * 66 ^ 2) =
      (1105 ^ 2, 1105 ^ 2 * 37 * 29) := by
    convert hd1105 using 2 <;> norm_num
  refine ⟨⟨hQ145', hd145', ?_⟩, ⟨hQ1105', hd1105', ?_⟩⟩
  · intro hex
    rw [mem_image_phi_iff_sq_abscissa (by norm_num) hQ145' (by norm_num)] at hex
    rcases hex with ⟨t, ht⟩
    have hnot : ¬ IsSquareInt 145 := by simpa [missingCenter145] using missingCenter145_spec.2.2.2.2.1
    exact hnot (isSquareInt_of_rat_sq ⟨t / 24, by push_cast; field_simp; linarith⟩)
  · intro hex
    rw [mem_image_phi_iff_sq_abscissa (by norm_num) hQ1105' (by norm_num)] at hex
    rcases hex with ⟨t, ht⟩
    have hnot : ¬ IsSquareInt 1105 := by simpa [missingCenter1105] using missingCenter1105_center_not_square
    exact hnot (isSquareInt_of_rat_sq ⟨t / 66, by push_cast; field_simp; linarith⟩)

end MagicSquared.Geometry.MissingCenterCongruentBridge
