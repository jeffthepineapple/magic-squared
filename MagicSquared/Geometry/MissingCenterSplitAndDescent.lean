import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.AffineInvariance
import MagicSquared.Geometry.MissingCenterEightSquares
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.QuadraticResidueObstruction8of9
import MagicSquared.Elliptic.SquareAndDoubleSquareTwists
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Missing-Center Ramification, `k^2` Primitive Descent, Split-Prime Center Law & Rank-0 Step Contrast

Bridging `MagicSquared.Geometry.MissingCenterEightSquares`,
`MagicSquared.Modular.QuadraticResidueObstruction8of9`, and
`MagicSquared.Elliptic.SquareAndDoubleSquareTwists`, this file establishes five core theorems on
8-of-9 missing-center perimeter-square magic grids (`AllPerimeterPositiveSquares`):

1. **Unconditional `v_p(C) ≠ 1` Ramification Law (`missing_center_ramification_law`)**:
   For every prime `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 31}` and any `(C, u, v)` with
   `AllPerimeterPositiveSquares (lucasSquare C u v)`, `(p : ℤ) ∣ C → (p : ℤ) ^ 2 ∣ C`. In
   particular, none of the split primes `5, 13, 17` can divide `C` to exact exponent `1`, ruling out
   `C = 65`, `C = 145`, and `C = 1105` even without `AllDistinct`.
2. **Exact `k^2` Primitive Scaling Descent (`exists_primitive_lucas_scale_of_8of9`)**:
   Every `(C, u, v)` satisfying `AllPerimeterPositiveSquares (lucasSquare C u v)` factors as
   `(C, u, v) = k ^ 2 • (C₀, u₀, v₀)` (`0 < k`) with `Int.gcd C₀ (Int.gcd u₀ v₀) = 1`, preserving
   `AllPerimeterPositiveSquares`, `AllDistinct`, and `IsSquareInt C ↔ IsSquareInt C₀`.
3. **Split-Prime Center Factorization Law (`primitive_missing_center_primes_one_mod_four`)**:
   Even when `C` is not a square, every prime `p` dividing a primitive missing-center `C` satisfies
   `p % 4 = 1`.
4. **Unconditional Lower Bound `9793 ≤ S.a11` (`unconditional_missing_center_8of9_ge_9793`)**:
   Combining `2^13 * 3^5 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 31 = 2,294,522,661,150,720 ∣ step_prod`
   on primitives with `4 * step_prod < C₀ ^ 4`, `C₀ % 24 = 1`, and `k^2` descent proves
   `9793 ≤ S.a11` and `29379 ≤ M` for EVERY distinct 8-of-9 perimeter-square magic square.
5. **Non-Congruent Rank-0 Step Decoupling (`nonSquare_center_realizes_rank_zero_steps`)**:
   While `IsMagicSquareOfSquares` forbids every square step `d = k^2` and double-square step
   `d = 2 * k^2` (`E_{k^2}(ℚ)` and `E_{2*k^2}(ℚ)` have rank `0`), non-square centers realize both
   infinite families (`C = 4 * m^4 + 1, d = (2*m)^2` and `C = m^4 + 1, d = 2 * m^2`) as well as
   `u - v = 576 = 24^2` inside the primitive 6-of-9 magic square `missingCenter1105`.
-/

namespace MagicSquared.Geometry.MissingCenterSplitAndDescent

open MagicSquared.Geometry.MissingCenterEightSquares
open MagicSquared.Modular.QuadraticResidueObstruction8of9
  (allPerimeterSquaresMod_of_allPerimeterPositiveSquares
   allPerimeterSquaresMod_eight
   primitive_perimeter_mod24
   not_dvd_center_of_primitive_8of9
   not_distinct_mod_and_dvd_step_prod_8of9)
open MagicSquared.Elliptic.SquareAndDoubleSquareTwists
  (int_square_twist_no_non_two_torsion_rat
   int_double_square_twist_no_non_two_torsion_rat)

/-- Definitional bridge between the Geometry and Modular `AllPerimeterPositiveSquares` predicates. -/
theorem allPerimeterPositiveSquares_eq_modular (S : Square3x3) :
    AllPerimeterPositiveSquares S =
      MagicSquared.Modular.QuadraticResidueObstruction8of9.AllPerimeterPositiveSquares S := rfl

/-! ## 1. Prime-Square Antipodal Lifting and the `v_p(C) ≠ 1` Ramification Law -/

/-- If an odd prime `p` divides both `C` and `d` on an antipodal pair of positive squares
`C - d = s^2`, `C + d = r^2`, then `p^2` divides both `C` and `d`. -/
theorem prime_sq_dvd_antipodal_of_prime_dvd {p : ℕ} (hp : Nat.Prime p) (hp_ne_two : p ≠ 2)
    {C d : ℤ} (hminus : IsPosSquare (C - d)) (hplus : IsPosSquare (C + d))
    (hC : (p : ℤ) ∣ C) (hd : (p : ℤ) ∣ d) :
    ((p : ℤ) ^ 2) ∣ C ∧ ((p : ℤ) ^ 2) ∣ d := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hminus.2 with ⟨s, hs⟩
  rcases hplus.2 with ⟨r, hr⟩
  have hps : (p : ℤ) ∣ s := hpZ.dvd_of_dvd_pow (hs ▸ dvd_sub hC hd)
  have hpr : (p : ℤ) ∣ r := hpZ.dvd_of_dvd_pow (hr ▸ dvd_add hC hd)
  have hp2_minus : ((p : ℤ) ^ 2) ∣ C - d := hs.symm ▸ pow_dvd_pow_of_dvd hps 2
  have hp2_plus : ((p : ℤ) ^ 2) ∣ C + d := hr.symm ▸ pow_dvd_pow_of_dvd hpr 2
  have hp2_twoC : ((p : ℤ) ^ 2) ∣ 2 * C := by
    have hsum : (C - d) + (C + d) = 2 * C := by ring
    exact hsum ▸ dvd_add hp2_minus hp2_plus
  have hp2_twod : ((p : ℤ) ^ 2) ∣ 2 * d := by
    have hdiff : (C + d) - (C - d) = 2 * d := by ring
    exact hdiff ▸ dvd_sub hp2_plus hp2_minus
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_two
  set m : ℤ := ((p / 2 : ℕ) : ℤ)
  have hpm : (p : ℤ) = 2 * m + 1 := by omega
  have hbez : (p : ℤ) ^ 2 - 2 * (2 * m ^ 2 + 2 * m) = 1 := by rw [hpm]; ring
  rcases hp2_twoC with ⟨kC, hkC⟩
  rcases hp2_twod with ⟨kd, hkd⟩
  refine ⟨⟨C - (2 * m ^ 2 + 2 * m) * kC, ?_⟩, ⟨d - (2 * m ^ 2 + 2 * m) * kd, ?_⟩⟩
  · calc C = C * ((p : ℤ) ^ 2 - 2 * (2 * m ^ 2 + 2 * m)) := by rw [hbez]; ring
      _ = (p : ℤ) ^ 2 * C - (2 * m ^ 2 + 2 * m) * (2 * C) := by ring
      _ = (p : ℤ) ^ 2 * (C - (2 * m ^ 2 + 2 * m) * kC) := by rw [hkC]; ring
  · calc d = d * ((p : ℤ) ^ 2 - 2 * (2 * m ^ 2 + 2 * m)) := by rw [hbez]; ring
      _ = (p : ℤ) ^ 2 * d - (2 * m ^ 2 + 2 * m) * (2 * d) := by ring
      _ = (p : ℤ) ^ 2 * (d - (2 * m ^ 2 + 2 * m) * kd) := by rw [hkd]; ring

/-- **Unconditional `v_p(C) ≠ 1` Ramification Law (`p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 31}`)**:
whenever `AllPerimeterPositiveSquares (lucasSquare C u v)` holds (even without `AllDistinct` or
primitivity!), if `p ∣ C` then `p^2 ∣ C`. -/
theorem missing_center_ramification_law {p : ℕ}
    (hp_mem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 31] : List ℕ))
    {C u v : ℤ} (hperim : AllPerimeterPositiveSquares (lucasSquare C u v))
    (hC : (p : ℤ) ∣ C) : ((p : ℤ) ^ 2) ∣ C := by
  have hp_info : Nat.Prime p ∧ p ≠ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hprod : (p : ℤ) ∣ u * v * (u + v) * (u - v) :=
    (not_distinct_mod_and_dvd_step_prod_8of9 hp_mem hperim).2.2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_info.1
  rcases hperim with ⟨h00, h01, h02, h10, h12, h20, h21, h22⟩
  rcases hpZ.dvd_or_dvd hprod with h123 | hsub
  · rcases hpZ.dvd_or_dvd h123 with h12 | hadd
    · rcases hpZ.dvd_or_dvd h12 with hu | hv
      · exact (prime_sq_dvd_antipodal_of_prime_dvd hp_info.1 hp_info.2 h00 h22 hC hu).1
      · exact (prime_sq_dvd_antipodal_of_prime_dvd hp_info.1 hp_info.2 h02 h20 hC hv).1
    · have hm : IsPosSquare (C - (u + v)) := by
        have : C - (u + v) = (lucasSquare C u v).a21 := by dsimp [lucasSquare]; ring
        rwa [this]
      have hp_pos : IsPosSquare (C + (u + v)) := by
        have : C + (u + v) = (lucasSquare C u v).a01 := by dsimp [lucasSquare]; ring
        rwa [this]
      exact (prime_sq_dvd_antipodal_of_prime_dvd hp_info.1 hp_info.2 hm hp_pos hC hadd).1
  · have hm : IsPosSquare (C - (u - v)) := by
      have : C - (u - v) = (lucasSquare C u v).a12 := by dsimp [lucasSquare]; ring
      rwa [this]
    have hp_pos : IsPosSquare (C + (u - v)) := by
      have : C + (u - v) = (lucasSquare C u v).a10 := by dsimp [lucasSquare]; ring
      rwa [this]
    exact (prime_sq_dvd_antipodal_of_prime_dvd hp_info.1 hp_info.2 hm hp_pos hC hsub).1

/-- None of the three smallest split primes `5, 13, 17` can divide `C` to exact exponent `1` in
any 8-of-9 perimeter-square Lucas grid. -/
theorem split_primes_5_13_17_ramified {C u v : ℤ}
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ((5 : ℤ) ∣ C → (25 : ℤ) ∣ C) ∧
    ((13 : ℤ) ∣ C → (169 : ℤ) ∣ C) ∧
    ((17 : ℤ) ∣ C → (289 : ℤ) ∣ C) :=
  ⟨fun h => by simpa using missing_center_ramification_law (p := 5) (by simp) hperim h,
   fun h => by simpa using missing_center_ramification_law (p := 13) (by simp) hperim h,
   fun h => by simpa using missing_center_ramification_law (p := 17) (by simp) hperim h⟩

/-- Immediate algebraic impossibility of 8-of-9 perimeter squares at `C ∈ {65, 145, 1105}` (even
allowing repeated entries!). -/
theorem no_perimeter_eight_squares_65_145_1105 :
    (¬ ∃ u v : ℤ, AllPerimeterPositiveSquares (lucasSquare 65 u v)) ∧
    (¬ ∃ u v : ℤ, AllPerimeterPositiveSquares (lucasSquare 145 u v)) ∧
    (¬ ∃ u v : ℤ, AllPerimeterPositiveSquares (lucasSquare 1105 u v)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨u, v, h⟩
  · have h25 := (split_primes_5_13_17_ramified h).1 (by norm_num)
    norm_num at h25
  · have h25 := (split_primes_5_13_17_ramified h).1 (by norm_num)
    norm_num at h25
  · have h25 := (split_primes_5_13_17_ramified h).1 (by norm_num)
    norm_num at h25

/-! ## 2. Exact `k^2` Primitive Scaling Descent on `AllPerimeterPositiveSquares` -/

private theorem isPosSquare_div_prime_sq {p : ℕ} (hp : Nat.Prime p) {x : ℤ}
    (h : IsPosSquare ((p : ℤ) ^ 2 * x)) : IsPosSquare x := by
  have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by nlinarith
  rcases h with ⟨hx_pos, r, hr⟩
  have hx0 : 0 < x := by nlinarith
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_r2 : (p : ℤ) ∣ r ^ 2 := ⟨(p : ℤ) * x, by rw [← hr]; ring⟩
  have hpr : (p : ℤ) ∣ r := hpZ.dvd_of_dvd_pow hdvd_r2
  rcases hpr with ⟨s, rfl⟩
  exact ⟨hx0, s, mul_left_cancel₀ (ne_of_gt hp_pos) (hr.trans (by ring))⟩

private theorem isSquareInt_prime_sq_iff {p : ℕ} (hp : Nat.Prime p) (x : ℤ) :
    IsSquareInt ((p : ℤ) ^ 2 * x) ↔ IsSquareInt x := by
  have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by nlinarith
  constructor
  · rintro ⟨r, hr⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_r2 : (p : ℤ) ∣ r ^ 2 := ⟨(p : ℤ) * x, by rw [← hr]; ring⟩
    rcases hpZ.dvd_of_dvd_pow hdvd_r2 with ⟨s, rfl⟩
    exact ⟨s, mul_left_cancel₀ (ne_of_gt hp_pos) (hr.trans (by ring))⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(p : ℤ) * s, by ring⟩

private theorem four_dvd_of_zmod8_zero_or_four' {x : ℤ}
    (h : (x : ZMod 8) = 0 ∨ (x : ZMod 8) = 4) : ((2 : ℤ) ^ 2) ∣ x := by
  rcases h with h0 | h4
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd x 8).mp h0 with ⟨k, rfl⟩
    exact ⟨2 * k, by ring⟩
  · have hsub : ((x - 4 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h4]; ring
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 4) 8).mp hsub with ⟨k, hk⟩
    exact ⟨2 * k + 1, by omega⟩

/-- Any prime `p` dividing `C`, `u`, and `v` on `AllPerimeterPositiveSquares (lucasSquare C u v)`
divides all three by `p^2`, producing a smaller perimeter-square Lucas triple. -/
theorem prime_common_divisor_lifts_to_sq_8of9 {p : ℕ} (hp : Nat.Prime p) {C u v : ℤ}
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v))
    (hC : (p : ℤ) ∣ C) (hu : (p : ℤ) ∣ u) (hv : (p : ℤ) ∣ v) :
    ∃ C' u' v' : ℤ,
      C = (p : ℤ) ^ 2 * C' ∧ u = (p : ℤ) ^ 2 * u' ∧ v = (p : ℤ) ^ 2 * v' ∧
      AllPerimeterPositiveSquares (lucasSquare C' u' v') := by
  have hp2_all : ((p : ℤ) ^ 2) ∣ C ∧ ((p : ℤ) ^ 2) ∣ u ∧ ((p : ℤ) ^ 2) ∣ v := by
    by_cases hp2 : p = 2
    · subst hp2
      rcases allPerimeterSquaresMod_eight
          (allPerimeterSquaresMod_of_allPerimeterPositiveSquares 8 hperim) with
        ⟨hC1, _, _⟩ | ⟨hC4, hu4, hv4⟩
      · exfalso
        have hsub : ((C - 1 : ℤ) : ZMod 8) = 0 := by push_cast; rw [hC1, sub_self]
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (C - 1) 8).mp hsub with ⟨m, hm⟩
        rcases hC with ⟨k, hk⟩
        omega
      · exact ⟨four_dvd_of_zmod8_zero_or_four' hC4,
               four_dvd_of_zmod8_zero_or_four' hu4,
               four_dvd_of_zmod8_zero_or_four' hv4⟩
    · rcases hperim with ⟨h00, _, h02, _, _, h20, _, h22⟩
      exact ⟨(prime_sq_dvd_antipodal_of_prime_dvd hp hp2 h00 h22 hC hu).1,
             (prime_sq_dvd_antipodal_of_prime_dvd hp hp2 h00 h22 hC hu).2,
             (prime_sq_dvd_antipodal_of_prime_dvd hp hp2 h02 h20 hC hv).2⟩
  rcases hp2_all with ⟨⟨C', rfl⟩, ⟨u', rfl⟩, ⟨v', rfl⟩⟩
  refine ⟨C', u', v', rfl, rfl, rfl, ?_⟩
  rcases hperim with ⟨h00, h01, h02, h10, h12, h20, h21, h22⟩
  dsimp [lucasSquare] at h00 h01 h02 h10 h12 h20 h21 h22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [lucasSquare] <;>
    apply isPosSquare_div_prime_sq hp
  · convert h00 using 1; ring
  · convert h01 using 1; ring
  · convert h02 using 1; ring
  · convert h10 using 1; ring
  · convert h12 using 1; ring
  · convert h20 using 1; ring
  · convert h21 using 1; ring
  · convert h22 using 1; ring

private theorem descent_aux :
    ∀ (n : ℕ) (C u v : ℤ), C.natAbs ≤ n →
      AllPerimeterPositiveSquares (lucasSquare C u v) →
      ∃ (k : ℕ) (C₀ u₀ v₀ : ℤ),
        0 < k ∧
        Int.gcd C₀ (Int.gcd u₀ v₀) = 1 ∧
        C = (k : ℤ) ^ 2 * C₀ ∧ u = (k : ℤ) ^ 2 * u₀ ∧ v = (k : ℤ) ^ 2 * v₀ ∧
        AllPerimeterPositiveSquares (lucasSquare C₀ u₀ v₀) ∧
        (IsSquareInt C ↔ IsSquareInt C₀)
  | 0, C, u, v, hn, hperim => by
      have hC_pos : 0 < C := center_pos_of_allPerimeterPositiveSquares_lucas hperim
      omega
  | n + 1, C, u, v, hn, hperim => by
      by_cases hgcd : Int.gcd C (Int.gcd u v) = 1
      · exact ⟨1, C, u, v, by omega, hgcd, by ring, by ring, by ring, hperim, Iff.rfl⟩
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgcd
        unfold Int.gcd at hpd
        simp only [Int.natAbs_ofNat, Nat.dvd_gcd_iff] at hpd
        rcases hpd with ⟨hdC_nat, hdu_nat, hdv_nat⟩
        have hdC : (p : ℤ) ∣ C := Int.ofNat_dvd_left.mpr hdC_nat
        have hdu : (p : ℤ) ∣ u := Int.ofNat_dvd_left.mpr hdu_nat
        have hdv : (p : ℤ) ∣ v := Int.ofNat_dvd_left.mpr hdv_nat
        obtain ⟨C', u', v', rfl, rfl, rfl, hperim'⟩ :=
          prime_common_divisor_lifts_to_sq_8of9 hp hperim hdC hdu hdv
        have hC'_pos : 0 < C' := center_pos_of_allPerimeterPositiveSquares_lucas hperim'
        have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        have hp2_ge4 : 4 ≤ (p : ℤ) ^ 2 := by nlinarith
        have h4 : 4 * C' ≤ (p : ℤ) ^ 2 * C' :=
          mul_le_mul_of_nonneg_right hp2_ge4 (le_of_lt hC'_pos)
        have hn' : C'.natAbs ≤ n := by omega
        obtain ⟨k', C₀, u₀, v₀, hk', hprim₀, rfl, rfl, rfl, hperim₀, hsq'⟩ :=
          descent_aux n C' u' v' hn' hperim'
        refine ⟨p * k', C₀, u₀, v₀, Nat.mul_pos hp.pos hk', hprim₀, ?_, ?_, ?_, hperim₀, ?_⟩
        · push_cast; ring
        · push_cast; ring
        · push_cast; ring
        · exact (isSquareInt_prime_sq_iff hp _).trans hsq'

/-- **Exact `k^2` Primitive Scaling Descent**: every perimeter-square Lucas triple `(C, u, v)`
factors uniquely up to sign as `k ^ 2 • (C₀, u₀, v₀)` (`0 < k`) with `Int.gcd C₀ (Int.gcd u₀ v₀) = 1`,
preserving `AllPerimeterPositiveSquares`, `AllDistinct`, and squareness of the center. -/
theorem exists_primitive_lucas_scale_of_8of9 {C u v : ℤ}
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∃ (k : ℕ) (C₀ u₀ v₀ : ℤ),
      0 < k ∧
      Int.gcd C₀ (Int.gcd u₀ v₀) = 1 ∧
      C = (k : ℤ) ^ 2 * C₀ ∧ u = (k : ℤ) ^ 2 * u₀ ∧ v = (k : ℤ) ^ 2 * v₀ ∧
      lucasSquare C u v = (lucasSquare C₀ u₀ v₀).scale ((k : ℤ) ^ 2) ∧
      AllPerimeterPositiveSquares (lucasSquare C₀ u₀ v₀) ∧
      (AllDistinct (lucasSquare C u v) ↔ AllDistinct (lucasSquare C₀ u₀ v₀)) ∧
      (IsSquareInt C ↔ IsSquareInt C₀) := by
  obtain ⟨k, C₀, u₀, v₀, hk, hprim, hC, hu, hv, hperim₀, hsq⟩ :=
    descent_aux C.natAbs C u v le_rfl hperim
  have hk2_ne : ((k : ℤ) ^ 2) ≠ 0 := by
    have hk_int : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hscale : lucasSquare C u v = (lucasSquare C₀ u₀ v₀).scale ((k : ℤ) ^ 2) := by
    rw [scale_lucasSquare, ← hC, ← hu, ← hv]
  refine ⟨k, C₀, u₀, v₀, hk, hprim, hC, hu, hv, hscale, hperim₀, ?_, hsq⟩
  rw [hscale, allDistinct_scale_iff hk2_ne]

/-! ## 3. Split-Prime Factorization Law for Primitive Missing-Center 8-of-9 Grids -/

/-- **Split-Prime Center Law (`p % 4 = 1`)**: in any primitive 8-of-9 perimeter-square Lucas grid
(`Int.gcd C (Int.gcd u v) = 1`), every prime `p` dividing `C` satisfies `p % 4 = 1` — even when `C`
is NOT a square! -/
theorem primitive_missing_center_primes_one_mod_four {C u v : ℤ}
    (hprim : Int.gcd C (Int.gcd u v) = 1)
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v))
    (p : ℕ) (hp : Nat.Prime p) (hC : (p : ℤ) ∣ C) : p % 4 = 1 := by
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    exact not_dvd_center_of_primitive_8of9 (p := 2) (by simp) hprim hperim hC
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_two
  by_contra hnot1
  have hp3 : p % 4 = 3 := by omega
  rcases (allPerimeterPositiveSquares_lucas_iff_four_center_two_squares C u v).mp hperim with
    ⟨p₁, q₁, p₂, q₂, _, _, _, _, _, _, _, _, _, _, _, _, hc₁, hc₂, _, _, hu, hv, _, _⟩
  have hp1 : (p : ℤ) ∣ p₁ :=
    (sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 p₁ q₁ (hc₁.symm ▸ hC)).1
  have hp2 : (p : ℤ) ∣ p₂ :=
    (sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 p₂ q₂ (hc₂.symm ▸ hC)).1
  have hu_dvd : (p : ℤ) ∣ u := by
    rcases hp1 with ⟨a, rfl⟩
    exact ⟨2 * a * q₁, by linarith⟩
  have hv_dvd : (p : ℤ) ∣ v := by
    rcases hp2 with ⟨b, rfl⟩
    exact ⟨2 * b * q₂, by linarith⟩
  have hdvd_gcd : p ∣ Int.gcd C (Int.gcd u v) := by
    unfold Int.gcd
    simpa [Int.natAbs_ofNat] using
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hC)
        (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hu_dvd) (Int.ofNat_dvd_left.mp hv_dvd))
  rw [hprim] at hdvd_gcd
  exact hp.not_dvd_one hdvd_gcd

/-! ## 4. Step-Product Divisor `2,294,522,661,150,720` and Unconditional Bound `9793 ≤ S.a11` -/

private theorem six_dvd_step_form (a b : ℤ) :
    (6 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  have h2 : (2 : ℤ) ∣ a * b * (a + b) * (a - b) := by
    have hadiv : 2 * (a / 2) + a % 2 = a := Int.ediv_add_emod a 2
    have hbdiv : 2 * (b / 2) + b % 2 = b := Int.ediv_add_emod b 2
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨a / 2, by omega⟩ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨a / 2, by omega⟩ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨b / 2, by omega⟩ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨a / 2 + b / 2 + 1, by omega⟩ _) _
  have h3 : (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
    have hadiv : 3 * (a / 3) + a % 3 = a := Int.ediv_add_emod a 3
    have hbdiv : 3 * (b / 3) + b % 3 = b := Int.ediv_add_emod b 3
    have ha0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
    have ha3 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 3 := Int.emod_nonneg b (by norm_num)
    have hb3 : b % 3 < 3 := Int.emod_lt_of_pos b (by norm_num)
    have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha_cases with ha | ha | ha
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨a / 3, by omega⟩ _) _) _
    · rcases hb_cases with hb | hb | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨b / 3, by omega⟩ _) _) _
      · exact dvd_mul_of_dvd_right ⟨a / 3 - b / 3, by omega⟩ _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨a / 3 + b / 3 + 1, by omega⟩ _) _
    · rcases hb_cases with hb | hb | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨b / 3, by omega⟩ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨a / 3 + b / 3 + 1, by omega⟩ _) _
      · exact dvd_mul_of_dvd_right ⟨a / 3 - b / 3, by omega⟩ _
  rcases h2 with ⟨k2, hk2⟩
  rcases h3 with ⟨k3, hk3⟩
  exact ⟨k2 - k3, by omega⟩

private theorem dvd_mul_of_bezout {m n P x y : ℤ} (hbez : x * m + y * n = 1)
    (hm : m ∣ P) (hn : n ∣ P) : (m * n) ∣ P := by
  rcases hm with ⟨km, hkm⟩
  rcases hn with ⟨kn, hkn⟩
  refine ⟨x * kn + y * km, ?_⟩
  calc P = P * (x * m + y * n) := by rw [hbez]; ring
    _ = x * m * P + y * n * P := by ring
    _ = x * m * (n * kn) + y * n * (m * km) := by rw [← hkn, ← hkm]
    _ = (m * n) * (x * kn + y * km) := by ring

/-- **Master Primitive 8-of-9 Step-Product Divisor**: on any primitive `(C, u, v)` satisfying
`AllPerimeterPositiveSquares (lucasSquare C u v)` (even without `AllDistinct`!),
`2,294,522,661,150,720 = 2^13 * 3^5 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 31` divides
`u * v * (u + v) * (u - v)`. -/
theorem primitive_step_prod_dvd_8of9 {C u v : ℤ}
    (hprim : Int.gcd C (Int.gcd u v) = 1)
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    (2294522661150720 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  set P : ℤ := u * v * (u + v) * (u - v)
  rcases primitive_perimeter_mod24 hprim hperim with ⟨_, ⟨a, hu_eq⟩, ⟨b, hv_eq⟩, _, _⟩
  have h1990656 : (1990656 : ℤ) ∣ P := by
    rcases six_dvd_step_form a b with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp [P]
    rw [hu_eq, hv_eq]
    calc (24 * a) * (24 * b) * (24 * a + 24 * b) * (24 * a - 24 * b)
        = 331776 * (a * b * (a + b) * (a - b)) := by ring
      _ = 331776 * (6 * k) := by rw [hk]
      _ = 1990656 * k := by ring
  have d5 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 5) (by simp) hperim).2.2
  have d7 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 7) (by simp) hperim).2.2
  have d11 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 11) (by simp) hperim).2.2
  have d13 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 13) (by simp) hperim).2.2
  have d17 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 17) (by simp) hperim).2.2
  have d19 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 19) (by simp) hperim).2.2
  have d23 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 23) (by simp) hperim).2.2
  have d31 := (not_distinct_mod_and_dvd_step_prod_8of9 (p := 31) (by simp) hperim).2.2
  have m1 : (9953280 : ℤ) ∣ P :=
    dvd_mul_of_bezout (m := 1990656) (n := 5) (x := 1) (y := -398131) (by norm_num) h1990656 d5
  have m2 : (69672960 : ℤ) ∣ P :=
    dvd_mul_of_bezout (m := 9953280) (n := 7) (x := 1) (y := -1421897) (by norm_num) m1 d7
  have m3 : (766402560 : ℤ) ∣ P :=
    dvd_mul_of_bezout (m := 69672960) (n := 11) (x := 9) (y := -57005149) (by norm_num) m2 d11
  have m4 : (9963233280 : ℤ) ∣ P :=
    dvd_mul_of_bezout (m := 766402560) (n := 13) (x := 1) (y := -58954043) (by norm_num) m3 d13
  have m5 : (169374965760 : ℤ) ∣ P :=
    dvd_mul_of_bezout (m := 9963233280) (n := 17) (x := 8) (y := -4688580367) (by norm_num) m4 d17
  have m6 : (3218124349440 : ℤ) ∣ P :=
    dvd_mul_of_bezout (m := 169374965760) (n := 19) (x := 10) (y := -89144718821) (by norm_num) m5 d19
  have m7 : (74016860037120 : ℤ) ∣ P :=
    dvd_mul_of_bezout (m := 3218124349440) (n := 23) (x := 20) (y := -2798368999513) (by norm_num) m6 d23
  exact dvd_mul_of_bezout (m := 74016860037120) (n := 31) (x := 24) (y := -57303375512609)
    (by norm_num) m7 d31

private theorem normalize_8of9 {C u v : ℤ}
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∃ u' v' : ℤ, 0 < v' ∧ v' < u' ∧
      Int.gcd C (Int.gcd u' v') = Int.gcd C (Int.gcd u v) ∧
      AllDistinct (lucasSquare C u' v') ∧
      AllPerimeterPositiveSquares (lucasSquare C u' v') := by
  have step1 : ∃ u1 : ℤ, 0 < u1 ∧
      Int.gcd C (Int.gcd u1 v) = Int.gcd C (Int.gcd u v) ∧
      AllDistinct (lucasSquare C u1 v) ∧
      AllPerimeterPositiveSquares (lucasSquare C u1 v) := by
    have hu0 : u ≠ 0 := ((distinct_lucas_iff C u v).mp hdist).1
    by_cases hu : 0 < u
    · exact ⟨u, hu, rfl, hdist, hperim⟩
    · refine ⟨-u, by omega, by simp [Int.gcd], ?_, ?_⟩
      · rw [← negate_u_lucasSquare]
        exact (reflectH_toList_perm _).nodup_iff.mpr
          ((transpose_toList_perm _).nodup_iff.mpr ((reflectH_toList_perm _).nodup_iff.mpr hdist))
      · rw [← negate_u_lucasSquare, reflectH_preserves_perimeterSquares,
          transpose_preserves_perimeterSquares, reflectH_preserves_perimeterSquares]
        exact hperim
  rcases step1 with ⟨u1, hu1, hgcd1, hdist1, hperim1⟩
  have step2 : ∃ v1 : ℤ, 0 < v1 ∧
      Int.gcd C (Int.gcd u1 v1) = Int.gcd C (Int.gcd u v) ∧
      AllDistinct (lucasSquare C u1 v1) ∧
      AllPerimeterPositiveSquares (lucasSquare C u1 v1) := by
    have hv0 : v ≠ 0 := ((distinct_lucas_iff C u1 v).mp hdist1).2.1
    by_cases hv : 0 < v
    · exact ⟨v, hv, hgcd1, hdist1, hperim1⟩
    · refine ⟨-v, by omega, by simpa [Int.gcd] using hgcd1, ?_, ?_⟩
      · rw [← transpose_lucasSquare]
        exact (transpose_toList_perm _).nodup_iff.mpr hdist1
      · rw [← transpose_lucasSquare, transpose_preserves_perimeterSquares]
        exact hperim1
  rcases step2 with ⟨v1, hv1, hgcd2, hdist2, hperim2⟩
  have huv1 : u1 ≠ v1 := ((distinct_lucas_iff C u1 v1).mp hdist2).2.2.1
  by_cases hlt : v1 < u1
  · exact ⟨u1, v1, hv1, hlt, hgcd2, hdist2, hperim2⟩
  · refine ⟨v1, u1, hu1, by omega, ?_, ?_, ?_⟩
    · unfold Int.gcd at hgcd2 ⊢
      rwa [Nat.gcd_comm v1.natAbs u1.natAbs]
    · rw [← reflectH_lucasSquare]
      exact (reflectH_toList_perm _).nodup_iff.mpr hdist2
    · rw [← reflectH_lucasSquare, reflectH_preserves_perimeterSquares]
      exact hperim2

private theorem gt_9787_of_pow4 {x : ℤ} (hx : 0 ≤ x) (h : 9178090644602880 < x ^ 4) :
    9787 < x := by
  by_contra hle
  have hle' : x ≤ 9787 := by omega
  have hsq1 : x ^ 2 ≤ 95785369 := by nlinarith
  have hsq_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hsq2 : (x ^ 2) ^ 2 ≤ 9174836914466161 := by nlinarith
  have hx4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  omega

private theorem ge_9793_of_gt_9787_mod24 {x : ℤ} (h1 : 9787 < x) (h2 : x % 24 = 1) :
    9793 ≤ x := by omega

private theorem four_step_prod_lt_pow4 {C₀ u' v' : ℤ}
    (hv' : 0 < v') (hlt' : v' < u') (ha21 : 0 < C₀ - u' - v') :
    4 * (u' * v' * (u' + v') * (u' - v')) < C₀ ^ 4 := by
  have hsum_lt : u' + v' < C₀ := by linarith
  have hsq_lt1 : u' ^ 2 + v' ^ 2 < (u' + v') ^ 2 := by nlinarith
  have hsq_lt2 : (u' + v') ^ 2 < C₀ ^ 2 := by nlinarith
  have hsq_lt : u' ^ 2 + v' ^ 2 < C₀ ^ 2 := lt_trans hsq_lt1 hsq_lt2
  have h4P_le : 4 * (u' * v' * (u' + v') * (u' - v')) ≤ (u' ^ 2 + v' ^ 2) ^ 2 := by
    have hnonneg : 0 ≤ (2 * u' * v' - (u' ^ 2 - v' ^ 2)) ^ 2 := sq_nonneg _
    have hid : (u' ^ 2 + v' ^ 2) ^ 2 - 4 * (u' * v' * (u' + v') * (u' - v')) =
        (2 * u' * v' - (u' ^ 2 - v' ^ 2)) ^ 2 := by ring
    linarith
  have hpos_sum : 0 ≤ u' ^ 2 + v' ^ 2 := by nlinarith
  have hC0_sq_pos : 0 ≤ C₀ ^ 2 := sq_nonneg C₀
  have hpow4 : (u' ^ 2 + v' ^ 2) ^ 2 < (C₀ ^ 2) ^ 2 := by nlinarith
  have hc4 : (C₀ ^ 2) ^ 2 = C₀ ^ 4 := by ring
  linarith

/-- **Unconditional Algebraic Bound `9793 ≤ S.a11` and `29379 ≤ M`**: EVERY `3×3` magic square `S`
of 9 distinct entries whose 8 perimeter entries are positive perfect squares satisfies
`9793 ≤ S.a11` and `29379 ≤ M` (without assuming primitivity or `IsPosSquare S.a11`). -/
theorem unconditional_missing_center_8of9_ge_9793 (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hdist : AllDistinct S) (hperim : AllPerimeterPositiveSquares S) :
    9793 ≤ S.a11 ∧ 29379 ≤ M := by
  rcases (isMagic_iff_lucas S M).mp hM with ⟨hM_eq, hS⟩
  have hdistL : AllDistinct (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := hS ▸ hdist
  have hperimL : AllPerimeterPositiveSquares (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) :=
    hS ▸ hperim
  obtain ⟨k, C₀, u₀, v₀, hk, hprim₀, hC_scale, _, _, _, hperim₀, hdist_iff, _⟩ :=
    exists_primitive_lucas_scale_of_8of9 hperimL
  have hdist₀ : AllDistinct (lucasSquare C₀ u₀ v₀) := hdist_iff.mp hdistL
  obtain ⟨u', v', hv', hlt', hgcd', hdist', hperim'⟩ := normalize_8of9 hdist₀ hperim₀
  have hprim' : Int.gcd C₀ (Int.gcd u' v') = 1 := hgcd'.trans hprim₀
  have hC0_mod24 : C₀ % 24 = 1 := (primitive_perimeter_mod24 hprim' hperim').1
  have hdvd : (2294522661150720 : ℤ) ∣ u' * v' * (u' + v') * (u' - v') :=
    primitive_step_prod_dvd_8of9 hprim' hperim'
  have hP_pos : 0 < u' * v' * (u' + v') * (u' - v') := by
    have h1 : 0 < u' := by linarith
    have h2 : 0 < u' + v' := by linarith
    have h3 : 0 < u' - v' := by linarith
    have h12 : 0 < u' * v' := by nlinarith
    have h123 : 0 < u' * v' * (u' + v') := by nlinarith
    nlinarith
  rcases hdvd with ⟨q, hq⟩
  have hq_ge1 : 1 ≤ q := by nlinarith
  have hP_ge : 2294522661150720 ≤ u' * v' * (u' + v') * (u' - v') := by linarith
  have h4P_lt : 4 * (u' * v' * (u' + v') * (u' - v')) < C₀ ^ 4 :=
    four_step_prod_lt_pow4 hv' hlt' hperim'.2.2.2.2.2.2.1.1
  have hC0_pow4 : (9178090644602880 : ℤ) < C₀ ^ 4 := by linarith
  have hC0_pos : 0 < C₀ := center_pos_of_allPerimeterPositiveSquares_lucas hperim'
  have hC0_ge_9793 : 9793 ≤ C₀ :=
    ge_9793_of_gt_9787_mod24 (gt_9787_of_pow4 (le_of_lt hC0_pos) hC0_pow4) hC0_mod24
  have hk_int : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hC_ge : 9793 ≤ S.a11 := by
    rw [hC_scale]
    nlinarith
  exact ⟨hC_ge, by linarith⟩

/-! ## 5. Rank-0 Elliptic Step Realization at Non-Square Centers -/

private theorem not_isSquareInt_between {n k : ℤ} (hk : 0 ≤ k)
    (hlo : k ^ 2 < n) (hhi : n < (k + 1) ^ 2) : ¬ IsSquareInt n := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt 0 r with hr | hr
  · rcases le_or_gt r k with hle | hgt
    · nlinarith
    · have : k + 1 ≤ r := by omega
      nlinarith
  · rcases le_or_gt (-r) k with hle | hgt
    · nlinarith
    · have : k + 1 ≤ -r := by omega
      nlinarith

/-- **Rank-0 Elliptic Decoupling Theorem**: whereas `SquareAndDoubleSquareTwists` forbids every
square step `d = k^2` and double-square step `d = 2 * k^2` on square-center progressions (`E_{k^2}`
and `E_{2*k^2}` have rank `0` over `ℚ`), non-square centers realize both infinite families of
antipodal positive squares AND realize `d = 576 = 24^2` inside `missingCenter1105`. -/
theorem nonSquare_center_realizes_rank_zero_steps :
    (∀ m : ℤ, 1 ≤ m →
      let C := 4 * m ^ 4 + 1
      let k := 2 * m
      ¬ IsSquareInt C ∧
      IsPosSquare (C - k ^ 2) ∧ IsPosSquare (C + k ^ 2) ∧
      ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - (k : ℚ) ^ 4 * X ∧ Y ≠ 0) ∧
    (∀ m : ℤ, 2 ≤ m →
      let C := m ^ 4 + 1
      ¬ IsSquareInt C ∧
      IsPosSquare (C - 2 * m ^ 2) ∧ IsPosSquare (C + 2 * m ^ 2) ∧
      ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 4 * (m : ℚ) ^ 4 * X ∧ Y ≠ 0) ∧
    (missingCenter1105.a10 - missingCenter1105.a11 = (24 : ℤ) ^ 2 ∧
     missingCenter1105.a11 - missingCenter1105.a12 = (24 : ℤ) ^ 2 ∧
     IsPosSquare missingCenter1105.a10 ∧ IsPosSquare missingCenter1105.a12 ∧
     ¬ IsSquareInt missingCenter1105.a11 ∧
     ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - (24 : ℚ) ^ 4 * X ∧ Y ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    dsimp only
    have hm2 : 1 ≤ m ^ 2 := by nlinarith
    have hlo : (2 * m ^ 2) ^ 2 < 4 * m ^ 4 + 1 := by
      have : (4 * m ^ 4 + 1) - (2 * m ^ 2) ^ 2 = 1 := by ring
      linarith
    have hhi : 4 * m ^ 4 + 1 < (2 * m ^ 2 + 1) ^ 2 := by
      have : (2 * m ^ 2 + 1) ^ 2 - (4 * m ^ 4 + 1) = 4 * m ^ 2 := by ring
      linarith
    have hsub_pos : 0 < 4 * m ^ 4 + 1 - (2 * m) ^ 2 := by
      have h1 : 1 ≤ 2 * m ^ 2 - 1 := by linarith
      have h2 : 1 ≤ (2 * m ^ 2 - 1) ^ 2 := by nlinarith
      have hid : 4 * m ^ 4 + 1 - (2 * m) ^ 2 = (2 * m ^ 2 - 1) ^ 2 := by ring
      linarith
    have hadd_pos : 0 < 4 * m ^ 4 + 1 + (2 * m) ^ 2 := by
      have h1 : 1 ≤ 2 * m ^ 2 + 1 := by linarith
      have h2 : 1 ≤ (2 * m ^ 2 + 1) ^ 2 := by nlinarith
      have hid : 4 * m ^ 4 + 1 + (2 * m) ^ 2 = (2 * m ^ 2 + 1) ^ 2 := by ring
      linarith
    exact ⟨not_isSquareInt_between (k := 2 * m ^ 2) (by linarith) hlo hhi,
      ⟨hsub_pos, 2 * m ^ 2 - 1, by ring⟩,
      ⟨hadd_pos, 2 * m ^ 2 + 1, by ring⟩,
      int_square_twist_no_non_two_torsion_rat (by omega)⟩
  · intro m hm
    dsimp only
    have hm2 : 4 ≤ m ^ 2 := by nlinarith
    have hlo : (m ^ 2) ^ 2 < m ^ 4 + 1 := by
      have : (m ^ 4 + 1) - (m ^ 2) ^ 2 = 1 := by ring
      linarith
    have hhi : m ^ 4 + 1 < (m ^ 2 + 1) ^ 2 := by
      have : (m ^ 2 + 1) ^ 2 - (m ^ 4 + 1) = 2 * m ^ 2 := by ring
      linarith
    have hsub_pos : 0 < m ^ 4 + 1 - 2 * m ^ 2 := by
      have h1 : 3 ≤ m ^ 2 - 1 := by linarith
      have h2 : 9 ≤ (m ^ 2 - 1) ^ 2 := by nlinarith
      have hid : m ^ 4 + 1 - 2 * m ^ 2 = (m ^ 2 - 1) ^ 2 := by ring
      linarith
    have hadd_pos : 0 < m ^ 4 + 1 + 2 * m ^ 2 := by
      have h1 : 5 ≤ m ^ 2 + 1 := by linarith
      have h2 : 25 ≤ (m ^ 2 + 1) ^ 2 := by nlinarith
      have hid : m ^ 4 + 1 + 2 * m ^ 2 = (m ^ 2 + 1) ^ 2 := by ring
      linarith
    exact ⟨not_isSquareInt_between (k := m ^ 2) (by linarith) hlo hhi,
      ⟨hsub_pos, m ^ 2 - 1, by ring⟩,
      ⟨hadd_pos, m ^ 2 + 1, by ring⟩,
      int_double_square_twist_no_non_two_torsion_rat (by omega)⟩
  · rcases missingCenter1105_six_posSquares with ⟨_, _, h10, h12, _, _⟩
    exact ⟨by unfold missingCenter1105; norm_num,
           by unfold missingCenter1105; norm_num,
           h10, h12, missingCenter1105_center_not_square,
           int_square_twist_no_non_two_torsion_rat (by norm_num)⟩

end MagicSquared.Geometry.MissingCenterSplitAndDescent
