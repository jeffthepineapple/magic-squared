import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Determinant
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Determinant Zero Locus, Divisibility, and Bounds on 3×3 Magic Squares

From `MagicSquared.Core.Determinant`, `det3 (lucasSquare C u v) = 9 * C * (v ^ 2 - u ^ 2) =
-9 * C * (u - v) * (u + v)`. This file establishes:

1. **Zero-Locus Classification (`det3 S = 0`)**: For any `IsMagicSum S M`,
   `det3 S = 0 ↔ M = 0 ∨ reflectH S = S ∨ reflectV S = S ↔ S.a11 = 0 ∨ S.a10 = S.a12 ∨ S.a01 = S.a21`,
   and under `AllDistinct S`, `det3 S = 0 ↔ S.a11 = 0` (witnessed by `lucasSquare 0 1 3`).
2. **Non-Singularity & Sign Law on `IsMagicSquareOfSquares`**: Every `IsMagicSquareOfSquares S`
   satisfies `det3 S ≠ 0`, with `det3 < 0` on normalized Lucas parameters (`0 < v < u`) and
   opposite signs across `(S, S.reflectH)`.
3. **Sharp Universal Divisibility (`129600 = 360²`) & Congruences**: Every `IsMagicSquareOfSquares S`
   satisfies `(5184 * S.a11 : ℤ) ∣ det3 S`, `(1728 * M : ℤ) ∣ det3 S`, and `(129600 : ℤ) ∣ det3 S`
   (`129600 = 2⁶ · 3⁴ · 5²`), attained in magnitude on `lucasSquare 25 24 0` (`det3 = -129600`).
4. **Sharp Envelope & Algebraic Magnitude Bounds**: Every `IsMagicSquareOfSquares S` satisfies
   `25920 * S.a11 ≤ |det3 S|`, `16200000 ≤ |det3 S|`, and
   `|det3 S| ≤ 9 * S.a11 * (S.a11 - 1) ^ 2 < 9 * S.a11 ^ 3` (`-M ^ 3 < 3 * det3 S < M ^ 3`).
-/

namespace MagicSquared.Geometry.DeterminantZeroLocus

/-! ## 1. Homogeneity, Intrinsic Formula, and Complete Zero-Locus Classification -/

/-- `det3` is homogeneous of degree `3` under entry-wise scaling. -/
theorem det3_scale (k : ℤ) (S : Square3x3) :
    det3 (S.scale k) = k ^ 3 * det3 S := by
  simp only [det3, Square3x3.scale]; ring

/-- `trace3` is homogeneous of degree `1` under entry-wise scaling. -/
theorem trace3_scale (k : ℤ) (S : Square3x3) :
    trace3 (S.scale k) = k * trace3 S := by
  simp only [trace3, Square3x3.scale]; ring

/-- `|det3|` is invariant under all `D₄` generators (`reflectH`, `reflectV`, `rot90`, `transpose`). -/
theorem abs_det3_symmetries (S : Square3x3) :
    |det3 S.reflectH| = |det3 S| ∧ |det3 S.reflectV| = |det3 S| ∧
    |det3 S.rot90| = |det3 S| ∧ |det3 S.transpose| = |det3 S| := by
  rw [det3_reflectH, det3_reflectV, det3_rot90, det3_transpose, abs_neg]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Closed form of `det3 S` for any `3×3` magic square `S` in terms of its entries. -/
theorem det3_of_isMagicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    det3 S = 9 * S.a11 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2) := by
  have hS := ((isMagic_iff_lucas S M).mp h).2
  conv_lhs => rw [hS]
  rw [det3_lucas]

/-- Factored central-line form of `det3 S` for any `3×3` magic square `S`. -/
theorem det3_of_isMagicSum_factored (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    det3 S = -9 * S.a11 * (S.a10 - S.a11) * (S.a01 - S.a11) := by
  have hS := ((isMagic_iff_lucas S M).mp h).2
  have ha10 : S.a10 - S.a11 = (S.a22 - S.a11) - (S.a20 - S.a11) := by
    have := congrArg Square3x3.a10 hS; dsimp [lucasSquare] at this; linarith
  have ha01 : S.a01 - S.a11 = (S.a22 - S.a11) + (S.a20 - S.a11) := by
    have := congrArg Square3x3.a01 hS; dsimp [lucasSquare] at this; linarith
  rw [det3_of_isMagicSum S M h, ha10, ha01]; ring

/-- Magic-sum form of `det3 S`: `det3 S = 3 * M * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2)`. -/
theorem det3_of_isMagicSum_magicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    det3 S = 3 * M * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2) := by
  rw [det3_of_isMagicSum S M h, magic_sum_eq_three_center S M h]; ring

/-- `lucasSquare C u v` is fixed by horizontal reflection `reflectH` if and only if `u = v`. -/
theorem reflectH_lucas_eq_self_iff (C u v : ℤ) :
    reflectH (lucasSquare C u v) = lucasSquare C u v ↔ u = v := by
  rw [reflectH_lucasSquare]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h22 := congrArg Square3x3.a22 h; dsimp [lucasSquare] at h22; linarith

/-- `lucasSquare C u v` is fixed by vertical reflection `reflectV` if and only if `u = -v`. -/
theorem reflectV_lucas_eq_self_iff (C u v : ℤ) :
    reflectV (lucasSquare C u v) = lucasSquare C u v ↔ u = -v := by
  rw [reflectV_lucasSquare]
  refine ⟨fun h => ?_, ?_⟩
  · have h22 := congrArg Square3x3.a22 h; dsimp [lucasSquare] at h22; linarith
  · rintro rfl; dsimp [lucasSquare]; congr 1 <;> ring

/-- Symmetry classification of `det3 (lucasSquare C u v) = 0`. -/
theorem det3_lucas_eq_zero_iff_symmetry (C u v : ℤ) :
    det3 (lucasSquare C u v) = 0 ↔
      C = 0 ∨ reflectH (lucasSquare C u v) = lucasSquare C u v ∨
      reflectV (lucasSquare C u v) = lucasSquare C u v := by
  rw [det3_lucas_eq_zero_iff, reflectH_lucas_eq_self_iff, reflectV_lucas_eq_self_iff]

/-- **Complete Geometric Classification of Singular 3×3 Magic Squares**:
For any `S` with `IsMagicSum S M`, `det3 S = 0 ↔ M = 0 ∨ reflectH S = S ∨ reflectV S = S`. -/
theorem det3_eq_zero_iff_of_isMagicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    det3 S = 0 ↔ M = 0 ∨ reflectH S = S ∨ reflectV S = S := by
  rcases (isMagic_iff_lucas S M).mp h with ⟨hM, hS⟩
  set C := S.a11
  rw [hS, hM, det3_lucas_eq_zero_iff_symmetry, show (3 * C = 0 ↔ C = 0) by omega]

/-- Entry-equality characterization of `det3 S = 0` for any `3×3` magic square `S`. -/
theorem det3_eq_zero_iff_entries_of_isMagicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    det3 S = 0 ↔ S.a11 = 0 ∨ S.a10 = S.a12 ∨ S.a01 = S.a21 := by
  have hS := ((isMagic_iff_lucas S M).mp h).2
  have ha10 : S.a10 = S.a12 ↔ S.a22 - S.a11 = S.a20 - S.a11 := by
    have e1 := congrArg Square3x3.a10 hS; have e2 := congrArg Square3x3.a12 hS
    dsimp [lucasSquare] at e1 e2; omega
  have ha01 : S.a01 = S.a21 ↔ S.a22 - S.a11 = -(S.a20 - S.a11) := by
    have e1 := congrArg Square3x3.a01 hS; have e2 := congrArg Square3x3.a21 hS
    dsimp [lucasSquare] at e1 e2; omega
  conv_lhs => rw [hS]
  rw [det3_lucas_eq_zero_iff, ha10, ha01]

/-- On `AllDistinct (lucasSquare C u v)`, `det3 (lucasSquare C u v) = 0 ↔ C = 0`. -/
theorem det3_lucas_eq_zero_iff_of_allDistinct (C u v : ℤ)
    (hd : AllDistinct (lucasSquare C u v)) :
    det3 (lucasSquare C u v) = 0 ↔ C = 0 := by
  rcases (distinct_lucas_iff C u v).mp hd with ⟨_, _, huv, hunv, _, _, _, _⟩
  rw [det3_lucas_eq_zero_iff]
  exact ⟨fun h => h.elim id (fun h' => h'.elim (False.elim ∘ huv) (False.elim ∘ hunv)), Or.inl⟩

/-- Witness `lucasSquare 0 1 3`: a `3×3` magic square of 9 distinct integers can have `det3 = 0`
when `C = 0` (positivity dropped). -/
theorem traceless_distinct_magic_det3_zero :
    IsMagicSum (lucasSquare 0 1 3) 0 ∧ AllDistinct (lucasSquare 0 1 3) ∧
    det3 (lucasSquare 0 1 3) = 0 := by
  refine ⟨by simpa using lucasSquare_isMagicSum 0 1 3, ?_, ?_⟩
  · rw [distinct_lucas_iff]; norm_num
  · rw [det3_lucas]; norm_num

/-! ## 2. Non-Vanishing and Sign Law on `IsMagicSquareOfSquares` -/

/-- Any `3×3` magic square with pairwise distinct entries and nonzero center is nonsingular. -/
theorem det3_ne_zero_of_isMagicSum_allDistinct_center_ne_zero (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hd : AllDistinct S) (hc : S.a11 ≠ 0) :
    det3 S ≠ 0 := by
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have hd' : AllDistinct (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := hS ▸ hd
  intro h0; rw [hS, det3_lucas_eq_zero_iff_of_allDistinct _ _ _ hd'] at h0; exact hc h0

/-- **Non-Singularity Theorem**: Every `3×3` magic square of 9 distinct positive squares has
nonzero determinant (`det3 S ≠ 0`). -/
theorem det3_ne_zero_of_isMagicSquareOfSquares (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    det3 S ≠ 0 := by
  rcases h with ⟨⟨M, hM⟩, hd, hpos⟩
  have hc_pos : 0 < S.a11 := (hpos S.a11 (by simp [Square3x3.toList])).1
  exact det3_ne_zero_of_isMagicSum_allDistinct_center_ne_zero S M hM hd (by omega)

/-- No singular `3×3` magic square of 9 distinct positive squares exists. -/
theorem no_singular_magic_square_of_squares :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ det3 S = 0 :=
  fun ⟨S, hS, h0⟩ => det3_ne_zero_of_isMagicSquareOfSquares S hS h0

/-- On normalized Lucas parameters (`0 < C`, `0 ≤ v`, `v < u`), `det3` is strictly negative. -/
theorem det3_lucas_neg_of_normalized (C u v : ℤ) (hC : 0 < C) (hv : 0 ≤ v) (hvu : v < u) :
    det3 (lucasSquare C u v) < 0 := by
  rw [det3_lucas_factored]
  have h4 : 0 < 9 * C * (u - v) * (u + v) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith

/-- On swapped Lucas parameters (`0 < C`, `0 ≤ u`, `u < v`), `det3` is strictly positive. -/
theorem det3_lucas_pos_of_swapped (C u v : ℤ) (hC : 0 < C) (hu : 0 ≤ u) (huv : u < v) :
    0 < det3 (lucasSquare C u v) := by
  have h := det3_lucas_neg_of_normalized C v u hC hu huv
  rw [← reflectH_lucasSquare, det3_reflectH] at h; linarith

/-- Every normalized `IsMagicSquareOfSquares (lucasSquare C u v)` (`0 < v < u`) has `det3 < 0`. -/
theorem det3_normalized_magic_neg (C u v : ℤ) (hv : 0 < v) (hvu : v < u)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    det3 (lucasSquare C u v) < 0 :=
  det3_lucas_neg_of_normalized C u v
    (h.2.2 C (by simp [Square3x3.toList, lucasSquare])).1 (le_of_lt hv) hvu

/-- Under `reflectH`, every `IsMagicSquareOfSquares S` pairs into opposite determinant signs. -/
theorem det3_sign_dichotomy_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (det3 S < 0 ∧ 0 < det3 S.reflectH) ∨ (0 < det3 S ∧ det3 S.reflectH < 0) := by
  rw [det3_reflectH]
  rcases lt_or_gt_of_ne (det3_ne_zero_of_isMagicSquareOfSquares S h) with hlt | hgt
  · exact Or.inl ⟨hlt, by linarith⟩
  · exact Or.inr ⟨hgt, by linarith⟩

/-! ## 3. Universal Modular Congruences and Sharp `129600 = 360²` Divisibility -/

/-- The determinant of every `3×3` magic square is divisible by `9`. -/
theorem nine_dvd_det3_of_isMagicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    (9 : ℤ) ∣ det3 S :=
  ⟨S.a11 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2), by rw [det3_of_isMagicSum S M h]; ring⟩

private theorem sq_emod_five (y : ℤ) :
    (y ^ 2) % 5 = 0 ∨ (y ^ 2) % 5 = 1 ∨ (y ^ 2) % 5 = 4 := by
  have hy : y = 5 * (y / 5) + y % 5 := (Int.ediv_add_emod y 5).symm
  set q := y / 5
  rcases (by omega : y % 5 = 0 ∨ y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4) with
    h0 | h1 | h2 | h3 | h4
  · have hy' : y = 5 * q := by omega
    left; rw [hy', show (5 * q) ^ 2 = 5 * (5 * q ^ 2) by ring]; omega
  · have hy' : y = 5 * q + 1 := by omega
    right; left; rw [hy', show (5 * q + 1) ^ 2 = 5 * (5 * q ^ 2 + 2 * q) + 1 by ring]; omega
  · have hy' : y = 5 * q + 2 := by omega
    right; right; rw [hy', show (5 * q + 2) ^ 2 = 5 * (5 * q ^ 2 + 4 * q) + 4 by ring]; omega
  · have hy' : y = 5 * q + 3 := by omega
    right; right; rw [hy', show (5 * q + 3) ^ 2 = 5 * (5 * q ^ 2 + 6 * q + 1) + 4 by ring]; omega
  · have hy' : y = 5 * q + 4 := by omega
    right; left; rw [hy', show (5 * q + 4) ^ 2 = 5 * (5 * q ^ 2 + 8 * q + 3) + 1 by ring]; omega

/-- In a 3-term square progression `x² + z² = 2 c²`, if `5 ∤ c`, then `5 ∣ (z² - c²)`. -/
theorem five_dvd_step_of_three_ap {x c z : ℤ} (h : x ^ 2 + z ^ 2 = 2 * c ^ 2)
    (hc : ¬ (5 : ℤ) ∣ c) : (5 : ℤ) ∣ (z ^ 2 - c ^ 2) := by
  have hrc : (c ^ 2) % 5 = 1 ∨ (c ^ 2) % 5 = 4 := by
    rcases sq_emod_five c with h0 | h1 | h4
    · exfalso
      have hc0 : c % 5 ≠ 0 := fun hm => hc ⟨c / 5, by have := Int.ediv_add_emod c 5; omega⟩
      have hce : c = 5 * (c / 5) + c % 5 := (Int.ediv_add_emod c 5).symm
      set qc := c / 5
      rcases (by omega : c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4) with r1 | r2 | r3 | r4
      · have hc' : c = 5 * qc + 1 := by omega
        rw [hc', show (5 * qc + 1) ^ 2 = 5 * (5 * qc ^ 2 + 2 * qc) + 1 by ring] at h0; omega
      · have hc' : c = 5 * qc + 2 := by omega
        rw [hc', show (5 * qc + 2) ^ 2 = 5 * (5 * qc ^ 2 + 4 * qc) + 4 by ring] at h0; omega
      · have hc' : c = 5 * qc + 3 := by omega
        rw [hc', show (5 * qc + 3) ^ 2 = 5 * (5 * qc ^ 2 + 6 * qc + 1) + 4 by ring] at h0; omega
      · have hc' : c = 5 * qc + 4 := by omega
        rw [hc', show (5 * qc + 4) ^ 2 = 5 * (5 * qc ^ 2 + 8 * qc + 3) + 1 by ring] at h0; omega
    · exact Or.inl h1
    · exact Or.inr h4
  have hrx := sq_emod_five x; have hrz := sq_emod_five z
  have hm : (x ^ 2 + z ^ 2) % 5 = (2 * c ^ 2) % 5 := congrArg (· % 5) h
  rw [Int.add_emod, Int.mul_emod] at hm
  have heq : (z ^ 2) % 5 = (c ^ 2) % 5 := by omega
  exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq, sub_self, Int.zero_emod])

/-- Whenever `R.toSquare = lucasSquare C u v`, `25 ∣ C * (v ^ 2 - u ^ 2)`. -/
theorem twenty_five_dvd_center_mul_step_sq_diff (R : RootSquare3x3) (C u v : ℤ)
    (hluc : R.toSquare = lucasSquare C u v) : (25 : ℤ) ∣ C * (v ^ 2 - u ^ 2) := by
  have hC : (R.r11 : ℤ) ^ 2 = C := by
    have := congrArg Square3x3.a11 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
  by_cases h5 : (5 : ℤ) ∣ (R.r11 : ℤ)
  · rcases h5 with ⟨k, hk⟩
    exact ⟨k ^ 2 * (v ^ 2 - u ^ 2), by rw [← hC, hk]; ring⟩
  · have h00 : (R.r00 : ℤ) ^ 2 = C - u := by
      have := congrArg Square3x3.a00 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
    have h22 : (R.r22 : ℤ) ^ 2 = C + u := by
      have := congrArg Square3x3.a22 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
    have h02 : (R.r02 : ℤ) ^ 2 = C - v := by
      have := congrArg Square3x3.a02 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
    have h20 : (R.r20 : ℤ) ^ 2 = C + v := by
      have := congrArg Square3x3.a20 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
    have hu5 : (5 : ℤ) ∣ u := by
      have hd := five_dvd_step_of_three_ap (x := R.r00) (c := R.r11) (z := R.r22) (by linarith) h5
      rwa [show (R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 = u by linarith] at hd
    have hv5 : (5 : ℤ) ∣ v := by
      have hd := five_dvd_step_of_three_ap (x := R.r02) (c := R.r11) (z := R.r20) (by linarith) h5
      rwa [show (R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 = v by linarith] at hd
    rcases hu5 with ⟨ku, rfl⟩; rcases hv5 with ⟨kv, rfl⟩
    exact ⟨C * (kv ^ 2 - ku ^ 2), by ring⟩

/-- On any primitive magic square of squares `R`, `(5184 * R.toSquare.a11 : ℤ) ∣ det3 R.toSquare`. -/
theorem primitive_det3_dvd_5184_mul_center (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (5184 * R.toSquare.a11 : ℤ) ∣ det3 R.toSquare := by
  rcases hmag.1 with ⟨M, hM⟩
  have hluc := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  rcases twenty_four_dvd_steps R _ _ _ hpos hprim hmag hluc with ⟨_, _, ⟨ks, hks⟩, ⟨kd, hkd⟩⟩
  conv_rhs => rw [hluc]
  rw [det3_lucas_factored, hks, hkd]
  exact ⟨-(kd * ks), by ring⟩

/-- On any primitive magic square of squares `R`, `(129600 : ℤ) ∣ det3 R.toSquare`. -/
theorem primitive_det3_dvd_129600 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (129600 : ℤ) ∣ det3 R.toSquare := by
  rcases primitive_det3_dvd_5184_mul_center R hpos hprim hmag with ⟨k1, hk1⟩
  rcases hmag.1 with ⟨M, hM⟩
  have hluc := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  rcases twenty_five_dvd_center_mul_step_sq_diff R _ _ _ hluc with ⟨k2, hk2⟩
  have hdet9 : det3 R.toSquare = 9 * (R.toSquare.a11 *
      ((R.toSquare.a20 - R.toSquare.a11) ^ 2 - (R.toSquare.a22 - R.toSquare.a11) ^ 2)) := by
    conv_lhs => rw [hluc]
    rw [det3_lucas]; ring
  have h25 : det3 R.toSquare = 25 * (9 * k2) := by rw [hdet9, hk2]; ring
  have h5184 : det3 R.toSquare = 5184 * (R.toSquare.a11 * k1) := by linarith
  exact ⟨14 * (9 * k2) - 2903 * (R.toSquare.a11 * k1), by linarith⟩

/-- For **every** `IsMagicSquareOfSquares S`, `(5184 * S.a11 : ℤ) ∣ det3 S`. -/
theorem center_mul_5184_dvd_det3 (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (5184 * S.a11 : ℤ) ∣ det3 S := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagic, _, _, _, _, _, _, _, hscale, hc⟩ :=
    exists_primitive_of_magic_explicit S h
  rcases primitive_det3_dvd_5184_mul_center R hpos hprim hmagic with ⟨k, hk⟩
  rw [← hc, hscale, det3_scale, hk]
  exact ⟨(g : ℤ) ^ 4 * k, by ring⟩

/-- For **every** `IsMagicSquareOfSquares S` with magic sum `M`, `(1728 * M : ℤ) ∣ det3 S`. -/
theorem magicSum_mul_1728_dvd_det3 (S : Square3x3) (M : ℤ)
    (h : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) :
    (1728 * M : ℤ) ∣ det3 S := by
  rcases center_mul_5184_dvd_det3 S h with ⟨k, hk⟩
  exact ⟨k, by rw [magic_sum_eq_three_center S M hM, hk]; ring⟩

/-- **Sharp Universal `129600` Divisibility Theorem**: For every `IsMagicSquareOfSquares S`,
`(129600 : ℤ) ∣ det3 S` (`129600 = 360 ^ 2 = 2 ^ 6 * 3 ^ 4 * 5 ^ 2`). -/
theorem det3_dvd_129600_of_isMagicSquareOfSquares (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (129600 : ℤ) ∣ det3 S := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagic, _, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S h
  rcases primitive_det3_dvd_129600 R hpos hprim hmagic with ⟨k, hk⟩
  rw [hscale, det3_scale, hk]
  exact ⟨(g : ℤ) ^ 6 * k, by ring⟩

/-- Modular congruences (`mod 3, 8, 24, 64, 81, 129600`) for `det3 S` on `IsMagicSquareOfSquares S`. -/
theorem det3_mod_congruences_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    det3 S % 3 = 0 ∧ det3 S % 8 = 0 ∧ det3 S % 24 = 0 ∧
    det3 S % 64 = 0 ∧ det3 S % 81 = 0 ∧ det3 S % 129600 = 0 := by
  rcases det3_dvd_129600_of_isMagicSquareOfSquares S h with ⟨k, hk⟩
  rw [hk]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Sharpness witness for `129600`: on the degenerate positive-square 3-AP square
`lucasSquare 25 24 0` (`[[1, 49, 25], [49, 25, 1], [25, 1, 49]]`), `det3 = -129600`. -/
theorem det3_latinThreeAP_sharpness_witness : det3 (lucasSquare 25 24 0) = -129600 := by
  rw [det3_lucas]; norm_num

/-! ## 4. Sharp Envelope Upper Bound and Algebraic Lower Bounds on `|det3 S|` -/

/-- For any `lucasSquare C u v` with `AllPositiveSquares`, `|det3| ≤ 9 * C * (C - 1) ^ 2 < 9 * C ^ 3`. -/
theorem abs_det3_lucas_upper_bound (C u v : ℤ)
    (hpos : AllPositiveSquares (lucasSquare C u v)) :
    |det3 (lucasSquare C u v)| ≤ 9 * C * (C - 1) ^ 2 ∧
    |det3 (lucasSquare C u v)| < 9 * C ^ 3 := by
  have h01 : 0 < C + u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h21 : 0 < C - u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h10 : 0 < C + u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h12 : 0 < C - u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have hC : 0 < C := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have hs_abs : |u + v| ≤ C - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have hd_abs : |u - v| ≤ C - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have hprod : |u - v| * |u + v| ≤ (C - 1) ^ 2 := by
    have := abs_nonneg (u - v); nlinarith
  have habs_eq : |det3 (lucasSquare C u v)| = 9 * C * (|u - v| * |u + v|) := by
    rw [det3_lucas_factored, show (-9 * C : ℤ) = -(9 * C) by ring, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by omega), mul_assoc]
  rw [habs_eq]
  refine ⟨by nlinarith, ?_⟩
  have hlt : (C - 1) ^ 2 < C ^ 2 := by nlinarith
  nlinarith

/-- **Universal Envelope Bound**: Every `IsMagicSquareOfSquares S` (magic sum `M`) satisfies
`|det3 S| ≤ 9 * S.a11 * (S.a11 - 1) ^ 2`, `|det3 S| < 9 * S.a11 ^ 3`, and `-M ^ 3 < 3 * det3 S < M ^ 3`. -/
theorem abs_det3_lt_nine_center_cube (S : Square3x3) (M : ℤ)
    (h : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) :
    |det3 S| ≤ 9 * S.a11 * (S.a11 - 1) ^ 2 ∧ |det3 S| < 9 * S.a11 ^ 3 ∧
    -M ^ 3 < 3 * det3 S ∧ 3 * det3 S < M ^ 3 := by
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  rcases abs_det3_lucas_upper_bound S.a11 (S.a22 - S.a11) (S.a20 - S.a11) (hS ▸ h.2.2) with
    ⟨hle, hlt⟩
  rw [← hS] at hle hlt
  have hMc := magic_sum_eq_three_center S M hM
  have habs := abs_lt.mp hlt
  exact ⟨hle, hlt, by rw [hMc]; linarith, by rw [hMc]; linarith⟩

private theorem step_quotient_bounds {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (ha2b : a ≠ 2 * b) (hb2a : b ≠ 2 * a) :
    5 ≤ |b ^ 2 - a ^ 2| ∧ 4 ≤ a + b := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [abs_of_pos (by nlinarith)]
    by_cases ha1 : a = 1
    · have : 3 ≤ b := by omega
      exact ⟨by nlinarith, by omega⟩
    · have : 2 ≤ a := by omega
      have : a + 1 ≤ b := by omega
      exact ⟨by nlinarith, by omega⟩
  · rw [abs_of_neg (by nlinarith)]
    by_cases hb1 : b = 1
    · have : 3 ≤ a := by omega
      exact ⟨by nlinarith, by omega⟩
    · have : 2 ≤ b := by omega
      have : b + 1 ≤ a := by omega
      exact ⟨by nlinarith, by omega⟩

private theorem nat_ge_of_sq_gt {n B : ℕ} (h : ((B : ℤ)) ^ 2 ≤ (n : ℤ) ^ 2 - 1) : B + 1 ≤ n := by
  by_contra hlt
  have hle : (n : ℤ) ≤ B := by omega
  have hnn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Pure-algebraic lower bounds on a primitive magic square of squares `R`:
`25920 * R.toSquare.a11 ≤ |det3 R.toSquare|` and `16200000 ≤ |det3 R.toSquare|`. -/
theorem primitive_abs_det3_lower_bounds (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    25920 * R.toSquare.a11 ≤ |det3 R.toSquare| ∧ 16200000 ≤ |det3 R.toSquare| := by
  rcases hmag.1 with ⟨M, hM⟩
  set C := R.toSquare.a11; set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  rcases (distinct_lucas_iff C u v).mp (hluc ▸ hmag.2.1) with
    ⟨hu0, hv0, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
  rcases twenty_four_dvd_steps R C u v hpos hprim hmag hluc with ⟨⟨ku, hku⟩, ⟨kv, hkv⟩, _, _⟩
  have ha_pos : 0 < |ku| := abs_pos.mpr (fun h => by subst h; omega)
  have hb_pos : 0 < |kv| := abs_pos.mpr (fun h => by subst h; omega)
  have hab : |ku| ≠ |kv| := fun h => by rcases abs_eq_abs.mp h with e | e <;> omega
  have ha2b : |ku| ≠ 2 * |kv| := fun h => by
    rcases abs_eq_abs.mp (by rw [abs_mul]; simpa using h : |ku| = |2 * kv|) with e | e <;> omega
  have hb2a : |kv| ≠ 2 * |ku| := fun h => by
    rcases abs_eq_abs.mp (by rw [abs_mul]; simpa using h : |kv| = |2 * ku|) with e | e <;> omega
  rcases step_quotient_bounds ha_pos hb_pos hab ha2b hb2a with ⟨hdiff5, hsum4⟩
  have hC_eq : C = (R.r11 : ℤ) ^ 2 := rfl
  have hC_pos : 0 < C := by rw [hC_eq]; exact pow_pos (Nat.cast_pos.mpr hpos.2.2.2.2.1) 2
  have habs_det : |det3 R.toSquare| = 5184 * C * |kv ^ 2 - ku ^ 2| := by
    conv_lhs => rw [hluc]
    rw [det3_lucas, show v ^ 2 = 576 * kv ^ 2 by rw [hkv]; ring,
      show u ^ 2 = 576 * ku ^ 2 by rw [hku]; ring,
      show 9 * C * (576 * kv ^ 2 - 576 * ku ^ 2) = (5184 * C) * (kv ^ 2 - ku ^ 2) by ring,
      abs_mul, abs_of_pos (by omega)]
  have hbound1 : 25920 * C ≤ |det3 R.toSquare| := by
    rw [habs_det, ← sq_abs kv, ← sq_abs ku]
    have := Int.mul_le_mul_of_nonneg_left hdiff5 (by omega : 0 ≤ 5184 * C); linarith
  have hp_list := hluc ▸ hmag.2.2
  have habs_uv_lt : |u| + |v| < C := by
    have he1 := (hp_list (C + u + v) (by simp [Square3x3.toList, lucasSquare])).1
    have he2 := (hp_list (C - u - v) (by simp [Square3x3.toList, lucasSquare])).1
    have he3 := (hp_list (C + u - v) (by simp [Square3x3.toList, lucasSquare])).1
    have he4 := (hp_list (C - u + v) (by simp [Square3x3.toList, lucasSquare])).1
    rcases le_or_gt 0 u with hu_nn | hu_neg <;> rcases le_or_gt 0 v with hv_nn | hv_neg
    · rw [abs_of_nonneg hu_nn, abs_of_nonneg hv_nn]; omega
    · rw [abs_of_nonneg hu_nn, abs_of_neg hv_neg]; omega
    · rw [abs_of_neg hu_neg, abs_of_nonneg hv_nn]; omega
    · rw [abs_of_neg hu_neg, abs_of_neg hv_neg]; omega
  have habs_u : |u| = 24 * |ku| := by rw [hku, abs_mul]; rfl
  have habs_v : |v| = 24 * |kv| := by rw [hkv, abs_mul]; rfl
  have hmod4 := (primitive_center_primes_one_mod_four R hpos hprim hmag).2
  have hnot3 := (primitive_all_roots_coprime_six R hpos hprim hmag).2.2.2.2.1.2
  refine ⟨hbound1, ?_⟩
  by_cases h5 : 5 ∣ R.r11
  · have hr11_ge10 : 10 ≤ R.r11 := nat_ge_of_sq_gt (B := 9) (by rw [← hC_eq]; omega)
    have hr11_ge25 : (25 : ℤ) ≤ R.r11 := by exact_mod_cast (by omega : 25 ≤ R.r11)
    have hC_ge625 : 625 ≤ C := by rw [hC_eq]; nlinarith
    linarith
  · have h5Z : ¬ (5 : ℤ) ∣ (R.r11 : ℤ) := fun hd5 => h5 (Int.ofNat_dvd.mp hd5)
    have hu5 : (5 : ℤ) ∣ u := by
      have h00 : (R.r00 : ℤ) ^ 2 = C - u := by
        have := congrArg Square3x3.a00 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
      have h22 : (R.r22 : ℤ) ^ 2 = C + u := by
        have := congrArg Square3x3.a22 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
      have hd5 := five_dvd_step_of_three_ap (x := R.r00) (c := R.r11) (z := R.r22) (by linarith) h5Z
      rwa [show (R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 = u by linarith] at hd5
    have hv5 : (5 : ℤ) ∣ v := by
      have h02 : (R.r02 : ℤ) ^ 2 = C - v := by
        have := congrArg Square3x3.a02 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
      have h20 : (R.r20 : ℤ) ^ 2 = C + v := by
        have := congrArg Square3x3.a20 hluc; simpa [RootSquare3x3.toSquare, lucasSquare] using this
      have hd5 := five_dvd_step_of_three_ap (x := R.r02) (c := R.r11) (z := R.r20) (by linarith) h5Z
      rwa [show (R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 = v by linarith] at hd5
    rcases hu5 with ⟨tu, htu⟩; rcases hv5 with ⟨tv, htv⟩
    obtain ⟨qu, hqu⟩ : ∃ qu : ℤ, ku = 5 * qu := ⟨5 * ku - tu, by linarith⟩
    obtain ⟨qv, hqv⟩ : ∃ qv : ℤ, kv = 5 * qv := ⟨5 * kv - tv, by linarith⟩
    have ha_eq : |ku| = 5 * |qu| := by rw [hqu, abs_mul, show |(5 : ℤ)| = 5 by norm_num]
    have hb_eq : |kv| = 5 * |qv| := by rw [hqv, abs_mul, show |(5 : ℤ)| = 5 by norm_num]
    rcases step_quotient_bounds (a := |qu|) (b := |qv|) (by omega) (by omega) (by omega)
      (by omega) (by omega) with ⟨_, hsum4'⟩
    have hr11_ge22 : 22 ≤ R.r11 := nat_ge_of_sq_gt (B := 21) (by rw [← hC_eq]; omega)
    have hr11_ge29 : (29 : ℤ) ≤ R.r11 := by exact_mod_cast (by omega : 29 ≤ R.r11)
    have hC_ge841 : 841 ≤ C := by rw [hC_eq]; nlinarith
    linarith

/-- **Universal Lower Bounds on `|det3 S|`**: Every `IsMagicSquareOfSquares S` satisfies
`25920 * S.a11 ≤ |det3 S|` and `16200000 ≤ |det3 S|`. -/
theorem abs_det3_lower_bounds_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    25920 * S.a11 ≤ |det3 S| ∧ 16200000 ≤ |det3 S| := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagic, hg, _, _, _, _, _, _, hscale, hc⟩ :=
    exists_primitive_of_magic_explicit S h
  rcases primitive_abs_det3_lower_bounds R hpos hprim hmagic with ⟨hb1, hb2⟩
  have hg1 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg2 : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
  have hg4 : (1 : ℤ) ≤ (g : ℤ) ^ 4 := by nlinarith
  have hg6 : (1 : ℤ) ≤ (g : ℤ) ^ 6 := by nlinarith
  have habs : |det3 S| = (g : ℤ) ^ 6 * |det3 R.toSquare| := by
    rw [hscale, det3_scale, show ((g : ℤ) ^ 2) ^ 3 = (g : ℤ) ^ 6 by ring, abs_mul,
      abs_of_pos (by positivity)]
  rw [habs, ← hc]
  have h1 : 25920 * ((g : ℤ) ^ 2 * R.toSquare.a11) ≤ (g : ℤ) ^ 2 * |det3 R.toSquare| := by
    nlinarith
  have h2 : (g : ℤ) ^ 2 * |det3 R.toSquare| ≤ (g : ℤ) ^ 6 * |det3 R.toSquare| := by
    have hnn := abs_nonneg (det3 R.toSquare)
    have hle6 : (g : ℤ) ^ 2 ≤ (g : ℤ) ^ 6 := by nlinarith
    nlinarith
  exact ⟨by linarith, by nlinarith⟩

/-- Signed bounds on normalized `IsMagicSquareOfSquares (lucasSquare C u v)` (`0 < v < u`):
`-9 * C ^ 3 < det3 (lucasSquare C u v)` and `det3 (lucasSquare C u v) ≤ -16200000`. -/
theorem det3_normalized_magic_bounds (C u v : ℤ) (hv : 0 < v) (hvu : v < u)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    -9 * C ^ 3 < det3 (lucasSquare C u v) ∧ det3 (lucasSquare C u v) ≤ -16200000 := by
  have hneg := det3_normalized_magic_neg C u v hv hvu h
  have hup := (abs_det3_lucas_upper_bound C u v h.2.2).2
  have hlo := (abs_det3_lower_bounds_of_magic (lucasSquare C u v) h).2
  rw [abs_of_neg hneg] at hup hlo
  exact ⟨by linarith, by linarith⟩

end MagicSquared.Geometry.DeterminantZeroLocus
