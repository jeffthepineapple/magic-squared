import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Geometry.MissingCenterEightSquares
import MagicSquared.Elliptic.SquareAndDoubleSquareTwists
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Non-Square-Center Near-Miss Geometry: Knight Phase Transition & Infinite 6-of-9 Family

This file develops the exact geometric boundary between **6-of-9** and **7-of-9** magic squares of
distinct positive integers when the center entry `C = S.a11` is not required to be a square:

1. **Disjoint Knight's-Move 3-APs & the 6-of-9 → 7-of-9 Congruent-Step Phase Transition**:
   - The 8 perimeter entries of `lucasSquare C u v` contain two **disjoint** `v`-step knight's-move
     3-APs `(a21, a00, a12)` and `(a10, a22, a01)` and two **disjoint** `u`-step knight's-move
     3-APs `(a21, a02, a10)` and `(a12, a20, a01)` (`lucas_knight_three_aps`).
   - Consequently, whenever at least 7 of the 8 perimeter entries are positive squares
     (`AtLeastSevenPerimeterPosSquares`), **both** diagonal steps `u` and `v` unconditionally realize
     non-trivial 3-APs of positive squares (`seven_perimeter_squares_forces_u_and_v_three_ap`),
     forcing non-2-torsion rational points on both `E_u(ℚ)` and `E_v(ℚ)` and ruling out
     `u, v ∈ {± k ^ 2, ± 2 * k ^ 2}` over `ℚ` (`seven_perimeter_squares_both_diagonal_steps_congruent`)
     without any squareness assumption on `C`.
   - By contrast, omitting a middle-edge antipodal pair `{a10, a12}` at 6-of-9 breaks all four
     knight's-move 3-APs simultaneously (`hourglass_omission_hits_all_four_knight_aps`).

2. **Complete 3-Mechanism Realization of Primitive Non-Square-Center 6-of-9 Magic Squares**:
   - Alongside `missingCenter1105` (`(u + v) - (u - v) = 2 * v`), we verify the minimal primitive
     non-square-center witnesses for the remaining two 3-antipodal-pair mechanisms:
     `apStep25345` (`C = 25345`, 3-AP step law `(u - v) + (u + v) = 2 * u`) and
     `hourglass157441` (`C = 157441`, additive hourglass law `u + v = (u + v)`, top and bottom rows
     all positive squares and middle row strictly square-free).

3. **Explicit Infinite Non-Proportional Polynomial Family of Non-Square-Center 6-of-9 Magic Squares**:
   - `nonSquareSixFamily (t : ℕ)` (`m = 300 * t + 156`) produces for every `t : ℕ` a `3 × 3` magic
     square of 9 distinct positive integers with `C(t) % 24 = 1`, `24 ∣ u(t)`, `24 ∣ v(t)`,
     `C(t) % 25 = 10` (`¬ IsSquareInt (C t)` unconditionally), and 6 perimeter entries given by
     explicit polynomial squares (`nonSquareSixFamily_spec`).
   - Exact factored cross-multiplication proves strict ratio monotonicity
     `u(t₁) * C(t₂) < u(t₂) * C(t₁)` for all `t₁ < t₂` (`nonSquareSixFamily_ratio_strictMono`),
     establishing infinitely many scaling-inequivalent projective classes
     (`nonSquareSixFamily_not_proportional`).
-/

namespace MagicSquared.Geometry.NonSquareCenterNearMissGeometry

open MagicSquared.Geometry.MissingCenterEightSquares
open MagicSquared.Elliptic.CongruentCurve
open MagicSquared.Elliptic.SquareAndDoubleSquareTwists

/-! ## 1. Disjoint Knight's-Move 3-APs & 6-of-9 → 7-of-9 Phase Transition -/

/-- The four perimeter knight's-move 3-term arithmetic progressions of `lucasSquare C u v`:
two disjoint `v`-step triples `(a21, a00, a12)` and `(a10, a22, a01)`, and two disjoint `u`-step
triples `(a21, a02, a10)` and `(a12, a20, a01)`, none involving the center `a11 = C`. -/
theorem lucas_knight_three_aps (C u v : ℤ) :
    ((lucasSquare C u v).a00 - (lucasSquare C u v).a21 = v ∧
      (lucasSquare C u v).a12 - (lucasSquare C u v).a00 = v) ∧
    ((lucasSquare C u v).a22 - (lucasSquare C u v).a10 = v ∧
      (lucasSquare C u v).a01 - (lucasSquare C u v).a22 = v) ∧
    ((lucasSquare C u v).a02 - (lucasSquare C u v).a21 = u ∧
      (lucasSquare C u v).a10 - (lucasSquare C u v).a02 = u) ∧
    ((lucasSquare C u v).a20 - (lucasSquare C u v).a12 = u ∧
      (lucasSquare C u v).a01 - (lucasSquare C u v).a20 = u) := by
  dsimp [lucasSquare]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- At least 7 of the 8 perimeter entries of `S` are positive perfect squares: there is at most one
omitted coordinate `(i₀, j₀)` outside which every perimeter entry `(i, j) ≠ (1, 1)` is `IsPosSquare`
(taking `(i₀, j₀) = (1, 1)` covers the full 8-of-8 perimeter-square case). -/
def AtLeastSevenPerimeterPosSquares (S : Square3x3) : Prop :=
  ∃ i₀ j₀ : Fin 3, ∀ i j : Fin 3,
    (i, j) ≠ (1, 1) → (i, j) ≠ (i₀, j₀) → IsPosSquare (S.entry i j)

/-- Full 8-of-8 perimeter positive squares imply `AtLeastSevenPerimeterPosSquares`. -/
theorem AllPerimeterPositiveSquares.atLeastSeven {S : Square3x3}
    (h : AllPerimeterPositiveSquares S) : AtLeastSevenPerimeterPosSquares S :=
  ⟨1, 1, fun i j hne _ => (allPerimeterPositiveSquares_iff_entry S).mp h i j hne⟩

/-- Disjointness of the two `v`-step knight triples `{(2,1), (0,0), (1,2)}` and
`{(1,0), (2,2), (0,1)}` and of the two `u`-step knight triples `{(2,1), (0,2), (1,0)}` and
`{(1,2), (2,0), (0,1)}` forces **both** `u` and `v` to be common differences of positive-root
3-APs of squares whenever at least 7 perimeter entries are positive squares. -/
theorem seven_perimeter_squares_forces_u_and_v_three_ap (C u v : ℤ)
    (h7 : AtLeastSevenPerimeterPosSquares (lucasSquare C u v)) :
    (∃ x c z : ℤ, 0 < x ∧ 0 < c ∧ 0 < z ∧ c ^ 2 - u = x ^ 2 ∧ c ^ 2 + u = z ^ 2) ∧
    (∃ x c z : ℤ, 0 < x ∧ 0 < c ∧ 0 < z ∧ c ^ 2 - v = x ^ 2 ∧ c ^ 2 + v = z ^ 2) := by
  obtain ⟨i₀, j₀, hp⟩ := h7
  have pos_root_of : ∀ a : ℤ, IsPosSquare a → ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
    rintro a ⟨ha, r, rfl⟩
    have hr0 : r ≠ 0 := by intro h0; rw [h0] at ha; norm_num at ha
    rcases lt_or_gt_of_ne hr0 with hlt | hgt
    · exact ⟨-r, by linarith, by ring⟩
    · exact ⟨r, hgt, rfl⟩
  constructor
  · by_cases hu : (i₀, j₀) = (2, 1) ∨ (i₀, j₀) = (0, 2) ∨ (i₀, j₀) = (1, 0)
    · have h12 : IsPosSquare (lucasSquare C u v).a12 :=
        hp 1 2 (by decide) (by rcases hu with h | h | h <;> rw [h] <;> decide)
      have h20 : IsPosSquare (lucasSquare C u v).a20 :=
        hp 2 0 (by decide) (by rcases hu with h | h | h <;> rw [h] <;> decide)
      have h01 : IsPosSquare (lucasSquare C u v).a01 :=
        hp 0 1 (by decide) (by rcases hu with h | h | h <;> rw [h] <;> decide)
      obtain ⟨x, hx, ex⟩ := pos_root_of _ h12
      obtain ⟨c, hc, ec⟩ := pos_root_of _ h20
      obtain ⟨z, hz, ez⟩ := pos_root_of _ h01
      refine ⟨x, c, z, hx, hc, hz, ?_, ?_⟩ <;> (dsimp [lucasSquare, Square3x3.entry] at ex ec ez; linarith)
    · push_neg at hu
      obtain ⟨x, hx, ex⟩ := pos_root_of _ (hp 2 1 (by decide) hu.1.symm)
      obtain ⟨c, hc, ec⟩ := pos_root_of _ (hp 0 2 (by decide) hu.2.1.symm)
      obtain ⟨z, hz, ez⟩ := pos_root_of _ (hp 1 0 (by decide) hu.2.2.symm)
      refine ⟨x, c, z, hx, hc, hz, ?_, ?_⟩ <;> (dsimp [lucasSquare, Square3x3.entry] at ex ec ez; linarith)
  · by_cases hv : (i₀, j₀) = (2, 1) ∨ (i₀, j₀) = (0, 0) ∨ (i₀, j₀) = (1, 2)
    · have h10 : IsPosSquare (lucasSquare C u v).a10 :=
        hp 1 0 (by decide) (by rcases hv with h | h | h <;> rw [h] <;> decide)
      have h22 : IsPosSquare (lucasSquare C u v).a22 :=
        hp 2 2 (by decide) (by rcases hv with h | h | h <;> rw [h] <;> decide)
      have h01 : IsPosSquare (lucasSquare C u v).a01 :=
        hp 0 1 (by decide) (by rcases hv with h | h | h <;> rw [h] <;> decide)
      obtain ⟨x, hx, ex⟩ := pos_root_of _ h10
      obtain ⟨c, hc, ec⟩ := pos_root_of _ h22
      obtain ⟨z, hz, ez⟩ := pos_root_of _ h01
      refine ⟨x, c, z, hx, hc, hz, ?_, ?_⟩ <;> (dsimp [lucasSquare, Square3x3.entry] at ex ec ez; linarith)
    · push_neg at hv
      obtain ⟨x, hx, ex⟩ := pos_root_of _ (hp 2 1 (by decide) hv.1.symm)
      obtain ⟨c, hc, ec⟩ := pos_root_of _ (hp 0 0 (by decide) hv.2.1.symm)
      obtain ⟨z, hz, ez⟩ := pos_root_of _ (hp 1 2 (by decide) hv.2.2.symm)
      refine ⟨x, c, z, hx, hc, hz, ?_, ?_⟩ <;> (dsimp [lucasSquare, Square3x3.entry] at ex ec ez; linarith)

/-- **6-of-9 → 7-of-9 Congruent-Step Phase Transition Theorem**:
On ANY distinct-entry magic square `lucasSquare C u v` with at least 7 positive-square perimeter
entries (whether `C` is a square or not), **both** diagonal steps `u` and `v` induce non-2-torsion
rational points on `E_u(ℚ)` and `E_v(ℚ)` and satisfy `d ≠ ± k ^ 2` and `d ≠ ± 2 * k ^ 2` for all
`k : ℚ`. -/
theorem seven_perimeter_squares_both_diagonal_steps_congruent (C u v : ℤ)
    (hd : AllDistinct (lucasSquare C u v))
    (h7 : AtLeastSevenPerimeterPosSquares (lucasSquare C u v)) :
    (∃ X Y : ℚ, IsNonTwoTorsionPointRat (u : ℚ) X Y) ∧
    (∃ X Y : ℚ, IsNonTwoTorsionPointRat (v : ℚ) X Y) ∧
    (∀ k : ℚ, (u : ℚ) ≠ k ^ 2 ∧ (u : ℚ) ≠ -(k ^ 2) ∧
      (u : ℚ) ≠ 2 * k ^ 2 ∧ (u : ℚ) ≠ -(2 * k ^ 2)) ∧
    (∀ k : ℚ, (v : ℚ) ≠ k ^ 2 ∧ (v : ℚ) ≠ -(k ^ 2) ∧
      (v : ℚ) ≠ 2 * k ^ 2 ∧ (v : ℚ) ≠ -(2 * k ^ 2)) := by
  obtain ⟨_, hu0, hv0, _, _⟩ := lucas_four_steps_distinct C u v hd
  obtain ⟨⟨xu, cu, zu, hxu, hcu, hzu, hmu, hpu⟩, ⟨xv, cv, zv, hxv, hcv, hzv, hmv, hpv⟩⟩ :=
    seven_perimeter_squares_forces_u_and_v_three_ap C u v h7
  have hmu_q : (cu : ℚ) ^ 2 - (u : ℚ) = (xu : ℚ) ^ 2 := by exact_mod_cast hmu
  have hpu_q : (cu : ℚ) ^ 2 + (u : ℚ) = (zu : ℚ) ^ 2 := by exact_mod_cast hpu
  have hmv_q : (cv : ℚ) ^ 2 - (v : ℚ) = (xv : ℚ) ^ 2 := by exact_mod_cast hmv
  have hpv_q : (cv : ℚ) ^ 2 + (v : ℚ) = (zv : ℚ) ^ 2 := by exact_mod_cast hpv
  refine ⟨⟨(cu : ℚ) ^ 2, (cu : ℚ) * (xu : ℚ) * (zu : ℚ), ?_⟩,
    ⟨(cv : ℚ) ^ 2, (cv : ℚ) * (xv : ℚ) * (zv : ℚ), ?_⟩,
    no_rat_three_ap_signed_square_or_double_square (Int.cast_ne_zero.mpr hu0) hmu_q hpu_q,
    no_rat_three_ap_signed_square_or_double_square (Int.cast_ne_zero.mpr hv0) hmv_q hpv_q⟩
  · exact three_ap_squares_rat_to_congruent_curve (u : ℚ) (xu : ℚ) (cu : ℚ) (zu : ℚ)
      (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))
      (Int.cast_ne_zero.mpr (by omega)) (by linarith) (by linarith)
  · exact three_ap_squares_rat_to_congruent_curve (v : ℚ) (xv : ℚ) (cv : ℚ) (zv : ℚ)
      (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))
      (Int.cast_ne_zero.mpr (by omega)) (by linarith) (by linarith)

/-- At 6-of-9, omitting the middle-row edge pair `{a10, a12}` (hourglass configuration) breaks all
four perimeter knight's-move 3-APs simultaneously. -/
theorem hourglass_omission_hits_all_four_knight_aps (S : Square3x3)
    (h10 : ¬ IsSquareInt S.a10) (h12 : ¬ IsSquareInt S.a12) :
    ¬ (IsSquareInt S.a21 ∧ IsSquareInt S.a00 ∧ IsSquareInt S.a12) ∧
    ¬ (IsSquareInt S.a10 ∧ IsSquareInt S.a22 ∧ IsSquareInt S.a01) ∧
    ¬ (IsSquareInt S.a21 ∧ IsSquareInt S.a02 ∧ IsSquareInt S.a10) ∧
    ¬ (IsSquareInt S.a12 ∧ IsSquareInt S.a20 ∧ IsSquareInt S.a01) :=
  ⟨fun h => h12 h.2.2, fun h => h10 h.1, fun h => h10 h.2.2, fun h => h12 h.1⟩

/-! ## 2. Minimal Primitive Non-Square-Center 6-of-9 Witnesses Across All Mechanisms -/

/-- Minimal primitive 6-of-9 non-square-center witness realizing the **3-AP step mechanism**
`(u - v) + (u + v) = 2 * u` (`C = 25345`, `u = 13464`, `v = 10920`, magic sum `76035`). -/
def apStep25345 : Square3x3 :=
  lucasSquare 25345 13464 10920

/-- Full verification of `apStep25345`: magic sum `76035`, primitive, 9 distinct positive entries,
non-square center `25345`, and 6 positive-square perimeter entries (`109², 223², 167², 151², 31², 197²`). -/
theorem apStep25345_spec :
    IsMagicSum apStep25345 76035 ∧
    IsPrimitiveIntSquare apStep25345 ∧
    AllDistinct apStep25345 ∧
    (∀ x ∈ apStep25345.toList, 0 < x) ∧
    ¬ IsSquareInt apStep25345.a11 ∧
    IsPosSquare apStep25345.a00 ∧ IsPosSquare apStep25345.a01 ∧
    IsPosSquare apStep25345.a10 ∧ IsPosSquare apStep25345.a12 ∧
    IsPosSquare apStep25345.a21 ∧ IsPosSquare apStep25345.a22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    ⟨by unfold apStep25345 lucasSquare; norm_num, 109, by unfold apStep25345 lucasSquare; norm_num⟩,
    ⟨by unfold apStep25345 lucasSquare; norm_num, 223, by unfold apStep25345 lucasSquare; norm_num⟩,
    ⟨by unfold apStep25345 lucasSquare; norm_num, 167, by unfold apStep25345 lucasSquare; norm_num⟩,
    ⟨by unfold apStep25345 lucasSquare; norm_num, 151, by unfold apStep25345 lucasSquare; norm_num⟩,
    ⟨by unfold apStep25345 lucasSquare; norm_num, 31, by unfold apStep25345 lucasSquare; norm_num⟩,
    ⟨by unfold apStep25345 lucasSquare; norm_num, 197, by unfold apStep25345 lucasSquare; norm_num⟩⟩
  · have hm := lucasSquare_isMagicSum 25345 13464 10920
    norm_num at hm; exact hm
  · intro d hd
    have h1 : d ∣ 25345 := hd 25345 (by simp [apStep25345, lucasSquare, Square3x3.toList])
    have h2 : d ∣ 38809 := hd 38809 (by simp [apStep25345, lucasSquare, Square3x3.toList])
    have h3 : d ∣ 36265 := hd 36265 (by simp [apStep25345, lucasSquare, Square3x3.toList])
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩
    have hbez : d * (-43295 * k1 - 185856 * k2 + 229152 * k3) = 1 := by
      linear_combination -43295 * hk1.symm - 185856 * hk2.symm + 229152 * hk3.symm
    exact Int.eq_one_or_neg_one_of_mul_eq_one hbez
  · rw [apStep25345, distinct_lucas_iff]; omega
  · intro x hx
    simp only [apStep25345, lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro ⟨r, hr⟩
    dsimp [apStep25345, lucasSquare] at hr
    have hpos : 0 ≤ |r| := abs_nonneg r
    have hsq : |r| ^ 2 = 25345 := by rw [sq_abs]; exact hr.symm
    by_cases hle : |r| ≤ 159
    · nlinarith
    · have hge : 160 ≤ |r| := by omega
      nlinarith

/-- Minimal primitive 6-of-9 non-square-center witness realizing the **hourglass additive mechanism**
`u + v = (u + v)` (`C = 157441`, `u = 135240`, `v = 19800`, magic sum `472323`), with all 6 top-row
and bottom-row entries positive squares and all 3 middle-row entries strictly non-square. -/
def hourglass157441 : Square3x3 :=
  lucasSquare 157441 135240 19800

/-- Full verification of `hourglass157441`: magic sum `472323`, primitive, 9 distinct positive
entries, top row `(149², 559², 371²)`, bottom row `(421², 49², 541²)`, and all 3 middle-row entries
(`272881, 157441, 42001`) non-square. -/
theorem hourglass157441_spec :
    IsMagicSum hourglass157441 472323 ∧
    IsPrimitiveIntSquare hourglass157441 ∧
    AllDistinct hourglass157441 ∧
    (∀ x ∈ hourglass157441.toList, 0 < x) ∧
    ¬ IsSquareInt hourglass157441.a10 ∧ ¬ IsSquareInt hourglass157441.a11 ∧
    ¬ IsSquareInt hourglass157441.a12 ∧
    IsPosSquare hourglass157441.a00 ∧ IsPosSquare hourglass157441.a01 ∧ IsPosSquare hourglass157441.a02 ∧
    IsPosSquare hourglass157441.a20 ∧ IsPosSquare hourglass157441.a21 ∧ IsPosSquare hourglass157441.a22 := by
  have not_sq : ∀ n b : ℤ, b ^ 2 < n → n < (b + 1) ^ 2 → ¬ IsSquareInt n := by
    rintro n b hlo hhi ⟨r, rfl⟩
    have hpos : 0 ≤ |r| := abs_nonneg r
    have habs : |r| ^ 2 = r ^ 2 := sq_abs r
    by_cases hle : |r| ≤ b
    · have hb0 : 0 ≤ b := by nlinarith
      nlinarith
    · have hge : b + 1 ≤ |r| := by omega
      nlinarith
  refine ⟨?_, ?_, ?_, ?_,
    not_sq 272881 522 (by norm_num) (by norm_num),
    not_sq 157441 396 (by norm_num) (by norm_num),
    not_sq 42001 204 (by norm_num) (by norm_num),
    ⟨by unfold hourglass157441 lucasSquare; norm_num, 149, by unfold hourglass157441 lucasSquare; norm_num⟩,
    ⟨by unfold hourglass157441 lucasSquare; norm_num, 559, by unfold hourglass157441 lucasSquare; norm_num⟩,
    ⟨by unfold hourglass157441 lucasSquare; norm_num, 371, by unfold hourglass157441 lucasSquare; norm_num⟩,
    ⟨by unfold hourglass157441 lucasSquare; norm_num, 421, by unfold hourglass157441 lucasSquare; norm_num⟩,
    ⟨by unfold hourglass157441 lucasSquare; norm_num, 49, by unfold hourglass157441 lucasSquare; norm_num⟩,
    ⟨by unfold hourglass157441 lucasSquare; norm_num, 541, by unfold hourglass157441 lucasSquare; norm_num⟩⟩
  · have hm := lucasSquare_isMagicSum 157441 135240 19800
    norm_num at hm; exact hm
  · intro d hd
    have h1 : d ∣ 157441 := hd 157441 (by simp [hourglass157441, lucasSquare, Square3x3.toList])
    have h2 : d ∣ 292681 := hd 292681 (by simp [hourglass157441, lucasSquare, Square3x3.toList])
    have h3 : d ∣ 177241 := hd 177241 (by simp [hourglass157441, lucasSquare, Square3x3.toList])
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩
    have hbez : d * (-405407 * k1 - 69536 * k2 + 474944 * k3) = 1 := by
      linear_combination -405407 * hk1.symm - 69536 * hk2.symm + 474944 * hk3.symm
    exact Int.eq_one_or_neg_one_of_mul_eq_one hbez
  · rw [hourglass157441, distinct_lucas_iff]; omega
  · intro x hx
    simp only [hourglass157441, lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ## 3. Explicit Infinite Non-Proportional Polynomial Family of Non-Square-Center 6-of-9 Grids -/

/-- Auxiliary polynomial leg `w_h(m) = 2 * m * (m + 1)`. -/
def polyWH (m : ℤ) : ℤ := 2 * m * (m + 1)

/-- Auxiliary polynomial leg `z_h(m) = 2 * m ^ 2 - 2 * m - 1`. -/
def polyZH (m : ℤ) : ℤ := 2 * m ^ 2 - 2 * m - 1

/-- Auxiliary polynomial factor `a2_h(m) = 4 * m ^ 2 + 2 * m + 1`. -/
def polyA2H (m : ℤ) : ℤ := 4 * m ^ 2 + 2 * m + 1

/-- First Gaussian leg `p₁(m) = w_h(m) * z_h(m)`. -/
def polyP1 (m : ℤ) : ℤ := polyWH m * polyZH m

/-- First Gaussian co-leg `q₁(m) = 2 * w_h(m) ^ 2 + z_h(m) ^ 2`. -/
def polyQ1 (m : ℤ) : ℤ := 2 * polyWH m ^ 2 + polyZH m ^ 2

/-- Second Gaussian leg `p₂₊(m) = a2_h(m) * z_h(m) - w_h(m) ^ 2`. -/
def polyP2P (m : ℤ) : ℤ := polyA2H m * polyZH m - polyWH m ^ 2

/-- Second Gaussian co-leg `q₂₊(m) = a2_h(m) * w_h(m) + w_h(m) * z_h(m)`. -/
def polyQ2P (m : ℤ) : ℤ := polyA2H m * polyWH m + polyWH m * polyZH m

/-- Third Gaussian leg `r₂₋(m) = a2_h(m) * w_h(m) - w_h(m) * z_h(m)`. -/
def polyR2M (m : ℤ) : ℤ := polyA2H m * polyWH m - polyWH m * polyZH m

/-- Third Gaussian co-leg `q₂₋(m) = w_h(m) ^ 2 + a2_h(m) * z_h(m)`. -/
def polyQ2M (m : ℤ) : ℤ := polyWH m ^ 2 + polyA2H m * polyZH m

/-- Polynomial center `C(m) = p₁(m) ^ 2 + q₁(m) ^ 2`. -/
def polyCenterM (m : ℤ) : ℤ := polyP1 m ^ 2 + polyQ1 m ^ 2

/-- Polynomial step `u(m) = 2 * p₁(m) * q₁(m)`. -/
def polyStepUM (m : ℤ) : ℤ := 2 * polyP1 m * polyQ1 m

/-- Polynomial step `v(m) = r₂₋(m) * q₂₋(m) - p₂₊(m) * q₂₊(m)`. -/
def polyStepVM (m : ℤ) : ℤ := polyR2M m * polyQ2M m - polyP2P m * polyQ2P m

/-- Parameter shift `m(t) = 300 * t + 156` ensuring simultaneously `12 ∣ m(t)` (`C ≡ 1 mod 24`),
`m(t) % 25 = 6` (`C % 25 = 10`, hence non-square), and `7 ≤ m(t)` (`0 < 2 * v < u < u + v < C`). -/
def familyParam (t : ℕ) : ℤ := 300 * (t : ℤ) + 156

/-- Explicit infinite polynomial family of 6-of-9 magic squares with non-square centers. -/
def nonSquareSixFamily (t : ℕ) : Square3x3 :=
  lucasSquare (polyCenterM (familyParam t)) (polyStepUM (familyParam t)) (polyStepVM (familyParam t))

/-- Exact polynomial identity equating all three two-square representations of `polyCenterM m` and
the 3-AP step syzygy `p₂₊ * q₂₊ + r₂₋ * q₂₋ = 2 * p₁ * q₁`. -/
theorem poly_three_pair_identities (m : ℤ) :
    polyP2P m ^ 2 + polyQ2P m ^ 2 = polyCenterM m ∧
    polyR2M m ^ 2 + polyQ2M m ^ 2 = polyCenterM m ∧
    polyP2P m * polyQ2P m + polyR2M m * polyQ2M m = polyStepUM m := by
  unfold polyCenterM polyStepUM polyP1 polyQ1 polyP2P polyQ2P polyR2M polyQ2M polyWH polyZH polyA2H
  exact ⟨by ring, by ring, by ring⟩

/-- Shifted positivity helper with plain integer variable `s ≥ 0`. -/
private theorem poly_bounds_shift (s : ℤ) (hs : 0 ≤ s) :
    0 < polyP1 (7 + s) ∧ polyP1 (7 + s) < polyQ1 (7 + s) ∧
    0 < polyP2P (7 + s) ∧ polyP2P (7 + s) < polyQ2P (7 + s) ∧
    0 < polyR2M (7 + s) ∧ polyR2M (7 + s) < polyQ2M (7 + s) ∧
    0 < polyStepVM (7 + s) ∧ 2 * polyStepVM (7 + s) < polyStepUM (7 + s) ∧
    polyStepUM (7 + s) + polyStepVM (7 + s) < polyCenterM (7 + s) := by
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hs3 : 0 ≤ s ^ 3 := by
    have : s ^ 3 = s * s ^ 2 := by ring
    rw [this]; exact mul_nonneg hs hs2
  have hs4 : 0 ≤ s ^ 4 := by
    have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    rw [this]; exact mul_nonneg hs2 hs2
  have hs5 : 0 ≤ s ^ 5 := by
    have : s ^ 5 = s * s ^ 4 := by ring
    rw [this]; exact mul_nonneg hs hs4
  have hs6 : 0 ≤ s ^ 6 := by
    have : s ^ 6 = s ^ 2 * s ^ 4 := by ring
    rw [this]; exact mul_nonneg hs2 hs4
  have hs7 : 0 ≤ s ^ 7 := by
    have : s ^ 7 = s ^ 3 * s ^ 4 := by ring
    rw [this]; exact mul_nonneg hs3 hs4
  have hs8 : 0 ≤ s ^ 8 := by
    have : s ^ 8 = s ^ 4 * s ^ 4 := by ring
    rw [this]; exact mul_nonneg hs4 hs4
  have hp1 : polyP1 (7 + s) = 4 * s ^ 4 + 112 * s ^ 3 + 1170 * s ^ 2 + 5402 * s + 9296 := by
    unfold polyP1 polyWH polyZH; ring
  have hq1 : polyQ1 (7 + s) - polyP1 (7 + s) =
      8 * s ^ 4 + 232 * s ^ 3 + 2534 * s ^ 2 + 12354 * s + 22681 := by
    unfold polyQ1 polyP1 polyWH polyZH; ring
  have hp2p : polyP2P (7 + s) = 4 * s ^ 4 + 100 * s ^ 3 + 914 * s ^ 2 + 3580 * s + 4969 := by
    unfold polyP2P polyA2H polyZH polyWH; ring
  have hq2p : polyQ2P (7 + s) - polyP2P (7 + s) =
      8 * s ^ 4 + 248 * s ^ 3 + 2866 * s ^ 2 + 14648 * s + 27959 := by
    unfold polyQ2P polyP2P polyA2H polyZH polyWH; ring
  have hr2m : polyR2M (7 + s) = 4 * s ^ 4 + 124 * s ^ 3 + 1440 * s ^ 2 + 7424 * s + 14336 := by
    unfold polyR2M polyA2H polyZH polyWH; ring
  have hq2m : polyQ2M (7 + s) - polyR2M (7 + s) =
      8 * s ^ 4 + 216 * s ^ 3 + 2170 * s ^ 2 + 9596 * s + 15721 := by
    unfold polyQ2M polyR2M polyA2H polyZH polyWH; ring
  have hv : polyStepVM (7 + s) = 256 * s ^ 7 + 12992 * s ^ 6 + 282464 * s ^ 5 +
      3410400 * s ^ 4 + 24695944 * s ^ 3 + 107256268 * s ^ 2 + 258684716 * s + 267277920 := by
    unfold polyStepVM polyR2M polyQ2M polyP2P polyQ2P polyA2H polyZH polyWH; ring
  have hu2v : polyStepUM (7 + s) - 2 * polyStepVM (7 + s) =
      96 * s ^ 8 + 4928 * s ^ 7 + 108784 * s ^ 6 + 1341424 * s ^ 5 + 10019400 * s ^ 4 +
      45733664 * s ^ 3 + 121014236 * s ^ 2 + 158229628 * s + 59960544 := by
    unfold polyStepUM polyStepVM polyP1 polyQ1 polyR2M polyQ2M polyP2P polyQ2P polyA2H polyZH polyWH
    ring
  have h6 : 0 < polyQ2M (7 + s) - polyR2M (7 + s) := by linarith
  have ⟨_, hid2, hid3⟩ := poly_three_pair_identities (7 + s)
  have htop : polyCenterM (7 + s) - (polyStepUM (7 + s) + polyStepVM (7 + s)) =
      (polyQ2M (7 + s) - polyR2M (7 + s)) ^ 2 := by
    unfold polyStepVM
    linear_combination -hid2 + hid3
  have h9 : 0 < (polyQ2M (7 + s) - polyR2M (7 + s)) ^ 2 := sq_pos_of_pos h6
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Positivity and strict step ordering for all `m ≥ 7`. -/
private theorem poly_bounds_of_ge_seven {m : ℤ} (hm : 7 ≤ m) :
    0 < polyP1 m ∧ polyP1 m < polyQ1 m ∧
    0 < polyP2P m ∧ polyP2P m < polyQ2P m ∧
    0 < polyR2M m ∧ polyR2M m < polyQ2M m ∧
    0 < polyStepVM m ∧ 2 * polyStepVM m < polyStepUM m ∧
    polyStepUM m + polyStepVM m < polyCenterM m := by
  have hm_eq : 7 + (m - 7) = m := by omega
  have hb := poly_bounds_shift (m - 7) (by omega)
  rwa [hm_eq] at hb

/-- Modular invariants of `familyParam t`: `C(t) % 24 = 1`, `24 ∣ u(t)`, `24 ∣ v(t)`, and
`C(t) % 25 = 10` (hence `¬ IsSquareInt (C t)` for every `t : ℕ`). -/
theorem nonSquareSixFamily_modular_and_nonsquare (t : ℕ) :
    polyCenterM (familyParam t) % 24 = 1 ∧
    24 ∣ polyStepUM (familyParam t) ∧
    24 ∣ polyStepVM (familyParam t) ∧
    polyCenterM (familyParam t) % 25 = 10 ∧
    ¬ IsSquareInt (polyCenterM (familyParam t)) := by
  set m := familyParam t
  have hm12 : ∃ r : ℤ, m = 12 * r := ⟨25 * (t : ℤ) + 13, by unfold m familyParam; ring⟩
  have hm25 : ∃ q : ℤ, m = 25 * q + 6 := ⟨12 * (t : ℤ) + 6, by unfold m familyParam; ring⟩
  obtain ⟨r, hr⟩ := hm12
  have hwh24 : ∃ k : ℤ, polyWH m = 24 * k := ⟨r * (12 * r + 1), by rw [hr]; unfold polyWH; ring⟩
  obtain ⟨kw, hkw⟩ := hwh24
  have hzh24 : ∃ k : ℤ, polyZH m = 24 * k - 1 := ⟨12 * r ^ 2 - r, by rw [hr]; unfold polyZH; ring⟩
  obtain ⟨kz, hkz⟩ := hzh24
  have hp1_24 : 24 ∣ polyP1 m := ⟨kw * polyZH m, by unfold polyP1; rw [hkw]; ring⟩
  obtain ⟨kp1, hkp1⟩ := hp1_24
  have hq1_24 : ∃ k : ℤ, polyQ1 m = 24 * k + 1 :=
    ⟨48 * kw ^ 2 + 24 * kz ^ 2 - 2 * kz, by unfold polyQ1; rw [hkw, hkz]; ring⟩
  obtain ⟨kq1, hkq1⟩ := hq1_24
  have hC24 : polyCenterM m % 24 = 1 := by
    have hCeq : polyCenterM m = 24 * (24 * kp1 ^ 2 + 24 * kq1 ^ 2 + 2 * kq1) + 1 := by
      unfold polyCenterM; rw [hkp1, hkq1]; ring
    omega
  have hu24 : 24 ∣ polyStepUM m := ⟨2 * kp1 * polyQ1 m, by unfold polyStepUM; rw [hkp1]; ring⟩
  have hv24 : 24 ∣ polyStepVM m := by
    refine ⟨kw * (polyA2H m - polyZH m) * polyQ2M m -
      polyP2P m * kw * (polyA2H m + polyZH m), ?_⟩
    unfold polyStepVM polyR2M polyQ2P; rw [hkw]; ring
  obtain ⟨q, hq⟩ := hm25
  have hC25 : polyCenterM m % 25 = 10 := by
    have hwh25 : ∃ a : ℤ, polyWH m = 25 * a + 9 :=
      ⟨50 * q ^ 2 + 26 * q + 3, by rw [hq]; unfold polyWH; ring⟩
    have hzh25 : ∃ b : ℤ, polyZH m = 25 * b + 9 :=
      ⟨50 * q ^ 2 + 22 * q + 2, by rw [hq]; unfold polyZH; ring⟩
    obtain ⟨a, ha⟩ := hwh25; obtain ⟨b, hb⟩ := hzh25
    have hp1_25 : ∃ c : ℤ, polyP1 m = 25 * c + 6 :=
      ⟨25 * a * b + 9 * a + 9 * b + 3, by unfold polyP1; rw [ha, hb]; ring⟩
    have hq1_25 : ∃ d : ℤ, polyQ1 m = 25 * d + 18 :=
      ⟨50 * a ^ 2 + 36 * a + 25 * b ^ 2 + 18 * b + 9, by unfold polyQ1; rw [ha, hb]; ring⟩
    obtain ⟨c, hc⟩ := hp1_25; obtain ⟨d, hd⟩ := hq1_25
    have hCeq25 : polyCenterM m = 25 * (25 * c ^ 2 + 12 * c + 25 * d ^ 2 + 36 * d + 14) + 10 := by
      unfold polyCenterM; rw [hc, hd]; ring
    omega
  have hnotSq : ¬ IsSquareInt (polyCenterM m) := by
    rintro ⟨s, hs⟩
    have h5 : 5 ∣ s ^ 2 := by omega
    have h5s : 5 ∣ s := Int.Prime.dvd_pow' (by decide) h5
    rcases h5s with ⟨w, rfl⟩
    have h25 : (5 * w) ^ 2 % 25 = 0 := by
      have : (5 * w) ^ 2 = 25 * w ^ 2 := by ring
      omega
    omega
  exact ⟨hC24, hu24, hv24, hC25, hnotSq⟩

/-- Abstract distinctness and positivity helper from `0 < v`, `2 * v < u`, and `u + v < C`. -/
private theorem lucas_distinct_and_pos_of_step_order {C u v : ℤ}
    (hv : 0 < v) (h2vu : 2 * v < u) (huvC : u + v < C) :
    AllDistinct (lucasSquare C u v) ∧ ∀ x ∈ (lucasSquare C u v).toList, 0 < x := by
  refine ⟨?_, ?_⟩
  · rw [distinct_lucas_iff]; omega
  · intro x hx
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Abstract non-negativity of `a - b` when `0 < b < a`. -/
private theorem sq_pos_sub_of_lt {a b : ℤ} (h : b < a) : 0 < (a - b) ^ 2 :=
  sq_pos_of_pos (sub_pos.mpr h)

/-- Abstract positivity of `(a + b) ^ 2` when `0 < b` and `b < a`. -/
private theorem sq_pos_add_of_pos_lt {a b : ℤ} (hb : 0 < b) (h : b < a) : 0 < (a + b) ^ 2 :=
  sq_pos_of_pos (by omega)

/-- **Infinite Family Verification Theorem**: for EVERY `t : ℕ`, `nonSquareSixFamily t` is a `3 × 3`
magic square of 9 distinct positive integers with provably non-square center and 6 positive-square
perimeter entries (`a00, a01, a10, a12, a21, a22`). -/
theorem nonSquareSixFamily_spec (t : ℕ) :
    IsMagicSum (nonSquareSixFamily t) (3 * (nonSquareSixFamily t).a11) ∧
    AllDistinct (nonSquareSixFamily t) ∧
    (∀ x ∈ (nonSquareSixFamily t).toList, 0 < x) ∧
    ¬ IsSquareInt (nonSquareSixFamily t).a11 ∧
    IsPosSquare (nonSquareSixFamily t).a00 ∧ IsPosSquare (nonSquareSixFamily t).a01 ∧
    IsPosSquare (nonSquareSixFamily t).a10 ∧ IsPosSquare (nonSquareSixFamily t).a12 ∧
    IsPosSquare (nonSquareSixFamily t).a21 ∧ IsPosSquare (nonSquareSixFamily t).a22 := by
  have hm7 : 7 ≤ familyParam t := by unfold familyParam; omega
  obtain ⟨hp1, hpq1, hp2p, hpq2p, hr2m, hrq2m, hv, h2vu, huvC⟩ := poly_bounds_of_ge_seven hm7
  obtain ⟨hid1, hid2, hid3⟩ := poly_three_pair_identities (familyParam t)
  obtain ⟨_, _, _, _, hnotSq⟩ := nonSquareSixFamily_modular_and_nonsquare t
  obtain ⟨hdist, hpos⟩ := lucas_distinct_and_pos_of_step_order hv h2vu huvC
  have ea00 : (nonSquareSixFamily t).a00 =
      (polyQ1 (familyParam t) - polyP1 (familyParam t)) ^ 2 := by
    dsimp [nonSquareSixFamily, lucasSquare]; unfold polyCenterM polyStepUM; ring
  have ea22 : (nonSquareSixFamily t).a22 =
      (polyQ1 (familyParam t) + polyP1 (familyParam t)) ^ 2 := by
    dsimp [nonSquareSixFamily, lucasSquare]; unfold polyCenterM polyStepUM; ring
  have ea01 : (nonSquareSixFamily t).a01 =
      (polyQ2M (familyParam t) + polyR2M (familyParam t)) ^ 2 := by
    dsimp [nonSquareSixFamily, lucasSquare]; unfold polyStepVM
    linear_combination -hid2 - hid3
  have ea21 : (nonSquareSixFamily t).a21 =
      (polyQ2M (familyParam t) - polyR2M (familyParam t)) ^ 2 := by
    dsimp [nonSquareSixFamily, lucasSquare]; unfold polyStepVM
    linear_combination -hid2 + hid3
  have ea10 : (nonSquareSixFamily t).a10 =
      (polyQ2P (familyParam t) + polyP2P (familyParam t)) ^ 2 := by
    dsimp [nonSquareSixFamily, lucasSquare]; unfold polyStepVM
    linear_combination -hid1 - hid3
  have ea12 : (nonSquareSixFamily t).a12 =
      (polyQ2P (familyParam t) - polyP2P (familyParam t)) ^ 2 := by
    dsimp [nonSquareSixFamily, lucasSquare]; unfold polyStepVM
    linear_combination -hid1 + hid3
  exact ⟨lucasSquare_isMagicSum _ _ _, hdist, hpos, hnotSq,
    ⟨ea00.symm ▸ sq_pos_sub_of_lt hpq1, _, ea00⟩,
    ⟨ea01.symm ▸ sq_pos_add_of_pos_lt hr2m hrq2m, _, ea01⟩,
    ⟨ea10.symm ▸ sq_pos_add_of_pos_lt hp2p hpq2p, _, ea10⟩,
    ⟨ea12.symm ▸ sq_pos_sub_of_lt hpq2p, _, ea12⟩,
    ⟨ea21.symm ▸ sq_pos_sub_of_lt hrq2m, _, ea21⟩,
    ⟨ea22.symm ▸ sq_pos_add_of_pos_lt hp1 hpq1, _, ea22⟩⟩

/-- Strict ratio monotonicity helper over plain integers `7 ≤ m₁ < m₂` (zero `nlinarith`). -/
private theorem poly_ratio_strictMono_of_ge_seven {m₁ m₂ : ℤ} (hm₁ : 7 ≤ m₁) (hm_lt : m₁ < m₂) :
    polyStepUM m₁ * polyCenterM m₂ < polyStepUM m₂ * polyCenterM m₁ := by
  have hm₂ : 7 ≤ m₂ := by omega
  obtain ⟨hp1₁, hpq1₁, _, _, _, _, _, _, _⟩ := poly_bounds_of_ge_seven hm₁
  obtain ⟨hp1₂, hpq1₂, _, _, _, _, _, _, _⟩ := poly_bounds_of_ge_seven hm₂
  have hzw_eq : polyZH m₂ * polyWH m₁ - polyZH m₁ * polyWH m₂ =
      2 * (m₂ - m₁) * (4 * (m₁ * m₂) + m₁ + m₂ + 1) := by
    unfold polyZH polyWH; ring
  have hm12_pos : 0 < m₁ * m₂ := mul_pos (by omega) (by omega)
  have hzw_pos : 0 < polyZH m₂ * polyWH m₁ - polyZH m₁ * polyWH m₂ := by
    rw [hzw_eq]
    exact mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  have hwz₁ : polyZH m₁ < polyWH m₁ := by
    have hdiff : polyWH m₁ - polyZH m₁ = 4 * m₁ + 1 := by unfold polyWH polyZH; ring
    omega
  have hwz₂ : polyZH m₂ < polyWH m₂ := by
    have hdiff : polyWH m₂ - polyZH m₂ = 4 * m₂ + 1 := by unfold polyWH polyZH; ring
    omega
  have hzh₁_pos : 0 < polyZH m₁ := by
    have hfac : polyZH m₁ = 2 * (m₁ * (m₁ - 1)) - 1 := by unfold polyZH; ring
    have hprod : 0 < m₁ * (m₁ - 1) := mul_pos (by omega) (by omega)
    omega
  have hzh₂_pos : 0 < polyZH m₂ := by
    have hfac : polyZH m₂ = 2 * (m₂ * (m₂ - 1)) - 1 := by unfold polyZH; ring
    have hprod : 0 < m₂ * (m₂ - 1) := mul_pos (by omega) (by omega)
    omega
  have hzz_lt_ww : polyZH m₁ * polyZH m₂ < polyWH m₁ * polyWH m₂ :=
    mul_lt_mul'' hwz₁ hwz₂ hzh₁_pos.le hzh₂_pos.le
  have hww_pos : 0 < polyWH m₁ * polyWH m₂ :=
    mul_pos (hzh₁_pos.trans hwz₁) (hzh₂_pos.trans hwz₂)
  have hwz_prod : 0 < 2 * polyWH m₁ * polyWH m₂ - polyZH m₁ * polyZH m₂ := by
    have h2 : 2 * polyWH m₁ * polyWH m₂ = polyWH m₁ * polyWH m₂ + polyWH m₁ * polyWH m₂ := by ring
    omega
  have hpq_eq : polyP1 m₂ * polyQ1 m₁ - polyP1 m₁ * polyQ1 m₂ =
      (polyZH m₂ * polyWH m₁ - polyZH m₁ * polyWH m₂) *
      (2 * polyWH m₁ * polyWH m₂ - polyZH m₁ * polyZH m₂) := by
    unfold polyP1 polyQ1; ring
  have hpq_pos : 0 < polyP1 m₂ * polyQ1 m₁ - polyP1 m₁ * polyQ1 m₂ := by
    rw [hpq_eq]; exact mul_pos hzw_pos hwz_prod
  have hqq_pos : 0 < polyQ1 m₁ * polyQ1 m₂ - polyP1 m₁ * polyP1 m₂ :=
    sub_pos.mpr (mul_lt_mul'' hpq1₁ hpq1₂ hp1₁.le hp1₂.le)
  have huC_eq : polyStepUM m₂ * polyCenterM m₁ - polyStepUM m₁ * polyCenterM m₂ =
      2 * (polyP1 m₂ * polyQ1 m₁ - polyP1 m₁ * polyQ1 m₂) *
      (polyQ1 m₁ * polyQ1 m₂ - polyP1 m₁ * polyP1 m₂) := by
    unfold polyStepUM polyCenterM; ring
  have hprod_pos : 0 < 2 * (polyP1 m₂ * polyQ1 m₁ - polyP1 m₁ * polyQ1 m₂) *
      (polyQ1 m₁ * polyQ1 m₂ - polyP1 m₁ * polyP1 m₂) :=
    mul_pos (mul_pos (by norm_num) hpq_pos) hqq_pos
  exact sub_pos.mp (huC_eq ▸ hprod_pos)

/-- **Strict Step-to-Center Ratio Monotonicity**: for `t₁ < t₂`,
`u(t₁) * C(t₂) < u(t₂) * C(t₁)` by exact three-stage polynomial cross-multiplication. -/
theorem nonSquareSixFamily_ratio_strictMono {t₁ t₂ : ℕ} (hlt : t₁ < t₂) :
    polyStepUM (familyParam t₁) * polyCenterM (familyParam t₂) <
      polyStepUM (familyParam t₂) * polyCenterM (familyParam t₁) :=
  poly_ratio_strictMono_of_ge_seven (by unfold familyParam; omega) (by unfold familyParam; omega)

/-- Abstract cross-proportionality helper avoiding unfolding `polyCenterM`. -/
private theorem not_proportional_of_cross_ne {C₁ u₁ C₂ u₂ α β : ℤ}
    (hα : α ≠ 0) (hc : α * C₁ = β * C₂) (hd : α * (C₁ + u₁) = β * (C₂ + u₂))
    (hne : u₁ * C₂ ≠ u₂ * C₁) : False := by
  have hu : α * u₁ = β * u₂ := by linarith
  have hcross : α * (u₁ * C₂ - u₂ * C₁) = 0 := by
    linear_combination C₂ * hu - u₂ * hc
  rcases mul_eq_zero.mp hcross with rfl | hzero
  · exact hα rfl
  · exact hne (sub_eq_zero.mp hzero)

/-- **Pairwise Scaling / Projective Inequivalence Across the Infinite Family**:
no two distinct members `nonSquareSixFamily t₁` and `nonSquareSixFamily t₂` (`t₁ ≠ t₂`) share a
nonzero integer scaling `α * a11(t₁) = β * a11(t₂)` and `α * a22(t₁) = β * a22(t₂)`. -/
theorem nonSquareSixFamily_not_proportional {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂)
    (α β : ℤ) (hα : α ≠ 0)
    (hc : α * (nonSquareSixFamily t₁).a11 = β * (nonSquareSixFamily t₂).a11)
    (hd : α * (nonSquareSixFamily t₁).a22 = β * (nonSquareSixFamily t₂).a22) : False := by
  have hcross_ne : polyStepUM (familyParam t₁) * polyCenterM (familyParam t₂) ≠
      polyStepUM (familyParam t₂) * polyCenterM (familyParam t₁) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (nonSquareSixFamily_ratio_strictMono hlt)
    · exact ne_of_gt (nonSquareSixFamily_ratio_strictMono hgt)
  exact not_proportional_of_cross_ne hα hc hd hcross_ne

end MagicSquared.Geometry.NonSquareCenterNearMissGeometry
