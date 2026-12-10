import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Missing-Center Perimeter-Square Magic Grids and 6-of-9 Non-Square-Center Witnesses

This file studies `3×3` magic squares in which the center entry `C = S.a11` is not required to be
a square while perimeter entries `(i, j) ≠ (1, 1)` are positive perfect squares:

1. **Perimeter positive-square predicate (`AllPerimeterPositiveSquares`)**:
   - Equivalence with list membership on `perimeterList` and entrywise indexing `(i, j) ≠ (1, 1)`,
   - Decomposition `AllPositiveSquares S ↔ IsPosSquare S.a11 ∧ AllPerimeterPositiveSquares S`,
   - `D₄` dihedral invariance (`reflectH`, `transpose`, `rot90`, `reflectV`),
   - Automatic positivity `0 < C` and equivalence `AllDistinct S ↔ (perimeterList S).Nodup` on any
     magic square (`IsMagicSum S M`).

2. **Coupled two-square characterizations of 8-of-9 missing-center magic squares**:
   - Equivalence between `AllPerimeterPositiveSquares (lucasSquare C u v)` and four positive-root
     decompositions `2 * C = r_k ^ 2 + s_k ^ 2` (`k = 1, 2, 3, 4`) with `r₁ ^ 2 - s₁ ^ 2 = 2 * u`,
     `r₂ ^ 2 - s₂ ^ 2 = 2 * v`, `r₃ ^ 2 - s₃ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) + (r₂ ^ 2 - s₂ ^ 2)`, and
     `r₄ ^ 2 - s₄ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) - (r₂ ^ 2 - s₂ ^ 2)`, together with parameter-free
     existential and distinctness-preserving forms,
   - Parity reduction `q_k = (r_k + s_k) / 2`, `p_k = (r_k - s_k) / 2` equating
     `AllPerimeterPositiveSquares (lucasSquare C u v)` with four decompositions `C = p_k ^ 2 + q_k ^ 2`
     satisfying `u = 2 * p₁ * q₁`, `v = 2 * p₂ * q₂`, `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, and
     `p₄ * q₄ = p₁ * q₁ - p₂ * q₂`.

3. **Explicit primitive 6-of-9 magic squares with non-square center**:
   - `missingCenter1105` (`C = 1105 = 5 · 13 · 17`, `u = 840`, `v = 264`, magic sum `3315`):
     primitive (`a21 = 1`, Bézout `1105 - 840 - 264 = 1`), distinct positive integers, non-square
     center `1105`, realizing three coupled `2 * C = r_k ^ 2 + s_k ^ 2` antipodal pairs (`47² + 1²`,
     `41² + 23²`, `37² + 29²`) so 6 perimeter entries are positive squares,
   - `missingCenter145` (`C = 145 = 5 · 29`, `u = 120`, `v = 24`, magic sum `435`): minimal-center
     primitive 6-of-9 witness with non-square center `145` and an all-square top row (`5², 17², 11²`).
-/

namespace MagicSquared.Geometry.MissingCenterEightSquares

/-! ## 1. Perimeter Positive-Square Predicate and Structural Lemmas -/

/-- Row-major list of the 8 perimeter (non-center) entries of `S : Square3x3`. -/
def perimeterList (S : Square3x3) : List ℤ :=
  [S.a00, S.a01, S.a02, S.a10, S.a12, S.a20, S.a21, S.a22]

/-- All 8 perimeter entries of `S` (all cells except `a11`) are positive perfect squares. -/
def AllPerimeterPositiveSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a00 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧
  IsPosSquare S.a10 ∧ IsPosSquare S.a12 ∧
  IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧ IsPosSquare S.a22

/-- An integer grid `S` is primitive if only `±1` divide all 9 entries of `S`. -/
def IsPrimitiveIntSquare (S : Square3x3) : Prop :=
  ∀ d : ℤ, (∀ x ∈ S.toList, d ∣ x) → d = 1 ∨ d = -1

/-- List-membership characterization of `AllPerimeterPositiveSquares`. -/
theorem allPerimeterPositiveSquares_iff_mem_perimeterList (S : Square3x3) :
    AllPerimeterPositiveSquares S ↔ ∀ x ∈ perimeterList S, IsPosSquare x := by
  unfold AllPerimeterPositiveSquares perimeterList
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h00, h01, h02, h10, h12, h20, h21, h22⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
           h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

/-- Coordinate characterization of `AllPerimeterPositiveSquares` over `(i, j) ≠ (1, 1)`. -/
theorem allPerimeterPositiveSquares_iff_entry (S : Square3x3) :
    AllPerimeterPositiveSquares S ↔
      ∀ i j : Fin 3, (i, j) ≠ (1, 1) → IsPosSquare (S.entry i j) := by
  unfold AllPerimeterPositiveSquares
  constructor
  · rintro ⟨h00, h01, h02, h10, h12, h20, h21, h22⟩ ⟨i, hi⟩ ⟨j, hj⟩ hne
    match i, hi, j, hj with
    | 0, _, 0, _ => exact h00
    | 0, _, 1, _ => exact h01
    | 0, _, 2, _ => exact h02
    | 1, _, 0, _ => exact h10
    | 1, _, 1, _ => exact False.elim (hne rfl)
    | 1, _, 2, _ => exact h12
    | 2, _, 0, _ => exact h20
    | 2, _, 1, _ => exact h21
    | 2, _, 2, _ => exact h22
  · intro h
    exact ⟨h 0 0 (by decide), h 0 1 (by decide), h 0 2 (by decide),
           h 1 0 (by decide), h 1 2 (by decide),
           h 2 0 (by decide), h 2 1 (by decide), h 2 2 (by decide)⟩

/-- `AllPositiveSquares S` splits into `IsPosSquare S.a11` and `AllPerimeterPositiveSquares S`. -/
theorem allPositiveSquares_iff_center_and_perimeter (S : Square3x3) :
    AllPositiveSquares S ↔ IsPosSquare S.a11 ∧ AllPerimeterPositiveSquares S := by
  unfold AllPositiveSquares Square3x3.toList AllPerimeterPositiveSquares
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
           h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨h11, h00, h01, h02, h10, h12, h20, h21, h22⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem reflectH_preserves_perimeterSquares (S : Square3x3) :
    AllPerimeterPositiveSquares S.reflectH ↔ AllPerimeterPositiveSquares S := by
  unfold AllPerimeterPositiveSquares Square3x3.reflectH
  dsimp only
  tauto

theorem transpose_preserves_perimeterSquares (S : Square3x3) :
    AllPerimeterPositiveSquares S.transpose ↔ AllPerimeterPositiveSquares S := by
  unfold AllPerimeterPositiveSquares Square3x3.transpose
  dsimp only
  tauto

theorem rot90_preserves_perimeterSquares (S : Square3x3) :
    AllPerimeterPositiveSquares S.rot90 ↔ AllPerimeterPositiveSquares S := by
  rw [Square3x3.rot90_eq_reflectH_transpose, reflectH_preserves_perimeterSquares,
    transpose_preserves_perimeterSquares]

theorem reflectV_preserves_perimeterSquares (S : Square3x3) :
    AllPerimeterPositiveSquares S.reflectV ↔ AllPerimeterPositiveSquares S := by
  rw [Square3x3.reflectV_eq_rot90_rot90_reflectH, rot90_preserves_perimeterSquares,
    rot90_preserves_perimeterSquares, reflectH_preserves_perimeterSquares]

/-- Positive perimeter squares force the center `C` to be strictly positive, even when `C` is not
a perfect square. -/
theorem center_pos_of_allPerimeterPositiveSquares_lucas {C u v : ℤ}
    (h : AllPerimeterPositiveSquares (lucasSquare C u v)) : 0 < C := by
  have h00 : 0 < C - u := h.1.1
  have h22 : 0 < C + u := h.2.2.2.2.2.2.2.1
  linarith

/-- In any magic square, all 9 entries are distinct if and only if the 8 perimeter entries are
distinct, because any perimeter collision with `a11` forces its antipodal partner to equal `a11`. -/
theorem allDistinct_lucas_iff_perimeterList_nodup (C u v : ℤ) :
    AllDistinct (lucasSquare C u v) ↔ (perimeterList (lucasSquare C u v)).Nodup := by
  rw [distinct_lucas_iff]
  unfold perimeterList lucasSquare
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_⟩,
      ?_⟩ <;> omega
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩,
      ⟨h8, h9, h10, h11, h12, h13⟩,
      ⟨h14, h15, h16, h17, h18⟩,
      ⟨h19, h20, h21, h22⟩,
      ⟨h23, h24, h25⟩,
      ⟨h26, h27⟩,
      h28⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 2. Equivalence with Four Coupled Representations of `2 * C = r_k^2 + s_k^2` -/

/-- **Parametrized Missing-Center Equivalence**: the 8 perimeter entries of `lucasSquare C u v`
are positive squares if and only if `2 * C` admits 4 positive-root sum-of-two-squares
representations `2 * C = r_k ^ 2 + s_k ^ 2` whose difference-of-squares steps satisfy
`r₁ ^ 2 - s₁ ^ 2 = 2 * u`, `r₂ ^ 2 - s₂ ^ 2 = 2 * v`,
`r₃ ^ 2 - s₃ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) + (r₂ ^ 2 - s₂ ^ 2)`, and
`r₄ ^ 2 - s₄ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) - (r₂ ^ 2 - s₂ ^ 2)`. -/
theorem allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps (C u v : ℤ) :
    AllPerimeterPositiveSquares (lucasSquare C u v) ↔
      ∃ r₁ s₁ r₂ s₂ r₃ s₃ r₄ s₄ : ℤ,
        0 < r₁ ∧ 0 < s₁ ∧ 0 < r₂ ∧ 0 < s₂ ∧
        0 < r₃ ∧ 0 < s₃ ∧ 0 < r₄ ∧ 0 < s₄ ∧
        2 * C = r₁ ^ 2 + s₁ ^ 2 ∧
        2 * C = r₂ ^ 2 + s₂ ^ 2 ∧
        2 * C = r₃ ^ 2 + s₃ ^ 2 ∧
        2 * C = r₄ ^ 2 + s₄ ^ 2 ∧
        r₁ ^ 2 - s₁ ^ 2 = 2 * u ∧
        r₂ ^ 2 - s₂ ^ 2 = 2 * v ∧
        r₃ ^ 2 - s₃ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) + (r₂ ^ 2 - s₂ ^ 2) ∧
        r₄ ^ 2 - s₄ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) - (r₂ ^ 2 - s₂ ^ 2) := by
  unfold AllPerimeterPositiveSquares lucasSquare
  simp only [isPosSquare_iff_exists_pos_root]
  constructor
  · rintro ⟨⟨s₁, hs₁, es₁⟩, ⟨r₃, hr₃, er₃⟩, ⟨s₂, hs₂, es₂⟩, ⟨r₄, hr₄, er₄⟩,
            ⟨s₄, hs₄, es₄⟩, ⟨r₂, hr₂, er₂⟩, ⟨s₃, hs₃, es₃⟩, ⟨r₁, hr₁, er₁⟩⟩
    refine ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
      hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
      by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
            hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
            hc₁, hc₂, hc₃, hc₄, hu, hv, hsum, hdiff⟩
    exact ⟨⟨s₁, hs₁, by linarith⟩, ⟨r₃, hr₃, by linarith⟩,
           ⟨s₂, hs₂, by linarith⟩, ⟨r₄, hr₄, by linarith⟩,
           ⟨s₄, hs₄, by linarith⟩, ⟨r₂, hr₂, by linarith⟩,
           ⟨s₃, hs₃, by linarith⟩, ⟨r₁, hr₁, by linarith⟩⟩

/-- **Existential Missing-Center Equivalence**: a center `C` supports a Lucas magic square whose
8 perimeter entries are positive squares if and only if `2 * C` admits 4 positive-root
representations `2 * C = r_k ^ 2 + s_k ^ 2` coupled by
`r₃ ^ 2 - s₃ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) + (r₂ ^ 2 - s₂ ^ 2)` and
`r₄ ^ 2 - s₄ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) - (r₂ ^ 2 - s₂ ^ 2)`. -/
theorem exists_lucas_allPerimeterPositiveSquares_iff_four_reps (C : ℤ) :
    (∃ u v : ℤ, AllPerimeterPositiveSquares (lucasSquare C u v)) ↔
      ∃ r₁ s₁ r₂ s₂ r₃ s₃ r₄ s₄ : ℤ,
        0 < r₁ ∧ 0 < s₁ ∧ 0 < r₂ ∧ 0 < s₂ ∧
        0 < r₃ ∧ 0 < s₃ ∧ 0 < r₄ ∧ 0 < s₄ ∧
        2 * C = r₁ ^ 2 + s₁ ^ 2 ∧
        2 * C = r₂ ^ 2 + s₂ ^ 2 ∧
        2 * C = r₃ ^ 2 + s₃ ^ 2 ∧
        2 * C = r₄ ^ 2 + s₄ ^ 2 ∧
        r₃ ^ 2 - s₃ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) + (r₂ ^ 2 - s₂ ^ 2) ∧
        r₄ ^ 2 - s₄ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) - (r₂ ^ 2 - s₂ ^ 2) := by
  constructor
  · rintro ⟨u, v, h⟩
    rcases (allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps C u v).mp h with
      ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
       hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
       hc₁, hc₂, hc₃, hc₄, _, _, hsum, hdiff⟩
    exact ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
      hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
      hc₁, hc₂, hc₃, hc₄, hsum, hdiff⟩
  · rintro ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
            hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
            hc₁, hc₂, hc₃, hc₄, hsum, hdiff⟩
    refine ⟨C - s₁ ^ 2, C - s₂ ^ 2, ?_⟩
    rw [allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps]
    exact ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
      hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
      hc₁, hc₂, hc₃, hc₄, by linarith, by linarith, hsum, hdiff⟩

/-- **Distinct Missing-Center 8-Square Magic Characterization**: a `3×3` magic square of 9
distinct entries with center `C` and 8 positive-square perimeter entries exists if and only if
`2 * C` admits 4 positive-root decompositions `2 * C = r_k ^ 2 + s_k ^ 2` satisfying the sum/diff
coupling with all 8 squares pairwise distinct. -/
theorem exists_distinct_perimeter_squares_magic_iff_four_reps (C : ℤ) :
    (∃ S : Square3x3, S.a11 = C ∧ (∃ M : ℤ, IsMagicSum S M) ∧
        AllDistinct S ∧ AllPerimeterPositiveSquares S) ↔
      ∃ r₁ s₁ r₂ s₂ r₃ s₃ r₄ s₄ : ℤ,
        0 < r₁ ∧ 0 < s₁ ∧ 0 < r₂ ∧ 0 < s₂ ∧
        0 < r₃ ∧ 0 < s₃ ∧ 0 < r₄ ∧ 0 < s₄ ∧
        2 * C = r₁ ^ 2 + s₁ ^ 2 ∧
        2 * C = r₂ ^ 2 + s₂ ^ 2 ∧
        2 * C = r₃ ^ 2 + s₃ ^ 2 ∧
        2 * C = r₄ ^ 2 + s₄ ^ 2 ∧
        r₃ ^ 2 - s₃ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) + (r₂ ^ 2 - s₂ ^ 2) ∧
        r₄ ^ 2 - s₄ ^ 2 = (r₁ ^ 2 - s₁ ^ 2) - (r₂ ^ 2 - s₂ ^ 2) ∧
        [s₁ ^ 2, r₃ ^ 2, s₂ ^ 2, r₄ ^ 2, s₄ ^ 2, r₂ ^ 2, s₃ ^ 2, r₁ ^ 2].Nodup := by
  constructor
  · rintro ⟨S, hC, ⟨M, hM⟩, hdist, hperim⟩
    have hS : S = lucasSquare C (S.a22 - C) (S.a20 - C) := by
      have hluc := ((isMagic_iff_lucas S M).mp hM).2
      rwa [hC] at hluc
    rw [hS] at hdist hperim
    have hnodup := (allDistinct_lucas_iff_perimeterList_nodup C (S.a22 - C) (S.a20 - C)).mp hdist
    rcases (allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps
        C (S.a22 - C) (S.a20 - C)).mp hperim with
      ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
       hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
       hc₁, hc₂, hc₃, hc₄, hu, hv, hsum, hdiff⟩
    refine ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
      hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
      hc₁, hc₂, hc₃, hc₄, hsum, hdiff, ?_⟩
    have e1 : C - (S.a22 - C) = s₁ ^ 2 := by linarith
    have e2 : C + (S.a22 - C) + (S.a20 - C) = r₃ ^ 2 := by linarith
    have e3 : C - (S.a20 - C) = s₂ ^ 2 := by linarith
    have e4 : C + (S.a22 - C) - (S.a20 - C) = r₄ ^ 2 := by linarith
    have e5 : C - (S.a22 - C) + (S.a20 - C) = s₄ ^ 2 := by linarith
    have e6 : C + (S.a20 - C) = r₂ ^ 2 := by linarith
    have e7 : C - (S.a22 - C) - (S.a20 - C) = s₃ ^ 2 := by linarith
    have e8 : C + (S.a22 - C) = r₁ ^ 2 := by linarith
    have hlist : perimeterList (lucasSquare C (S.a22 - C) (S.a20 - C)) =
        [s₁ ^ 2, r₃ ^ 2, s₂ ^ 2, r₄ ^ 2, s₄ ^ 2, r₂ ^ 2, s₃ ^ 2, r₁ ^ 2] := by
      unfold perimeterList lucasSquare
      dsimp only
      rw [e2, e4, e5, e7, e1, e3, e6, e8]
    rwa [← hlist]
  · rintro ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
            hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
            hc₁, hc₂, hc₃, hc₄, hsum, hdiff, hnodup⟩
    refine ⟨lucasSquare C (C - s₁ ^ 2) (C - s₂ ^ 2), rfl,
      ⟨3 * C, lucasSquare_isMagicSum C (C - s₁ ^ 2) (C - s₂ ^ 2)⟩, ?_, ?_⟩
    · rw [allDistinct_lucas_iff_perimeterList_nodup]
      have e1 : C - (C - s₁ ^ 2) = s₁ ^ 2 := by linarith
      have e2 : C + (C - s₁ ^ 2) + (C - s₂ ^ 2) = r₃ ^ 2 := by linarith
      have e3 : C - (C - s₂ ^ 2) = s₂ ^ 2 := by linarith
      have e4 : C + (C - s₁ ^ 2) - (C - s₂ ^ 2) = r₄ ^ 2 := by linarith
      have e5 : C - (C - s₁ ^ 2) + (C - s₂ ^ 2) = s₄ ^ 2 := by linarith
      have e6 : C + (C - s₂ ^ 2) = r₂ ^ 2 := by linarith
      have e7 : C - (C - s₁ ^ 2) - (C - s₂ ^ 2) = s₃ ^ 2 := by linarith
      have e8 : C + (C - s₁ ^ 2) = r₁ ^ 2 := by linarith
      have hlist : perimeterList (lucasSquare C (C - s₁ ^ 2) (C - s₂ ^ 2)) =
          [s₁ ^ 2, r₃ ^ 2, s₂ ^ 2, r₄ ^ 2, s₄ ^ 2, r₂ ^ 2, s₃ ^ 2, r₁ ^ 2] := by
        unfold perimeterList lucasSquare
        dsimp only
        rw [e2, e4, e5, e7, e1, e3, e6, e8]
      rwa [hlist]
    · rw [allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps]
      exact ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
        hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
        hc₁, hc₂, hc₃, hc₄, by linarith, by linarith, hsum, hdiff⟩

/-- Parity-halving lemma: any integer representation `2 * C = r ^ 2 + s ^ 2` arises from
`r = q + p`, `s = q - p` with `C = p ^ 2 + q ^ 2` and `r ^ 2 - s ^ 2 = 4 * p * q`. -/
theorem center_sum_two_squares_of_two_mul_rep {C r s : ℤ}
    (hc : 2 * C = r ^ 2 + s ^ 2) :
    ∃ p q : ℤ, q + p = r ∧ q - p = s ∧ C = p ^ 2 + q ^ 2 ∧ r ^ 2 - s ^ 2 = 4 * p * q := by
  have hrdiv : 2 * (r / 2) + r % 2 = r := Int.ediv_add_emod r 2
  have hsdiv : 2 * (s / 2) + s % 2 = s := Int.ediv_add_emod s 2
  rcases Int.emod_two_eq_zero_or_one r with hrm | hrm <;>
    rcases Int.emod_two_eq_zero_or_one s with hsm | hsm
  · rw [hrm] at hrdiv
    rw [hsm] at hsdiv
    refine ⟨r / 2 - s / 2, r / 2 + s / 2, by omega, by omega, ?_, ?_⟩
    · have hc' : (2 * (r / 2) + 0) ^ 2 + (2 * (s / 2) + 0) ^ 2 = 2 * C := by
        rw [hrdiv, hsdiv, hc]
      have hid : 2 * ((r / 2 - s / 2) ^ 2 + (r / 2 + s / 2) ^ 2) =
          (2 * (r / 2) + 0) ^ 2 + (2 * (s / 2) + 0) ^ 2 := by ring
      linarith
    · have hr' : r = (r / 2 + s / 2) + (r / 2 - s / 2) := by omega
      have hs' : s = (r / 2 + s / 2) - (r / 2 - s / 2) := by omega
      calc r ^ 2 - s ^ 2
          = ((r / 2 + s / 2) + (r / 2 - s / 2)) ^ 2 -
            ((r / 2 + s / 2) - (r / 2 - s / 2)) ^ 2 := by rw [← hr', ← hs']
        _ = 4 * (r / 2 - s / 2) * (r / 2 + s / 2) := by ring
  · exfalso
    rw [hrm] at hrdiv
    rw [hsm] at hsdiv
    have hc' : (2 * (r / 2) + 0) ^ 2 + (2 * (s / 2) + 1) ^ 2 = 2 * C := by
      rw [hrdiv, hsdiv, hc]
    have hexp : (2 * (r / 2) + 0) ^ 2 + (2 * (s / 2) + 1) ^ 2 =
        2 * (2 * (r / 2) ^ 2 + 2 * (s / 2) ^ 2 + 2 * (s / 2)) + 1 := by ring
    omega
  · exfalso
    rw [hrm] at hrdiv
    rw [hsm] at hsdiv
    have hc' : (2 * (r / 2) + 1) ^ 2 + (2 * (s / 2) + 0) ^ 2 = 2 * C := by
      rw [hrdiv, hsdiv, hc]
    have hexp : (2 * (r / 2) + 1) ^ 2 + (2 * (s / 2) + 0) ^ 2 =
        2 * (2 * (r / 2) ^ 2 + 2 * (r / 2) + 2 * (s / 2) ^ 2) + 1 := by ring
    omega
  · rw [hrm] at hrdiv
    rw [hsm] at hsdiv
    refine ⟨r / 2 - s / 2, r / 2 + s / 2 + 1, by omega, by omega, ?_, ?_⟩
    · have hc' : (2 * (r / 2) + 1) ^ 2 + (2 * (s / 2) + 1) ^ 2 = 2 * C := by
        rw [hrdiv, hsdiv, hc]
      have hid : 2 * ((r / 2 - s / 2) ^ 2 + (r / 2 + s / 2 + 1) ^ 2) =
          (2 * (r / 2) + 1) ^ 2 + (2 * (s / 2) + 1) ^ 2 := by ring
      linarith
    · have hr' : r = (r / 2 + s / 2 + 1) + (r / 2 - s / 2) := by omega
      have hs' : s = (r / 2 + s / 2 + 1) - (r / 2 - s / 2) := by omega
      calc r ^ 2 - s ^ 2
          = ((r / 2 + s / 2 + 1) + (r / 2 - s / 2)) ^ 2 -
            ((r / 2 + s / 2 + 1) - (r / 2 - s / 2)) ^ 2 := by rw [← hr', ← hs']
        _ = 4 * (r / 2 - s / 2) * (r / 2 + s / 2 + 1) := by ring

/-- **Gaussian Norm / Two-Square Reduction**: `AllPerimeterPositiveSquares (lucasSquare C u v)` holds
if and only if `C` itself admits 4 sum-of-two-squares decompositions `C = p_k ^ 2 + q_k ^ 2` with
`0 < q_k + p_k`, `0 < q_k - p_k`, `u = 2 * p₁ * q₁`, `v = 2 * p₂ * q₂`,
`p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂`. -/
theorem allPerimeterPositiveSquares_lucas_iff_four_center_two_squares (C u v : ℤ) :
    AllPerimeterPositiveSquares (lucasSquare C u v) ↔
      ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℤ,
        0 < q₁ + p₁ ∧ 0 < q₁ - p₁ ∧
        0 < q₂ + p₂ ∧ 0 < q₂ - p₂ ∧
        0 < q₃ + p₃ ∧ 0 < q₃ - p₃ ∧
        0 < q₄ + p₄ ∧ 0 < q₄ - p₄ ∧
        p₁ ^ 2 + q₁ ^ 2 = C ∧
        p₂ ^ 2 + q₂ ^ 2 = C ∧
        p₃ ^ 2 + q₃ ^ 2 = C ∧
        p₄ ^ 2 + q₄ ^ 2 = C ∧
        u = 2 * p₁ * q₁ ∧
        v = 2 * p₂ * q₂ ∧
        p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
        p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
  rw [allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps]
  constructor
  · rintro ⟨r₁, s₁, r₂, s₂, r₃, s₃, r₄, s₄,
            hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
            hc₁, hc₂, hc₃, hc₄, hu, hv, hsum, hdiff⟩
    obtain ⟨p₁, q₁, hqp₁, hqm₁, hpq₁, hd₁⟩ := center_sum_two_squares_of_two_mul_rep hc₁
    obtain ⟨p₂, q₂, hqp₂, hqm₂, hpq₂, hd₂⟩ := center_sum_two_squares_of_two_mul_rep hc₂
    obtain ⟨p₃, q₃, hqp₃, hqm₃, hpq₃, hd₃⟩ := center_sum_two_squares_of_two_mul_rep hc₃
    obtain ⟨p₄, q₄, hqp₄, hqm₄, hpq₄, hd₄⟩ := center_sum_two_squares_of_two_mul_rep hc₄
    refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith,
      hpq₁.symm, hpq₂.symm, hpq₃.symm, hpq₄.symm,
      by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
            hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
            hc₁, hc₂, hc₃, hc₄, hu, hv, hsum, hdiff⟩
    refine ⟨q₁ + p₁, q₁ - p₁, q₂ + p₂, q₂ - p₂, q₃ + p₃, q₃ - p₃, q₄ + p₄, q₄ - p₄,
      hr₁, hs₁, hr₂, hs₂, hr₃, hs₃, hr₄, hs₄,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hid : (q₁ + p₁) ^ 2 + (q₁ - p₁) ^ 2 = 2 * (p₁ ^ 2 + q₁ ^ 2) := by ring
      linarith
    · have hid : (q₂ + p₂) ^ 2 + (q₂ - p₂) ^ 2 = 2 * (p₂ ^ 2 + q₂ ^ 2) := by ring
      linarith
    · have hid : (q₃ + p₃) ^ 2 + (q₃ - p₃) ^ 2 = 2 * (p₃ ^ 2 + q₃ ^ 2) := by ring
      linarith
    · have hid : (q₄ + p₄) ^ 2 + (q₄ - p₄) ^ 2 = 2 * (p₄ ^ 2 + q₄ ^ 2) := by ring
      linarith
    · have hid : (q₁ + p₁) ^ 2 - (q₁ - p₁) ^ 2 = 4 * p₁ * q₁ := by ring
      linarith
    · have hid : (q₂ + p₂) ^ 2 - (q₂ - p₂) ^ 2 = 4 * p₂ * q₂ := by ring
      linarith
    · have hid1 : (q₁ + p₁) ^ 2 - (q₁ - p₁) ^ 2 = 4 * p₁ * q₁ := by ring
      have hid2 : (q₂ + p₂) ^ 2 - (q₂ - p₂) ^ 2 = 4 * p₂ * q₂ := by ring
      have hid3 : (q₃ + p₃) ^ 2 - (q₃ - p₃) ^ 2 = 4 * p₃ * q₃ := by ring
      linarith
    · have hid1 : (q₁ + p₁) ^ 2 - (q₁ - p₁) ^ 2 = 4 * p₁ * q₁ := by ring
      have hid2 : (q₂ + p₂) ^ 2 - (q₂ - p₂) ^ 2 = 4 * p₂ * q₂ := by ring
      have hid4 : (q₄ + p₄) ^ 2 - (q₄ - p₄) ^ 2 = 4 * p₄ * q₄ := by ring
      linarith

/-! ## 3. Explicit 6-of-9 Primitive Non-Square-Center Magic Squares (`C = 1105` and `C = 145`) -/

private theorem not_isSquareInt_of_between {n k : ℤ} (hk : 0 ≤ k)
    (hlo : k ^ 2 < n) (hhi : n < (k + 1) ^ 2) : ¬ IsSquareInt n := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt 0 r with hr | hr
  · rcases le_or_gt r k with hle | hgt
    · nlinarith
    · have hge : k + 1 ≤ r := by omega
      nlinarith
  · rcases le_or_gt (-r) k with hle | hgt
    · nlinarith
    · have hge : k + 1 ≤ -r := by omega
      nlinarith

private theorem int_eq_one_or_neg_one_of_dvd_one {d : ℤ} (hd : d ∣ 1) : d = 1 ∨ d = -1 := by
  rcases hd with ⟨k, hk⟩
  have h1 : d ≤ 1 := by
    by_contra hgt
    have hd2 : 2 ≤ d := by omega
    rcases le_or_gt k 0 with hk0 | hk0
    · nlinarith
    · have hk1 : 1 ≤ k := by omega
      nlinarith
  have h2 : -1 ≤ d := by
    by_contra hlt
    have hd2 : d ≤ -2 := by omega
    rcases le_or_gt 0 k with hk0 | hk0
    · nlinarith
    · have hk1 : k ≤ -1 := by omega
      nlinarith
  have hd0 : d ≠ 0 := by
    rintro rfl
    norm_num at hk
  omega

/-- Primitive `6`-of-`9` magic square with non-square center `C = 1105 = 5 · 13 · 17` and steps
`u = 840`, `v = 264` (magic sum `M = 3315`), realizing three of the four coupled
`2 * C = r_k ^ 2 + s_k ^ 2` antipodal square pairs (`47² + 1²`, `41² + 23²`, `37² + 29²`). -/
def missingCenter1105 : Square3x3 where
  a00 := 265
  a01 := 2209
  a02 := 841
  a10 := 1681
  a11 := 1105
  a12 := 529
  a20 := 1369
  a21 := 1
  a22 := 1945

theorem missingCenter1105_eq_lucas :
    missingCenter1105 = lucasSquare 1105 840 264 := rfl

theorem missingCenter1105_isMagicSum :
    IsMagicSum missingCenter1105 3315 := by
  unfold IsMagicSum missingCenter1105
  norm_num

theorem missingCenter1105_allDistinct :
    AllDistinct missingCenter1105 := by
  unfold AllDistinct Square3x3.toList missingCenter1105
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]
  norm_num

theorem missingCenter1105_entries_pos :
    ∀ x ∈ missingCenter1105.toList, 0 < x := by
  unfold Square3x3.toList missingCenter1105
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Bézout identity `1 * 1105 + (-1) * 840 + (-1) * 264 = 1` witnessing coprimality of `(C, u, v)`. -/
theorem missingCenter1105_params_coprime {d : ℤ}
    (hC : d ∣ 1105) (hu : d ∣ 840) (hv : d ∣ 264) : d = 1 ∨ d = -1 := by
  rcases hC with ⟨a, ha⟩
  rcases hu with ⟨b, hb⟩
  rcases hv with ⟨c, hc⟩
  apply int_eq_one_or_neg_one_of_dvd_one
  refine ⟨a - b - c, ?_⟩
  linarith

/-- `missingCenter1105` is primitive: only `±1` divide all 9 entries. -/
theorem missingCenter1105_isPrimitive :
    IsPrimitiveIntSquare missingCenter1105 := by
  intro d hd
  apply int_eq_one_or_neg_one_of_dvd_one
  exact hd 1 (by unfold Square3x3.toList missingCenter1105; simp)

/-- Explicit square roots of the 6 positive-square perimeter entries of `missingCenter1105`,
together with the three `2 * 1105 = 2210` antipodal identities. -/
theorem missingCenter1105_six_roots_and_antipodal_reps :
    missingCenter1105.a01 = 47 ^ 2 ∧
    missingCenter1105.a02 = 29 ^ 2 ∧
    missingCenter1105.a10 = 41 ^ 2 ∧
    missingCenter1105.a12 = 23 ^ 2 ∧
    missingCenter1105.a20 = 37 ^ 2 ∧
    missingCenter1105.a21 = 1 ^ 2 ∧
    (47 : ℤ) ^ 2 + 1 ^ 2 = 2 * 1105 ∧
    (41 : ℤ) ^ 2 + 23 ^ 2 = 2 * 1105 ∧
    (37 : ℤ) ^ 2 + 29 ^ 2 = 2 * 1105 ∧
    ((47 : ℤ) ^ 2 - 1 ^ 2) - ((41 : ℤ) ^ 2 - 23 ^ 2) = 2 * ((37 : ℤ) ^ 2 - 29 ^ 2) := by
  unfold missingCenter1105
  norm_num

theorem missingCenter1105_six_posSquares :
    IsPosSquare missingCenter1105.a01 ∧
    IsPosSquare missingCenter1105.a02 ∧
    IsPosSquare missingCenter1105.a10 ∧
    IsPosSquare missingCenter1105.a12 ∧
    IsPosSquare missingCenter1105.a20 ∧
    IsPosSquare missingCenter1105.a21 :=
  ⟨⟨by unfold missingCenter1105; norm_num, 47, by unfold missingCenter1105; norm_num⟩,
   ⟨by unfold missingCenter1105; norm_num, 29, by unfold missingCenter1105; norm_num⟩,
   ⟨by unfold missingCenter1105; norm_num, 41, by unfold missingCenter1105; norm_num⟩,
   ⟨by unfold missingCenter1105; norm_num, 23, by unfold missingCenter1105; norm_num⟩,
   ⟨by unfold missingCenter1105; norm_num, 37, by unfold missingCenter1105; norm_num⟩,
   ⟨by unfold missingCenter1105; norm_num, 1, by unfold missingCenter1105; norm_num⟩⟩

/-- The center `a11 = 1105` is NOT a perfect square (`33² = 1089 < 1105 < 1156 = 34²`). -/
theorem missingCenter1105_center_not_square :
    ¬ IsSquareInt missingCenter1105.a11 :=
  not_isSquareInt_of_between (k := 33) (by norm_num)
    (by unfold missingCenter1105; norm_num)
    (by unfold missingCenter1105; norm_num)

theorem missingCenter1105_a00_not_square :
    ¬ IsSquareInt missingCenter1105.a00 :=
  not_isSquareInt_of_between (k := 16) (by norm_num)
    (by unfold missingCenter1105; norm_num)
    (by unfold missingCenter1105; norm_num)

theorem missingCenter1105_a22_not_square :
    ¬ IsSquareInt missingCenter1105.a22 :=
  not_isSquareInt_of_between (k := 44) (by norm_num)
    (by unfold missingCenter1105; norm_num)
    (by unfold missingCenter1105; norm_num)

/-- Exact cell-by-cell classification of positive squares in `missingCenter1105`: an entry `(i, j)`
is a positive square if and only if `(i, j) ∉ {(0, 0), (1, 1), (2, 2)}` (the 6 off-main-diagonal
entries are positive squares; the 3 main-diagonal entries including center are non-squares). -/
theorem missingCenter1105_entry_isPosSquare_iff (i j : Fin 3) :
    IsPosSquare (missingCenter1105.entry i j) ↔
      (i, j) ≠ (0, 0) ∧ (i, j) ≠ (1, 1) ∧ (i, j) ≠ (2, 2) := by
  rcases missingCenter1105_six_posSquares with ⟨h01, h02, h10, h12, h20, h21⟩
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact iff_of_false (fun h => missingCenter1105_a00_not_square h.2) (by decide +revert)
  | ⟨0, _⟩, ⟨1, _⟩ => exact iff_of_true h01 (by decide +revert)
  | ⟨0, _⟩, ⟨2, _⟩ => exact iff_of_true h02 (by decide +revert)
  | ⟨1, _⟩, ⟨0, _⟩ => exact iff_of_true h10 (by decide +revert)
  | ⟨1, _⟩, ⟨1, _⟩ => exact iff_of_false (fun h => missingCenter1105_center_not_square h.2) (by decide +revert)
  | ⟨1, _⟩, ⟨2, _⟩ => exact iff_of_true h12 (by decide +revert)
  | ⟨2, _⟩, ⟨0, _⟩ => exact iff_of_true h20 (by decide +revert)
  | ⟨2, _⟩, ⟨1, _⟩ => exact iff_of_true h21 (by decide +revert)
  | ⟨2, _⟩, ⟨2, _⟩ => exact iff_of_false (fun h => missingCenter1105_a22_not_square h.2) (by decide +revert)

/-- Minimal-center primitive `6`-of-`9` magic square with non-square center `C = 145 = 5 · 29`
(`u = 120`, `v = 24`, magic sum `435`), whose entire top row `(5², 17², 11²)` is all squares. -/
def missingCenter145 : Square3x3 where
  a00 := 25
  a01 := 289
  a02 := 121
  a10 := 241
  a11 := 145
  a12 := 49
  a20 := 169
  a21 := 1
  a22 := 265

theorem missingCenter145_eq_lucas :
    missingCenter145 = lucasSquare 145 120 24 := rfl

theorem missingCenter145_spec :
    IsMagicSum missingCenter145 435 ∧
    AllDistinct missingCenter145 ∧
    (∀ x ∈ missingCenter145.toList, 0 < x) ∧
    IsPrimitiveIntSquare missingCenter145 ∧
    ¬ IsSquareInt missingCenter145.a11 ∧
    IsPosSquare missingCenter145.a00 ∧
    IsPosSquare missingCenter145.a01 ∧
    IsPosSquare missingCenter145.a02 ∧
    IsPosSquare missingCenter145.a12 ∧
    IsPosSquare missingCenter145.a20 ∧
    IsPosSquare missingCenter145.a21 ∧
    ¬ IsSquareInt missingCenter145.a10 ∧
    ¬ IsSquareInt missingCenter145.a22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsMagicSum missingCenter145; norm_num
  · unfold AllDistinct Square3x3.toList missingCenter145
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]
    norm_num
  · unfold Square3x3.toList missingCenter145
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · intro d hd
    exact int_eq_one_or_neg_one_of_dvd_one (hd 1 (by unfold Square3x3.toList missingCenter145; simp))
  · exact not_isSquareInt_of_between (k := 12) (by norm_num)
      (by unfold missingCenter145; norm_num) (by unfold missingCenter145; norm_num)
  · exact ⟨by unfold missingCenter145; norm_num, 5, by unfold missingCenter145; norm_num⟩
  · exact ⟨by unfold missingCenter145; norm_num, 17, by unfold missingCenter145; norm_num⟩
  · exact ⟨by unfold missingCenter145; norm_num, 11, by unfold missingCenter145; norm_num⟩
  · exact ⟨by unfold missingCenter145; norm_num, 7, by unfold missingCenter145; norm_num⟩
  · exact ⟨by unfold missingCenter145; norm_num, 13, by unfold missingCenter145; norm_num⟩
  · exact ⟨by unfold missingCenter145; norm_num, 1, by unfold missingCenter145; norm_num⟩
  · exact not_isSquareInt_of_between (k := 15) (by norm_num)
      (by unfold missingCenter145; norm_num) (by unfold missingCenter145; norm_num)
  · exact not_isSquareInt_of_between (k := 16) (by norm_num)
      (by unfold missingCenter145; norm_num) (by unfold missingCenter145; norm_num)

/-- Existence of a primitive `3×3` magic square of 9 distinct positive integers with non-square
center (`¬ IsSquareInt S.a11`) and 6 positive-square perimeter entries (`missingCenter1105`). -/
theorem exists_primitive_six_of_nine_nonSquare_center :
    ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      IsPrimitiveIntSquare S ∧
      ¬ IsSquareInt S.a11 ∧
      IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧
      IsPosSquare S.a10 ∧ IsPosSquare S.a12 ∧
      IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧
      ¬ IsSquareInt S.a00 ∧ ¬ IsSquareInt S.a22 := by
  rcases missingCenter1105_six_posSquares with ⟨h01, h02, h10, h12, h20, h21⟩
  exact ⟨missingCenter1105, ⟨3315, missingCenter1105_isMagicSum⟩,
    missingCenter1105_allDistinct, missingCenter1105_entries_pos,
    missingCenter1105_isPrimitive, missingCenter1105_center_not_square,
    h01, h02, h10, h12, h20, h21,
    missingCenter1105_a00_not_square, missingCenter1105_a22_not_square⟩

end MagicSquared.Geometry.MissingCenterEightSquares
