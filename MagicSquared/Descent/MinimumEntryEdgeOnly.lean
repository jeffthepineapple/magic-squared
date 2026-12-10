import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.EntryBounds
import MagicSquared.Core.Primitive
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Minimum Entry Must Be an Edge and the Negative Pell Constraint

In any normalized Lucas magic square of distinct positive squares `lucasSquare C u v`
(`0 < v < u`, `u ≠ 2 * v`):

1. The bottom-edge entry `a21 = C - u - v` is strictly smaller than every one of the other 8
   entries (`a00, a01, a02, a10, a11, a12, a20, a22`). Under `u ≠ 2 * v`, all 9 entries admit
   an explicit strict linear ordering (`normalized_full_entry_ordering`).
2. Because `1 ≤ C - u - v`, every other entry is strictly greater than `1` (and since it is a
   perfect square, is at least `4`). Consequently, `1` **cannot** equal the center `C`, any of
   the 4 corner entries (`C ± u`, `C ± v`), or any of the other 3 edge entries
   (`C + u + v`, `C + u - v`, `C - u + v`).
3. If `1` appears anywhere in the normalized square, it **must** be the minimum edge entry
   `a21 = C - u - v = 1`. This forces `u + v = C - 1` and hence the opposite top-edge entry
   `a01 = C + u + v = 2 * C - 1`, yielding the negative Pell equation
   `r01 ^ 2 - 2 * r11 ^ 2 = -1`.
4. Without normalization, in **any** `IsMagicSquareOfSquares S`, `1` can never occupy the center
   or any corner; if `1 ∈ S.toList`, `1` must occupy one of the four edges (`a01, a10, a12, a21`)
   and its opposite edge satisfies `r_opp ^ 2 - 2 * r11 ^ 2 = -1`.
-/

namespace MagicSquared.Descent.MinimumEntryEdgeOnly

/-- Every positive square integer is at least `1`. -/
theorem isPosSquare_ge_one {n : ℤ} (hn : IsPosSquare n) : 1 ≤ n := by
  have hpos : 0 < n := hn.1
  omega

/-- Every positive square integer strictly greater than `1` is at least `4`. -/
theorem isPosSquare_ge_four_of_gt_one {n : ℤ} (hn : IsPosSquare n) (hgt : 1 < n) : 4 ≤ n := by
  rcases (isPosSquare_iff_exists_pos_root n).mp hn with ⟨r, hr_pos, rfl⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    omega
  have hprod : 0 ≤ (r - 2) * (r + 2) := mul_nonneg (by linarith) (by linarith)
  have hid : r ^ 2 - 4 = (r - 2) * (r + 2) := by ring
  linarith

/-- Under `0 < v < u`, `C - u - v` is strictly smaller than each of the other 8 Lucas entries. -/
theorem normalized_min_entry_lt_all_others (C u v : ℤ) (hv : 0 < v) (hvu : v < u) :
    C - u - v < C - u ∧
    C - u - v < C + u + v ∧
    C - u - v < C - v ∧
    C - u - v < C + u - v ∧
    C - u - v < C ∧
    C - u - v < C - u + v ∧
    C - u - v < C + v ∧
    C - u - v < C + u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Field-level form of `normalized_min_entry_lt_all_others`: `a21` is strictly smaller than all
8 other entries of `lucasSquare C u v`. -/
theorem normalized_a21_strict_min (C u v : ℤ) (hv : 0 < v) (hvu : v < u) :
    (lucasSquare C u v).a21 < (lucasSquare C u v).a00 ∧
    (lucasSquare C u v).a21 < (lucasSquare C u v).a01 ∧
    (lucasSquare C u v).a21 < (lucasSquare C u v).a02 ∧
    (lucasSquare C u v).a21 < (lucasSquare C u v).a10 ∧
    (lucasSquare C u v).a21 < (lucasSquare C u v).a11 ∧
    (lucasSquare C u v).a21 < (lucasSquare C u v).a12 ∧
    (lucasSquare C u v).a21 < (lucasSquare C u v).a20 ∧
    (lucasSquare C u v).a21 < (lucasSquare C u v).a22 := by
  dsimp [lucasSquare]
  exact normalized_min_entry_lt_all_others C u v hv hvu

/-- Under the full normalized Lucas conditions `0 < v < u` and `u ≠ 2 * v`, the 9 entries satisfy
one of two complete strict total orderings, both with `C - u - v` (`a21`) at the bottom and
`C + u + v` (`a01`) at the top. -/
theorem normalized_full_entry_ordering (C u v : ℤ) (hv : 0 < v) (hvu : v < u)
    (hu2v : u ≠ 2 * v) :
    (u < 2 * v ∧
      C - u - v < C - u ∧ C - u < C - v ∧ C - v < C - u + v ∧ C - u + v < C ∧
      C < C + u - v ∧ C + u - v < C + v ∧ C + v < C + u ∧ C + u < C + u + v) ∨
    (2 * v < u ∧
      C - u - v < C - u ∧ C - u < C - u + v ∧ C - u + v < C - v ∧ C - v < C ∧
      C < C + v ∧ C + v < C + u - v ∧ C + u - v < C + u ∧ C + u < C + u + v) := by
  by_cases h : u < 2 * v
  · left
    refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right
    have h2 : 2 * v < u := by omega
    refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- In any Lucas magic square of positive squares, the bottom edge `C - u - v` is at least `1`. -/
theorem normalized_min_entry_ge_one {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    1 ≤ C - u - v := by
  have hmem : C - u - v ∈ (lucasSquare C u v).toList := by
    simp [Square3x3.toList, lucasSquare]
  exact isPosSquare_ge_one (h.2.2 (C - u - v) hmem)

/-- In a normalized Lucas magic square of squares (`0 < v < u`), every entry at `(i, j) ≠ (2, 1)`
is at least `4`. -/
theorem normalized_other_entries_ge_four {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (i j : Fin 3) (hij : (i, j) ≠ (2, 1)) :
    4 ≤ (lucasSquare C u v).entry i j := by
  have hmin := normalized_min_entry_ge_one h
  have hlt := lucas_min_entry_is_edge_entry C u v hv hvu i j hij
  have hsq := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp h.2.2 i j
  exact isPosSquare_ge_four_of_gt_one hsq (by linarith)

/-- In a normalized Lucas magic square of squares (`0 < v < u`), the center `C` cannot equal `1`. -/
theorem normalized_center_ne_one {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    C ≠ 1 := by
  have hmin := normalized_min_entry_ge_one h
  omega

/-- In a normalized Lucas magic square of squares (`0 < v < u`), none of the 4 corner entries
(`C - u`, `C - v`, `C + v`, `C + u`) can equal `1`. -/
theorem normalized_corners_ne_one {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    C - u ≠ 1 ∧ C - v ≠ 1 ∧ C + v ≠ 1 ∧ C + u ≠ 1 := by
  have hmin := normalized_min_entry_ge_one h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- In a normalized Lucas magic square of squares (`0 < v < u`), none of the other 3 edge entries
(`C + u + v`, `C + u - v`, `C - u + v`) can equal `1`. -/
theorem normalized_other_edges_ne_one {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    C + u + v ≠ 1 ∧ C + u - v ≠ 1 ∧ C - u + v ≠ 1 := by
  have hmin := normalized_min_entry_ge_one h
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Combined exclusion of `1` from all 8 non-minimum entries of a normalized Lucas magic square
of squares (`0 < v < u`, `u ≠ 2 * v` automatic from `IsMagicSquareOfSquares`). -/
theorem normalized_other_entries_ne_one {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    (lucasSquare C u v).a00 ≠ 1 ∧
    (lucasSquare C u v).a01 ≠ 1 ∧
    (lucasSquare C u v).a02 ≠ 1 ∧
    (lucasSquare C u v).a10 ≠ 1 ∧
    (lucasSquare C u v).a11 ≠ 1 ∧
    (lucasSquare C u v).a12 ≠ 1 ∧
    (lucasSquare C u v).a20 ≠ 1 ∧
    (lucasSquare C u v).a22 ≠ 1 := by
  have hmin := normalized_min_entry_ge_one h
  dsimp [lucasSquare]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- An indexed entry of a normalized Lucas magic square of squares equals `1` if and only if it
is the bottom edge `(2, 1)` and `C - u - v = 1`. -/
theorem normalized_entry_eq_one_iff {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (i j : Fin 3) :
    (lucasSquare C u v).entry i j = 1 ↔ (i, j) = (2, 1) ∧ C - u - v = 1 := by
  constructor
  · intro heq
    by_cases hij : (i, j) = (2, 1)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      exact ⟨rfl, heq⟩
    · have hge := normalized_other_entries_ge_four h hv hvu i j hij
      omega
  · rintro ⟨hij, hc⟩
    rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
    exact hc

/-- `1` belongs to `(lucasSquare C u v).toList` in a normalized Lucas magic square of squares
(`0 < v < u`) if and only if the bottom edge `a21 = C - u - v` equals `1`. -/
theorem one_mem_normalized_iff {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    (1 : ℤ) ∈ (lucasSquare C u v).toList ↔ C - u - v = 1 := by
  have hmin := normalized_min_entry_ge_one h
  simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hx
    rcases hx with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  · intro h21
    right; right; right; right; right; right; right; left
    exact h21.symm

/-- If `1` appears in a normalized Lucas magic square of squares (`0 < v < u`), it must be the
edge `a21 = C - u - v = 1`, which forces `u + v = C - 1` and `a01 = C + u + v = 2 * C - 1`. -/
theorem one_mem_normalized_forces_a21_and_a01 {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hone : (1 : ℤ) ∈ (lucasSquare C u v).toList) :
    (lucasSquare C u v).a21 = 1 ∧
    C - u - v = 1 ∧
    u + v = C - 1 ∧
    (lucasSquare C u v).a01 = 2 * C - 1 ∧
    C + u + v = 2 * C - 1 := by
  have h21 : C - u - v = 1 := (one_mem_normalized_iff h hv hvu).mp hone
  dsimp [lucasSquare]
  refine ⟨h21, h21, by omega, by omega, by omega⟩

/-- Whenever `C - u - v = 1` in `lucasSquare C u v` with `IsMagicSquareOfSquares`, the opposite
edge `a01 = C + u + v` equals `2 * C - 1`, so the positive roots `r01, r11` of `a01` and `a11 = C`
satisfy the negative Pell equation `r01 ^ 2 - 2 * r11 ^ 2 = -1`. -/
theorem negative_pell_of_min_entry_eq_one {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hmin : C - u - v = 1) :
    (lucasSquare C u v).a21 = 1 ∧
    (lucasSquare C u v).a01 = 2 * C - 1 ∧
    C + u + v = 2 * C - 1 ∧
    ∃ r01 r11 : ℤ, 0 < r01 ∧ 0 < r11 ∧
      (lucasSquare C u v).a01 = r01 ^ 2 ∧
      C = r11 ^ 2 ∧
      r01 ^ 2 - 2 * r11 ^ 2 = -1 := by
  have ha01_sq : IsPosSquare ((lucasSquare C u v).a01) :=
    h.2.2 _ (by simp [Square3x3.toList, lucasSquare])
  have hC_sq : IsPosSquare C :=
    h.2.2 _ (by simp [Square3x3.toList, lucasSquare])
  rcases (isPosSquare_iff_exists_pos_root _).mp ha01_sq with ⟨r01, hr01_pos, hr01_eq⟩
  rcases (isPosSquare_iff_exists_pos_root C).mp hC_sq with ⟨r11, hr11_pos, hr11_eq⟩
  have ha01_val : (lucasSquare C u v).a01 = 2 * C - 1 := by
    dsimp [lucasSquare]
    omega
  refine ⟨hmin, ha01_val, ?_, r01, r11, hr01_pos, hr11_pos, hr01_eq, hr11_eq, ?_⟩
  · omega
  · linarith

/-- Main normalized theorem: if `1` appears anywhere in a normalized Lucas magic square of squares
(`0 < v < u`), then `a21 = C - u - v = 1`, `a01 = C + u + v = 2 * C - 1`, and the positive square
roots `r01, r11` of `a01` and `a11 = C` satisfy `r01 ^ 2 - 2 * r11 ^ 2 = -1`. -/
theorem negative_pell_of_one_mem_normalized {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hone : (1 : ℤ) ∈ (lucasSquare C u v).toList) :
    (lucasSquare C u v).a21 = 1 ∧
    (lucasSquare C u v).a01 = 2 * C - 1 ∧
    C + u + v = 2 * C - 1 ∧
    ∃ r01 r11 : ℤ, 0 < r01 ∧ 0 < r11 ∧
      (lucasSquare C u v).a01 = r01 ^ 2 ∧
      C = r11 ^ 2 ∧
      r01 ^ 2 - 2 * r11 ^ 2 = -1 :=
  negative_pell_of_min_entry_eq_one h ((one_mem_normalized_iff h hv hvu).mp hone)

private theorem nat_eq_one_of_int_sq_eq_one {r : ℕ} (hr : (r : ℤ) ^ 2 = 1) : r = 1 := by
  by_contra hne
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · norm_num at hr
  · have hr2 : (2 : ℤ) ≤ (r : ℤ) := by omega
    have hprod : 0 ≤ ((r : ℤ) - 2) * ((r : ℤ) + 2) := mul_nonneg (by linarith) (by linarith)
    have hid : (r : ℤ) ^ 2 - 4 = ((r : ℤ) - 2) * ((r : ℤ) + 2) := by ring
    linarith

/-- Root-grid (`RootSquare3x3`) form of the negative Pell constraint: if `R.toSquare` is a
normalized Lucas magic square of squares (`0 < v < u`) containing `1`, then `R.r21 = 1`,
`C - u - v = 1`, `C + u + v = 2 * C - 1`, and `(R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = -1`. -/
theorem negative_pell_roots_of_one_mem_normalized (R : RootSquare3x3) {C u v : ℤ}
    (hR : R.toSquare = lucasSquare C u v)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hone : (1 : ℤ) ∈ R.toSquare.toList) :
    R.r21 = 1 ∧
    C - u - v = 1 ∧
    C + u + v = 2 * C - 1 ∧
    (R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = -1 := by
  rw [hR] at hone
  have h21 : C - u - v = 1 := (one_mem_normalized_iff h hv hvu).mp hone
  have hr21_sq : (R.r21 : ℤ) ^ 2 = C - u - v := by
    have := congrArg Square3x3.a21 hR
    simpa [RootSquare3x3.toSquare, lucasSquare] using this
  have hr01_sq : (R.r01 : ℤ) ^ 2 = C + u + v := by
    have := congrArg Square3x3.a01 hR
    simpa [RootSquare3x3.toSquare, lucasSquare] using this
  have hr11_sq : (R.r11 : ℤ) ^ 2 = C := by
    have := congrArg Square3x3.a11 hR
    simpa [RootSquare3x3.toSquare, lucasSquare] using this
  have hr21_one : R.r21 = 1 := nat_eq_one_of_int_sq_eq_one (by linarith)
  refine ⟨hr21_one, h21, by omega, ?_⟩
  linarith

/-- Unnormalized symmetry-free exclusion: in **any** `3×3` magic square of distinct positive
squares `S`, neither the center `S.a11` nor any of the four corners (`S.a00, S.a02, S.a20, S.a22`)
can equal `1`. -/
theorem center_and_corners_ne_one_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    S.a11 ≠ 1 ∧ S.a00 ≠ 1 ∧ S.a02 ≠ 1 ∧ S.a20 ≠ 1 ∧ S.a22 ≠ 1 := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  set C := S.a11
  set u := S.a22 - S.a11
  set v := S.a20 - S.a11
  have hdistL : AllDistinct (lucasSquare C u v) := by rw [← hS]; exact hdist
  have hposL : AllPositiveSquares (lucasSquare C u v) := by rw [← hS]; exact hpos
  have hu : u ≠ 0 := ((distinct_lucas_iff C u v).mp hdistL).1
  have hv : v ≠ 0 := ((distinct_lucas_iff C u v).mp hdistL).2.1
  have he01 : 1 ≤ C + u + v := isPosSquare_ge_one (hposL _ (by simp [Square3x3.toList, lucasSquare]))
  have he10 : 1 ≤ C + u - v := isPosSquare_ge_one (hposL _ (by simp [Square3x3.toList, lucasSquare]))
  have he12 : 1 ≤ C - u + v := isPosSquare_ge_one (hposL _ (by simp [Square3x3.toList, lucasSquare]))
  have he21 : 1 ≤ C - u - v := isPosSquare_ge_one (hposL _ (by simp [Square3x3.toList, lucasSquare]))
  have hc11 : (lucasSquare C u v).a11 ≠ 1 := by dsimp [lucasSquare]; omega
  have hc00 : (lucasSquare C u v).a00 ≠ 1 := by dsimp [lucasSquare]; omega
  have hc02 : (lucasSquare C u v).a02 ≠ 1 := by dsimp [lucasSquare]; omega
  have hc20 : (lucasSquare C u v).a20 ≠ 1 := by dsimp [lucasSquare]; omega
  have hc22 : (lucasSquare C u v).a22 ≠ 1 := by dsimp [lucasSquare]; omega
  rw [hS]
  exact ⟨hc11, hc00, hc02, hc20, hc22⟩

/-- Unnormalized theorem: if `1` appears in **any** `3×3` magic square of distinct positive
squares `S`, then `1` must occupy one of the four edge positions (`a01, a10, a12, a21`), and
there exist positive integers `r_opp, r11` such that `S.a11 = r11 ^ 2` and
`r_opp ^ 2 - 2 * r11 ^ 2 = -1`. -/
theorem one_mem_magic_edge_and_negative_pell (S : Square3x3) (h : IsMagicSquareOfSquares S)
    (hone : (1 : ℤ) ∈ S.toList) :
    (S.a01 = 1 ∨ S.a10 = 1 ∨ S.a12 = 1 ∨ S.a21 = 1) ∧
    ∃ r_opp r11 : ℤ, 0 < r_opp ∧ 0 < r11 ∧ S.a11 = r11 ^ 2 ∧ r_opp ^ 2 - 2 * r11 ^ 2 = -1 := by
  have hno := center_and_corners_ne_one_of_magic S h
  rcases hno with ⟨h11, h00, h02, h20, h22⟩
  have hedge : S.a01 = 1 ∨ S.a10 = 1 ∨ S.a12 = 1 ∨ S.a21 = 1 := by
    simp only [Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hone
    rcases hone with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact absurd h0.symm h00
    · exact Or.inl h1.symm
    · exact absurd h2.symm h02
    · exact Or.inr (Or.inl h3.symm)
    · exact absurd h4.symm h11
    · exact Or.inr (Or.inr (Or.inl h5.symm))
    · exact absurd h6.symm h20
    · exact Or.inr (Or.inr (Or.inr h7.symm))
    · exact absurd h8.symm h22
  refine ⟨hedge, ?_⟩
  rcases h with ⟨⟨M, hM⟩, _hdist, hpos⟩
  have hM3 : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  rcases hM with ⟨_hr0, hr1, _hr2, _hc0, hc1, _hc2, _hd0, _hd1⟩
  have hC_sq : IsPosSquare S.a11 := hpos _ (by simp [Square3x3.toList])
  rcases (isPosSquare_iff_exists_pos_root S.a11).mp hC_sq with ⟨r11, hr11_pos, hr11_eq⟩
  rcases hedge with ha01 | ha10 | ha12 | ha21
  · have hopp_sq : IsPosSquare S.a21 := hpos _ (by simp [Square3x3.toList])
    rcases (isPosSquare_iff_exists_pos_root S.a21).mp hopp_sq with ⟨ropp, hropp_pos, hropp_eq⟩
    exact ⟨ropp, r11, hropp_pos, hr11_pos, hr11_eq, by linarith⟩
  · have hopp_sq : IsPosSquare S.a12 := hpos _ (by simp [Square3x3.toList])
    rcases (isPosSquare_iff_exists_pos_root S.a12).mp hopp_sq with ⟨ropp, hropp_pos, hropp_eq⟩
    exact ⟨ropp, r11, hropp_pos, hr11_pos, hr11_eq, by linarith⟩
  · have hopp_sq : IsPosSquare S.a10 := hpos _ (by simp [Square3x3.toList])
    rcases (isPosSquare_iff_exists_pos_root S.a10).mp hopp_sq with ⟨ropp, hropp_pos, hropp_eq⟩
    exact ⟨ropp, r11, hropp_pos, hr11_pos, hr11_eq, by linarith⟩
  · have hopp_sq : IsPosSquare S.a01 := hpos _ (by simp [Square3x3.toList])
    rcases (isPosSquare_iff_exists_pos_root S.a01).mp hopp_sq with ⟨ropp, hropp_pos, hropp_eq⟩
    exact ⟨ropp, r11, hropp_pos, hr11_pos, hr11_eq, by linarith⟩

end MagicSquared.Descent.MinimumEntryEdgeOnly
