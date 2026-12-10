import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The Lo Shu Square and Uniqueness of Normal 3×3 Magic Squares

This file formalizes the classical **Lo Shu** `3×3` magic square:

```
  4  9  2
  3  5  7
  8  1  6
```

and establishes both the linear invariants of `3×3` magic squares with prescribed total sum and
the complete classification of normal (and minimal positive) `3×3` magic squares:

1. **Lo Shu properties**: `loShu = lucasSquare 5 1 3` satisfies `IsMagicSum loShu 15`,
   `AllDistinct loShu`, and `loShu.toList.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9]`, while failing
   `AllPositiveSquares`.
2. **Total-sum invariants**: For *any* `S : Square3x3` with `IsMagicSum S M`, the sum of all 9
   entries equals `3 * M = 9 * S.a11`. Consequently, whenever `S.a00 + ⋯ + S.a22 = 45` (in
   particular whenever `S.toList` is a permutation of `[1..9]`), one necessarily has
   `M = 15` and `S.a11 = 5`.
3. **Extremality & `D₄` uniqueness**: Any `3×3` magic square of 9 distinct positive integers
   (`∀ x ∈ S.toList, 1 ≤ x`) satisfies `5 ≤ S.a11` and `15 ≤ M`, and equality (`S.a11 = 5` or
   `M = 15` or `IsNormalMagic3x3 S M`) holds if and only if `S` is one of the 8 distinct
   dihedral symmetries in `loShuSymmetries`.
-/

namespace MagicSquared.Geometry.LoShuUniqueness

/-- The classical Lo Shu 3×3 magic square `[[4, 9, 2], [3, 5, 7], [8, 1, 6]]`. -/
def loShu : Square3x3 where
  a00 := 4
  a01 := 9
  a02 := 2
  a10 := 3
  a11 := 5
  a12 := 7
  a20 := 8
  a21 := 1
  a22 := 6

/-- The standard normal entry list `[1, 2, 3, 4, 5, 6, 7, 8, 9]`. -/
def normalEntries : List ℤ := [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- A 3×3 square is a normal magic square with magic sum `M` if it has magic sum `M`
and its 9 entries are a permutation of `[1, 2, 3, 4, 5, 6, 7, 8, 9]`. -/
def IsNormalMagic3x3 (S : Square3x3) (M : ℤ) : Prop :=
  IsMagicSum S M ∧ S.toList.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The 8 dihedral (`D₄`) symmetries of `loShu`. -/
def loShuSymmetries : List Square3x3 :=
  [loShu, loShu.rot90, loShu.rot90.rot90, loShu.rot90.rot90.rot90,
   loShu.reflectH, loShu.reflectV, loShu.transpose, loShu.transpose.rot90.rot90]

/-- `loShu` is the Lucas square centered at `5` with step parameters `u = 1, v = 3`. -/
theorem loShu_eq_lucas : loShu = lucasSquare 5 1 3 := by
  decide

/-- `loShu` has magic sum `15` along all 3 rows, 3 columns, and 2 main diagonals. -/
theorem loShu_isMagicSum : IsMagicSum loShu 15 := by
  dsimp [IsMagicSum, loShu]
  norm_num

/-- All 9 entries of `loShu` are pairwise distinct. -/
theorem loShu_allDistinct : AllDistinct loShu := by
  rw [loShu_eq_lucas, distinct_lucas_iff]
  norm_num

/-- The entries of `loShu` are a permutation of `[1, 2, 3, 4, 5, 6, 7, 8, 9]`. -/
theorem loShu_toList_perm : loShu.toList.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9] := by
  decide

/-- `loShu` is a normal `3×3` magic square with magic sum `15`. -/
theorem loShu_isNormalMagic3x3 : IsNormalMagic3x3 loShu 15 :=
  ⟨loShu_isMagicSum, loShu_toList_perm⟩

/-- For any `3×3` magic square with magic sum `M`, the total sum of its 9 entries is `3 * M`. -/
theorem total_sum_eq_three_magic_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 = 3 * M := by
  rcases h with ⟨hr0, hr1, hr2, _hc0, _hc1, _hc2, _hd0, _hd1⟩
  linarith

/-- For any `3×3` magic square, the total sum of its 9 entries is `9 * S.a11`. -/
theorem total_sum_eq_nine_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 = 9 * S.a11 := by
  have hsum := total_sum_eq_three_magic_sum S M h
  have hM := magic_sum_eq_three_center S M h
  linarith

/-- Equivalence between `S.toList.sum` and the explicit 9-entry sum. -/
theorem toList_sum_eq_entries (S : Square3x3) :
    S.toList.sum =
      S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 := by
  simp only [Square3x3.toList, List.sum_cons, List.sum_nil]
  ring

/-- `List.sum` form of `total_sum_eq_three_magic_sum`. -/
theorem toList_sum_eq_three_magic_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.toList.sum = 3 * M := by
  rw [toList_sum_eq_entries]
  exact total_sum_eq_three_magic_sum S M h

/-- `List.sum` form of `total_sum_eq_nine_center`. -/
theorem toList_sum_eq_nine_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.toList.sum = 9 * S.a11 := by
  rw [toList_sum_eq_entries]
  exact total_sum_eq_nine_center S M h

/-- **Total-Sum 45 Rigidity**: Any `3×3` magic square with `IsMagicSum S M` whose 9 entries sum
to `45` necessarily has magic sum `M = 15` and center entry `S.a11 = 5`. -/
theorem magic_sum_and_center_of_total_sum_45 (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M)
    (hsum : S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 = 45) :
    M = 15 ∧ S.a11 = 5 := by
  have h3M := total_sum_eq_three_magic_sum S M hM
  have h9c := total_sum_eq_nine_center S M hM
  constructor <;> linarith

/-- Magic sum equals `15` whenever `IsMagicSum S M` and the 9 entries sum to `45`. -/
theorem magic_sum_eq_15_of_total_sum_45 (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M)
    (hsum : S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 = 45) :
    M = 15 :=
  (magic_sum_and_center_of_total_sum_45 S M hM hsum).1

/-- Center entry equals `5` whenever `IsMagicSum S M` and the 9 entries sum to `45`. -/
theorem center_eq_5_of_total_sum_45 (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M)
    (hsum : S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 = 45) :
    S.a11 = 5 :=
  (magic_sum_and_center_of_total_sum_45 S M hM hsum).2

/-- `toList.sum = 45` version of `magic_sum_and_center_of_total_sum_45`. -/
theorem magic_sum_and_center_of_toList_sum_45 (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hsum : S.toList.sum = 45) :
    M = 15 ∧ S.a11 = 5 := by
  rw [toList_sum_eq_entries] at hsum
  exact magic_sum_and_center_of_total_sum_45 S M hM hsum

/-- Any `Square3x3` whose entries permute `[1..9]` has total entry sum `45`. -/
theorem normal_perm_total_sum_45 (S : Square3x3)
    (hperm : S.toList.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9]) :
    S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 = 45 := by
  have h1 : S.toList.sum = ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℤ).sum := hperm.sum_eq
  have h2 : ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℤ).sum = 45 := by norm_num
  rw [toList_sum_eq_entries, h2] at h1
  exact h1

/-- Any `Square3x3` whose entries permute `[1..9]` has pairwise distinct entries. -/
theorem allDistinct_of_perm_normal (S : Square3x3)
    (hperm : S.toList.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9]) :
    AllDistinct S := by
  unfold AllDistinct
  have hnd : ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℤ).Nodup := by decide
  exact hperm.nodup_iff.mpr hnd

/-- **Normal 3×3 Center & Magic Sum Theorem**: Any `3×3` magic square whose entries are a
permutation of `[1, 2, 3, 4, 5, 6, 7, 8, 9]` has magic sum `M = 15` and center `S.a11 = 5`. -/
theorem magic_sum_and_center_of_perm_normal (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M)
    (hperm : S.toList.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9]) :
    M = 15 ∧ S.a11 = 5 :=
  magic_sum_and_center_of_total_sum_45 S M hM (normal_perm_total_sum_45 S hperm)

/-- Any normal `3×3` magic square has magic sum `15`. -/
theorem normal_magic_sum_eq_15 (S : Square3x3) (M : ℤ)
    (h : IsNormalMagic3x3 S M) : M = 15 :=
  (magic_sum_and_center_of_perm_normal S M h.1 h.2).1

/-- Any normal `3×3` magic square has center entry `5`. -/
theorem normal_magic_center_eq_5 (S : Square3x3) (M : ℤ)
    (h : IsNormalMagic3x3 S M) : S.a11 = 5 :=
  (magic_sum_and_center_of_perm_normal S M h.1 h.2).2

/-- Minimum combined step span of any distinct Lucas square: `4 ≤ |u| + |v|`. -/
theorem distinct_lucas_max_step_ge_four (C u v : ℤ)
    (hd : AllDistinct (lucasSquare C u v)) :
    4 ≤ u.natAbs + v.natAbs := by
  have h := (distinct_lucas_iff C u v).mp hd
  rcases h with ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
  omega

/-- Any `3×3` magic square of 9 distinct positive integers (`∀ x ∈ S.toList, 1 ≤ x`) has center
`5 ≤ S.a11` and magic sum `15 ≤ M`. -/
theorem distinct_pos_magic_center_and_sum_ge (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hd : AllDistinct S)
    (hpos : ∀ x ∈ S.toList, 1 ≤ x) :
    5 ≤ S.a11 ∧ 15 ≤ M := by
  rcases (isMagic_iff_lucas S M).mp hM with ⟨hM3, hS⟩
  have hd_lucas : AllDistinct (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := by
    rwa [← hS]
  have hspan := distinct_lucas_max_step_ge_four S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hd_lucas
  have hp : ∀ x ∈ (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)).toList, 1 ≤ x := by
    intro x hx
    rw [← hS] at hx
    exact hpos x hx
  have h1 := hp (S.a11 + (S.a22 - S.a11) + (S.a20 - S.a11)) (by simp [Square3x3.toList, lucasSquare])
  have h2 := hp (S.a11 - (S.a22 - S.a11) - (S.a20 - S.a11)) (by simp [Square3x3.toList, lucasSquare])
  have h3 := hp (S.a11 + (S.a22 - S.a11) - (S.a20 - S.a11)) (by simp [Square3x3.toList, lucasSquare])
  have h4 := hp (S.a11 - (S.a22 - S.a11) + (S.a20 - S.a11)) (by simp [Square3x3.toList, lucasSquare])
  omega

private theorem loShu_steps_of_center_five_pos (u v : ℤ)
    (hd : AllDistinct (lucasSquare 5 u v))
    (hb1 : 1 ≤ 5 + u + v) (hb2 : 1 ≤ 5 - u - v)
    (hb3 : 1 ≤ 5 + u - v) (hb4 : 1 ≤ 5 - u + v) :
    (u = 1 ∧ v = 3) ∨ (u = -3 ∧ v = 1) ∨ (u = -1 ∧ v = -3) ∨ (u = 3 ∧ v = -1) ∨
    (u = 3 ∧ v = 1) ∨ (u = -3 ∧ v = -1) ∨ (u = 1 ∧ v = -3) ∨ (u = -1 ∧ v = 3) := by
  have h := (distinct_lucas_iff 5 u v).mp hd
  rcases h with ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
  have hu_cases : u = -3 ∨ u = -1 ∨ u = 1 ∨ u = 3 := by omega
  rcases hu_cases with rfl | rfl | rfl | rfl
  · have hv_cases : v = 1 ∨ v = -1 := by omega
    rcases hv_cases with rfl | rfl <;> simp
  · have hv_cases : v = -3 ∨ v = 3 := by omega
    rcases hv_cases with rfl | rfl <;> simp
  · have hv_cases : v = 3 ∨ v = -3 := by omega
    rcases hv_cases with rfl | rfl <;> simp
  · have hv_cases : v = -1 ∨ v = 1 := by omega
    rcases hv_cases with rfl | rfl <;> simp

/-- **Minimal Positive Magic Square Uniqueness**: Any `3×3` magic square of 9 distinct positive
integers (`1 ≤ x`) with center `S.a11 = 5` is one of the 8 dihedral symmetries of `loShu`. -/
theorem distinct_pos_magic_center_five_mem_loShuSymmetries (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hd : AllDistinct S)
    (hpos : ∀ x ∈ S.toList, 1 ≤ x) (hc : S.a11 = 5) :
    M = 15 ∧ S ∈ loShuSymmetries := by
  rcases (isMagic_iff_lucas S M).mp hM with ⟨hM3, hS⟩
  rw [hc] at hS hM3
  have hd_lucas : AllDistinct (lucasSquare 5 (S.a22 - 5) (S.a20 - 5)) := by rwa [← hS]
  have hp : ∀ x ∈ (lucasSquare 5 (S.a22 - 5) (S.a20 - 5)).toList, 1 ≤ x := by
    intro x hx
    rw [← hS] at hx
    exact hpos x hx
  have h1 := hp (5 + (S.a22 - 5) + (S.a20 - 5)) (by simp [Square3x3.toList, lucasSquare])
  have h2 := hp (5 - (S.a22 - 5) - (S.a20 - 5)) (by simp [Square3x3.toList, lucasSquare])
  have h3 := hp (5 + (S.a22 - 5) - (S.a20 - 5)) (by simp [Square3x3.toList, lucasSquare])
  have h4 := hp (5 - (S.a22 - 5) + (S.a20 - 5)) (by simp [Square3x3.toList, lucasSquare])
  have hcases := loShu_steps_of_center_five_pos (S.a22 - 5) (S.a20 - 5) hd_lucas h1 h2 h3 h4
  refine ⟨by linarith, ?_⟩
  rw [hS]
  rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ |
    ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;> decide

/-- The 8 dihedral symmetries of `loShu` are pairwise distinct. -/
theorem loShuSymmetries_nodup : loShuSymmetries.Nodup := by
  decide

/-- Every square in `loShuSymmetries` is a normal `3×3` magic square with magic sum `15` and
distinct entries. -/
theorem mem_loShuSymmetries_isNormalMagic3x3 (S : Square3x3) (h : S ∈ loShuSymmetries) :
    IsNormalMagic3x3 S 15 ∧ AllDistinct S := by
  have hnorm : IsNormalMagic3x3 S 15 := by
    simp only [loShuSymmetries, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, by decide⟩ <;>
      (dsimp [IsMagicSum, loShu, Square3x3.rot90, Square3x3.reflectH, Square3x3.reflectV,
        Square3x3.transpose]; norm_num)
  exact ⟨hnorm, allDistinct_of_perm_normal S hnorm.2⟩

/-- **Lo Shu Uniqueness Theorem**: `S` is a normal `3×3` magic square with magic sum `M` if and
only if `M = 15` and `S` belongs to the 8-element dihedral orbit `loShuSymmetries`. -/
theorem isNormalMagic3x3_iff_mem_loShuSymmetries (S : Square3x3) (M : ℤ) :
    IsNormalMagic3x3 S M ↔ M = 15 ∧ S ∈ loShuSymmetries := by
  constructor
  · rintro ⟨hM, hperm⟩
    have hc : S.a11 = 5 := (magic_sum_and_center_of_perm_normal S M hM hperm).2
    have hd : AllDistinct S := allDistinct_of_perm_normal S hperm
    have hpos : ∀ x ∈ S.toList, 1 ≤ x := by
      intro x hx
      have hx' : x ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℤ) := hperm.subset hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact distinct_pos_magic_center_five_mem_loShuSymmetries S M hM hd hpos hc
  · rintro ⟨rfl, hmem⟩
    exact (mem_loShuSymmetries_isNormalMagic3x3 S hmem).1

/-- `loShu` does not consist entirely of positive perfect squares (e.g. center `5` is non-square). -/
theorem loShu_not_allPositiveSquares : ¬ AllPositiveSquares loShu := by
  intro hpos
  have h5 : IsPosSquare 5 := hpos 5 (by simp [loShu, Square3x3.toList])
  rcases (isPosSquare_iff_exists_pos_root 5).mp h5 with ⟨r, hr0, hr2⟩
  have hr3 : r < 3 := by nlinarith
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl <;> norm_num at hr2

end MagicSquared.Geometry.LoShuUniqueness
