import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.LineDependence
import MagicSquared.Core.Primitive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Eight-Line Magic Square of Repeated Positive Squares (`RepeatedEightLines`)

This file formalizes the canonical 3×3 full magic square of repeated positive squares
(`repeatedEightLineSquare`):

```
   1²   7²   5²        1   49   25
   7²   5²   1²   =   49   25    1
   5²   1²   7²       25    1   49
```

Built on the smallest non-constant 3-term arithmetic progression of positive squares
`(1, 25, 49) = (1², 5², 7²)` (common difference `24 = 2 · 3 · 4` from the `(3, 4, 5)` right
triangle), this grid realizes `lucasSquare 25 24 0` on the degenerate locus `v = 0`:

1. **Full 8-line magic sum (`IsMagicSum repeatedEightLineSquare 75`)**: all 3 rows, all 3 columns,
   the main diagonal (`1 + 25 + 49 = 75`), and the anti-diagonal (`25 + 25 + 25 = 75`) sum to `75`.
2. **All positive squares (`AllPositiveSquares repeatedEightLineSquare`)**: every entry belongs to
   `{1², 5², 7²}`.
3. **Repeated entries (`¬ AllDistinct repeatedEightLineSquare`)**: each of `1`, `25`, `49` appears
   three times, so `AllDistinct` fails while the other two conjuncts of `IsMagicSquareOfSquares`
   hold (`exists_parker_like_square`).

Together with `EulerSemiMagic` (dropping the 2 diagonals), `SallowsSevenLines` (dropping 1 diagonal),
and `BremnerSevenSquares` (dropping 2 of 9 squares), this establishes the sharpness of requiring
`AllDistinct` in `IsMagicSquareOfSquares`. We also prove the general reduction
`repeatedEightLines_of_three_ap_pos_squares` showing that *any* 3-term arithmetic progression of
positive squares `a + b = 2 * C` yields an 8-line repeated positive-square magic square
`lucasSquare C (C - a) 0`.
-/

namespace MagicSquared.Literature.RepeatedEightLines

/-- Positive integer square roots `[[1, 7, 5], [7, 5, 1], [5, 1, 7]]` underlying
`repeatedEightLineSquare`. -/
def repeatedEightLineRootSquare : RootSquare3x3 where
  r00 := 1
  r01 := 7
  r02 := 5
  r10 := 7
  r11 := 5
  r12 := 1
  r20 := 5
  r21 := 1
  r22 := 7

/-- The 3×3 Latin-circulant magic square of repeated positive squares
`[[1, 49, 25], [49, 25, 1], [25, 1, 49]]` with magic sum `75`. -/
def repeatedEightLineSquare : Square3x3 where
  a00 := 1
  a01 := 49
  a02 := 25
  a10 := 49
  a11 := 25
  a12 := 1
  a20 := 25
  a21 := 1
  a22 := 49

/-- Squaring `repeatedEightLineRootSquare` entrywise yields `repeatedEightLineSquare`. -/
theorem repeatedEightLineRootSquare_toSquare :
    repeatedEightLineRootSquare.toSquare = repeatedEightLineSquare := by
  rfl

/-- `repeatedEightLineSquare` coincides with the degenerate (`v = 0`) Lucas square
`lucasSquare 25 24 0`. -/
theorem repeatedEightLineSquare_eq_lucas :
    repeatedEightLineSquare = lucasSquare 25 24 0 := by
  rfl

/-- `repeatedEightLineSquare` is symmetric (`S.transpose = S`). -/
theorem repeatedEightLineSquare_transpose :
    repeatedEightLineSquare.transpose = repeatedEightLineSquare := by
  rfl

/-- Explicit square representations of all 9 entries of `repeatedEightLineSquare`. -/
theorem repeatedEightLineSquare_entry_squares :
    repeatedEightLineSquare.a00 = 1 ^ 2 ∧
    repeatedEightLineSquare.a01 = 7 ^ 2 ∧
    repeatedEightLineSquare.a02 = 5 ^ 2 ∧
    repeatedEightLineSquare.a10 = 7 ^ 2 ∧
    repeatedEightLineSquare.a11 = 5 ^ 2 ∧
    repeatedEightLineSquare.a12 = 1 ^ 2 ∧
    repeatedEightLineSquare.a20 = 5 ^ 2 ∧
    repeatedEightLineSquare.a21 = 1 ^ 2 ∧
    repeatedEightLineSquare.a22 = 7 ^ 2 := by
  norm_num [repeatedEightLineSquare]

/-- All 9 roots of `repeatedEightLineRootSquare` are strictly positive. -/
theorem repeatedEightLineRootSquare_allPos : repeatedEightLineRootSquare.AllPos := by
  unfold RootSquare3x3.AllPos repeatedEightLineRootSquare
  norm_num

/-- The 9 roots of `repeatedEightLineRootSquare` are globally coprime (`gcd = 1`). -/
theorem repeatedEightLineRootSquare_isPrimitive : repeatedEightLineRootSquare.IsPrimitive := by
  rw [RootSquare3x3.isPrimitive_iff_gcd9_eq_one]
  rfl

/-- All 3 rows, all 3 columns, and both main diagonals of `repeatedEightLineSquare` sum to `75`. -/
theorem repeatedEightLineSquare_isMagicSum :
    IsMagicSum repeatedEightLineSquare 75 := by
  unfold IsMagicSum repeatedEightLineSquare
  norm_num

/-- `75` is the unique magic sum of `repeatedEightLineSquare`. -/
theorem repeatedEightLineSquare_isMagicSum_iff (M : ℤ) :
    IsMagicSum repeatedEightLineSquare M ↔ M = 75 := by
  constructor
  · intro h
    have hM := magic_sum_eq_three_center repeatedEightLineSquare M h
    norm_num [repeatedEightLineSquare] at hM
    exact hM
  · rintro rfl
    exact repeatedEightLineSquare_isMagicSum

/-- All 8 line sums of `repeatedEightLineSquare` equal `75`. -/
theorem repeatedEightLineSquare_lineSums :
    repeatedEightLineSquare.lineSums = [75, 75, 75, 75, 75, 75, 75, 75] := by
  rfl

/-- Exactly 8 of the 8 magic lines of `repeatedEightLineSquare` equal `75`. -/
theorem repeatedEightLineSquare_lineSums_count :
    repeatedEightLineSquare.lineSums.countP (fun x => x = 75) = 8 := by
  rfl

/-- Every entry of `repeatedEightLineSquare` is a positive perfect square. -/
theorem repeatedEightLineSquare_allPositiveSquares :
    AllPositiveSquares repeatedEightLineSquare := by
  rw [← repeatedEightLineRootSquare_toSquare]
  exact RootSquare3x3.allPositiveSquares_toSquare repeatedEightLineRootSquare_allPos

/-- Each of the three positive squares `1`, `25`, `49` appears three times in
`repeatedEightLineSquare`. -/
theorem repeatedEightLineSquare_repeated_entries :
    repeatedEightLineSquare.a00 = repeatedEightLineSquare.a12 ∧
    repeatedEightLineSquare.a12 = repeatedEightLineSquare.a21 ∧
    repeatedEightLineSquare.a02 = repeatedEightLineSquare.a11 ∧
    repeatedEightLineSquare.a11 = repeatedEightLineSquare.a20 ∧
    repeatedEightLineSquare.a01 = repeatedEightLineSquare.a10 ∧
    repeatedEightLineSquare.a10 = repeatedEightLineSquare.a22 := by
  norm_num [repeatedEightLineSquare]

/-- The entries of `repeatedEightLineSquare` realize exactly the 3 distinct positive squares
`1`, `25`, and `49`. -/
theorem repeatedEightLineSquare_three_distinct_values :
    ([1, 25, 49] : List ℤ).Nodup ∧
    ∀ x : ℤ, x ∈ repeatedEightLineSquare.toList ↔ x ∈ ([1, 25, 49] : List ℤ) := by
  constructor
  · simp
  · intro x
    unfold repeatedEightLineSquare Square3x3.toList
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- The 9 entries of `repeatedEightLineSquare` are not pairwise distinct. -/
theorem repeatedEightLineSquare_not_allDistinct :
    ¬ AllDistinct repeatedEightLineSquare := by
  unfold AllDistinct repeatedEightLineSquare Square3x3.toList
  simp

/-- `repeatedEightLineSquare` is not a 3×3 magic square of 9 distinct positive squares. -/
theorem repeatedEightLineSquare_not_isMagicSquareOfSquares :
    ¬ IsMagicSquareOfSquares repeatedEightLineSquare := by
  intro h
  exact repeatedEightLineSquare_not_allDistinct h.2.1

/-- Complete specification of `repeatedEightLineSquare` for sharpness and variant tables. -/
theorem repeatedEightLineSquare_spec :
    IsMagicSum repeatedEightLineSquare 75 ∧
    AllPositiveSquares repeatedEightLineSquare ∧
    ¬ AllDistinct repeatedEightLineSquare ∧
    ¬ IsMagicSquareOfSquares repeatedEightLineSquare :=
  ⟨repeatedEightLineSquare_isMagicSum,
   repeatedEightLineSquare_allPositiveSquares,
   repeatedEightLineSquare_not_allDistinct,
   repeatedEightLineSquare_not_isMagicSquareOfSquares⟩

/-- **Sharpness of Distinctness (`exists_parker_like_square`)**: dropping `AllDistinct` from
`IsMagicSquareOfSquares` makes the 8-line magic square of positive squares solvable, witnessed by
`repeatedEightLineSquare` with magic sum `75`. -/
theorem exists_parker_like_square :
    ∃ S : Square3x3, (∃ M, IsMagicSum S M) ∧ AllPositiveSquares S :=
  ⟨repeatedEightLineSquare, ⟨75, repeatedEightLineSquare_isMagicSum⟩,
    repeatedEightLineSquare_allPositiveSquares⟩

/-- Strengthened sharpness witness explicitly recording that `AllDistinct` fails on the witness. -/
theorem exists_repeated_eight_lines_pos_squares :
    ∃ S : Square3x3, (∃ M, IsMagicSum S M) ∧ AllPositiveSquares S ∧ ¬ AllDistinct S :=
  ⟨repeatedEightLineSquare, ⟨75, repeatedEightLineSquare_isMagicSum⟩,
    repeatedEightLineSquare_allPositiveSquares,
    repeatedEightLineSquare_not_allDistinct⟩

/-- General 3-AP reduction: any 3-term arithmetic progression of positive squares `a + b = 2 * C`
produces an 8-line magic square of repeated positive squares `lucasSquare C (C - a) 0` on the
degenerate `v = 0` locus. -/
theorem repeatedEightLines_of_three_ap_pos_squares {a C b : ℤ}
    (ha : IsPosSquare a) (hC : IsPosSquare C) (hb : IsPosSquare b)
    (hap : a + b = 2 * C) :
    IsMagicSum (lucasSquare C (C - a) 0) (3 * C) ∧
    AllPositiveSquares (lucasSquare C (C - a) 0) ∧
    ¬ AllDistinct (lucasSquare C (C - a) 0) := by
  refine ⟨lucasSquare_isMagicSum C (C - a) 0, ?_, ?_⟩
  · intro x hx
    unfold lucasSquare Square3x3.toList at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have h00 : C - (C - a) = a := by ring
    have h01 : C + (C - a) + 0 = b := by linarith
    have h02 : C - 0 = C := by ring
    have h10 : C + (C - a) - 0 = b := by linarith
    have h12 : C - (C - a) + 0 = a := by ring
    have h20 : C + 0 = C := by ring
    have h21 : C - (C - a) - 0 = a := by ring
    have h22 : C + (C - a) = b := by linarith
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rwa [h00]
    · rwa [h01]
    · rwa [h02]
    · rwa [h10]
    · exact hC
    · rwa [h12]
    · rwa [h20]
    · rwa [h21]
    · rwa [h22]
  · rw [distinct_lucas_iff]
    intro h
    exact h.2.1 rfl

end MagicSquared.Literature.RepeatedEightLines
