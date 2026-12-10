import MagicSquared.Core.Basic
import MagicSquared.Core.LineDependence
import MagicSquared.Core.Primitive
import Mathlib.Tactic.NormNum

/-!
# Sallows-Type 7-of-8-Line Square of Nine Distinct Positive Squares

This file formalizes the smallest `3×3` grid of **nine distinct positive squares** in which
**7 of the 8** magic lines (all 3 rows, all 3 columns, and the main diagonal) share a common
magic sum (`M = 21609`), while only the anti-diagonal fails (`10092 ≠ 21609`):

```
   74²  127²    2²       5476  16129      4
   97²   58²   94²   =   9409   3364   8836
   82²   46²  113²       6724   2116  12769
```

Key properties verified in this module:
1. `sevenOfEightLinesSquare_allDistinct`: all 9 entries are pairwise distinct.
2. `sevenOfEightLinesSquare_allPositiveSquares`: all 9 entries are positive perfect squares,
   with globally coprime positive roots (`sevenOfEightRootSquare_isPrimitive`).
3. `sevenOfEightLinesSquare_seven_lines_sum`: all 3 rows, all 3 columns, and the main diagonal
   sum to `21609`, whereas the anti-diagonal equals `4 + 3364 + 6724 = 10092 = 3 * 58² ≠ 21609`.
4. `exists_seven_of_eight_lines_magic_squares`: headline sharpness witness demonstrating that
   dropping just ONE diagonal condition from `IsMagicSquareOfSquares` makes the problem solvable
   in distinct positive squares.
-/

namespace MagicSquared.Literature.SallowsSevenLines

/-- Positive integer square roots `[[74, 127, 2], [97, 58, 94], [82, 46, 113]]` of
`sevenOfEightLinesSquare`. -/
def sevenOfEightRootSquare : RootSquare3x3 where
  r00 := 74
  r01 := 127
  r02 := 2
  r10 := 97
  r11 := 58
  r12 := 94
  r20 := 82
  r21 := 46
  r22 := 113

/-- The 7-of-8-line near-miss square of nine distinct positive squares with common line sum
`21609` across all 3 rows, all 3 columns, and the main diagonal, and anti-diagonal `10092`. -/
def sevenOfEightLinesSquare : Square3x3 where
  a00 := 5476
  a01 := 16129
  a02 := 4
  a10 := 9409
  a11 := 3364
  a12 := 8836
  a20 := 6724
  a21 := 2116
  a22 := 12769

/-- Squaring `sevenOfEightRootSquare` entrywise yields `sevenOfEightLinesSquare`. -/
theorem sevenOfEightRootSquare_toSquare :
    sevenOfEightRootSquare.toSquare = sevenOfEightLinesSquare := by
  rfl

/-- Explicit square representations of all 9 entries of `sevenOfEightLinesSquare`. -/
theorem sevenOfEightLinesSquare_entry_squares :
    sevenOfEightLinesSquare.a00 = 74 ^ 2 ∧
    sevenOfEightLinesSquare.a01 = 127 ^ 2 ∧
    sevenOfEightLinesSquare.a02 = 2 ^ 2 ∧
    sevenOfEightLinesSquare.a10 = 97 ^ 2 ∧
    sevenOfEightLinesSquare.a11 = 58 ^ 2 ∧
    sevenOfEightLinesSquare.a12 = 94 ^ 2 ∧
    sevenOfEightLinesSquare.a20 = 82 ^ 2 ∧
    sevenOfEightLinesSquare.a21 = 46 ^ 2 ∧
    sevenOfEightLinesSquare.a22 = 113 ^ 2 := by
  norm_num [sevenOfEightLinesSquare]

/-- All 9 roots of `sevenOfEightRootSquare` are strictly positive. -/
theorem sevenOfEightRootSquare_allPos : sevenOfEightRootSquare.AllPos := by
  unfold RootSquare3x3.AllPos sevenOfEightRootSquare
  norm_num

/-- The 9 roots of `sevenOfEightRootSquare` are globally coprime (`gcd = 1`). -/
theorem sevenOfEightRootSquare_isPrimitive : sevenOfEightRootSquare.IsPrimitive := by
  rw [RootSquare3x3.isPrimitive_iff_gcd9_eq_one]
  rfl

/-- Every entry of `sevenOfEightLinesSquare` is a positive perfect square. -/
theorem sevenOfEightLinesSquare_allPositiveSquares :
    AllPositiveSquares sevenOfEightLinesSquare := by
  rw [← sevenOfEightRootSquare_toSquare]
  exact RootSquare3x3.allPositiveSquares_toSquare sevenOfEightRootSquare_allPos

/-- All 9 entries of `sevenOfEightLinesSquare` are pairwise distinct. -/
theorem sevenOfEightLinesSquare_allDistinct :
    AllDistinct sevenOfEightLinesSquare := by
  unfold AllDistinct Square3x3.toList sevenOfEightLinesSquare
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]
  norm_num

/-- Row 0 of `sevenOfEightLinesSquare` (`5476 + 16129 + 4`) sums to `21609`. -/
theorem sevenOfEightLinesSquare_row0_sum :
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a01 + sevenOfEightLinesSquare.a02 =
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- Row 1 of `sevenOfEightLinesSquare` (`9409 + 3364 + 8836`) sums to `21609`. -/
theorem sevenOfEightLinesSquare_row1_sum :
    sevenOfEightLinesSquare.a10 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a12 =
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- Row 2 of `sevenOfEightLinesSquare` (`6724 + 2116 + 12769`) sums to `21609`. -/
theorem sevenOfEightLinesSquare_row2_sum :
    sevenOfEightLinesSquare.a20 + sevenOfEightLinesSquare.a21 + sevenOfEightLinesSquare.a22 =
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- Column 0 of `sevenOfEightLinesSquare` (`5476 + 9409 + 6724`) sums to `21609`. -/
theorem sevenOfEightLinesSquare_col0_sum :
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a10 + sevenOfEightLinesSquare.a20 =
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- Column 1 of `sevenOfEightLinesSquare` (`16129 + 3364 + 2116`) sums to `21609`. -/
theorem sevenOfEightLinesSquare_col1_sum :
    sevenOfEightLinesSquare.a01 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a21 =
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- Column 2 of `sevenOfEightLinesSquare` (`4 + 8836 + 12769`) sums to `21609`. -/
theorem sevenOfEightLinesSquare_col2_sum :
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a12 + sevenOfEightLinesSquare.a22 =
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- Main diagonal of `sevenOfEightLinesSquare` (`5476 + 3364 + 12769`) sums to `21609`. -/
theorem sevenOfEightLinesSquare_mainDiag_sum :
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a22 =
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- Anti-diagonal of `sevenOfEightLinesSquare` (`4 + 3364 + 6724`) sums to `10092`. -/
theorem sevenOfEightLinesSquare_antiDiag_sum :
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a20 =
      10092 := by
  norm_num [sevenOfEightLinesSquare]

/-- Anti-diagonal of `sevenOfEightLinesSquare` does not equal the 7-line target sum `21609`. -/
theorem sevenOfEightLinesSquare_antiDiag_ne_21609 :
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a20 ≠
      21609 := by
  norm_num [sevenOfEightLinesSquare]

/-- The failing anti-diagonal equals three times the center entry (`10092 = 3 * 3364`). -/
theorem sevenOfEightLinesSquare_antiDiag_eq_three_center :
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a20 =
      3 * sevenOfEightLinesSquare.a11 := by
  norm_num [sevenOfEightLinesSquare]

/-- Complete 8-line breakdown: all 3 rows, all 3 columns, and the main diagonal equal `21609`,
while the anti-diagonal equals `10092 ≠ 21609`. -/
theorem sevenOfEightLinesSquare_seven_lines_sum :
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a01 + sevenOfEightLinesSquare.a02 = 21609 ∧
    sevenOfEightLinesSquare.a10 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a12 = 21609 ∧
    sevenOfEightLinesSquare.a20 + sevenOfEightLinesSquare.a21 + sevenOfEightLinesSquare.a22 = 21609 ∧
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a10 + sevenOfEightLinesSquare.a20 = 21609 ∧
    sevenOfEightLinesSquare.a01 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a21 = 21609 ∧
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a12 + sevenOfEightLinesSquare.a22 = 21609 ∧
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a22 = 21609 ∧
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a20 = 10092 ∧
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a20 ≠ 21609 :=
  ⟨sevenOfEightLinesSquare_row0_sum,
   sevenOfEightLinesSquare_row1_sum,
   sevenOfEightLinesSquare_row2_sum,
   sevenOfEightLinesSquare_col0_sum,
   sevenOfEightLinesSquare_col1_sum,
   sevenOfEightLinesSquare_col2_sum,
   sevenOfEightLinesSquare_mainDiag_sum,
   sevenOfEightLinesSquare_antiDiag_sum,
   sevenOfEightLinesSquare_antiDiag_ne_21609⟩

/-- The list of 8 line sums of `sevenOfEightLinesSquare` is
`[21609, 21609, 21609, 21609, 21609, 21609, 21609, 10092]`. -/
theorem sevenOfEightLinesSquare_lineSums :
    sevenOfEightLinesSquare.lineSums =
      [21609, 21609, 21609, 21609, 21609, 21609, 21609, 10092] := by
  rfl

/-- Exactly 7 of the 8 line sums of `sevenOfEightLinesSquare` equal `21609`. -/
theorem sevenOfEightLinesSquare_lineSums_count :
    sevenOfEightLinesSquare.lineSums.countP (fun x => x = 21609) = 7 := by
  rfl

/-- `sevenOfEightLinesSquare` does not satisfy `IsMagicSum` at `21609` because its anti-diagonal
sums to `10092 ≠ 21609`. -/
theorem sevenOfEightLinesSquare_not_isMagicSum_21609 :
    ¬ IsMagicSum sevenOfEightLinesSquare 21609 := by
  intro h
  exact sevenOfEightLinesSquare_antiDiag_ne_21609 h.2.2.2.2.2.2.2

/-- `sevenOfEightLinesSquare` is not a full 8-line magic square for any target sum `M`. -/
theorem sevenOfEightLinesSquare_not_isMagicSum (M : ℤ) :
    ¬ IsMagicSum sevenOfEightLinesSquare M := by
  intro h
  have hM : M = 21609 := by
    have hr0 := h.1
    linarith [sevenOfEightLinesSquare_row0_sum]
  subst hM
  exact sevenOfEightLinesSquare_not_isMagicSum_21609 h

/-- No magic sum exists for `sevenOfEightLinesSquare`. -/
theorem sevenOfEightLinesSquare_no_magicSum :
    ¬ ∃ M : ℤ, IsMagicSum sevenOfEightLinesSquare M := by
  rintro ⟨M, hM⟩
  exact sevenOfEightLinesSquare_not_isMagicSum M hM

/-- `sevenOfEightLinesSquare` is not a full 8-line magic square of distinct positive squares. -/
theorem sevenOfEightLinesSquare_not_isMagicSquareOfSquares :
    ¬ IsMagicSquareOfSquares sevenOfEightLinesSquare := by
  intro h
  exact sevenOfEightLinesSquare_no_magicSum h.1

/-- Complete bundled specification of `sevenOfEightLinesSquare`: pairwise distinct positive
squares whose 3 rows, 3 columns, and main diagonal all equal `21609`, while the anti-diagonal
equals `10092 ≠ 21609`. -/
theorem sevenOfEightLinesSquare_spec :
    AllDistinct sevenOfEightLinesSquare ∧
    AllPositiveSquares sevenOfEightLinesSquare ∧
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a01 + sevenOfEightLinesSquare.a02 = 21609 ∧
    sevenOfEightLinesSquare.a10 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a12 = 21609 ∧
    sevenOfEightLinesSquare.a20 + sevenOfEightLinesSquare.a21 + sevenOfEightLinesSquare.a22 = 21609 ∧
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a10 + sevenOfEightLinesSquare.a20 = 21609 ∧
    sevenOfEightLinesSquare.a01 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a21 = 21609 ∧
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a12 + sevenOfEightLinesSquare.a22 = 21609 ∧
    sevenOfEightLinesSquare.a00 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a22 = 21609 ∧
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a20 = 10092 ∧
    sevenOfEightLinesSquare.a02 + sevenOfEightLinesSquare.a11 + sevenOfEightLinesSquare.a20 ≠ 21609 :=
  ⟨sevenOfEightLinesSquare_allDistinct,
   sevenOfEightLinesSquare_allPositiveSquares,
   sevenOfEightLinesSquare_seven_lines_sum⟩

/-- Existence of a `3×3` square of nine pairwise distinct positive squares whose 3 rows, 3 columns,
and main diagonal all sum to `21609` (7 of 8 magic lines), while its anti-diagonal sums to
`10092 ≠ 21609`, witnessed by `sevenOfEightLinesSquare`. -/
theorem exists_seven_of_eight_lines_magic_squares :
    ∃ S : Square3x3,
      AllDistinct S ∧
      AllPositiveSquares S ∧
      S.a00 + S.a01 + S.a02 = 21609 ∧
      S.a10 + S.a11 + S.a12 = 21609 ∧
      S.a20 + S.a21 + S.a22 = 21609 ∧
      S.a00 + S.a10 + S.a20 = 21609 ∧
      S.a01 + S.a11 + S.a21 = 21609 ∧
      S.a02 + S.a12 + S.a22 = 21609 ∧
      S.a00 + S.a11 + S.a22 = 21609 ∧
      S.a02 + S.a11 + S.a20 = 10092 ∧
      S.a02 + S.a11 + S.a20 ≠ 21609 :=
  ⟨sevenOfEightLinesSquare, sevenOfEightLinesSquare_spec⟩

/-- Target-sum-polymorphic sharpness corollary: there exist a `3×3` grid `S` of nine distinct
positive squares and a target sum `M` such that `7` of the `8` magic lines sum to `M` while `S`
is not magic. -/
theorem exists_seven_of_eight_lines_square :
    ∃ S : Square3x3, ∃ M : ℤ,
      AllDistinct S ∧
      AllPositiveSquares S ∧
      S.lineSums.countP (fun x => x = M) = 7 ∧
      ¬ IsMagicSum S M ∧
      ¬ ∃ M' : ℤ, IsMagicSum S M' :=
  ⟨sevenOfEightLinesSquare, 21609,
   sevenOfEightLinesSquare_allDistinct,
   sevenOfEightLinesSquare_allPositiveSquares,
   sevenOfEightLinesSquare_lineSums_count,
   sevenOfEightLinesSquare_not_isMagicSum_21609,
   sevenOfEightLinesSquare_no_magicSum⟩

end MagicSquared.Literature.SallowsSevenLines
