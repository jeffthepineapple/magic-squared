import MagicSquared.Core.Basic
import MagicSquared.Core.LineDependence
import MagicSquared.Core.Primitive
import Mathlib.Tactic.NormNum

/-!
# The Parker Square (Semimagic + Main Diagonal Near-Miss with Repeated Squares)

This file formalizes Matt Parker's famous 3×3 near-miss square of squares (`parkerSquare`):

```
  29²   1²  47²       841     1  2209
  41²  37²   1²   =  1681  1369     1
  23²  41²  29²       529  1681   841
```

It fails `IsMagicSquareOfSquares` for **two** independent reasons:
1. **Repeated entries (`¬ AllDistinct parkerSquare`)**: only 6 distinct squares appear
   (`841`, `1`, `1681` each occur twice).
2. **Failed anti-diagonal (`¬ ∃ M, IsMagicSum parkerSquare M`)**: all 3 rows, all 3 columns,
   and the **main diagonal** (`841 + 1369 + 841 = 3051`) sum to `3051` (7 of 8 lines), whereas
   the **anti-diagonal** sums to `2209 + 1369 + 529 = 4107 = 3 * 1369 ≠ 3051`.

We also prove the general linear identity `antiDiag_eq_three_center_of_rows_col_mainDiag`:
whenever Row 0, Row 2, Column 1, and the main diagonal all sum to `M`, the anti-diagonal is
forced to equal `3 * a11`, explaining why any 7-of-8-line square with `M ≠ 3 * a11` misses
the remaining diagonal by `3 * a11 - M`.
-/

namespace MagicSquared.Literature.ParkerSquare

/-- Positive integer square roots underlying the Parker Square. -/
def parkerRootSquare : RootSquare3x3 where
  r00 := 29
  r01 := 1
  r02 := 47
  r10 := 41
  r11 := 37
  r12 := 1
  r20 := 23
  r21 := 41
  r22 := 29

/-- The Parker Square: a 3×3 grid of positive squares summing to `3051` on 7 of 8 lines. -/
def parkerSquare : Square3x3 where
  a00 := 841
  a01 := 1
  a02 := 2209
  a10 := 1681
  a11 := 1369
  a12 := 1
  a20 := 529
  a21 := 1681
  a22 := 841

/-- Squaring `parkerRootSquare` entrywise yields `parkerSquare`. -/
theorem parkerRootSquare_toSquare : parkerRootSquare.toSquare = parkerSquare := by
  rfl

/-- Explicit square representations of all 9 entries of `parkerSquare`. -/
theorem parkerSquare_entry_squares :
    parkerSquare.a00 = 29 ^ 2 ∧
    parkerSquare.a01 = 1 ^ 2 ∧
    parkerSquare.a02 = 47 ^ 2 ∧
    parkerSquare.a10 = 41 ^ 2 ∧
    parkerSquare.a11 = 37 ^ 2 ∧
    parkerSquare.a12 = 1 ^ 2 ∧
    parkerSquare.a20 = 23 ^ 2 ∧
    parkerSquare.a21 = 41 ^ 2 ∧
    parkerSquare.a22 = 29 ^ 2 := by
  norm_num [parkerSquare]

/-- All 9 roots of `parkerRootSquare` are strictly positive. -/
theorem parkerRootSquare_allPos : parkerRootSquare.AllPos := by
  unfold RootSquare3x3.AllPos parkerRootSquare
  norm_num

/-- The 9 roots of `parkerRootSquare` are globally coprime (`gcd = 1`). -/
theorem parkerRootSquare_isPrimitive : parkerRootSquare.IsPrimitive := by
  rw [RootSquare3x3.isPrimitive_iff_gcd9_eq_one]
  rfl

/-- Every entry of `parkerSquare` is a positive perfect square. -/
theorem parkerSquare_allPositiveSquares : AllPositiveSquares parkerSquare := by
  rw [← parkerRootSquare_toSquare]
  exact RootSquare3x3.allPositiveSquares_toSquare parkerRootSquare_allPos

/-- Row 0 of `parkerSquare` sums to `3051`. -/
theorem parkerSquare_row0_sum :
    parkerSquare.a00 + parkerSquare.a01 + parkerSquare.a02 = 3051 := by
  norm_num [parkerSquare]

/-- Row 1 of `parkerSquare` sums to `3051`. -/
theorem parkerSquare_row1_sum :
    parkerSquare.a10 + parkerSquare.a11 + parkerSquare.a12 = 3051 := by
  norm_num [parkerSquare]

/-- Row 2 of `parkerSquare` sums to `3051`. -/
theorem parkerSquare_row2_sum :
    parkerSquare.a20 + parkerSquare.a21 + parkerSquare.a22 = 3051 := by
  norm_num [parkerSquare]

/-- Column 0 of `parkerSquare` sums to `3051`. -/
theorem parkerSquare_col0_sum :
    parkerSquare.a00 + parkerSquare.a10 + parkerSquare.a20 = 3051 := by
  norm_num [parkerSquare]

/-- Column 1 of `parkerSquare` sums to `3051`. -/
theorem parkerSquare_col1_sum :
    parkerSquare.a01 + parkerSquare.a11 + parkerSquare.a21 = 3051 := by
  norm_num [parkerSquare]

/-- Column 2 of `parkerSquare` sums to `3051`. -/
theorem parkerSquare_col2_sum :
    parkerSquare.a02 + parkerSquare.a12 + parkerSquare.a22 = 3051 := by
  norm_num [parkerSquare]

/-- The main diagonal of `parkerSquare` (`841 + 1369 + 841`) sums to `3051`. -/
theorem parkerSquare_mainDiag_sum :
    parkerSquare.a00 + parkerSquare.a11 + parkerSquare.a22 = 3051 := by
  norm_num [parkerSquare]

/-- The anti-diagonal of `parkerSquare` (`2209 + 1369 + 529`) sums to `4107`. -/
theorem parkerSquare_antiDiag_sum :
    parkerSquare.a02 + parkerSquare.a11 + parkerSquare.a20 = 4107 := by
  norm_num [parkerSquare]

/-- The anti-diagonal of `parkerSquare` does not equal the target sum `3051`. -/
theorem parkerSquare_antiDiag_ne_3051 :
    parkerSquare.a02 + parkerSquare.a11 + parkerSquare.a20 ≠ 3051 := by
  norm_num [parkerSquare]

/-- Structural identity: in any `Square3x3` whose Row 0, Row 2, Column 1, and main diagonal
all sum to `M`, the anti-diagonal automatically equals `3 * S.a11`. -/
theorem antiDiag_eq_three_center_of_rows_col_mainDiag (S : Square3x3) (M : ℤ)
    (hr0 : S.a00 + S.a01 + S.a02 = M)
    (hr2 : S.a20 + S.a21 + S.a22 = M)
    (hc1 : S.a01 + S.a11 + S.a21 = M)
    (hd0 : S.a00 + S.a11 + S.a22 = M) :
    S.a02 + S.a11 + S.a20 = 3 * S.a11 := by
  linarith

/-- In `parkerSquare`, the failing anti-diagonal equals `3 * parkerSquare.a11 = 4107`. -/
theorem parkerSquare_antiDiag_eq_three_center :
    parkerSquare.a02 + parkerSquare.a11 + parkerSquare.a20 = 3 * parkerSquare.a11 :=
  antiDiag_eq_three_center_of_rows_col_mainDiag parkerSquare 3051
    parkerSquare_row0_sum parkerSquare_row2_sum parkerSquare_col1_sum parkerSquare_mainDiag_sum

/-- Complete 8-line breakdown: all 3 rows, all 3 columns, and the main diagonal equal `3051`
(7 of 8 lines), while the anti-diagonal equals `4107 ≠ 3051`. -/
theorem parkerSquare_seven_lines_sum :
    parkerSquare.a00 + parkerSquare.a01 + parkerSquare.a02 = 3051 ∧
    parkerSquare.a10 + parkerSquare.a11 + parkerSquare.a12 = 3051 ∧
    parkerSquare.a20 + parkerSquare.a21 + parkerSquare.a22 = 3051 ∧
    parkerSquare.a00 + parkerSquare.a10 + parkerSquare.a20 = 3051 ∧
    parkerSquare.a01 + parkerSquare.a11 + parkerSquare.a21 = 3051 ∧
    parkerSquare.a02 + parkerSquare.a12 + parkerSquare.a22 = 3051 ∧
    parkerSquare.a00 + parkerSquare.a11 + parkerSquare.a22 = 3051 ∧
    parkerSquare.a02 + parkerSquare.a11 + parkerSquare.a20 = 4107 ∧
    parkerSquare.a02 + parkerSquare.a11 + parkerSquare.a20 ≠ 3051 :=
  ⟨parkerSquare_row0_sum, parkerSquare_row1_sum, parkerSquare_row2_sum,
   parkerSquare_col0_sum, parkerSquare_col1_sum, parkerSquare_col2_sum,
   parkerSquare_mainDiag_sum, parkerSquare_antiDiag_sum, parkerSquare_antiDiag_ne_3051⟩

/-- The list of 8 line sums of `parkerSquare` is `[3051, 3051, 3051, 3051, 3051, 3051, 3051, 4107]`. -/
theorem parkerSquare_lineSums :
    parkerSquare.lineSums = [3051, 3051, 3051, 3051, 3051, 3051, 3051, 4107] := by
  rfl

/-- Exactly 7 of the 8 line sums of `parkerSquare` equal `3051`. -/
theorem parkerSquare_lineSums_count :
    parkerSquare.lineSums.countP (fun x => x = 3051) = 7 := by
  rfl

/-- Explicit repeated entry pairs in `parkerSquare` (`841`, `1`, and `1681` each appear twice). -/
theorem parkerSquare_repeated_entries :
    parkerSquare.a00 = parkerSquare.a22 ∧
    parkerSquare.a01 = parkerSquare.a12 ∧
    parkerSquare.a10 = parkerSquare.a21 := by
  norm_num [parkerSquare]

/-- The 9 entries of `parkerSquare` are not pairwise distinct. -/
theorem parkerSquare_not_allDistinct : ¬ AllDistinct parkerSquare := by
  unfold AllDistinct parkerSquare Square3x3.toList
  simp

/-- The entries of `parkerSquare` realize exactly 6 distinct positive square values. -/
theorem parkerSquare_six_distinct_values :
    ([841, 1, 2209, 1681, 1369, 529] : List ℤ).Nodup ∧
    ∀ x : ℤ, x ∈ parkerSquare.toList ↔ x ∈ ([841, 1, 2209, 1681, 1369, 529] : List ℤ) := by
  constructor
  · simp
  · intro x
    unfold parkerSquare Square3x3.toList
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- `parkerSquare` does not have magic sum `3051` (its anti-diagonal fails). -/
theorem parkerSquare_not_isMagicSum_3051 : ¬ IsMagicSum parkerSquare 3051 := by
  intro h
  exact parkerSquare_antiDiag_ne_3051 h.2.2.2.2.2.2.2

/-- `parkerSquare` is not a magic square for any target sum `M`. -/
theorem parkerSquare_not_isMagicSum (M : ℤ) : ¬ IsMagicSum parkerSquare M := by
  intro h
  have hM : M = 3051 := by
    have hr0 := h.1
    linarith [parkerSquare_row0_sum]
  subst hM
  exact parkerSquare_not_isMagicSum_3051 h

/-- No magic sum exists for `parkerSquare`. -/
theorem parkerSquare_no_magicSum : ¬ ∃ M : ℤ, IsMagicSum parkerSquare M := by
  rintro ⟨M, hM⟩
  exact parkerSquare_not_isMagicSum M hM

/-- `parkerSquare` is not a 3×3 magic square of distinct positive squares. -/
theorem parkerSquare_not_isMagicSquareOfSquares : ¬ IsMagicSquareOfSquares parkerSquare := by
  intro h
  exact parkerSquare_not_allDistinct h.2.1

/-- Headline summary of the Parker Square for synthesis and benchmark tables. -/
theorem parkerSquare_properties :
    AllPositiveSquares parkerSquare ∧
    ¬ AllDistinct parkerSquare ∧
    (¬ ∃ M : ℤ, IsMagicSum parkerSquare M) ∧
    ¬ IsMagicSquareOfSquares parkerSquare ∧
    parkerSquare.lineSums.countP (fun x => x = 3051) = 7 ∧
    parkerSquare.a00 + parkerSquare.a11 + parkerSquare.a22 = 3051 ∧
    parkerSquare.a02 + parkerSquare.a11 + parkerSquare.a20 = 4107 :=
  ⟨parkerSquare_allPositiveSquares,
   parkerSquare_not_allDistinct,
   parkerSquare_no_magicSum,
   parkerSquare_not_isMagicSquareOfSquares,
   parkerSquare_lineSums_count,
   parkerSquare_mainDiag_sum,
   parkerSquare_antiDiag_sum⟩

end MagicSquared.Literature.ParkerSquare
