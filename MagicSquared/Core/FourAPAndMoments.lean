import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring

/-!
# Four-AP Structure and Quadratic Moments of Lucas Squares

This file establishes linear and quadratic moment identities for `lucasSquare C u v`:
- `lucas_total_sum`: the sum of all 9 entries is `9 * C`,
- `lucas_sum_of_squares`: the sum of squares of all 9 entries is `9 * C ^ 2 + 6 * (u ^ 2 + v ^ 2)`,
- `lucas_row0_row2_sq_balance`: the first and third rows have equal sums of squares,
- `lucas_col0_col2_sq_balance`: the first and third columns have equal sums of squares,
- `lucas_corner_edge_sums`: the four corners sum to `4 * C`, and the four edge midpoints sum to `4 * C`.
-/

/-- The sum of all 9 entries of `lucasSquare C u v` equals `9 * C`. -/
theorem lucas_total_sum (C u v : ℤ) :
    (lucasSquare C u v).a00 + (lucasSquare C u v).a01 + (lucasSquare C u v).a02 +
    (lucasSquare C u v).a10 + (lucasSquare C u v).a11 + (lucasSquare C u v).a12 +
    (lucasSquare C u v).a20 + (lucasSquare C u v).a21 + (lucasSquare C u v).a22 = 9 * C := by
  dsimp [lucasSquare]
  ring

/-- The `toList.sum` form of `lucas_total_sum`. -/
theorem lucas_total_sum_toList (C u v : ℤ) :
    (lucasSquare C u v).toList.sum = 9 * C := by
  dsimp [Square3x3.toList, lucasSquare]
  ring

/-- The sum of squares of all 9 entries of `lucasSquare C u v` equals
`9 * C ^ 2 + 6 * (u ^ 2 + v ^ 2)`. -/
theorem lucas_sum_of_squares (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2 +
    (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a12 ^ 2 +
    (lucasSquare C u v).a20 ^ 2 + (lucasSquare C u v).a21 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      9 * C ^ 2 + 6 * (u ^ 2 + v ^ 2) := by
  dsimp [lucasSquare]
  ring

/-- The `toList` form of `lucas_sum_of_squares`. -/
theorem lucas_sum_of_squares_toList (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (· ^ 2)).sum = 9 * C ^ 2 + 6 * (u ^ 2 + v ^ 2) := by
  dsimp [Square3x3.toList, lucasSquare]
  ring

/-- The first and third rows of `lucasSquare C u v` have equal sums of squares. -/
theorem lucas_row0_row2_sq_balance (C u v : ℤ) :
    ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2) -
    ((lucasSquare C u v).a20 ^ 2 + (lucasSquare C u v).a21 ^ 2 + (lucasSquare C u v).a22 ^ 2) = 0 := by
  dsimp [lucasSquare]
  ring

/-- The first and third columns of `lucasSquare C u v` have equal sums of squares. -/
theorem lucas_col0_col2_sq_balance (C u v : ℤ) :
    ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a20 ^ 2) -
    ((lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a12 ^ 2 + (lucasSquare C u v).a22 ^ 2) = 0 := by
  dsimp [lucasSquare]
  ring

/-- In `lucasSquare C u v`, the four corner entries sum to `4 * C` and the four edge-midpoint
entries sum to `4 * C`. -/
theorem lucas_corner_edge_sums (C u v : ℤ) :
    (lucasSquare C u v).a00 + (lucasSquare C u v).a02 +
      (lucasSquare C u v).a20 + (lucasSquare C u v).a22 = 4 * C ∧
    (lucasSquare C u v).a01 + (lucasSquare C u v).a10 +
      (lucasSquare C u v).a12 + (lucasSquare C u v).a21 = 4 * C := by
  dsimp [lucasSquare]
  exact ⟨by ring, by ring⟩
