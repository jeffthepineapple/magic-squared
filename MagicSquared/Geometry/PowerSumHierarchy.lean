import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.FourAPAndMoments
import Mathlib.Tactic.Ring

/-!
# Power-Sum Hierarchy of 3×3 Lucas Magic Squares

For `S = lucasSquare C u v`, every line sum of `x ^ 1` equals `3 * C`, while higher power sums
split into a clean algebraic hierarchy in `C`, `u`, and `v`:

- **`k = 1` (Linear hierarchy)**: All 8 lines (3 rows, 3 columns, 2 main diagonals) sum to `3 * C`,
  the total entry sum is `9 * C`, and the 1st central moment `∑ (x_ij - C)` vanishes.
- **`k = 2` (Quadratic hierarchy)**: The 8 line sums of `x ^ 2` evaluate to the 6 closed forms
  `3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 ± u * v)` (outer rows/columns),
  `3 * C ^ 2 + 2 * (u ± v) ^ 2` (middle column/row), and
  `3 * C ^ 2 + 2 * u ^ 2`, `3 * C ^ 2 + 2 * v ^ 2` (main and anti-diagonals),
  with total square sum `9 * C ^ 2 + 6 * (u ^ 2 + v ^ 2)` and 2nd central moment `6 * (u ^ 2 + v ^ 2)`.
- **`k = 3` (Cubic hierarchy)**: Along the four central lines (`diag_main`, `diag_anti`, `row1`, `col1`)
  the central deviations cancel cubically, giving `3 * C ^ 3 + 6 * C * d ^ 2` for `d ∈ {u, v, u - v, u + v}`;
  on the four outer lines cubic skew terms `± 3 * u * v * (u ± v)` appear and cancel across opposite
  pairs, yielding total cube sum `9 * C ^ 3 + 18 * C * (u ^ 2 + v ^ 2)` and vanishing 3rd central moment.
- **`k = 4` (Quartic central & raw moments)**: The 4th central moment over all 9 entries is
  `∑ (x_ij - C) ^ 4 = 6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2`, and the raw 4th power sum is
  `9 * C ^ 4 + 36 * C ^ 2 * (u ^ 2 + v ^ 2) + 6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2`.
-/

namespace MagicSquared.Geometry.PowerSumHierarchy

/-! ## `k = 1`: Linear Line Sums and First Central Moment -/

/-- Row 0 first-power sum on `lucasSquare C u v`. -/
theorem lucas_row0_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a00 + (lucasSquare C u v).a01 + (lucasSquare C u v).a02 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Row 1 first-power sum on `lucasSquare C u v`. -/
theorem lucas_row1_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a10 + (lucasSquare C u v).a11 + (lucasSquare C u v).a12 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Row 2 first-power sum on `lucasSquare C u v`. -/
theorem lucas_row2_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a20 + (lucasSquare C u v).a21 + (lucasSquare C u v).a22 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Column 0 first-power sum on `lucasSquare C u v`. -/
theorem lucas_col0_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a00 + (lucasSquare C u v).a10 + (lucasSquare C u v).a20 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Column 1 first-power sum on `lucasSquare C u v`. -/
theorem lucas_col1_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a01 + (lucasSquare C u v).a11 + (lucasSquare C u v).a21 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Column 2 first-power sum on `lucasSquare C u v`. -/
theorem lucas_col2_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a02 + (lucasSquare C u v).a12 + (lucasSquare C u v).a22 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Main diagonal first-power sum on `lucasSquare C u v`. -/
theorem lucas_diag_main_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a00 + (lucasSquare C u v).a11 + (lucasSquare C u v).a22 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Anti-diagonal first-power sum on `lucasSquare C u v`. -/
theorem lucas_diag_anti_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a02 + (lucasSquare C u v).a11 + (lucasSquare C u v).a20 = 3 * C := by
  dsimp [lucasSquare]; ring

/-- Complete `k = 1` line-sum package: all 8 lines of `lucasSquare C u v` sum to `3 * C`. -/
theorem lucas_line_sums_pow1 (C u v : ℤ) :
    (lucasSquare C u v).a00 + (lucasSquare C u v).a01 + (lucasSquare C u v).a02 = 3 * C ∧
    (lucasSquare C u v).a10 + (lucasSquare C u v).a11 + (lucasSquare C u v).a12 = 3 * C ∧
    (lucasSquare C u v).a20 + (lucasSquare C u v).a21 + (lucasSquare C u v).a22 = 3 * C ∧
    (lucasSquare C u v).a00 + (lucasSquare C u v).a10 + (lucasSquare C u v).a20 = 3 * C ∧
    (lucasSquare C u v).a01 + (lucasSquare C u v).a11 + (lucasSquare C u v).a21 = 3 * C ∧
    (lucasSquare C u v).a02 + (lucasSquare C u v).a12 + (lucasSquare C u v).a22 = 3 * C ∧
    (lucasSquare C u v).a00 + (lucasSquare C u v).a11 + (lucasSquare C u v).a22 = 3 * C ∧
    (lucasSquare C u v).a02 + (lucasSquare C u v).a11 + (lucasSquare C u v).a20 = 3 * C :=
  lucasSquare_isMagicSum C u v

/-- The 1st central moment `∑ (x_ij - C)` over all 9 entries of `lucasSquare C u v` vanishes. -/
theorem lucas_central_moment1 (C u v : ℤ) :
    ((lucasSquare C u v).a00 - C) + ((lucasSquare C u v).a01 - C) + ((lucasSquare C u v).a02 - C) +
    ((lucasSquare C u v).a10 - C) + ((lucasSquare C u v).a11 - C) + ((lucasSquare C u v).a12 - C) +
    ((lucasSquare C u v).a20 - C) + ((lucasSquare C u v).a21 - C) + ((lucasSquare C u v).a22 - C) = 0 := by
  dsimp [lucasSquare]; ring

/-- List form of the vanishing 1st central moment. -/
theorem lucas_central_moment1_toList (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (fun x => x - C)).sum = 0 := by
  dsimp [Square3x3.toList, lucasSquare]; ring

/-! ## `k = 2`: Quadratic Line-Sum Hierarchy and Second Central Moment -/

/-- Row 0 sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 + u * v)`. -/
theorem lucas_row0_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 + u * v) := by
  dsimp [lucasSquare]; ring

/-- Row 1 sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * (u - v) ^ 2`. -/
theorem lucas_row1_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a12 ^ 2 =
      3 * C ^ 2 + 2 * (u - v) ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Row 2 sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 + u * v)`. -/
theorem lucas_row2_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a20 ^ 2 + (lucasSquare C u v).a21 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 + u * v) := by
  dsimp [lucasSquare]; ring

/-- Column 0 sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 - u * v)`. -/
theorem lucas_col0_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a20 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 - u * v) := by
  dsimp [lucasSquare]; ring

/-- Column 1 sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * (u + v) ^ 2`. -/
theorem lucas_col1_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a21 ^ 2 =
      3 * C ^ 2 + 2 * (u + v) ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Column 2 sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 - u * v)`. -/
theorem lucas_col2_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a12 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 - u * v) := by
  dsimp [lucasSquare]; ring

/-- Main diagonal sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * u ^ 2`. -/
theorem lucas_diag_main_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * u ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Anti-diagonal sum of squares on `lucasSquare C u v`: `3 * C ^ 2 + 2 * v ^ 2`. -/
theorem lucas_diag_anti_sq_sum (C u v : ℤ) :
    (lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a20 ^ 2 =
      3 * C ^ 2 + 2 * v ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Complete `k = 2` line-sum hierarchy on `lucasSquare C u v`: closed forms for all 8 lines. -/
theorem lucas_line_sums_sq (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 + u * v) ∧
    (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a12 ^ 2 =
      3 * C ^ 2 + 2 * (u - v) ^ 2 ∧
    (lucasSquare C u v).a20 ^ 2 + (lucasSquare C u v).a21 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 + u * v) ∧
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a20 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 - u * v) ∧
    (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a21 ^ 2 =
      3 * C ^ 2 + 2 * (u + v) ^ 2 ∧
    (lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a12 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + v ^ 2 - u * v) ∧
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * u ^ 2 ∧
    (lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a20 ^ 2 =
      3 * C ^ 2 + 2 * v ^ 2 :=
  ⟨lucas_row0_sq_sum C u v, lucas_row1_sq_sum C u v, lucas_row2_sq_sum C u v,
   lucas_col0_sq_sum C u v, lucas_col1_sq_sum C u v, lucas_col2_sq_sum C u v,
   lucas_diag_main_sq_sum C u v, lucas_diag_anti_sq_sum C u v⟩

/-- The 2nd central moment `∑ (x_ij - C) ^ 2` over all 9 entries equals `6 * (u ^ 2 + v ^ 2)`. -/
theorem lucas_central_moment2 (C u v : ℤ) :
    ((lucasSquare C u v).a00 - C) ^ 2 + ((lucasSquare C u v).a01 - C) ^ 2 +
    ((lucasSquare C u v).a02 - C) ^ 2 + ((lucasSquare C u v).a10 - C) ^ 2 +
    ((lucasSquare C u v).a11 - C) ^ 2 + ((lucasSquare C u v).a12 - C) ^ 2 +
    ((lucasSquare C u v).a20 - C) ^ 2 + ((lucasSquare C u v).a21 - C) ^ 2 +
    ((lucasSquare C u v).a22 - C) ^ 2 = 6 * (u ^ 2 + v ^ 2) := by
  dsimp [lucasSquare]; ring

/-- List form of the 2nd central moment `∑ (x_ij - C) ^ 2 = 6 * (u ^ 2 + v ^ 2)`. -/
theorem lucas_central_moment2_toList (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (fun x => (x - C) ^ 2)).sum = 6 * (u ^ 2 + v ^ 2) := by
  dsimp [Square3x3.toList, lucasSquare]; ring

/-! ## `k = 3`: Cubic Line Sums, Diagonal Sums, and Total Sum of Cubes -/

/-- Main diagonal sum of cubes on `lucasSquare C u v`: `3 * C ^ 3 + 6 * C * u ^ 2`. -/
theorem lucas_diag_main_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * u ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Anti-diagonal sum of cubes on `lucasSquare C u v`: `3 * C ^ 3 + 6 * C * v ^ 2`. -/
theorem lucas_diag_anti_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      3 * C ^ 3 + 6 * C * v ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Row 0 sum of cubes on `lucasSquare C u v`. -/
theorem lucas_row0_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 + u * v) + 3 * u * v * (u + v) := by
  dsimp [lucasSquare]; ring

/-- Row 1 sum of cubes on `lucasSquare C u v` (vanishing central cubic skew). -/
theorem lucas_row1_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a12 ^ 3 =
      3 * C ^ 3 + 6 * C * (u - v) ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Row 2 sum of cubes on `lucasSquare C u v`. -/
theorem lucas_row2_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 + u * v) - 3 * u * v * (u + v) := by
  dsimp [lucasSquare]; ring

/-- Column 0 sum of cubes on `lucasSquare C u v`. -/
theorem lucas_col0_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 - u * v) - 3 * u * v * (u - v) := by
  dsimp [lucasSquare]; ring

/-- Column 1 sum of cubes on `lucasSquare C u v` (vanishing central cubic skew). -/
theorem lucas_col1_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a21 ^ 3 =
      3 * C ^ 3 + 6 * C * (u + v) ^ 2 := by
  dsimp [lucasSquare]; ring

/-- Column 2 sum of cubes on `lucasSquare C u v`. -/
theorem lucas_col2_cube_sum (C u v : ℤ) :
    (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a12 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 - u * v) + 3 * u * v * (u - v) := by
  dsimp [lucasSquare]; ring

/-- Complete `k = 3` line-sum hierarchy on `lucasSquare C u v`: closed forms for all 8 lines. -/
theorem lucas_line_sums_cube (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 + u * v) + 3 * u * v * (u + v) ∧
    (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a12 ^ 3 =
      3 * C ^ 3 + 6 * C * (u - v) ^ 2 ∧
    (lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 + u * v) - 3 * u * v * (u + v) ∧
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 - u * v) - 3 * u * v * (u - v) ∧
    (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a21 ^ 3 =
      3 * C ^ 3 + 6 * C * (u + v) ^ 2 ∧
    (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a12 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + v ^ 2 - u * v) + 3 * u * v * (u - v) ∧
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * u ^ 2 ∧
    (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      3 * C ^ 3 + 6 * C * v ^ 2 :=
  ⟨lucas_row0_cube_sum C u v, lucas_row1_cube_sum C u v, lucas_row2_cube_sum C u v,
   lucas_col0_cube_sum C u v, lucas_col1_cube_sum C u v, lucas_col2_cube_sum C u v,
   lucas_diag_main_cube_sum C u v, lucas_diag_anti_cube_sum C u v⟩

/-- The sum of cubes of all 9 entries of `lucasSquare C u v` equals
`9 * C ^ 3 + 18 * C * (u ^ 2 + v ^ 2)`. -/
theorem lucas_sum_of_cubes (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3 +
    (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a12 ^ 3 +
    (lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      9 * C ^ 3 + 18 * C * (u ^ 2 + v ^ 2) := by
  dsimp [lucasSquare]; ring

/-- List form of the total sum of cubes: `∑ x_ij ^ 3 = 9 * C ^ 3 + 18 * C * (u ^ 2 + v ^ 2)`. -/
theorem lucas_sum_of_cubes_toList (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (· ^ 3)).sum = 9 * C ^ 3 + 18 * C * (u ^ 2 + v ^ 2) := by
  dsimp [Square3x3.toList, lucasSquare]; ring

/-- The 3rd central moment `∑ (x_ij - C) ^ 3` over all 9 entries vanishes identically. -/
theorem lucas_central_moment3 (C u v : ℤ) :
    ((lucasSquare C u v).a00 - C) ^ 3 + ((lucasSquare C u v).a01 - C) ^ 3 +
    ((lucasSquare C u v).a02 - C) ^ 3 + ((lucasSquare C u v).a10 - C) ^ 3 +
    ((lucasSquare C u v).a11 - C) ^ 3 + ((lucasSquare C u v).a12 - C) ^ 3 +
    ((lucasSquare C u v).a20 - C) ^ 3 + ((lucasSquare C u v).a21 - C) ^ 3 +
    ((lucasSquare C u v).a22 - C) ^ 3 = 0 := by
  dsimp [lucasSquare]; ring

/-- List form of the vanishing 3rd central moment `∑ (x_ij - C) ^ 3 = 0`. -/
theorem lucas_central_moment3_toList (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (fun x => (x - C) ^ 3)).sum = 0 := by
  dsimp [Square3x3.toList, lucasSquare]; ring

/-- Universal cubic-to-quadratic moment syzygy on `lucasSquare C u v`:
`∑ x_ij ^ 3 = 3 * C * (∑ x_ij ^ 2) - 18 * C ^ 3`, independent of `(u, v)`. -/
theorem lucas_sum_of_cubes_eq_three_center_mul_sq_sub (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (· ^ 3)).sum =
      3 * C * ((lucasSquare C u v).toList.map (· ^ 2)).sum - 18 * C ^ 3 := by
  rw [lucas_sum_of_cubes_toList, lucas_sum_of_squares_toList]
  ring

/-! ## `k = 4`: Exact Fourth Central Moment and Raw Fourth-Power Sum -/

/-- Exact 4th central moment over all 9 entries of `lucasSquare C u v`:
`∑ (x_ij - C) ^ 4 = 6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2`. -/
theorem lucas_central_moment4 (C u v : ℤ) :
    ((lucasSquare C u v).a00 - C) ^ 4 + ((lucasSquare C u v).a01 - C) ^ 4 +
    ((lucasSquare C u v).a02 - C) ^ 4 + ((lucasSquare C u v).a10 - C) ^ 4 +
    ((lucasSquare C u v).a11 - C) ^ 4 + ((lucasSquare C u v).a12 - C) ^ 4 +
    ((lucasSquare C u v).a20 - C) ^ 4 + ((lucasSquare C u v).a21 - C) ^ 4 +
    ((lucasSquare C u v).a22 - C) ^ 4 =
      6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2 := by
  dsimp [lucasSquare]; ring

/-- List form of the exact 4th central moment:
`∑ (x_ij - C) ^ 4 = 6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2`. -/
theorem lucas_central_moment4_toList (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (fun x => (x - C) ^ 4)).sum =
      6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2 := by
  dsimp [Square3x3.toList, lucasSquare]; ring

/-- Expanded polynomial form of the 4th central moment: `6 * u ^ 4 + 24 * u ^ 2 * v ^ 2 + 6 * v ^ 4`. -/
theorem lucas_central_moment4_expanded (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (fun x => (x - C) ^ 4)).sum =
      6 * u ^ 4 + 24 * u ^ 2 * v ^ 2 + 6 * v ^ 4 := by
  rw [lucas_central_moment4_toList]
  ring

/-- Raw 4th power sum over all 9 entries of `lucasSquare C u v`. -/
theorem lucas_sum_of_fourth_powers (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 4 + (lucasSquare C u v).a01 ^ 4 + (lucasSquare C u v).a02 ^ 4 +
    (lucasSquare C u v).a10 ^ 4 + (lucasSquare C u v).a11 ^ 4 + (lucasSquare C u v).a12 ^ 4 +
    (lucasSquare C u v).a20 ^ 4 + (lucasSquare C u v).a21 ^ 4 + (lucasSquare C u v).a22 ^ 4 =
      9 * C ^ 4 + 36 * C ^ 2 * (u ^ 2 + v ^ 2) + 6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2 := by
  dsimp [lucasSquare]; ring

/-- List form of the raw 4th power sum over all 9 entries of `lucasSquare C u v`. -/
theorem lucas_sum_of_fourth_powers_toList (C u v : ℤ) :
    ((lucasSquare C u v).toList.map (· ^ 4)).sum =
      9 * C ^ 4 + 36 * C ^ 2 * (u ^ 2 + v ^ 2) + 6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2 := by
  dsimp [Square3x3.toList, lucasSquare]; ring

/-! ## General `IsMagicSum` Moment Consequences -/

/-- For any 3×3 magic square `S` (`IsMagicSum S M`), the sum of cubes of all 9 entries is
uniquely determined by the center `S.a11` and the sum of squares of all 9 entries:
`∑ x_ij ^ 3 = 3 * S.a11 * (∑ x_ij ^ 2) - 18 * S.a11 ^ 3`. -/
theorem magic_sum_of_cubes_eq (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    (S.toList.map (· ^ 3)).sum = 3 * S.a11 * (S.toList.map (· ^ 2)).sum - 18 * S.a11 ^ 3 := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp h).2
  conv_lhs => rw [hS]
  rw [lucas_sum_of_cubes_eq_three_center_mul_sq_sub]
  rw [← hS]

/-- For any 3×3 magic square `S` (`IsMagicSum S M`), the 4th central moment around `S.a11` equals
`6 * ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2) ^ 2 + 12 * (S.a22 - S.a11) ^ 2 * (S.a20 - S.a11) ^ 2`. -/
theorem magic_central_moment4 (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    (S.toList.map (fun x => (x - S.a11) ^ 4)).sum =
      6 * ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2) ^ 2 +
        12 * (S.a22 - S.a11) ^ 2 * (S.a20 - S.a11) ^ 2 := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp h).2
  conv_lhs => rw [hS]
  simpa using lucas_central_moment4_toList S.a11 (S.a22 - S.a11) (S.a20 - S.a11)

end MagicSquared.Geometry.PowerSumHierarchy
