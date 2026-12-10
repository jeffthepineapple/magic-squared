import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Perimeter Sum, Knight's-Move, and Alternating Quadratic Identities

For any `3 × 3` magic square `S : Square3x3` satisfying `IsMagicSum S M`, the eight perimeter
entries satisfy exact linear and quadratic relations determined by the center `S.a11` and the
Lucas parameters `u = S.a22 - S.a11` and `v = S.a20 - S.a11`:

- **Corner and edge linear sums**:
  - `corner_sum_eq_four_center`: `S.a00 + S.a02 + S.a20 + S.a22 = 4 * S.a11`
  - `edge_sum_eq_four_center`: `S.a01 + S.a10 + S.a12 + S.a21 = 4 * S.a11`
  - `corner_sum_eq_edge_sum` and `perimeter_sum_eq_eight_center`
- **Four knight's-move identities** (each corner is the arithmetic mean of its two opposite
  knight's-move edge midpoints):
  - `knight_move_a00`: `2 * S.a00 = S.a12 + S.a21`
  - `knight_move_a02`: `2 * S.a02 = S.a10 + S.a21`
  - `knight_move_a20`: `2 * S.a20 = S.a01 + S.a12`
  - `knight_move_a22`: `2 * S.a22 = S.a01 + S.a10`
- **Alternating perimeter square-sum identity** and quadratic consequences:
  - `alternating_perimeter_sq_sum`:
    `(S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2) -
      (S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2) =
      2 * ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2)`
  - `two_mul_corner_sq_sum_sub_edge_sq_sum`:
    `2 * (S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2) -
      (S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2) = 4 * S.a11 ^ 2`
  - `corner_sq_sum_lt_edge_sq_sum_of_distinct`: for any magic square with pairwise distinct
    entries, the sum of squares of the four edge entries strictly exceeds that of the four corners.
-/

namespace MagicSquared.Geometry.PerimeterSumIdentities

/-! ## Corner and Edge Linear Sum Identities -/

/-- In any `3 × 3` magic square, the four corner entries sum to `4 * S.a11`. -/
theorem corner_sum_eq_four_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 + S.a02 + S.a20 + S.a22 = 4 * S.a11 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  linarith

/-- In any `3 × 3` magic square, the four non-corner edge entries sum to `4 * S.a11`. -/
theorem edge_sum_eq_four_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a01 + S.a10 + S.a12 + S.a21 = 4 * S.a11 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  linarith

/-- Combined corner-sum and edge-sum identity for any `3 × 3` magic square. -/
theorem corner_and_edge_sums (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 + S.a02 + S.a20 + S.a22 = 4 * S.a11 ∧
    S.a01 + S.a10 + S.a12 + S.a21 = 4 * S.a11 :=
  ⟨corner_sum_eq_four_center S M h, edge_sum_eq_four_center S M h⟩

/-- In any `3 × 3` magic square, the four corners have the same sum as the four edge midpoints. -/
theorem corner_sum_eq_edge_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 + S.a02 + S.a20 + S.a22 = S.a01 + S.a10 + S.a12 + S.a21 := by
  linarith [corner_sum_eq_four_center S M h, edge_sum_eq_four_center S M h]

/-- In any `3 × 3` magic square, all eight perimeter entries sum to `8 * S.a11`. -/
theorem perimeter_sum_eq_eight_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 + S.a01 + S.a02 + S.a10 + S.a12 + S.a20 + S.a21 + S.a22 = 8 * S.a11 := by
  linarith [corner_sum_eq_four_center S M h, edge_sum_eq_four_center S M h]

/-! ## Knight's-Move Identities -/

/-- Top-left knight's-move identity: `2 * S.a00 = S.a12 + S.a21`. -/
theorem knight_move_a00 (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    2 * S.a00 = S.a12 + S.a21 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  linarith

/-- Top-right knight's-move identity: `2 * S.a02 = S.a10 + S.a21`. -/
theorem knight_move_a02 (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    2 * S.a02 = S.a10 + S.a21 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  linarith

/-- Bottom-left knight's-move identity: `2 * S.a20 = S.a01 + S.a12`. -/
theorem knight_move_a20 (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    2 * S.a20 = S.a01 + S.a12 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  linarith

/-- Bottom-right knight's-move identity: `2 * S.a22 = S.a01 + S.a10`. -/
theorem knight_move_a22 (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    2 * S.a22 = S.a01 + S.a10 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  linarith

/-- All four knight's-move arithmetic-progression identities bundled together. -/
theorem knight_move_identities (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    2 * S.a00 = S.a12 + S.a21 ∧
    2 * S.a02 = S.a10 + S.a21 ∧
    2 * S.a20 = S.a01 + S.a12 ∧
    2 * S.a22 = S.a01 + S.a10 :=
  ⟨knight_move_a00 S M h, knight_move_a02 S M h,
   knight_move_a20 S M h, knight_move_a22 S M h⟩

/-! ## Quadratic Perimeter and Alternating Square-Sum Identities -/

/-- Sum of squares of the four corner entries in terms of `S.a11` and the Lucas steps
`u = S.a22 - S.a11`, `v = S.a20 - S.a11`. -/
theorem corner_sq_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2 =
      4 * S.a11 ^ 2 + 2 * ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2) := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp h).2
  conv_lhs => rw [hS]
  dsimp [lucasSquare]
  ring

/-- Sum of squares of the four non-corner edge entries in terms of `S.a11` and the Lucas steps
`u = S.a22 - S.a11`, `v = S.a20 - S.a11`. -/
theorem edge_sq_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2 =
      4 * S.a11 ^ 2 + 4 * ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2) := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp h).2
  conv_lhs => rw [hS]
  dsimp [lucasSquare]
  ring

/-- Alternating perimeter square-sum identity: the sum of squares of the four edge midpoints
minus the sum of squares of the four corners equals `2 * ((S.a22 - S.a11)^2 + (S.a20 - S.a11)^2)`. -/
theorem alternating_perimeter_sq_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    (S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2) -
      (S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2) =
      2 * ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2) := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp h).2
  conv_lhs => rw [hS]
  dsimp [lucasSquare]
  ring

/-- Step-free quadratic balance between corners, edge midpoints, and center:
twice the corner square-sum minus the edge square-sum equals `4 * S.a11 ^ 2`. -/
theorem two_mul_corner_sq_sum_sub_edge_sq_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    2 * (S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2) -
      (S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2) = 4 * S.a11 ^ 2 := by
  have hc := corner_sq_sum S M h
  have he := edge_sq_sum S M h
  linarith

/-- In any `3 × 3` magic square, the sum of squares of the four corners is at most the sum of
squares of the four edge midpoints. -/
theorem corner_sq_sum_le_edge_sq_sum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2 ≤
      S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2 := by
  have halt := alternating_perimeter_sq_sum S M h
  have hu : 0 ≤ (S.a22 - S.a11) ^ 2 := sq_nonneg (S.a22 - S.a11)
  have hv : 0 ≤ (S.a20 - S.a11) ^ 2 := sq_nonneg (S.a20 - S.a11)
  linarith

/-- In any `3 × 3` magic square with pairwise distinct entries, the sum of squares of the four
edge midpoints strictly exceeds the sum of squares of the four corners. -/
theorem corner_sq_sum_lt_edge_sq_sum_of_distinct (S : Square3x3) (M : ℤ)
    (h : IsMagicSum S M) (hd : AllDistinct S) :
    S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2 <
      S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2 := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp h).2
  have hd_lucas : AllDistinct (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := by
    rwa [← hS]
  have hu_ne : S.a22 - S.a11 ≠ 0 := ((distinct_lucas_iff _ _ _).mp hd_lucas).1
  have hv_ne : S.a20 - S.a11 ≠ 0 := ((distinct_lucas_iff _ _ _).mp hd_lucas).2.1
  have hu_pos : 0 < (S.a22 - S.a11) ^ 2 := sq_pos_of_ne_zero hu_ne
  have hv_pos : 0 < (S.a20 - S.a11) ^ 2 := sq_pos_of_ne_zero hv_ne
  have halt := alternating_perimeter_sq_sum S M h
  linarith

/-! ## Specializations to `IsMagicSquareOfSquares` -/

/-- Specialization of perimeter linear, knight's-move, and strict quadratic inequalities to any
`IsMagicSquareOfSquares S`. -/
theorem magic_square_of_squares_perimeter_identities (S : Square3x3)
    (h : IsMagicSquareOfSquares S) :
    S.a00 + S.a02 + S.a20 + S.a22 = 4 * S.a11 ∧
    S.a01 + S.a10 + S.a12 + S.a21 = 4 * S.a11 ∧
    (2 * S.a00 = S.a12 + S.a21 ∧
     2 * S.a02 = S.a10 + S.a21 ∧
     2 * S.a20 = S.a01 + S.a12 ∧
     2 * S.a22 = S.a01 + S.a10) ∧
    (S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2) -
      (S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2) =
      2 * ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2) ∧
    S.a00 ^ 2 + S.a02 ^ 2 + S.a20 ^ 2 + S.a22 ^ 2 <
      S.a01 ^ 2 + S.a10 ^ 2 + S.a12 ^ 2 + S.a21 ^ 2 := by
  rcases h with ⟨⟨M, hM⟩, hd, _⟩
  exact ⟨corner_sum_eq_four_center S M hM,
         edge_sum_eq_four_center S M hM,
         knight_move_identities S M hM,
         alternating_perimeter_sq_sum S M hM,
         corner_sq_sum_lt_edge_sq_sum_of_distinct S M hM hd⟩

end MagicSquared.Geometry.PerimeterSumIdentities
