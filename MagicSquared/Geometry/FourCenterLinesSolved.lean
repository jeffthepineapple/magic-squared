import MagicSquared.Core.Basic
import Mathlib.Tactic.NormNum

/-!
# Four Center Lines Solved in Nine Distinct Positive Squares

Every `3×3` magic square of squares requires four distinct symmetric 3-term arithmetic
progressions of positive squares centered at `a11 = c^2` (along Row 1, Column 1, the main
diagonal, and the anti-diagonal), together with four border-line sum constraints.

The smallest integer `c` whose square is the hypotenuse of four distinct Pythagorean right
triangles is `c = 65 = 5 * 13`, with `65^2 = 4225`:
- `16^2 + 63^2 = 65^2`, yielding the 3-AP `(47^2, 65^2, 79^2) = (2209, 4225, 6241)` (step `2016`),
- `25^2 + 60^2 = 65^2`, yielding the 3-AP `(35^2, 65^2, 85^2) = (1225, 4225, 7225)` (step `3000`),
- `33^2 + 56^2 = 65^2`, yielding the 3-AP `(23^2, 65^2, 89^2) = (529, 4225, 7921)` (step `3696`),
- `39^2 + 52^2 = 65^2`, yielding the 3-AP `(13^2, 65^2, 91^2) = (169, 4225, 8281)` (step `4056`).

Placing these four antipodal pairs around center `4225` constructs an explicit `Square3x3`
of 9 distinct positive squares in which all four center lines sum to `12675 = 3 * 65^2`,
demonstrating sharpness of the outer border-line constraints in `IsMagicSquareOfSquares`.
-/

namespace MagicSquared.Geometry.FourCenterLinesSolved

/-- Predicate asserting that all four lines through the center entry `a11`
(Row 1, Column 1, main diagonal, and anti-diagonal) sum to `M`. -/
def IsFourCenterLinesSum (S : Square3x3) (M : ℤ) : Prop :=
  S.a10 + S.a11 + S.a12 = M ∧
  S.a01 + S.a11 + S.a21 = M ∧
  S.a00 + S.a11 + S.a22 = M ∧
  S.a02 + S.a11 + S.a20 = M

/-- Any full magic sum satisfies the four-center-lines sum predicate. -/
theorem isFourCenterLinesSum_of_isMagicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    IsFourCenterLinesSum S M :=
  ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Explicit `3×3` grid of 9 distinct positive squares centered at `65^2 = 4225`
built from the four symmetric 3-AP pairs `(47^2, 79^2)`, `(35^2, 85^2)`,
`(23^2, 89^2)`, and `(13^2, 91^2)`. -/
def fourCenterLinesSquare : Square3x3 where
  a00 := 2209
  a01 := 529
  a02 := 1225
  a10 := 169
  a11 := 4225
  a12 := 8281
  a20 := 7225
  a21 := 7921
  a22 := 6241

/-- The four distinct ordered positive Pythagorean decompositions of `65^2 = 4225`. -/
theorem sixty_five_sq_four_pythagorean_decompositions :
    (16 : ℤ) ^ 2 + 63 ^ 2 = 65 ^ 2 ∧
    (25 : ℤ) ^ 2 + 60 ^ 2 = 65 ^ 2 ∧
    (33 : ℤ) ^ 2 + 56 ^ 2 = 65 ^ 2 ∧
    (39 : ℤ) ^ 2 + 52 ^ 2 = 65 ^ 2 := by
  norm_num

/-- The four symmetric 3-term arithmetic progressions of squares around `65^2 = 4225`,
with steps `2016`, `3000`, `3696`, and `4056`. -/
theorem sixty_five_sq_four_three_ap_pairs :
    ((47 : ℤ) ^ 2 + 79 ^ 2 = 2 * 65 ^ 2 ∧
      (65 : ℤ) ^ 2 - 47 ^ 2 = 2016 ∧ (79 : ℤ) ^ 2 - 65 ^ 2 = 2016) ∧
    ((35 : ℤ) ^ 2 + 85 ^ 2 = 2 * 65 ^ 2 ∧
      (65 : ℤ) ^ 2 - 35 ^ 2 = 3000 ∧ (85 : ℤ) ^ 2 - 65 ^ 2 = 3000) ∧
    ((23 : ℤ) ^ 2 + 89 ^ 2 = 2 * 65 ^ 2 ∧
      (65 : ℤ) ^ 2 - 23 ^ 2 = 3696 ∧ (89 : ℤ) ^ 2 - 65 ^ 2 = 3696) ∧
    ((13 : ℤ) ^ 2 + 91 ^ 2 = 2 * 65 ^ 2 ∧
      (65 : ℤ) ^ 2 - 13 ^ 2 = 4056 ∧ (91 : ℤ) ^ 2 - 65 ^ 2 = 4056) := by
  norm_num

/-- Explicit square-root decomposition of all 9 entries of `fourCenterLinesSquare`. -/
theorem fourCenterLinesSquare_entries_eq_squares :
    fourCenterLinesSquare.a00 = 47 ^ 2 ∧
    fourCenterLinesSquare.a01 = 23 ^ 2 ∧
    fourCenterLinesSquare.a02 = 35 ^ 2 ∧
    fourCenterLinesSquare.a10 = 13 ^ 2 ∧
    fourCenterLinesSquare.a11 = 65 ^ 2 ∧
    fourCenterLinesSquare.a12 = 91 ^ 2 ∧
    fourCenterLinesSquare.a20 = 85 ^ 2 ∧
    fourCenterLinesSquare.a21 = 89 ^ 2 ∧
    fourCenterLinesSquare.a22 = 79 ^ 2 := by
  dsimp [fourCenterLinesSquare]
  norm_num

/-- All 9 entries of `fourCenterLinesSquare` are pairwise distinct. -/
theorem fourCenterLinesSquare_allDistinct : AllDistinct fourCenterLinesSquare := by
  unfold AllDistinct Square3x3.toList fourCenterLinesSquare
  decide

/-- All 9 entries of `fourCenterLinesSquare` are positive perfect squares. -/
theorem fourCenterLinesSquare_allPositiveSquares :
    AllPositiveSquares fourCenterLinesSquare := by
  intro x hx
  simp only [fourCenterLinesSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 47, by norm_num⟩
  · exact ⟨by norm_num, 23, by norm_num⟩
  · exact ⟨by norm_num, 35, by norm_num⟩
  · exact ⟨by norm_num, 13, by norm_num⟩
  · exact ⟨by norm_num, 65, by norm_num⟩
  · exact ⟨by norm_num, 91, by norm_num⟩
  · exact ⟨by norm_num, 85, by norm_num⟩
  · exact ⟨by norm_num, 89, by norm_num⟩
  · exact ⟨by norm_num, 79, by norm_num⟩

/-- Row 1, Column 1, the main diagonal, and the anti-diagonal of `fourCenterLinesSquare`
all sum to `12675 = 3 * 65^2`. -/
theorem fourCenterLinesSquare_isFourCenterLinesSum :
    IsFourCenterLinesSum fourCenterLinesSquare 12675 := by
  unfold IsFourCenterLinesSum fourCenterLinesSquare
  norm_num

/-- None of the four outer border lines (Row 0, Row 2, Column 0, Column 2) of
`fourCenterLinesSquare` sums to `12675`. -/
theorem fourCenterLinesSquare_border_lines_ne :
    fourCenterLinesSquare.a00 + fourCenterLinesSquare.a01 + fourCenterLinesSquare.a02 ≠ 12675 ∧
    fourCenterLinesSquare.a20 + fourCenterLinesSquare.a21 + fourCenterLinesSquare.a22 ≠ 12675 ∧
    fourCenterLinesSquare.a00 + fourCenterLinesSquare.a10 + fourCenterLinesSquare.a20 ≠ 12675 ∧
    fourCenterLinesSquare.a02 + fourCenterLinesSquare.a12 + fourCenterLinesSquare.a22 ≠ 12675 := by
  dsimp [fourCenterLinesSquare]
  norm_num

/-- `fourCenterLinesSquare` does not satisfy `IsMagicSum` for any magic constant `M`. -/
theorem fourCenterLinesSquare_not_isMagicSum :
    ¬ ∃ M : ℤ, IsMagicSum fourCenterLinesSquare M := by
  rintro ⟨M, hM⟩
  have hrow0 : fourCenterLinesSquare.a00 + fourCenterLinesSquare.a01 +
      fourCenterLinesSquare.a02 = M := hM.1
  have hrow1 : fourCenterLinesSquare.a10 + fourCenterLinesSquare.a11 +
      fourCenterLinesSquare.a12 = M := hM.2.1
  dsimp [fourCenterLinesSquare] at hrow0 hrow1
  omega

/-- `fourCenterLinesSquare` is not a full `3×3` magic square of squares. -/
theorem fourCenterLinesSquare_not_isMagicSquareOfSquares :
    ¬ IsMagicSquareOfSquares fourCenterLinesSquare := by
  intro h
  exact fourCenterLinesSquare_not_isMagicSum h.1

/-- Headline witness theorem: there exists an explicit `3×3` square `S` of 9 distinct
positive squares centered at `65^2 = 4225` in which Row 1, Column 1, the main diagonal,
and the anti-diagonal all sum to `12675 = 3 * 65^2`. -/
theorem exists_four_center_lines_nine_distinct_pos_squares :
    ∃ S : Square3x3,
      AllDistinct S ∧
      AllPositiveSquares S ∧
      S.a11 = 65 ^ 2 ∧
      S.a10 + S.a11 + S.a12 = 12675 ∧
      S.a01 + S.a11 + S.a21 = 12675 ∧
      S.a00 + S.a11 + S.a22 = 12675 ∧
      S.a02 + S.a11 + S.a20 = 12675 ∧
      (12675 : ℤ) = 3 * 65 ^ 2 := by
  refine ⟨fourCenterLinesSquare, fourCenterLinesSquare_allDistinct,
    fourCenterLinesSquare_allPositiveSquares, ?_⟩
  dsimp [fourCenterLinesSquare]
  norm_num

/-- Packaged existential form using `IsFourCenterLinesSum`. -/
theorem exists_four_center_lines_sum_nine_distinct_pos_squares :
    ∃ S : Square3x3,
      (∃ M : ℤ, 0 < M ∧ IsFourCenterLinesSum S M) ∧
      AllDistinct S ∧
      AllPositiveSquares S := by
  exact ⟨fourCenterLinesSquare,
    ⟨12675, by norm_num, fourCenterLinesSquare_isFourCenterLinesSum⟩,
    fourCenterLinesSquare_allDistinct,
    fourCenterLinesSquare_allPositiveSquares⟩

end MagicSquared.Geometry.FourCenterLinesSolved

export MagicSquared.Geometry.FourCenterLinesSolved (
  IsFourCenterLinesSum
  isFourCenterLinesSum_of_isMagicSum
  fourCenterLinesSquare
  exists_four_center_lines_nine_distinct_pos_squares
  exists_four_center_lines_sum_nine_distinct_pos_squares
)
