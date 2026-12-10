import MagicSquared.Core.Basic
import MagicSquared.Core.LineDependence
import MagicSquared.Literature.ParkerSquare
import MagicSquared.Literature.RepeatedEightLines
import MagicSquared.Literature.EulerSemiMagic
import MagicSquared.Literature.SallowsSevenLines
import MagicSquared.Literature.BremnerSevenSquares
import MagicSquared.Geometry.FourCenterLinesSolved
import MagicSquared.Geometry.MultiplicativeMagicSquares

/-!
# Unified Hypothesis-Sharpness Synthesis for `IsMagicSquareOfSquares`

The target predicate `IsMagicSquareOfSquares S` asserts simultaneously:
1. **Additive 8-line magic sum** (`∃ M : ℤ, IsMagicSum S M`): all 3 rows, all 3 columns, and both
   main diagonals add to a common sum `M` (decomposing both into `IsSemiMagicSum` + 2 diagonals,
   and into `IsFourCenterLinesSum` + 4 outer perimeter lines, under `+` rather than `*`);
2. **Pairwise distinctness** (`AllDistinct S`): all 9 entries of `S` are distinct;
3. **All positive squares** (`AllPositiveSquares S`): all 9 entries of `S` are positive squares.

This synthesis module imports the seven formalized near-miss and variant modules across
`MagicSquared.Literature` and `MagicSquared.Geometry` and establishes:
- Exact logical decompositions of `IsMagicSum` and `IsMagicSquareOfSquares` along the semi-magic /
  diagonal axis and the center-lines / perimeter-lines axis;
- Strict single-requirement relaxation predicates (`RelaxesDistinctnessOnly`,
  `RelaxesDiagonalsOnly`, `RelaxesEighthLineOnly`, `RelaxesEighthAndNinthSquareOnly`,
  `RelaxesPerimeterLinesOnly`, `RelaxesAdditiveToMultiplicative`), each proved mutually exclusive
  with `IsMagicSquareOfSquares`;
- Comparison with Matt Parker's double relaxation (`parkerSquare`, dropping both distinctness and
  the 8th line), showing it is strictly upgraded along each axis independently by
  `repeatedEightLineSquare` and `sevenOfEightLinesSquare`, with all 7 benchmark squares pairwise
  distinct;
- **`all_hypothesis_sharpness_witnesses`**: a single conjunctive theorem proving that relaxing ANY
  individual requirement of `IsMagicSquareOfSquares` (distinctness, diagonals, 8th line, 8th & 9th
  square, perimeter lines, or additive-to-multiplicative) admits an explicit verified witness.
-/

namespace MagicSquared.Literature.SharpnessSynthesis

open MagicSquared.Literature.ParkerSquare
open MagicSquared.Literature.RepeatedEightLines
open MagicSquared.Literature.EulerSemiMagic
open MagicSquared.Literature.SallowsSevenLines
open MagicSquared.Literature.BremnerSevenSquares
open MagicSquared.Geometry.FourCenterLinesSolved
open MagicSquared.Geometry.MultiplicativeMagicSquares

/-! ## 1. Structural Decomposition of `IsMagicSum` and `IsMagicSquareOfSquares` -/

/-- Predicate asserting that the 4 outer border lines (Row 0, Row 2, Column 0, Column 2) sum to `M`. -/
def IsOuterPerimeterSum (S : Square3x3) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 = M ∧
  S.a20 + S.a21 + S.a22 = M ∧
  S.a00 + S.a10 + S.a20 = M ∧
  S.a02 + S.a12 + S.a22 = M

/-- `IsMagicSum` decomposes into the 4 center lines (`IsFourCenterLinesSum`) and the 4 outer
perimeter lines (`IsOuterPerimeterSum`). -/
theorem isMagicSum_iff_center_and_perimeter (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ IsFourCenterLinesSum S M ∧ IsOuterPerimeterSum S M := by
  unfold IsMagicSum IsFourCenterLinesSum IsOuterPerimeterSum
  tauto

/-- Axis-1 decomposition of `IsMagicSquareOfSquares` into semi-magic rows/columns, the two
diagonals, distinctness, and positive squares. -/
theorem isMagicSquareOfSquares_iff_semi_and_diags (S : Square3x3) :
    IsMagicSquareOfSquares S ↔
      (∃ M : ℤ, IsSemiMagicSum S M ∧
        S.a00 + S.a11 + S.a22 = M ∧ S.a02 + S.a11 + S.a20 = M) ∧
      AllDistinct S ∧ AllPositiveSquares S := by
  unfold IsMagicSquareOfSquares
  simp only [isMagicSum_iff_isSemiMagicSum_and_diags]

/-- Axis-2 decomposition of `IsMagicSquareOfSquares` into the 4 center lines, the 4 outer
perimeter lines, distinctness, and positive squares. -/
theorem isMagicSquareOfSquares_iff_center_and_perimeter (S : Square3x3) :
    IsMagicSquareOfSquares S ↔
      (∃ M : ℤ, IsFourCenterLinesSum S M ∧ IsOuterPerimeterSum S M) ∧
      AllDistinct S ∧ AllPositiveSquares S := by
  unfold IsMagicSquareOfSquares
  simp only [isMagicSum_iff_center_and_perimeter]

/-! ## 2. Strict Single-Hypothesis Relaxations and Disjointness from Full Magic -/

/-- Strict relaxation of `AllDistinct`: full 8-line magic sum and 9 positive squares, with repeated
entries. -/
def RelaxesDistinctnessOnly (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ ¬ AllDistinct S ∧ AllPositiveSquares S

/-- Strict relaxation of both diagonals: 6 semi-magic row/column sums equal `M`, both diagonals
miss `M`, no 8-line magic sum exists, and all 9 entries are distinct positive squares. -/
def RelaxesDiagonalsOnly (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsSemiMagicSum S M ∧
    S.a00 + S.a11 + S.a22 ≠ M ∧ S.a02 + S.a11 + S.a20 ≠ M) ∧
  (¬ ∃ M : ℤ, IsMagicSum S M) ∧
  AllDistinct S ∧ AllPositiveSquares S

/-- Strict relaxation of the 8th magic line: 7 of the 8 lines equal `M`, no 8-line magic sum
exists, and all 9 entries are distinct positive squares. -/
def RelaxesEighthLineOnly (S : Square3x3) : Prop :=
  (∃ M : ℤ, S.lineSums.countP (fun x => x = M) = 7 ∧ ¬ IsMagicSum S M) ∧
  (¬ ∃ M : ℤ, IsMagicSum S M) ∧
  AllDistinct S ∧ AllPositiveSquares S

/-- Strict relaxation of the 8th & 9th squares: full 8-line magic sum, 9 distinct positive integer
entries, 7 entries satisfying `IsPosSquare`, and 2 entries failing `IsSquareInt`. -/
def RelaxesEighthAndNinthSquareOnly (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ (∀ x ∈ S.toList, 0 < x) ∧
  (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
   IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
   IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
  ¬ IsSquareInt S.a01 ∧ ¬ IsSquareInt S.a20 ∧ ¬ AllPositiveSquares S

/-- Strict relaxation of the 4 outer perimeter lines: all 4 center lines sum to `M > 0`, all 4
outer perimeter lines miss `M`, no 8-line magic sum exists, and all 9 entries are distinct
positive squares. -/
def RelaxesPerimeterLinesOnly (S : Square3x3) : Prop :=
  (∃ M : ℤ, 0 < M ∧ IsFourCenterLinesSum S M ∧
    S.a00 + S.a01 + S.a02 ≠ M ∧ S.a20 + S.a21 + S.a22 ≠ M ∧
    S.a00 + S.a10 + S.a20 ≠ M ∧ S.a02 + S.a12 + S.a22 ≠ M) ∧
  (¬ ∃ M : ℤ, IsMagicSum S M) ∧
  AllDistinct S ∧ AllPositiveSquares S

/-- Strict replacement of additive magic sum by multiplicative magic product: all 8 lines have
positive product `P`, no additive magic sum exists, and all 9 entries are distinct positive squares. -/
def RelaxesAdditiveToMultiplicative (S : Square3x3) : Prop :=
  (∃ P : ℤ, 0 < P ∧ IsMultMagicProduct S P) ∧
  (¬ ∃ M : ℤ, IsMagicSum S M) ∧
  AllDistinct S ∧ AllPositiveSquares S

/-- Every strict single-hypothesis relaxation excludes `IsMagicSquareOfSquares`. -/
theorem strict_relaxations_exclude_magic (S : Square3x3) :
    (RelaxesDistinctnessOnly S → ¬ IsMagicSquareOfSquares S) ∧
    (RelaxesDiagonalsOnly S → ¬ IsMagicSquareOfSquares S) ∧
    (RelaxesEighthLineOnly S → ¬ IsMagicSquareOfSquares S) ∧
    (RelaxesEighthAndNinthSquareOnly S → ¬ IsMagicSquareOfSquares S) ∧
    (RelaxesPerimeterLinesOnly S → ¬ IsMagicSquareOfSquares S) ∧
    (RelaxesAdditiveToMultiplicative S → ¬ IsMagicSquareOfSquares S) :=
  ⟨fun h hm => h.2.1 hm.2.1,
   fun h hm => h.2.1 hm.1,
   fun h hm => h.2.1 hm.1,
   fun h hm => h.2.2.2.2.2.2 hm.2.2,
   fun h hm => h.2.1 hm.1,
   fun h hm => h.2.1 hm.1⟩

/-! ## 3. Concrete Witness Instantiations -/

/-- `repeatedEightLineSquare` strictly relaxes `AllDistinct` alone (`M = 75`). -/
theorem repeatedEightLineSquare_strict :
    RelaxesDistinctnessOnly repeatedEightLineSquare :=
  ⟨⟨75, repeatedEightLineSquare_isMagicSum⟩,
   repeatedEightLineSquare_not_allDistinct,
   repeatedEightLineSquare_allPositiveSquares⟩

/-- `eulerSemiMagicSquare` strictly relaxes the two diagonals alone (`M = 3249 = 57²`). -/
theorem eulerSemiMagicSquare_strict :
    RelaxesDiagonalsOnly eulerSemiMagicSquare :=
  ⟨⟨3249, eulerSemiMagicSquare_isSemiMagicSum,
    eulerSemiMagicSquare_mainDiag_sum.2, eulerSemiMagicSquare_antiDiag_sum.2⟩,
   eulerSemiMagicSquare_no_magicSum,
   eulerSemiMagicSquare_allDistinct,
   eulerSemiMagicSquare_allPositiveSquares⟩

/-- `sevenOfEightLinesSquare` strictly relaxes the 8th line alone (`M = 21609`). -/
theorem sevenOfEightLinesSquare_strict :
    RelaxesEighthLineOnly sevenOfEightLinesSquare :=
  ⟨⟨21609, sevenOfEightLinesSquare_lineSums_count, sevenOfEightLinesSquare_not_isMagicSum_21609⟩,
   sevenOfEightLinesSquare_no_magicSum,
   sevenOfEightLinesSquare_allDistinct,
   sevenOfEightLinesSquare_allPositiveSquares⟩

/-- `bremnerSevenSquares` strictly relaxes the 8th and 9th squares alone (`M = 541875`). -/
theorem bremnerSevenSquares_strict :
    RelaxesEighthAndNinthSquareOnly bremnerSevenSquares :=
  ⟨⟨541875, bremnerSevenSquares_isMagicSum⟩,
   bremnerSevenSquares_allDistinct,
   bremnerSevenSquares_entries_pos,
   bremnerSevenSquares_seven_posSquares,
   bremnerSevenSquares_a01_not_square,
   bremnerSevenSquares_a20_not_square,
   bremnerSevenSquares_not_allPositiveSquares⟩

/-- `fourCenterLinesSquare` strictly relaxes the 4 outer perimeter lines alone (`M = 12675`). -/
theorem fourCenterLinesSquare_strict :
    RelaxesPerimeterLinesOnly fourCenterLinesSquare := by
  refine ⟨⟨12675, by decide, fourCenterLinesSquare_isFourCenterLinesSum,
    fourCenterLinesSquare_border_lines_ne.1,
    fourCenterLinesSquare_border_lines_ne.2.1,
    fourCenterLinesSquare_border_lines_ne.2.2.1,
    fourCenterLinesSquare_border_lines_ne.2.2.2⟩,
   fourCenterLinesSquare_not_isMagicSum,
   fourCenterLinesSquare_allDistinct,
   fourCenterLinesSquare_allPositiveSquares⟩

/-- `loShuPowersOfFour` strictly replaces additive sums with multiplicative products (`P = 4^15`). -/
theorem loShuPowersOfFour_strict :
    RelaxesAdditiveToMultiplicative loShuPowersOfFour := by
  refine ⟨⟨4 ^ 15, by decide, loShuPowersOfFour_isMultMagicProduct⟩, ?_,
    loShuPowersOfFour_allDistinct, loShuPowersOfFour_allPositiveSquares⟩
  rintro ⟨M, hM⟩
  exact loShuPowersOfFour_not_isMagicSum M hM

/-! ## 4. Parker Square Comparison and 7-Witness Catalog -/

/-- Parker's near-miss (`parkerSquare`) drops BOTH distinctness and the 8th line, and is strictly
upgraded along each individual axis by `repeatedEightLineSquare` (restoring the 8th line) and
`sevenOfEightLinesSquare` (restoring all 9 distinct entries). -/
theorem parkerSquare_double_relaxation_upgraded :
    (AllPositiveSquares parkerSquare ∧
      ¬ AllDistinct parkerSquare ∧
      parkerSquare.lineSums.countP (fun x => x = 3051) = 7 ∧
      ¬ ∃ M : ℤ, IsMagicSum parkerSquare M) ∧
    RelaxesDistinctnessOnly repeatedEightLineSquare ∧
    RelaxesEighthLineOnly sevenOfEightLinesSquare :=
  ⟨⟨parkerSquare_allPositiveSquares,
    parkerSquare_not_allDistinct,
    parkerSquare_lineSums_count,
    parkerSquare_no_magicSum⟩,
   repeatedEightLineSquare_strict,
   sevenOfEightLinesSquare_strict⟩

/-- The seven benchmark squares across `Literature` and `Geometry` are pairwise distinct grids,
and none satisfies `IsMagicSquareOfSquares`. -/
theorem seven_benchmark_squares_distinct_and_non_magic :
    [parkerSquare, repeatedEightLineSquare, eulerSemiMagicSquare,
     sevenOfEightLinesSquare, bremnerSevenSquares,
     fourCenterLinesSquare, loShuPowersOfFour].Nodup ∧
    (∀ S ∈ [parkerSquare, repeatedEightLineSquare, eulerSemiMagicSquare,
            sevenOfEightLinesSquare, bremnerSevenSquares,
            fourCenterLinesSquare, loShuPowersOfFour],
      ¬ IsMagicSquareOfSquares S) := by
  refine ⟨by decide, ?_⟩
  intro S hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact parkerSquare_not_isMagicSquareOfSquares
  · exact (strict_relaxations_exclude_magic _).1 repeatedEightLineSquare_strict
  · exact (strict_relaxations_exclude_magic _).2.1 eulerSemiMagicSquare_strict
  · exact (strict_relaxations_exclude_magic _).2.2.1 sevenOfEightLinesSquare_strict
  · exact (strict_relaxations_exclude_magic _).2.2.2.1 bremnerSevenSquares_strict
  · exact (strict_relaxations_exclude_magic _).2.2.2.2.1 fourCenterLinesSquare_strict
  · exact (strict_relaxations_exclude_magic _).2.2.2.2.2 loShuPowersOfFour_strict

/-! ## 5. Master Sharpness Synthesis Theorem -/

/-- **Master Hypothesis-Sharpness Theorem (`all_hypothesis_sharpness_witnesses`)**:
Relaxing ANY individual requirement of `IsMagicSquareOfSquares` admits an explicit, verified
witness while failing only the relaxed requirement:
1. **Distinctness** (`repeatedEightLineSquare`, sum `75`): full 8-line magic sum of 9 positive
   squares with repeated entries (`¬ AllDistinct S`);
2. **Diagonals** (`eulerSemiMagicSquare`, semi-magic sum `3249 = 57²`): 6 row/column sums equal,
   9 distinct positive squares, no 8-line magic sum;
3. **8th line** (`sevenOfEightLinesSquare`, 7-line sum `21609`): 7 of 8 magic lines equal,
   9 distinct positive squares, no 8-line magic sum;
4. **8th & 9th squares** (`bremnerSevenSquares`, magic sum `541875`): full 8-line magic sum of
   9 distinct positive integers with 7 positive squares and 2 non-squares (`a01`, `a20`);
5. **Perimeter lines** (`fourCenterLinesSquare`, center-line sum `12675 = 3 · 65²`): all 4 center
   lines equal, 9 distinct positive squares, no 8-line magic sum;
6. **Additive-to-multiplicative** (`loShuPowersOfFour`, product `4^15`): all 8 lines share a
   positive product, 9 distinct positive squares, no additive magic sum. -/
theorem all_hypothesis_sharpness_witnesses :
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ ¬ AllDistinct S ∧ AllPositiveSquares S) ∧
    (∃ S : Square3x3,
      (∃ M : ℤ, IsSemiMagicSum S M) ∧ (¬ ∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧ AllPositiveSquares S) ∧
    (∃ S : Square3x3,
      (∃ M : ℤ, S.lineSums.countP (fun x => x = M) = 7) ∧ (¬ ∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧ AllPositiveSquares S) ∧
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧ ¬ IsSquareInt S.a20) ∧
    (∃ S : Square3x3,
      (∃ M : ℤ, 0 < M ∧ IsFourCenterLinesSum S M) ∧ (¬ ∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧ AllPositiveSquares S) ∧
    (∃ S : Square3x3,
      (∃ P : ℤ, 0 < P ∧ IsMultMagicProduct S P) ∧ (¬ ∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧ AllPositiveSquares S) :=
  ⟨⟨repeatedEightLineSquare,
    repeatedEightLineSquare_strict.1,
    repeatedEightLineSquare_strict.2.1,
    repeatedEightLineSquare_strict.2.2⟩,
   ⟨eulerSemiMagicSquare,
    ⟨3249, eulerSemiMagicSquare_isSemiMagicSum⟩,
    eulerSemiMagicSquare_no_magicSum,
    eulerSemiMagicSquare_allDistinct,
    eulerSemiMagicSquare_allPositiveSquares⟩,
   ⟨sevenOfEightLinesSquare,
    ⟨21609, sevenOfEightLinesSquare_lineSums_count⟩,
    sevenOfEightLinesSquare_no_magicSum,
    sevenOfEightLinesSquare_allDistinct,
    sevenOfEightLinesSquare_allPositiveSquares⟩,
   ⟨bremnerSevenSquares,
    ⟨541875, bremnerSevenSquares_isMagicSum⟩,
    bremnerSevenSquares_allDistinct,
    bremnerSevenSquares_entries_pos,
    bremnerSevenSquares_seven_posSquares,
    bremnerSevenSquares_a01_not_square,
    bremnerSevenSquares_a20_not_square⟩,
   ⟨fourCenterLinesSquare,
    ⟨12675, by decide, fourCenterLinesSquare_isFourCenterLinesSum⟩,
    fourCenterLinesSquare_not_isMagicSum,
    fourCenterLinesSquare_allDistinct,
    fourCenterLinesSquare_allPositiveSquares⟩,
   ⟨loShuPowersOfFour,
    loShuPowersOfFour_strict.1,
    loShuPowersOfFour_strict.2.1,
    loShuPowersOfFour_strict.2.2.1,
    loShuPowersOfFour_strict.2.2.2⟩⟩

/-- Bundled strict form of `all_hypothesis_sharpness_witnesses` asserting simultaneous existence
of witnesses for all six `Relaxes...` predicates. -/
theorem all_strict_single_relaxation_witnesses :
    (∃ S : Square3x3, RelaxesDistinctnessOnly S) ∧
    (∃ S : Square3x3, RelaxesDiagonalsOnly S) ∧
    (∃ S : Square3x3, RelaxesEighthLineOnly S) ∧
    (∃ S : Square3x3, RelaxesEighthAndNinthSquareOnly S) ∧
    (∃ S : Square3x3, RelaxesPerimeterLinesOnly S) ∧
    (∃ S : Square3x3, RelaxesAdditiveToMultiplicative S) :=
  ⟨⟨repeatedEightLineSquare, repeatedEightLineSquare_strict⟩,
   ⟨eulerSemiMagicSquare, eulerSemiMagicSquare_strict⟩,
   ⟨sevenOfEightLinesSquare, sevenOfEightLinesSquare_strict⟩,
   ⟨bremnerSevenSquares, bremnerSevenSquares_strict⟩,
   ⟨fourCenterLinesSquare, fourCenterLinesSquare_strict⟩,
   ⟨loShuPowersOfFour, loShuPowersOfFour_strict⟩⟩

end MagicSquared.Literature.SharpnessSynthesis

export MagicSquared.Literature.SharpnessSynthesis (all_hypothesis_sharpness_witnesses)
