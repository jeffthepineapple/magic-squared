import MagicSquared.Core.Basic
import MagicSquared.Core.LineDependence
import MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
import MagicSquared.Descent.NonNegativeSquaresPrimePower
import MagicSquared.Geometry.NoBimagic3x3
import MagicSquared.Geometry.MultiplicativeMagicSquares
import MagicSquared.Literature.RepeatedEightLines
import MagicSquared.Literature.EulerSemiMagic
import MagicSquared.Literature.SallowsSevenLines
import MagicSquared.Literature.BremnerSevenSquares

/-!
# Power Hierarchy and Variant Landscape for `3 × 3` Magic Squares of Powers

This synthesis module (`Card 9C`) unifies the impossibility theorems and constructive near-miss /
variant witnesses surrounding the open `3 × 3` magic square of distinct positive squares problem
(`IsMagicSquareOfSquares`):

1. **Power Hierarchy (`power_hierarchy_landscape`)** on the uniform `AllPositivePowers m S` scale:
   - `m = 1`: `3 × 3` magic squares of 9 distinct positive first powers exist.
   - `m = 2`: `AllPositivePowers 2 S` characterizes `IsMagicSquareOfSquares S` (open), and allowing
     `0²` (`IsMagicSquareOfNonNegSquares`) yields the exact same problem.
   - `m = 4` and `4 ∣ m`: unconditionally impossible by Euler's 3-AP syzygy and Fermat's infinite
     descent (`a⁴ - b⁴ ≠ c²`).

2. **Master Variant Landscape (`magic_square_variant_landscape`)**: proves simultaneously
   - **(a) Fourth-power impossibility**: no `3 × 3` magic square of 9 distinct positive 4th powers
     exists (`MagicSquareOfFourthPowersImpossible`);
   - **(b) Zero-entry impossibility & non-negative equivalence**: `IsMagicSquareOfNonNegSquares S ↔
     IsMagicSquareOfSquares S` and `(0 : ℤ) ∉ S.toList` (`NonNegativeSquaresPrimePower`);
   - **(c) Bimagic impossibility**: no `3 × 3` distinct bimagic square exists (`NoBimagic3x3`);
   while every structural relaxation or algebraic variant admits an explicit verified witness:
   - **(d) Multiplicative magic square** of 9 distinct positive squares (`MultiplicativeMagicSquares`);
   - **(e) Repeated-entry 8-line magic square** of positive squares (`RepeatedEightLines`);
   - **(f) Euler semi-magic square** (6 of 8 lines) of 9 distinct positive squares (`EulerSemiMagic`);
   - **(g) Sallows 7-of-8-line square** of 9 distinct positive squares (`SallowsSevenLines`);
   - **(h) Bremner 7-of-9-square** 8-line magic square of distinct positive integers
     (`BremnerSevenSquares`).
-/

namespace MagicSquared.Synthesis.PowerAndVariantTable

open MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
open MagicSquared.Descent.NonNegativeSquaresPrimePower
open MagicSquared.Geometry.NoBimagic3x3
open MagicSquared.Geometry.MultiplicativeMagicSquares
open MagicSquared.Literature.RepeatedEightLines
open MagicSquared.Literature.EulerSemiMagic
open MagicSquared.Literature.SallowsSevenLines
open MagicSquared.Literature.BremnerSevenSquares

/-! ## 1. Uniform Power Hierarchy (`m = 1`, `m = 2`, `m = 4`, `4 ∣ m`) -/

/-- A positive integer `n` is a positive square (`IsPosSquare n`) if and only if it is a positive
second power (`IsPosPower 2 n`). -/
theorem isPosSquare_iff_isPosPower_two (n : ℤ) :
    IsPosSquare n ↔ IsPosPower 2 n :=
  isPosSquare_iff_exists_pos_root n

/-- All 9 entries of `S` are positive squares if and only if `AllPositivePowers 2 S` holds. -/
theorem allPositiveSquares_iff_allPositivePowers_two (S : Square3x3) :
    AllPositiveSquares S ↔ AllPositivePowers 2 S :=
  ⟨fun h x hx => (isPosSquare_iff_isPosPower_two x).mp (h x hx),
   fun h x hx => (isPosSquare_iff_isPosPower_two x).mpr (h x hx)⟩

/-- `IsMagicSquareOfSquares S` coincides with the `m = 2` instance of `3 × 3` magic squares of
distinct positive `m`-th powers. -/
theorem isMagicSquareOfSquares_iff_powers_two (S : Square3x3) :
    IsMagicSquareOfSquares S ↔
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 2 S := by
  unfold IsMagicSquareOfSquares
  rw [allPositiveSquares_iff_allPositivePowers_two]

/-- Base of the power hierarchy (`m = 1`): `3 × 3` magic squares of 9 pairwise distinct positive
first powers exist. -/
theorem exists_magic_square_of_pos_first_powers :
    ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 1 S := by
  refine ⟨bremnerSevenSquares, ⟨541875, bremnerSevenSquares_isMagicSum⟩,
    bremnerSevenSquares_allDistinct, ?_⟩
  intro x hx
  exact ⟨x, bremnerSevenSquares_entries_pos x hx, (pow_one x).symm⟩

/-- **Power Hierarchy Landscape (`power_hierarchy_landscape`)**:
places `m = 1` (exists), `m = 2` (equivalent to `IsMagicSquareOfSquares` and to non-negative
squares), `m = 4` (impossible), `4 * k` for `1 ≤ k` (impossible), and `4 ∣ m` (impossible) on the
single uniform `AllPositivePowers m S` scale. -/
theorem power_hierarchy_landscape :
    -- (1) m = 1: solvable
    (∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 1 S) ∧
    -- (2) m = 2: canonical open problem, invariant under allowing 0²
    ((∀ S : Square3x3,
        IsMagicSquareOfSquares S ↔
          (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 2 S) ∧
      ((∃ S : Square3x3, IsMagicSquareOfNonNegSquares S) ↔
        (∃ S : Square3x3, IsMagicSquareOfSquares S))) ∧
    -- (3) m = 4: impossible
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 4 S) ∧
    -- (4) m = 4 * k (1 ≤ k): impossible
    (∀ k : ℕ, 1 ≤ k →
      ¬ ∃ S : Square3x3,
        (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (4 * k) S) ∧
    -- (5) 4 ∣ m: impossible
    (∀ m : ℕ, 4 ∣ m →
      ¬ ∃ S : Square3x3,
        (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S) :=
  ⟨exists_magic_square_of_pos_first_powers,
   ⟨isMagicSquareOfSquares_iff_powers_two, exists_magicSquareOfNonNegSquares_iff⟩,
   no_magic_square_of_fourth_powers,
   no_magic_square_of_four_mul_powers,
   fun _ hm => no_magic_square_of_four_dvd_powers hm⟩

/-! ## 2. Non-Negative and Sign-Free Square Reductions -/

/-- Complete sign and zero-entry reduction for `3 × 3` magic squares of squares: allowing `0²` or
dropping positivity altogether yields the exact same predicate `IsMagicSquareOfSquares`. -/
theorem nonneg_and_signfree_squares_landscape :
    (∀ S : Square3x3, IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S) ∧
    (∀ S : Square3x3, IsMagicSquareOfNonNegSquares S → (0 : ℤ) ∉ S.toList) ∧
    (¬ ∃ S : Square3x3, IsMagicSquareOfNonNegSquares S ∧ (0 : ℤ) ∈ S.toList) ∧
    ((∃ S : Square3x3, IsMagicSquareOfNonNegSquares S) ↔
      (∃ S : Square3x3, IsMagicSquareOfSquares S)) ∧
    (∀ S : Square3x3,
      ((∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ ∀ x ∈ S.toList, IsSquareInt x) ↔
        IsMagicSquareOfSquares S) :=
  ⟨isMagicSquareOfNonNegSquares_iff,
   no_zero_entry_in_nonneg_magic_square,
   fun ⟨S, hS, h0⟩ => no_zero_entry_in_nonneg_magic_square S hS h0,
   exists_magicSquareOfNonNegSquares_iff,
   isMagicSquareOfSquares_iff_allSquaresInt⟩

/-! ## 3. Individual Landscape Clauses (a)–(h) -/

/-- **(a)** No `3 × 3` magic square of 9 distinct positive fourth powers exists. -/
theorem variant_a_no_fourth_powers :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveFourthPowers S :=
  no_magic_square_of_fourth_powers

/-- **(b)** Non-negative squares `↔` positive squares, and `0` never occurs in any `3 × 3` magic
square of distinct non-negative squares. -/
theorem variant_b_nonneg_iff_pos :
    (∀ S : Square3x3, IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S) ∧
    (¬ ∃ S : Square3x3, IsMagicSquareOfNonNegSquares S ∧ (0 : ℤ) ∈ S.toList) :=
  ⟨isMagicSquareOfNonNegSquares_iff,
   fun ⟨S, hS, h0⟩ => no_zero_entry_in_nonneg_magic_square S hS h0⟩

/-- **(c)** Benson–Jacoby rigidity: no `3 × 3` bimagic square with 9 distinct entries exists. -/
theorem variant_c_no_bimagic :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2 :=
  no_distinct_3x3_bimagic_square

/-- **(d)** Multiplicative magic squares of 9 distinct positive squares exist. -/
theorem variant_d_multiplicative_exists :
    ∃ S : Square3x3,
      (∃ P : ℤ, 0 < P ∧ IsMultMagicProduct S P) ∧ AllDistinct S ∧ AllPositiveSquares S :=
  exists_multiplicative_magic_nine_distinct_pos_squares

/-- **(e)** Full 8-line magic squares of repeated positive squares (`¬ AllDistinct S`) exist. -/
theorem variant_e_repeated_eight_lines_exists :
    ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllPositiveSquares S ∧ ¬ AllDistinct S :=
  exists_repeated_eight_lines_pos_squares

/-- **(f)** Euler semi-magic squares (all 6 rows and columns equal, strictly non-magic on
diagonals) of 9 distinct positive squares exist. -/
theorem variant_f_euler_semi_magic_exists :
    ∃ S : Square3x3,
      (∃ M : ℤ, IsSemiMagicSum S M) ∧
      AllDistinct S ∧
      AllPositiveSquares S ∧
      ¬ ∃ M : ℤ, IsMagicSum S M :=
  ⟨eulerSemiMagicSquare,
   ⟨3249, eulerSemiMagicSquare_isSemiMagicSum⟩,
   eulerSemiMagicSquare_allDistinct,
   eulerSemiMagicSquare_allPositiveSquares,
   eulerSemiMagicSquare_no_magicSum⟩

/-- **(g)** Sallows-type 7-of-8-line squares of 9 distinct positive squares exist. -/
theorem variant_g_sallows_seven_lines_exists :
    ∃ S : Square3x3, ∃ M : ℤ,
      AllDistinct S ∧
      AllPositiveSquares S ∧
      S.lineSums.countP (fun x => x = M) = 7 ∧
      ¬ IsMagicSum S M ∧
      ¬ ∃ M' : ℤ, IsMagicSum S M' :=
  exists_seven_of_eight_lines_square

/-- **(h)** Bremner's 7-of-9-square full 8-line magic square of 9 distinct positive integers (with
7 positive squares and 2 non-squares) exists. -/
theorem variant_h_bremner_seven_squares_exists :
    ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧
      ¬ IsSquareInt S.a20 :=
  ⟨bremnerSevenSquares,
   ⟨541875, bremnerSevenSquares_isMagicSum⟩,
   bremnerSevenSquares_allDistinct,
   bremnerSevenSquares_entries_pos,
   bremnerSevenSquares_seven_posSquares,
   bremnerSevenSquares_a01_not_square,
   bremnerSevenSquares_a20_not_square⟩

/-! ## 4. Unified Master Theorem: `magic_square_variant_landscape` -/

/-- **Master Power and Variant Landscape (`magic_square_variant_landscape`)**:
simultaneously establishes
- **(a)** no `3 × 3` magic square of 9 distinct positive fourth powers exists;
- **(b)** magic squares of distinct non-negative squares are equivalent to positive squares
  (`IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S`) because `0` cannot occur;
- **(c)** no `3 × 3` bimagic square of 9 distinct integers exists;
while all five benchmark relaxations and multiplicative/near-miss variants DO exist:
- **(d)** a `3 × 3` multiplicative magic square of 9 distinct positive squares;
- **(e)** a `3 × 3` full 8-line magic square of repeated positive squares (`¬ AllDistinct S`);
- **(f)** an Euler `3 × 3` semi-magic square (6 of 8 lines) of 9 distinct positive squares;
- **(g)** a Sallows `3 × 3` 7-of-8-line square of 9 distinct positive squares; and
- **(h)** Bremner's `3 × 3` full 8-line magic square of 9 distinct positive integers containing
  7 positive squares and 2 non-squares. -/
theorem magic_square_variant_landscape :
    -- (a) No 3×3 magic square of 9 distinct positive 4th powers exists
    (¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveFourthPowers S) ∧
    -- (b) Non-negative squares ↔ positive squares (0 impossible)
    ((∀ S : Square3x3, IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S) ∧
      (¬ ∃ S : Square3x3, IsMagicSquareOfNonNegSquares S ∧ (0 : ℤ) ∈ S.toList)) ∧
    -- (c) No 3×3 distinct bimagic square exists
    (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2) ∧
    -- (d) Multiplicative 9-distinct-positive-square magic square exists
    (∃ S : Square3x3,
      (∃ P : ℤ, 0 < P ∧ IsMultMagicProduct S P) ∧ AllDistinct S ∧ AllPositiveSquares S) ∧
    -- (e) Repeated-entry 8-line positive-square magic square exists
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllPositiveSquares S ∧ ¬ AllDistinct S) ∧
    -- (f) Euler semi-magic 9-distinct-positive-square square exists
    (∃ S : Square3x3,
      (∃ M : ℤ, IsSemiMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S ∧
      ¬ ∃ M : ℤ, IsMagicSum S M) ∧
    -- (g) Sallows 7-of-8-line 9-distinct-positive-square square exists
    (∃ S : Square3x3, ∃ M : ℤ,
      AllDistinct S ∧ AllPositiveSquares S ∧
      S.lineSums.countP (fun x => x = M) = 7 ∧
      ¬ IsMagicSum S M ∧ ¬ ∃ M' : ℤ, IsMagicSum S M') ∧
    -- (h) Bremner 7-of-9-square 8-line distinct positive magic square exists
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧ ¬ IsSquareInt S.a20) :=
  ⟨variant_a_no_fourth_powers,
   variant_b_nonneg_iff_pos,
   variant_c_no_bimagic,
   variant_d_multiplicative_exists,
   variant_e_repeated_eight_lines_exists,
   variant_f_euler_semi_magic_exists,
   variant_g_sallows_seven_lines_exists,
   variant_h_bremner_seven_squares_exists⟩

end MagicSquared.Synthesis.PowerAndVariantTable

namespace MagicSquared.Synthesis
export PowerAndVariantTable (
  power_hierarchy_landscape
  nonneg_and_signfree_squares_landscape
  magic_square_variant_landscape
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.PowerAndVariantTable (magic_square_variant_landscape)
