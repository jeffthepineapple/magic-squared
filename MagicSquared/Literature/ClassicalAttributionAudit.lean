import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.FermatDiffFourth
import MagicSquared.Descent.EulerCubicThreeAP
import MagicSquared.Geometry.NoBimagic3x3
import MagicSquared.Geometry.FourByFourEulerMagicSquares
import MagicSquared.Geometry.MissingCenterEightSquares
import MagicSquared.Gaussian.Center325Impossibility
import MagicSquared.Literature.EulerSemiMagic
import MagicSquared.Literature.SallowsSevenLines
import MagicSquared.Literature.BremnerSevenSquares
import MagicSquared.Literature.BoyerMagicOfSquares5x5
import MagicSquared.Literature.HourglassSemiprimeImpossibility
import MagicSquared.Literature.LabrunieSevenOfNine
import MagicSquared.Literature.MorgensternBremnerParam
import MagicSquared.Literature.ParkerSquare
import MagicSquared.Literature.TunnellCriterionExamples
import MagicSquared.Literature.TwoByTwoImpossibility

/-!
# Zero-Tactic Kernel Audit of Classical Literature Results & Near-Miss Scope (`P023`)

This module performs an explicit, zero-tactic Lean 4 kernel audit (`:= rfl` and direct term-mode
assignment `:= <theorem>`, with zero Mathlib tactic imports and zero `native_decide`) verifying
both **definitional fidelity** and **historical mathematical attribution / scope honesty** across
the classical literature benchmarks and swarm extensions:

1. **Multi-Dimensional & Near-Miss Definitional Checks (`rfl`)**: verifies that `IsMagic2x2OfSquares`,
   `IsMagic4x4OfSquares`, `IsMagic5x5OfSquares`, `IsSemiMagicSum`, and `IsHourglassSevenSquares`
   unfold definitionally to their exact mathematical row/column/diagonal, `Nodup`, and `IsPosSquare`
   predicates.
2. **Established Classical Literature Theorems (`ESTABLISHED_LITERATURE` / `NOVEL_LEAN_FORMALIZATION`)**:
   - **Pierre de Fermat (c. 1640)**: `a⁴ - b⁴ ≠ c²` for nonzero integers (`FermatDiffFourth`).
   - **Leonhard Euler (1770)**: absence of nontrivial cubic 3-APs (`x³ + z³ ≠ 2 y³`), `3 × 3`
     semi-magic square of 9 distinct positive squares (`M = 57² = 3249`), and `4 × 4` full magic
     square of 16 distinct positive squares (`M = 8515`).
   - **Édouard Lucas (1876)**: `3 × 3` magic-square parametrization `lucasSquare C u v`.
   - **William H. Benson & Oswald Jacoby (1976)**: impossibility of distinct `3 × 3` bimagic squares.
   - **Jerrold B. Tunnell (1983) & Classical Descent**: unconditional `[1..10]` congruent-number
     classification (`{5, 6, 7}`) matching Tunnell's ternary quadratic form criterion without BSD.
   - **Stéphane Labrunie (1996) & Lee Sallows (1997)**: 7-of-8-line distinct positive square witness
     (`M = 21609`) and knight's-move near-miss structure.
   - **Andrew Bremner (1999, 2001)**: `7-of-9` square-center magic square (`c = 425`, `M = 541875`),
     paired with explicit `IsPosSquare S.a11` vs non-square-center (`¬ IsSquareInt S.a11`) near-miss
     scope separation (`LabrunieSevenOfNine`, `MissingCenterEightSquares`) and the pure-kernel proof
     that Bremner's center `425²` admits no `9-of-9` sibling (`Center325Impossibility`).
   - **Christian Boyer (2004, 2005)**: `5 × 5` full magic square of 25 distinct positive squares
     (`M = 1375`), plus the swarm's novel `2^a * m * p * q` semiprime impossibility and `325 ≤ c`
     bound on Boyer's `3 × 3` Magic Hourglass (`HourglassSemiprimeImpossibility`).
   - **Lee Morgenstern (2007)** & **Matt Parker (2016) / Bruce E. Cain (2019)**: primitive `6-of-9`
     hourglass (`c = 845`) and corner-missing (`c = 65`) witnesses, `2 × 2` impossibility, and the
     Parker Square (`6` distinct squares, `7` of `8` lines `= 3051`).
-/

namespace MagicSquared.Literature.ClassicalAttributionAudit

open MagicSquared.Literature.TwoByTwoImpossibility
open MagicSquared.Literature.BoyerMagicOfSquares5x5
open MagicSquared.Literature.MorgensternBremnerParam

/-! ## 1. Definitional Fidelity Checks Across Orders `2 × 2`, `3 × 3`, `4 × 4`, `5 × 5` (`rfl`) -/

/-- Definitional check: `IsMagic2x2OfSquares` requires all 6 lines (2 rows, 2 cols, 2 diagonals)
equal, all 4 entries pairwise `Nodup`, and all 4 entries `IsPosSquare`. -/
theorem audit_def_IsMagic2x2OfSquares (S : Square2x2) :
    IsMagic2x2OfSquares S = ((∃ M : ℤ,
      S.a00 + S.a01 = M ∧ S.a10 + S.a11 = M ∧
      S.a00 + S.a10 = M ∧ S.a01 + S.a11 = M ∧
      S.a00 + S.a11 = M ∧ S.a01 + S.a10 = M) ∧
      [S.a00, S.a01, S.a10, S.a11].Nodup ∧
      (∀ x ∈ [S.a00, S.a01, S.a10, S.a11], IsPosSquare x)) := rfl

/-- Definitional check: `IsMagic4x4OfSquares` requires all 10 lines (4 rows, 4 cols, 2 main
diagonals) equal, all 16 entries pairwise `Nodup`, and all 16 entries `IsPosSquare`. -/
theorem audit_def_IsMagic4x4OfSquares (S : Square4x4) :
    IsMagic4x4OfSquares S = ((∃ M : ℤ, IsMagicSum4x4 S M) ∧
      S.toList.Nodup ∧ (∀ x ∈ S.toList, IsPosSquare x)) := rfl

/-- Definitional check: `IsMagic5x5OfSquares` requires all 12 lines (5 rows, 5 cols, 2 main
diagonals) equal, all 25 entries pairwise `Nodup`, and all 25 entries `IsPosSquare`. -/
theorem audit_def_IsMagic5x5OfSquares (S : Square5x5) :
    IsMagic5x5OfSquares S = ((∃ M : ℤ, IsMagicSum5x5 S M) ∧
      S.toList.Nodup ∧ (∀ x ∈ S.toList, IsPosSquare x)) := rfl

/-- Definitional check: `IsSemiMagicSum` requires all 3 rows and all 3 columns of a `3 × 3` grid
to equal `M`. -/
theorem audit_def_IsSemiMagicSum (S : Square3x3) (M : ℤ) :
    IsSemiMagicSum S M = (
      S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧ S.a20 + S.a21 + S.a22 = M ∧
      S.a00 + S.a10 + S.a20 = M ∧ S.a01 + S.a11 + S.a21 = M ∧ S.a02 + S.a12 + S.a22 = M) := rfl

/-- Definitional check: Boyer's `IsHourglassSevenSquares` requires positive squares at the 7
hourglass cells `(a00, a01, a02, a11, a20, a21, a22)` including center `a11`. -/
theorem audit_def_IsHourglassSevenSquares (S : Square3x3) :
    IsHourglassSevenSquares S = (
      IsPosSquare S.a00 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧
      IsPosSquare S.a11 ∧
      IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧ IsPosSquare S.a22) := rfl

/-! ## 2. Classical Number-Theoretic & Magic-Square Theorems (Fermat, Euler, Lucas, Benson–Jacoby, Tunnell) -/

/-- **Fermat (c. 1640)**: No difference of two nonzero fourth powers is a nonzero square. -/
theorem audit_fermat_1640_diff_fourth_powers :
    ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 4 - b ^ 4 ≠ c ^ 2 :=
  MagicSquared.Descent.FermatDiffFourth.not_fermat_diff_42

/-- **Euler (1770, *Algebra*)**: No three distinct integers with nonzero middle term form a
3-term arithmetic progression of cubes (`x³ + z³ ≠ 2 y³`). -/
theorem audit_euler_1770_no_cubic_three_ap :
    ∀ x y z : ℤ, y ≠ 0 → x ≠ z → x ^ 3 + z ^ 3 ≠ 2 * y ^ 3 :=
  MagicSquared.Descent.EulerCubicThreeAP.euler_no_nontrivial_three_ap_cubes

/-- **Euler (1770)**: Constructive `3 × 3` semi-magic square of 9 distinct positive squares with
semi-magic sum `57² = 3249` that is strictly non-magic on diagonals. -/
theorem audit_euler_1770_semi_magic_3x3 :
    ∃ S : Square3x3, IsSemiMagicSum S (57 ^ 2) ∧ AllDistinct S ∧
      AllPositiveSquares S ∧ ¬ ∃ M : ℤ, IsMagicSum S M :=
  MagicSquared.Literature.EulerSemiMagic.exists_semi_magic_not_magic_nine_distinct_pos_squares

/-- **Euler (1770)**: Constructive `4 × 4` full 10-line magic square of 16 distinct positive
squares with magic sum `M = 8515`. -/
theorem audit_euler_1770_magic_4x4_8515 :
    ∃ S : Square4x4, IsMagicSum4x4 S 8515 ∧ AllDistinct4x4 S ∧ AllPositiveSquares4x4 S :=
  MagicSquared.Geometry.FourByFourEulerMagicSquares.exists_4x4_magic_square_8515

/-- **Lucas (1876)**: Complete 3-parameter characterization `lucasSquare S.a11 u v` of all `3 × 3`
integer magic squares (`M = 3 * S.a11`). -/
theorem audit_lucas_1876_parametrization :
    ∀ (S : Square3x3) (M : ℤ),
      IsMagicSum S M ↔ M = 3 * S.a11 ∧ S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
  isMagic_iff_lucas

/-- **Benson & Jacoby (1976)**: No `3 × 3` integer square with 9 distinct entries is bimagic. -/
theorem audit_benson_jacoby_1976_no_bimagic_3x3 :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2 :=
  no_distinct_3x3_bimagic_square

/-- **Tunnell (1983) & Classical Descent**: Unconditional BSD-free equivalence over `1 ≤ d ≤ 10`
between `IsCongruentNumber d`, `d ∈ [5, 6, 7]`, and Tunnell's ternary quadratic form test. -/
theorem audit_tunnell_1983_range_1_to_10 :
    ∀ d : ℤ, 1 ≤ d → d ≤ 10 →
      (MagicSquared.Elliptic.CanonicalCongruentExamples.IsCongruentNumber d ↔
        d ∈ ([5, 6, 7] : List ℤ)) ∧
      ((∃ X Y : ℚ, MagicSquared.Elliptic.IsNonTwoTorsionPointRat (d : ℚ) X Y) ↔
        d ∈ ([5, 6, 7] : List ℤ)) ∧
      (MagicSquared.Elliptic.CanonicalCongruentExamples.IsCongruentNumber d ↔
        MagicSquared.Literature.TunnellCriterionExamples.tunnellCandidate d.toNat = true) :=
  MagicSquared.Literature.TunnellCriterionExamples.congruent_classification_1_to_10

/-! ## 3. Classical Near-Misses, Higher Orders & Explicit `IsPosSquare S.a11` Scope Honesty -/

/-- **Classical `2 × 2` Impossibility**: No `2 × 2` magic square of 4 distinct positive squares exists. -/
theorem audit_classical_no_2x2_magic_of_squares :
    ¬ ∃ S : Square2x2, IsMagic2x2OfSquares S :=
  no_2x2_magic_square_of_distinct_pos_squares

/-- **Sallows (1997)**: Constructive `3 × 3` grid of 9 distinct positive squares satisfying 7 of
the 8 magic line sums (`M = 21609`, anti-diagonal `= 10092 ≠ 21609`). -/
theorem audit_sallows_1997_seven_of_eight_lines :
    ∃ S : Square3x3,
      AllDistinct S ∧ AllPositiveSquares S ∧
      S.a00 + S.a01 + S.a02 = 21609 ∧ S.a10 + S.a11 + S.a12 = 21609 ∧
      S.a20 + S.a21 + S.a22 = 21609 ∧ S.a00 + S.a10 + S.a20 = 21609 ∧
      S.a01 + S.a11 + S.a21 = 21609 ∧ S.a02 + S.a12 + S.a22 = 21609 ∧
      S.a00 + S.a11 + S.a22 = 21609 ∧ S.a02 + S.a11 + S.a20 = 10092 ∧
      S.a02 + S.a11 + S.a20 ≠ 21609 :=
  MagicSquared.Literature.SallowsSevenLines.exists_seven_of_eight_lines_magic_squares

/-- **Bremner (1999, 2001)**: Constructive `3 × 3` full 8-line magic square (`M = 541875 = 3 × 425²`)
of 9 distinct positive integers with 7 positive squares (including square center `a11 = 425²`) and
2 non-squares (`a01 = 360721`, `a20 = 222121`). -/
theorem audit_bremner_1999_seven_of_nine_squares :
    ∃ S : Square3x3,
      IsMagicSum S 541875 ∧ AllDistinct S ∧ (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧ ¬ IsSquareInt S.a20 :=
  MagicSquared.Literature.BremnerSevenSquares.exists_seven_of_nine_squares_magic

/-- **Swarm Pure-Kernel Theorem on Bremner's Center (`c = 425`)**: Bremner's `7-of-9` center
`425² = 180625` (magic sum `541875`) admits NO `9-of-9` magic square of distinct positive squares. -/
theorem audit_bremner_center_425_no_nine_of_nine :
    (¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (425 : ℤ) ^ 2) ∧
    (∀ S : Square3x3, IsMagicSquareOfSquares S → ¬ IsMagicSum S 541875) :=
  ⟨MagicSquared.Gaussian.Center325Impossibility.not_exists_magic_square_bremner_center,
   MagicSquared.Gaussian.Center325Impossibility.no_magic_square_bremner_magic_sum_541875⟩

/-- **Explicit Square-Center vs Non-Square-Center Near-Miss Scope Audit (`Labrunie 1996 / Bremner 1999`)**:
Every member of the 8-element `bremnerD4Orbit` has **square center** (`IsPosSquare S.a11`), whereas
removing the square-center hypothesis (`¬ IsSquareInt S.a11`) admits primitive all-positive `6-of-9`
magic squares even below `65²` (`C = 1105 < 65²`, `M = 3315`; and `C = 145`, `M = 435`). -/
theorem audit_near_miss_square_vs_nonsquare_center_scope :
    (MagicSquared.Literature.LabrunieSevenOfNine.bremnerD4Orbit.length = 8 ∧
      MagicSquared.Literature.LabrunieSevenOfNine.bremnerD4Orbit.Nodup ∧
      ∀ S ∈ MagicSquared.Literature.LabrunieSevenOfNine.bremnerD4Orbit, IsPosSquare S.a11 ∧
        ∃ e c : Fin 3 × Fin 3,
          MagicSquared.Literature.LabrunieSevenOfNine.IsEdgeCell e ∧
          MagicSquared.Literature.LabrunieSevenOfNine.IsCornerCell c ∧
          MagicSquared.Literature.LabrunieSevenOfNine.IsPrimitiveSevenOfNineWithMissingPair S 541875 e c) ∧
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ (∀ x ∈ S.toList, 0 < x) ∧
      MagicSquared.Geometry.MissingCenterEightSquares.IsPrimitiveIntSquare S ∧
      ¬ IsSquareInt S.a11 ∧
      IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧ IsPosSquare S.a10 ∧
      IsPosSquare S.a12 ∧ IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧
      ¬ IsSquareInt S.a00 ∧ ¬ IsSquareInt S.a22) :=
  ⟨MagicSquared.Literature.LabrunieSevenOfNine.square_vs_nonSquare_center_near_miss_contrast.1,
   MagicSquared.Geometry.MissingCenterEightSquares.exists_primitive_six_of_nine_nonSquare_center⟩

/-- **Boyer (2004, 2005)**: Constructive `5 × 5` full 12-line magic square of 25 distinct positive
squares (`M = 1375`, non-square sum `¬ IsSquareInt 1375` and `M ≠ 5 * a22`). -/
theorem audit_boyer_2004_magic_5x5_1375 :
    (∃ S : Square5x5, IsMagicSum5x5 S 1375 ∧ AllDistinct5x5 S ∧ AllPositiveSquares5x5 S) ∧
    ¬ IsSquareInt 1375 :=
  ⟨exists_5x5_magic_square_1375, boyerCB4_magicSum_not_square⟩

/-- **Swarm Novel Impossibility on Boyer's Magic Hourglass (`NOVEL_STRUCTURAL_SYNTHESIS`)**:
No distinct `3 × 3` magic hourglass (`IsHourglassSevenSquares S`) can have center `((2^a * m * p * q) : ℤ)²`
for any primes `p, q` and odd `3 (mod 4)`-supported `m`, forcing `325 ≤ c` (`Ω_{1 mod 4}(c) ≥ 3`). -/
theorem audit_hourglass_semiprime_impossibility_and_325_bound :
    (∀ a m p q : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → Nat.Prime q → ∀ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) → AllDistinct S → IsHourglassSevenSquares S →
      S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2) ∧
    (∀ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) → AllDistinct S →
      IsHourglassSevenSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 325 ≤ c) :=
  ⟨MagicSquared.Literature.HourglassSemiprimeImpossibility.no_hourglass_seven_squares_two_pow_inert_semiprime_center,
   MagicSquared.Literature.HourglassSemiprimeImpossibility.hourglass_center_root_ge_325⟩

/-- **Morgenstern (2007)**: Entry-primitive all-positive `6-of-9` hourglass (`c = 845`, `M = 2142075`)
and corner-missing (`c = 65`, `M = 12675`) magic squares. -/
theorem audit_morgenstern_2007_six_of_nine_witnesses :
    (IsMagicSum morgensternSixHourglassSquare 2142075 ∧
      AllDistinct morgensternSixHourglassSquare ∧
      IsEntryPrimitive morgensternSixHourglassSquare) ∧
    (IsMagicSum morgensternSixCornerMissingSquare 12675 ∧
      AllDistinct morgensternSixCornerMissingSquare ∧
      IsEntryPrimitive morgensternSixCornerMissingSquare) :=
  ⟨⟨morgensternSixHourglassSquare_spec.1,
    morgensternSixHourglassSquare_spec.2.1,
    morgensternSixHourglassSquare_spec.2.2.1⟩,
   ⟨morgensternSixCornerMissingSquare_spec.1,
    morgensternSixCornerMissingSquare_spec.2.1,
    morgensternSixCornerMissingSquare_spec.2.2.1⟩⟩

/-- **Parker (2016) / Cain (2019)**: The Parker Square has 9 positive squares (6 distinct values,
`¬ AllDistinct`), equals `3051` on 7 of 8 lines (`4107` on anti-diagonal), and fails `IsMagicSquareOfSquares`. -/
theorem audit_parker_2016_square_properties :
    AllPositiveSquares MagicSquared.Literature.ParkerSquare.parkerSquare ∧
    ¬ AllDistinct MagicSquared.Literature.ParkerSquare.parkerSquare ∧
    (¬ ∃ M : ℤ, IsMagicSum MagicSquared.Literature.ParkerSquare.parkerSquare M) ∧
    ¬ IsMagicSquareOfSquares MagicSquared.Literature.ParkerSquare.parkerSquare ∧
    MagicSquared.Literature.ParkerSquare.parkerSquare.lineSums.countP (fun x => x = 3051) = 7 ∧
    MagicSquared.Literature.ParkerSquare.parkerSquare.a00 +
      MagicSquared.Literature.ParkerSquare.parkerSquare.a11 +
      MagicSquared.Literature.ParkerSquare.parkerSquare.a22 = 3051 ∧
    MagicSquared.Literature.ParkerSquare.parkerSquare.a02 +
      MagicSquared.Literature.ParkerSquare.parkerSquare.a11 +
      MagicSquared.Literature.ParkerSquare.parkerSquare.a20 = 4107 :=
  MagicSquared.Literature.ParkerSquare.parkerSquare_properties

end MagicSquared.Literature.ClassicalAttributionAudit
