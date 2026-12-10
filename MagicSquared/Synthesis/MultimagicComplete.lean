import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Geometry.NoBimagic3x3
import MagicSquared.Geometry.HigherMultimagic3x3
import MagicSquared.Geometry.PowerSumHierarchy
import MagicSquared.Geometry.LoShuUniqueness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Complete Multimagic Impossibility and Power-Sum Synthesis for `3 × 3` Grids

This synthesis module (`Card 9J`) combines `MagicSquared.Geometry.PowerSumHierarchy` with
`MagicSquared.Geometry.NoBimagic3x3` and `MagicSquared.Geometry.HigherMultimagic3x3`:

1. **`HasPowerLineSum k S Mk`**: uniform 8-line `k`-th power sum predicate bridging `IsMagicSum`
   (`k = 1`), `IsBimagicSum` (`(1, 2)`), `IsOneThreeMagicSum` (`(1, 3)`), and `IsTrimagicSum`.
2. **Skew & Central-Moment Hierarchy**: derives the quadratic skew `4 * u * v`, diagonal gap
   `2 * (u ^ 2 - v ^ 2)`, and cubic skews `6 * u * v * (u + v)`, `6 * u * v * (v - u)` from
   `PowerSumHierarchy`, proving any single skew equality kills `AllDistinct S` and that every
   distinct `3 × 3` magic square has vanishing odd (`k = 1, 3`) and strictly positive even
   (`k = 2, 4`) central moments.
3. **`no_distinct_3x3_multimagic_12_or_13`**: any `3 × 3` magic square (`IsMagicSum S M`) that
   additionally equalizes either all 8 line sums of squares or all 8 line sums of cubes MUST fail
   `AllDistinct S`.
4. **`multimagic_3x3_complete_landscape`**: contrasts `k = 1` (`loShu`), `(1, 2)` (constant grids),
   `(1, 3)` (constant or zero-center skew grids `lucasSquare 0 u 0`), and `(1, 2, 3)` (constant).
-/

namespace MagicSquared.Synthesis.MultimagicComplete

open MagicSquared.Geometry.NoBimagic3x3
open MagicSquared.Geometry.HigherMultimagic3x3
open MagicSquared.Geometry.PowerSumHierarchy
open MagicSquared.Geometry.LoShuUniqueness

/-! ## 1. Uniform `k`-th Power Line-Sum Predicate and Bridges -/

/-- All 8 magic lines (3 rows, 3 columns, and 2 main diagonals) of `S` have `k`-th power sum `Mk`. -/
def HasPowerLineSum (k : ℕ) (S : Square3x3) (Mk : ℤ) : Prop :=
  S.a00 ^ k + S.a01 ^ k + S.a02 ^ k = Mk ∧
  S.a10 ^ k + S.a11 ^ k + S.a12 ^ k = Mk ∧
  S.a20 ^ k + S.a21 ^ k + S.a22 ^ k = Mk ∧
  S.a00 ^ k + S.a10 ^ k + S.a20 ^ k = Mk ∧
  S.a01 ^ k + S.a11 ^ k + S.a21 ^ k = Mk ∧
  S.a02 ^ k + S.a12 ^ k + S.a22 ^ k = Mk ∧
  S.a00 ^ k + S.a11 ^ k + S.a22 ^ k = Mk ∧
  S.a02 ^ k + S.a11 ^ k + S.a20 ^ k = Mk

/-- First-power line sums coincide with `IsMagicSum`. -/
theorem hasPowerLineSum_one_iff (S : Square3x3) (M : ℤ) :
    HasPowerLineSum 1 S M ↔ IsMagicSum S M := by
  simp only [HasPowerLineSum, IsMagicSum, pow_one]

/-- Definitional bridge: `IsBimagicSum S M M2` equals `IsMagicSum S M ∧ HasPowerLineSum 2 S M2`. -/
theorem isBimagicSum_eq_magic_and_powerLineSum_two (S : Square3x3) (M M2 : ℤ) :
    IsBimagicSum S M M2 = (IsMagicSum S M ∧ HasPowerLineSum 2 S M2) :=
  rfl

/-- Definitional bridge: `IsOneThreeMagicSum S M M3` equals `IsMagicSum S M ∧ HasPowerLineSum 3 S M3`. -/
theorem isOneThreeMagicSum_eq_magic_and_powerLineSum_three (S : Square3x3) (M M3 : ℤ) :
    IsOneThreeMagicSum S M M3 = (IsMagicSum S M ∧ HasPowerLineSum 3 S M3) :=
  rfl

/-- Definitional bridge: `IsTrimagicSum S M M2 M3` equals `IsBimagicSum S M M2 ∧ HasPowerLineSum 3 S M3`. -/
theorem isTrimagicSum_eq_bimagic_and_powerLineSum_three (S : Square3x3) (M M2 M3 : ℤ) :
    IsTrimagicSum S M M2 M3 = (IsBimagicSum S M M2 ∧ HasPowerLineSum 3 S M3) :=
  rfl

/-- Characterization of `(1, 2)`-bimagic squares on the uniform `HasPowerLineSum` scale. -/
theorem isBimagicSum_iff_powerLineSum (S : Square3x3) (M M2 : ℤ) :
    IsBimagicSum S M M2 ↔ HasPowerLineSum 1 S M ∧ HasPowerLineSum 2 S M2 := by
  rw [isBimagicSum_eq_magic_and_powerLineSum_two, hasPowerLineSum_one_iff]

/-- Characterization of `(1, 3)`-magic squares on the uniform `HasPowerLineSum` scale. -/
theorem isOneThreeMagicSum_iff_powerLineSum (S : Square3x3) (M M3 : ℤ) :
    IsOneThreeMagicSum S M M3 ↔ HasPowerLineSum 1 S M ∧ HasPowerLineSum 3 S M3 := by
  rw [isOneThreeMagicSum_eq_magic_and_powerLineSum_three, hasPowerLineSum_one_iff]

/-- Characterization of `(1, 2, 3)`-trimagic squares on the uniform `HasPowerLineSum` scale. -/
theorem isTrimagicSum_iff_powerLineSum (S : Square3x3) (M M2 M3 : ℤ) :
    IsTrimagicSum S M M2 M3 ↔
      HasPowerLineSum 1 S M ∧ HasPowerLineSum 2 S M2 ∧ HasPowerLineSum 3 S M3 := by
  rw [isTrimagicSum_eq_bimagic_and_powerLineSum_three, isBimagicSum_iff_powerLineSum, and_assoc]

/-! ## 2. Quadratic & Cubic Skew Obstructions and Moment Invariants from `PowerSumHierarchy` -/

/-- Exact quadratic (`k = 2`) and cubic (`k = 3`) line-difference skew polynomials on
`lucasSquare C u v`, derived directly from the closed-form line sums of `PowerSumHierarchy`. -/
theorem lucas_quadratic_and_cubic_skew_from_hierarchy (C u v : ℤ) :
    ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2) -
      ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a20 ^ 2) =
      4 * u * v ∧
    ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a22 ^ 2) -
      ((lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a20 ^ 2) =
      2 * (u ^ 2 - v ^ 2) ∧
    ((lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3) -
      ((lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3) =
      6 * u * v * (u + v) ∧
    ((lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a20 ^ 3) -
      ((lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a12 ^ 3 + (lucasSquare C u v).a22 ^ 3) =
      6 * u * v * (v - u) := by
  rw [lucas_row0_sq_sum, lucas_col0_sq_sum, lucas_diag_main_sq_sum, lucas_diag_anti_sq_sum,
    lucas_row0_cube_sum, lucas_row2_cube_sum, lucas_col0_cube_sum, lucas_col2_cube_sum]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Equalizing Column 0 and Column 2 cube sums on any `3 × 3` magic square forces
`u = 0 ∨ v = 0 ∨ u = v`, contradicting `AllDistinct S`. -/
theorem no_distinct_3x3_magic_col0_col2_cube_eq :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ (∃ M : ℤ, IsMagicSum S M) ∧
        S.a00 ^ 3 + S.a10 ^ 3 + S.a20 ^ 3 = S.a02 ^ 3 + S.a12 ^ 3 + S.a22 ^ 3 := by
  rintro ⟨S, hdist, ⟨M, hmag⟩, hcc⟩
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hmag
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hdist_lucas : AllDistinct (lucasSquare C u v) := by
    rwa [← hS]
  rcases (distinct_lucas_iff C u v).mp hdist_lucas with ⟨hu, hv, huv, _⟩
  have hcc_lucas :
      (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a12 ^ 3 + (lucasSquare C u v).a22 ^ 3 := by
    rw [← hS]
    exact hcc
  have hskew6 : 6 * u * v * (v - u) = 0 := by
    have hd := (lucas_quadratic_and_cubic_skew_from_hierarchy C u v).2.2.2
    linarith
  have hprod : (u * v) * (v - u) = 0 := by
    have h6 : 6 * ((u * v) * (v - u)) = 0 := by
      have hid : 6 * ((u * v) * (v - u)) = 6 * u * v * (v - u) := by ring
      linarith
    linarith
  rcases mul_eq_zero.mp hprod with huv0 | hdiff0
  · rcases mul_eq_zero.mp huv0 with hu0 | hv0
    · exact hu hu0
    · exact hv hv0
  · apply huv
    linarith

/-- Single-pair skew obstruction: any `3 × 3` magic square (`IsMagicSum S M`) satisfying even one
of the three outer-line equalities (Row 0 = Col 0 on `x ^ 2`, Row 0 = Row 2 on `x ^ 3`, or
Col 0 = Col 2 on `x ^ 3`) must fail `AllDistinct S`. -/
theorem no_distinct_3x3_magic_single_skew_pair
    (S : Square3x3) (M : ℤ) (hmag : IsMagicSum S M)
    (hskew :
      (S.a00 ^ 2 + S.a01 ^ 2 + S.a02 ^ 2 = S.a00 ^ 2 + S.a10 ^ 2 + S.a20 ^ 2) ∨
      (S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 = S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3) ∨
      (S.a00 ^ 3 + S.a10 ^ 3 + S.a20 ^ 3 = S.a02 ^ 3 + S.a12 ^ 3 + S.a22 ^ 3)) :
    ¬ AllDistinct S := by
  intro hdist
  rcases hskew with hrc | hrr | hcc
  · exact no_distinct_3x3_magic_row0_col0_sq_eq ⟨S, hdist, ⟨M, hmag⟩, hrc⟩
  · exact no_distinct_3x3_magic_row0_row2_cube_eq ⟨S, hdist, ⟨M, hmag⟩, hrr⟩
  · exact no_distinct_3x3_magic_col0_col2_cube_eq ⟨S, hdist, ⟨M, hmag⟩, hcc⟩

/-- Central-moment and cubic-to-quadratic moment invariants of every distinct `3 × 3` magic square
from `PowerSumHierarchy`: odd central moments (`k = 1, 3`) vanish identically, even central moments
(`k = 2, 4`) are strictly positive, and the total cube sum obeys `∑ x³ = 3 C (∑ x²) - 18 C³`. -/
theorem distinct_magic_moment_invariants
    (S : Square3x3) (M : ℤ) (hmag : IsMagicSum S M) (hdist : AllDistinct S) :
    (S.toList.map (fun x => x - S.a11)).sum = 0 ∧
    0 < (S.toList.map (fun x => (x - S.a11) ^ 2)).sum ∧
    (S.toList.map (fun x => (x - S.a11) ^ 3)).sum = 0 ∧
    0 < (S.toList.map (fun x => (x - S.a11) ^ 4)).sum ∧
    (S.toList.map (· ^ 3)).sum = 3 * S.a11 * (S.toList.map (· ^ 2)).sum - 18 * S.a11 ^ 3 := by
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hmag
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hdist_lucas : AllDistinct (lucasSquare C u v) := by
    rwa [← hS]
  rcases (distinct_lucas_iff C u v).mp hdist_lucas with ⟨hu, hv, _⟩
  have hu2_pos : 0 < u ^ 2 := by
    rcases lt_or_gt_of_ne hu with h | h <;> nlinarith
  have hv2_pos : 0 < v ^ 2 := by
    rcases lt_or_gt_of_ne hv with h | h <;> nlinarith
  have hm1 : (S.toList.map (fun x => x - C)).sum = 0 := by
    conv_lhs => rw [hS]
    exact lucas_central_moment1_toList C u v
  have hm2_eq : (S.toList.map (fun x => (x - C) ^ 2)).sum = 6 * (u ^ 2 + v ^ 2) := by
    conv_lhs => rw [hS]
    exact lucas_central_moment2_toList C u v
  have hm3 : (S.toList.map (fun x => (x - C) ^ 3)).sum = 0 := by
    conv_lhs => rw [hS]
    exact lucas_central_moment3_toList C u v
  have hm4_eq : (S.toList.map (fun x => (x - C) ^ 4)).sum =
      6 * (u ^ 2 + v ^ 2) ^ 2 + 12 * u ^ 2 * v ^ 2 := by
    conv_lhs => rw [hS]
    exact lucas_central_moment4_toList C u v
  refine ⟨hm1, ?_, hm3, ?_, magic_sum_of_cubes_eq S M hmag⟩
  · linarith
  · have hsum_sq_pos : 0 < (u ^ 2 + v ^ 2) ^ 2 := by nlinarith
    have hprod_sq_pos : 0 < u ^ 2 * v ^ 2 := mul_pos hu2_pos hv2_pos
    linarith

/-! ## 3. Headline Theorem: `no_distinct_3x3_multimagic_12_or_13` -/

/-- **Impossibility of Distinct `3 × 3` `(1, 2)`- or `(1, 3)`-Multimagic Squares
(`no_distinct_3x3_multimagic_12_or_13`)**:
Any `3 × 3` magic square (`IsMagicSum S M`) that additionally equalizes **either** the 8 line sums
of squares (`HasPowerLineSum 2 S M2`, i.e., `(1, 2)`-bimagic) **or** the 8 line sums of cubes
(`HasPowerLineSum 3 S M3`, i.e., `(1, 3)`-magic) MUST fail `AllDistinct S`. -/
theorem no_distinct_3x3_multimagic_12_or_13
    (S : Square3x3) (M : ℤ) (hmag : IsMagicSum S M)
    (hmul : (∃ M2 : ℤ, HasPowerLineSum 2 S M2) ∨ (∃ M3 : ℤ, HasPowerLineSum 3 S M3)) :
    ¬ AllDistinct S := by
  intro hdist
  rcases hmul with ⟨M2, hsq⟩ | ⟨M3, hcube⟩
  · exact no_distinct_3x3_bimagic_square ⟨S, hdist, M, M2, hmag, hsq⟩
  · exact no_distinct_3x3_one_three_magic_square ⟨S, hdist, M, M3, hmag, hcube⟩

/-- Unfolded entry-level form of `no_distinct_3x3_multimagic_12_or_13` written directly in terms of
the 8 quadratic line sums and 8 cubic line sums, with zero auxiliary definitions. -/
theorem no_distinct_3x3_multimagic_12_or_13_raw
    (S : Square3x3) (M : ℤ) (hmag : IsMagicSum S M)
    (hmul :
      (∃ M2 : ℤ,
        S.a00 ^ 2 + S.a01 ^ 2 + S.a02 ^ 2 = M2 ∧
        S.a10 ^ 2 + S.a11 ^ 2 + S.a12 ^ 2 = M2 ∧
        S.a20 ^ 2 + S.a21 ^ 2 + S.a22 ^ 2 = M2 ∧
        S.a00 ^ 2 + S.a10 ^ 2 + S.a20 ^ 2 = M2 ∧
        S.a01 ^ 2 + S.a11 ^ 2 + S.a21 ^ 2 = M2 ∧
        S.a02 ^ 2 + S.a12 ^ 2 + S.a22 ^ 2 = M2 ∧
        S.a00 ^ 2 + S.a11 ^ 2 + S.a22 ^ 2 = M2 ∧
        S.a02 ^ 2 + S.a11 ^ 2 + S.a20 ^ 2 = M2) ∨
      (∃ M3 : ℤ,
        S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 = M3 ∧
        S.a10 ^ 3 + S.a11 ^ 3 + S.a12 ^ 3 = M3 ∧
        S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3 = M3 ∧
        S.a00 ^ 3 + S.a10 ^ 3 + S.a20 ^ 3 = M3 ∧
        S.a01 ^ 3 + S.a11 ^ 3 + S.a21 ^ 3 = M3 ∧
        S.a02 ^ 3 + S.a12 ^ 3 + S.a22 ^ 3 = M3 ∧
        S.a00 ^ 3 + S.a11 ^ 3 + S.a22 ^ 3 = M3 ∧
        S.a02 ^ 3 + S.a11 ^ 3 + S.a20 ^ 3 = M3)) :
    ¬ AllDistinct S :=
  no_distinct_3x3_multimagic_12_or_13 S M hmag hmul

/-- Existential negation form: no `3 × 3` square with pairwise distinct entries is `(1, 2)`-bimagic,
`(1, 3)`-magic, or `(1, 2, 3)`-trimagic. -/
theorem not_exists_distinct_3x3_multimagic_12_or_13 :
    ¬ ∃ S : Square3x3, AllDistinct S ∧
      ((∃ M M2 : ℤ, IsBimagicSum S M M2) ∨
       (∃ M M3 : ℤ, IsOneThreeMagicSum S M M3) ∨
       (∃ M M2 M3 : ℤ, IsTrimagicSum S M M2 M3)) := by
  rintro ⟨S, hdist, ⟨M, M2, hbi⟩ | ⟨M, M3, hone⟩ | ⟨M, M2, M3, htri⟩⟩
  · exact no_distinct_3x3_multimagic_12_or_13 S M hbi.1 (Or.inl ⟨M2, hbi.2⟩) hdist
  · exact no_distinct_3x3_multimagic_12_or_13 S M hone.1 (Or.inr ⟨M3, hone.2⟩) hdist
  · exact no_distinct_3x3_trimagic_square ⟨S, hdist, M, M2, M3, htri⟩

/-- Specialization to `IsMagicSquareOfSquares`: any `3 × 3` magic square of 9 distinct positive
squares can neither equalize the 8 line sums of squared entries (i.e., 4th powers of roots) nor
equalize the 8 line sums of cubed entries (i.e., 6th powers of roots). -/
theorem no_multimagic_12_or_13_of_magicSquareOfSquares
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (∀ M2 : ℤ, ¬ HasPowerLineSum 2 S M2) ∧
    (∀ M3 : ℤ, ¬ HasPowerLineSum 3 S M3) ∧
    (∀ M M2 : ℤ, ¬ IsBimagicSum S M M2) ∧
    (∀ M M3 : ℤ, ¬ IsOneThreeMagicSum S M M3) ∧
    (∀ M M2 M3 : ℤ, ¬ IsTrimagicSum S M M2 M3) := by
  rcases hS with ⟨⟨M, hmag⟩, hdist, _hpos⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M2 h2
    exact no_distinct_3x3_multimagic_12_or_13 S M hmag (Or.inl ⟨M2, h2⟩) hdist
  · intro M3 h3
    exact no_distinct_3x3_multimagic_12_or_13 S M hmag (Or.inr ⟨M3, h3⟩) hdist
  · intro M' M2 hbi
    exact no_distinct_3x3_multimagic_12_or_13 S M' hbi.1 (Or.inl ⟨M2, hbi.2⟩) hdist
  · intro M' M3 hone
    exact no_distinct_3x3_multimagic_12_or_13 S M' hone.1 (Or.inr ⟨M3, hone.2⟩) hdist
  · intro M' M2 M3 htri
    exact no_distinct_3x3_trimagic_square ⟨S, hdist, M', M2, M3, htri⟩

/-! ## 4. Complete `3 × 3` Multimagic Classification Landscape -/

/-- **Complete `3 × 3` Multimagic Landscape (`multimagic_3x3_complete_landscape`)**:
synthesizes the full `k = 1`, `(1, 2)`, `(1, 3)`, and `(1, 2, 3)` hierarchy on `3 × 3` integer grids:
- **(1) `k = 1` (`IsMagicSum`)**: solvable with 9 distinct positive entries (`loShu`);
- **(2) `(1, 2)` (`IsBimagicSum`)**: collapses every integer grid to constant `lucasSquare S.a11 0 0`
  and admits no distinct solution;
- **(3) `(1, 3)` (`IsOneThreeMagicSum`)**: strictly broader than constant grids via zero-center skew
  solutions (`lucasSquare 0 1 0`), completely classified on Lucas squares, yet admits no distinct
  solution;
- **(4) `(1, 2, 3)` (`IsTrimagicSum`)**: collapses back to constant `lucasSquare S.a11 0 0` and
  admits no distinct solution;
- **(5) Unified `(1, 2) ∨ (1, 3)` distinctness obstruction**: equalizing either the 8 quadratic line
  sums or the 8 cubic line sums on any `IsMagicSum S M` kills `AllDistinct S`. -/
theorem multimagic_3x3_complete_landscape :
    -- (1) Pure (1)-magic squares with 9 distinct positive entries exist
    (∃ S : Square3x3, ∃ M : ℤ, IsMagicSum S M ∧ AllDistinct S) ∧
    -- (2) (1, 2)-bimagic squares are strictly constant and never distinct
    ((∀ S : Square3x3, ∀ M M2 : ℤ,
        IsBimagicSum S M M2 ↔
          M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ S = lucasSquare S.a11 0 0) ∧
      (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2)) ∧
    -- (3) (1, 3)-magic squares admit non-constant zero-center skew grids, yet never distinct ones
    ((∃ S : Square3x3, S ≠ lucasSquare S.a11 0 0 ∧ IsOneThreeMagicSum S 0 0 ∧
        ¬ ∃ M M2 : ℤ, IsBimagicSum S M M2) ∧
      (∀ C u v M M3 : ℤ,
        IsOneThreeMagicSum (lucasSquare C u v) M M3 ↔
          M = 3 * C ∧ M3 = 3 * C ^ 3 ∧ ((u = 0 ∧ v = 0) ∨ (C = 0 ∧ (u = 0 ∨ v = 0)))) ∧
      (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M3 : ℤ, IsOneThreeMagicSum S M M3)) ∧
    -- (4) (1, 2, 3)-trimagic squares collapse back to constant grids and are never distinct
    ((∀ S : Square3x3, ∀ M M2 M3 : ℤ,
        IsTrimagicSum S M M2 M3 ↔
          M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ M3 = 3 * S.a11 ^ 3 ∧
          S = lucasSquare S.a11 0 0) ∧
      (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 M3 : ℤ, IsTrimagicSum S M M2 M3)) ∧
    -- (5) Unified (1, 2) or (1, 3) exclusion on any 3×3 magic square
    (∀ S : Square3x3, ∀ M : ℤ, IsMagicSum S M →
      ((∃ M2 : ℤ, HasPowerLineSum 2 S M2) ∨ (∃ M3 : ℤ, HasPowerLineSum 3 S M3)) →
      ¬ AllDistinct S) :=
  ⟨⟨loShu, 15, loShu_isMagicSum, loShu_allDistinct⟩,
   ⟨isBimagicSum_iff_constant, no_distinct_3x3_bimagic_square⟩,
   ⟨exists_nonconstant_one_three_magic_square,
    isOneThreeMagicSum_lucas_iff,
    no_distinct_3x3_one_three_magic_square⟩,
   ⟨isTrimagicSum_iff_constant, no_distinct_3x3_trimagic_square⟩,
   no_distinct_3x3_multimagic_12_or_13⟩

end MagicSquared.Synthesis.MultimagicComplete

namespace MagicSquared.Synthesis
export MultimagicComplete (
  HasPowerLineSum
  no_distinct_3x3_multimagic_12_or_13
  no_distinct_3x3_multimagic_12_or_13_raw
  not_exists_distinct_3x3_multimagic_12_or_13
  no_multimagic_12_or_13_of_magicSquareOfSquares
  multimagic_3x3_complete_landscape
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.MultimagicComplete (
  HasPowerLineSum
  no_distinct_3x3_multimagic_12_or_13
  multimagic_3x3_complete_landscape
)
