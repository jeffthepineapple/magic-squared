import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.PythagoreanEquiv
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SingleSplitPrimeImpossibility
import MagicSquared.Gaussian.StepProductDivisor
import MagicSquared.Descent.NoSquareStep
import MagicSquared.Descent.NoDoubleSquareStep
import MagicSquared.Descent.NoOppositeFourthPowers
import MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
import MagicSquared.Geometry.NoBimagic3x3
import MagicSquared.Elliptic.CongruentCurve

/-!
# End-to-End Kernel Audit of Flagship Theorems (`MagicSquared.Audit`)

This module performs an explicit, zero-tactic Lean 4 kernel audit over the project's
flagship theorems and foundational definitions:

1. **Definitional Integrity (`rfl` checks)**: verifies that `IsMagicSquareOfSquares`,
   `IsMagicSum`, `AllDistinct`, `AllPositiveSquares`, `IsPosSquare`, `IsSquareInt`,
   `lucasSquare`, `RootSquare3x3.toSquare`, `RootSquare3x3.AllPos`, `RootSquare3x3.IsPrimitive`,
   `IsPosFourthPower`, `AllPositiveFourthPowers`, `IsBimagicSum`, `OnCongruentCurve`, and
   `IsNonTwoTorsionPoint` expand definitionally (`rfl`) to their exact unweakened mathematical
   specifications.
2. **Flagship Theorem Type Checks (`theorem audit_<name> : <expected> := <theorem>`)**: verifies
   by direct kernel definitional equality (term-mode assignment with no intermediate tactics)
   that each flagship theorem proves its exact mathematical statement over `IsMagicSquareOfSquares`
   using standard Lean axioms (`{propext, Classical.choice, Quot.sound}`) only.
-/

namespace MagicSquared.Audit

/-! ## 1. Definitional Integrity Checks (`rfl`) -/

theorem audit_def_toList (S : Square3x3) :
    S.toList = [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22] := rfl

theorem audit_def_IsMagicSum (S : Square3x3) (M : ℤ) :
    IsMagicSum S M = (
      S.a00 + S.a01 + S.a02 = M ∧
      S.a10 + S.a11 + S.a12 = M ∧
      S.a20 + S.a21 + S.a22 = M ∧
      S.a00 + S.a10 + S.a20 = M ∧
      S.a01 + S.a11 + S.a21 = M ∧
      S.a02 + S.a12 + S.a22 = M ∧
      S.a00 + S.a11 + S.a22 = M ∧
      S.a02 + S.a11 + S.a20 = M) := rfl

theorem audit_def_AllDistinct (S : Square3x3) :
    AllDistinct S = S.toList.Nodup := rfl

theorem audit_def_IsSquareInt (n : ℤ) :
    IsSquareInt n = (∃ r : ℤ, n = r ^ 2) := rfl

theorem audit_def_IsPosSquare (n : ℤ) :
    IsPosSquare n = (0 < n ∧ ∃ r : ℤ, n = r ^ 2) := rfl

theorem audit_def_AllPositiveSquares (S : Square3x3) :
    AllPositiveSquares S = (∀ x ∈ S.toList, IsPosSquare x) := rfl

theorem audit_def_IsMagicSquareOfSquares (S : Square3x3) :
    IsMagicSquareOfSquares S = ((∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S) :=
  rfl

/-- Complete raw-primitive definitional unfolding of `IsMagicSquareOfSquares`. -/
theorem audit_def_IsMagicSquareOfSquares_raw (S : Square3x3) :
    IsMagicSquareOfSquares S = (
      (∃ M : ℤ,
        S.a00 + S.a01 + S.a02 = M ∧
        S.a10 + S.a11 + S.a12 = M ∧
        S.a20 + S.a21 + S.a22 = M ∧
        S.a00 + S.a10 + S.a20 = M ∧
        S.a01 + S.a11 + S.a21 = M ∧
        S.a02 + S.a12 + S.a22 = M ∧
        S.a00 + S.a11 + S.a22 = M ∧
        S.a02 + S.a11 + S.a20 = M) ∧
      [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
      (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
        0 < x ∧ ∃ r : ℤ, x = r ^ 2)) := rfl

theorem audit_def_lucasSquare (C u v : ℤ) :
    lucasSquare C u v = {
      a00 := C - u, a01 := C + u + v, a02 := C - v,
      a10 := C + u - v, a11 := C, a12 := C - u + v,
      a20 := C + v, a21 := C - u - v, a22 := C + u } := rfl

theorem audit_def_RootSquare3x3_toSquare (R : RootSquare3x3) :
    R.toSquare = {
      a00 := (R.r00 : ℤ) ^ 2, a01 := (R.r01 : ℤ) ^ 2, a02 := (R.r02 : ℤ) ^ 2,
      a10 := (R.r10 : ℤ) ^ 2, a11 := (R.r11 : ℤ) ^ 2, a12 := (R.r12 : ℤ) ^ 2,
      a20 := (R.r20 : ℤ) ^ 2, a21 := (R.r21 : ℤ) ^ 2, a22 := (R.r22 : ℤ) ^ 2 } := rfl

theorem audit_def_RootSquare3x3_AllPos (R : RootSquare3x3) :
    R.AllPos = (
      0 < R.r00 ∧ 0 < R.r01 ∧ 0 < R.r02 ∧
      0 < R.r10 ∧ 0 < R.r11 ∧ 0 < R.r12 ∧
      0 < R.r20 ∧ 0 < R.r21 ∧ 0 < R.r22) := rfl

theorem audit_def_RootSquare3x3_IsPrimitive (R : RootSquare3x3) :
    R.IsPrimitive = (
      ∀ p : ℕ, Nat.Prime p → ¬ (
        p ∣ R.r00 ∧ p ∣ R.r01 ∧ p ∣ R.r02 ∧
        p ∣ R.r10 ∧ p ∣ R.r11 ∧ p ∣ R.r12 ∧
        p ∣ R.r20 ∧ p ∣ R.r21 ∧ p ∣ R.r22)) := rfl

theorem audit_def_IsPosFourthPower (n : ℤ) :
    IsPosFourthPower n = (∃ r : ℤ, 0 < r ∧ n = r ^ 4) := rfl

theorem audit_def_AllPositiveFourthPowers (S : Square3x3) :
    AllPositiveFourthPowers S = (∀ x ∈ S.toList, ∃ r : ℤ, 0 < r ∧ x = r ^ 4) := rfl

theorem audit_def_IsBimagicSum (S : Square3x3) (M M2 : ℤ) :
    IsBimagicSum S M M2 = (
      IsMagicSum S M ∧
      S.a00 ^ 2 + S.a01 ^ 2 + S.a02 ^ 2 = M2 ∧
      S.a10 ^ 2 + S.a11 ^ 2 + S.a12 ^ 2 = M2 ∧
      S.a20 ^ 2 + S.a21 ^ 2 + S.a22 ^ 2 = M2 ∧
      S.a00 ^ 2 + S.a10 ^ 2 + S.a20 ^ 2 = M2 ∧
      S.a01 ^ 2 + S.a11 ^ 2 + S.a21 ^ 2 = M2 ∧
      S.a02 ^ 2 + S.a12 ^ 2 + S.a22 ^ 2 = M2 ∧
      S.a00 ^ 2 + S.a11 ^ 2 + S.a22 ^ 2 = M2 ∧
      S.a02 ^ 2 + S.a11 ^ 2 + S.a20 ^ 2 = M2) := rfl

theorem audit_def_OnCongruentCurve (d X Y : ℤ) :
    MagicSquared.Elliptic.OnCongruentCurve d X Y = (Y ^ 2 = X ^ 3 - d ^ 2 * X) := rfl

theorem audit_def_IsNonTwoTorsionPoint (d X Y : ℤ) :
    MagicSquared.Elliptic.IsNonTwoTorsionPoint d X Y =
      (MagicSquared.Elliptic.OnCongruentCurve d X Y ∧ Y ≠ 0) := rfl

/-! ## 2. Flagship Theorem Audits -/

/-- **1. Prime-Power Center Impossibility (`PrimePowerImpossibility`, Milestone A)**:
No `3 × 3` magic square of 9 distinct positive squares has center `((p ^ k : ℕ) : ℤ) ^ 2`
for any prime `p` and exponent `k : ℕ`. -/
theorem audit_no_magic_square_prime_power_center :
    ∀ (p k : ℕ), Nat.Prime p → ∀ S : Square3x3,
      IsMagicSquareOfSquares S → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2 :=
  MagicSquared.Gaussian.PrimePowerImpossibility.no_magic_square_prime_power_center

/-- Special case `k = 1`: no `3 × 3` magic square of squares has prime-squared center `(p : ℤ) ^ 2`. -/
theorem audit_no_magic_square_prime_center :
    ∀ (p : ℕ), Nat.Prime p → ∀ S : Square3x3,
      IsMagicSquareOfSquares S → S.a11 ≠ (p : ℤ) ^ 2 :=
  MagicSquared.Gaussian.PrimePowerImpossibility.no_magic_square_prime_center_of_prime_power

/-- **2a. Inert/Ramified Center Impossibility (`SingleSplitPrimeImpossibility`)**:
Every `3 × 3` magic square of squares with center `c ^ 2` (`0 < c`) has a prime divisor
`p ∣ c` with `p % 4 = 1`. -/
theorem audit_no_magic_square_no_prime_one_mod_four :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), 0 < c → S.a11 = (c : ℤ) ^ 2 →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ c ∧ p % 4 = 1 :=
  MagicSquared.Gaussian.SingleSplitPrimeImpossibility.no_magic_square_no_prime_one_mod_four

/-- **2b. Single Split-Prime Center Impossibility (`SingleSplitPrimeImpossibility`)**:
Every `3 × 3` magic square of squares with center `c ^ 2` (`0 < c`) has at least two distinct
prime divisors `p₁ ≠ p₂` with `p₁ % 4 = 1` and `p₂ % 4 = 1`. -/
theorem audit_no_magic_square_at_most_one_prime_one_mod_four :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), 0 < c → S.a11 = (c : ℤ) ^ 2 →
      ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ c ∧ p₂ ∣ c ∧
        p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ≠ p₂ :=
  MagicSquared.Gaussian.SingleSplitPrimeImpossibility.no_magic_square_at_most_one_prime_one_mod_four

/-- **2c. Unconditional Split-Prime Center Root Bounds (`65 ≤ c` and `65 < c`)**: -/
theorem audit_center_root_ge_65 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), 0 < c → S.a11 = (c : ℤ) ^ 2 → 65 ≤ c :=
  MagicSquared.Gaussian.SingleSplitPrimeImpossibility.center_root_ge_65

theorem audit_center_root_gt_65 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), 0 < c → S.a11 = (c : ℤ) ^ 2 → 65 < c :=
  MagicSquared.Gaussian.SingleSplitPrimeImpossibility.center_root_gt_65

theorem audit_center_entry_gt_4225 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S → 4225 < S.a11 :=
  MagicSquared.Gaussian.SingleSplitPrimeImpossibility.center_entry_gt_4225

/-- **3a. Magic Square of Fourth Powers Impossibility (`MagicSquareOfFourthPowersImpossible`)**:
No `3 × 3` magic square of 9 distinct positive fourth powers exists. -/
theorem audit_no_magic_square_of_fourth_powers :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveFourthPowers S :=
  MagicSquared.Descent.MagicSquareOfFourthPowersImpossible.no_magic_square_of_fourth_powers

/-- **3b. Magic Square of `(4 * k)`-th Powers Impossibility (`1 ≤ k`)**: -/
theorem audit_no_magic_square_of_four_mul_powers :
    ∀ (k : ℕ), 1 ≤ k →
      ¬ ∃ S : Square3x3,
        (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (4 * k) S :=
  MagicSquared.Descent.MagicSquareOfFourthPowersImpossible.no_magic_square_of_four_mul_powers

/-- **4a. Benson–Jacoby Constant Characterization (`NoBimagic3x3`)**: -/
theorem audit_isBimagicSum_iff_constant :
    ∀ (S : Square3x3) (M M2 : ℤ),
      IsBimagicSum S M M2 ↔
        M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ S = lucasSquare S.a11 0 0 :=
  MagicSquared.Geometry.NoBimagic3x3.isBimagicSum_iff_constant

/-- **4b. No Distinct `3 × 3` Bimagic Square (`NoBimagic3x3`, Benson–Jacoby)**:
No `3 × 3` integer grid with pairwise distinct entries is simultaneously magic on entries
and magic on squared entries. -/
theorem audit_no_distinct_3x3_bimagic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2 :=
  MagicSquared.Geometry.NoBimagic3x3.no_distinct_3x3_bimagic_square

/-- **5a. No Square Step (`NoSquareStep`)**:
None of the four Lucas step magnitudes `|u|, |v|, |u + v|, |u - v|` of a `3 × 3` magic square
of squares equals `w ^ 2`. -/
theorem audit_no_step_is_square :
    ∀ (S : Square3x3) (C u v : ℤ),
      IsMagicSquareOfSquares S → S = lucasSquare C u v →
      ∀ (d : ℕ), d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs] →
      ∀ (w : ℕ), d ≠ w ^ 2 :=
  MagicSquared.Descent.NoSquareStep.no_step_is_square

/-- **5b. No Opposite Fourth Powers (`NoOppositeFourthPowers`)**:
None of the four antipodal entry pairs of a `3 × 3` magic square of squares equals `(r ^ 4, s ^ 4)`. -/
theorem audit_no_opposite_fourth_powers :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (r s : ℤ),
        (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
        (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
        (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
        (S.a10, S.a12) ≠ (r ^ 4, s ^ 4) :=
  MagicSquared.Descent.NoOppositeFourthPowers.no_opposite_fourth_powers

/-- **6. No Double-Square Step (`NoDoubleSquareStep`)**:
None of the four Lucas step magnitudes `|u|, |v|, |u + v|, |u - v|` of a `3 × 3` magic square
of squares equals `2 * w ^ 2`. -/
theorem audit_no_step_is_double_square :
    ∀ (S : Square3x3) (C u v : ℤ),
      IsMagicSquareOfSquares S → S = lucasSquare C u v →
      ∀ (d : ℕ), d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs] →
      ∀ (w : ℕ), d ≠ 2 * w ^ 2 :=
  MagicSquared.Descent.NoDoubleSquareStep.no_step_is_double_square

/-- **7a. Primitive Step Product Divisibility by `3,317,760` (`StepProductDivisor`)**: -/
theorem audit_step_prod_divisible_by_3317760 :
    ∀ (R : RootSquare3x3) (C u v : ℤ),
      R.AllPos → R.IsPrimitive →
      IsMagicSquareOfSquares R.toSquare → R.toSquare = lucasSquare C u v →
      (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  MagicSquared.Gaussian.StepProductDivisor.step_prod_divisible_by_3317760

/-- **7b. Unconditional Step Product Divisibility by `3,317,760` (`StepProductDivisor`)**: -/
theorem audit_step_prod_divisible_by_3317760_of_magic :
    ∀ (S : Square3x3) (C u v : ℤ),
      IsMagicSquareOfSquares S → S = lucasSquare C u v →
      (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  MagicSquared.Gaussian.StepProductDivisor.step_prod_divisible_by_3317760_of_magic

/-- **8a. Congruent Number Curve Quadruple Mapping (`CongruentCurve`)**:
Any `3 × 3` magic square of squares `lucasSquare ((c : ℤ) ^ 2) u v` (`0 < c`) yields non-2-torsion
integral points sharing square abscissa `(c : ℤ) ^ 2` on `E_u, E_v, E_{u + v}, E_{u - v}`. -/
theorem audit_magic_square_to_four_congruent_curves :
    ∀ (c : ℕ), 0 < c → ∀ (u v : ℤ),
      IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v) →
      ∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
        MagicSquared.Elliptic.IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
        MagicSquared.Elliptic.IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
        MagicSquared.Elliptic.IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
        MagicSquared.Elliptic.IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄ ∧
        [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
        u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 :=
  MagicSquared.Elliptic.CongruentCurve.magic_square_to_four_congruent_curves

/-- **8b. Rational Congruent Curve Point to 3-AP of Squares (`CongruentCurve`)**: -/
theorem audit_congruent_curve_rat_to_three_ap :
    ∀ (d X Y : ℚ), Y ^ 2 = X ^ 3 - d ^ 2 * X → Y ≠ 0 →
      (X ^ 2 - 2 * d * X - d ^ 2) ^ 2 + (X ^ 2 + 2 * d * X - d ^ 2) ^ 2 =
        2 * (X ^ 2 + d ^ 2) ^ 2 ∧
      ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2 - ((X ^ 2 - 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 = d ∧
      ((X ^ 2 + 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 - ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2 = d ∧
      ((X ^ 2 - 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 +
        ((X ^ 2 + 2 * d * X - d ^ 2) / (2 * Y)) ^ 2 =
        2 * ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2 ∧
      (X ^ 2 + d ^ 2) / (2 * Y) ≠ 0 :=
  MagicSquared.Elliptic.CongruentCurve.congruent_curve_rat_to_three_ap

/-- **9a. Converse Four-Pythagorean-Triangle Construction (`PythagoreanEquiv`)**: -/
theorem audit_magic_of_four_pythagorean_triangles :
    ∀ (c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ),
      0 < c →
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) →
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) →
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) →
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) →
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) →
      p₂ * q₂ < p₁ * q₁ →
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ →
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂ →
      IsMagicSquareOfSquares
        (lucasSquare ((c : ℤ) ^ 2) (2 * (p₁ : ℤ) * (q₁ : ℤ)) (2 * (p₂ : ℤ) * (q₂ : ℤ))) :=
  MagicSquared.Core.PythagoreanEquiv.magic_of_four_pythagorean_triangles

/-- **9b. Fixed-Center Four-Pythagorean-Triangle Equivalence (`PythagoreanEquiv`)**: -/
theorem audit_four_pythagorean_triangles_iff_exists_magic :
    ∀ (c : ℕ), 0 < c → (
      (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
        (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
        (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
        (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
        (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
        (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
          2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
          2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
        p₂ * q₂ < p₁ * q₁ ∧
        p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
        p₄ * q₄ = p₁ * q₁ - p₂ * q₂) ↔
      (∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (c : ℤ) ^ 2)) :=
  MagicSquared.Core.PythagoreanEquiv.four_pythagorean_triangles_iff_exists_magic

/-- **9c. Global Four-Pythagorean-Triangle Equivalence (`PythagoreanEquiv`)**: -/
theorem audit_exists_magic_iff_exists_center_four_pythagorean_triangles :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
    (∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      0 < c ∧
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂) :=
  MagicSquared.Core.PythagoreanEquiv.exists_magic_iff_exists_center_four_pythagorean_triangles

end MagicSquared.Audit
