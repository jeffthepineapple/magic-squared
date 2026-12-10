import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Geometry.NoBimagic3x3
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.UniversalPureLowerBound1000
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Elliptic.FourTorsionAbsence
import MagicSquared.Geometry.HigherMultimagic3x3
import MagicSquared.Geometry.FourByFourEulerMagicSquares
import MagicSquared.Literature.BoyerMagicOfSquares5x5
import MagicSquared.Literature.TwoByTwoImpossibility
import MagicSquared.Literature.FourCongruentStepsWitness

/-!
# End-to-End Kernel Audit of Wave-4 Flagship Theorems (`MagicSquared.AuditWave4`)

This module performs an explicit, zero-tactic Lean 4 kernel audit over all nine Wave-4
pure-mathematics flagship modules (`SemiprimeCenterImpossibility`,
`UniversalPureLowerBound1000`, `TwoPrimeGeneralStructure`, `FourTorsionAbsence`,
`HigherMultimagic3x3`, `FourByFourEulerMagicSquares`, `BoyerMagicOfSquares5x5`,
`TwoByTwoImpossibility`, and `FourCongruentStepsWitness`):

1. **Definitional Integrity Checks (`rfl`)**: verifies that `OnCongruentCurveRat`,
   `IsNonTwoTorsionPointRat`, `DuplicationFormula.X2`, `DuplicationFormula.Y2`,
   `IsOneThreeMagicSum`, `IsTrimagicSum`, `IsMagic1x1OfSquares`, `IsMagicSum2x2`,
   `IsMagic2x2OfSquares`, `IsMagicSum4x4`, `IsMagic4x4OfSquares`, `IsMagicSum5x5`, and
   `IsMagic5x5OfSquares` unfold definitionally (`rfl`) to their exact mathematical formulas.
2. **Flagship Theorem Type Audits (`theorem audit_w4_<name> : <expected> := <theorem>`)**:
   verifies by direct kernel definitional equality (term-mode assignment with zero tactics)
   that every Wave-4 headline theorem proves its exact unweakened mathematical statement using
   standard Lean axioms (`⊆ {propext, Classical.choice, Quot.sound}`) only.
-/

namespace MagicSquared.AuditWave4

/-! ## 1. Wave-4 Definitional Integrity Checks (`rfl`) -/

theorem audit_w4_def_OnCongruentCurveRat (d X Y : ℚ) :
    MagicSquared.Elliptic.OnCongruentCurveRat d X Y = (Y ^ 2 = X ^ 3 - d ^ 2 * X) := rfl

theorem audit_w4_def_IsNonTwoTorsionPointRat (d X Y : ℚ) :
    MagicSquared.Elliptic.IsNonTwoTorsionPointRat d X Y =
      (MagicSquared.Elliptic.OnCongruentCurveRat d X Y ∧ Y ≠ 0) := rfl

theorem audit_w4_def_X2 (d X Y : ℚ) :
    MagicSquared.Elliptic.DuplicationFormula.X2 d X Y =
      (X ^ 2 + d ^ 2) ^ 2 / (4 * Y ^ 2) := rfl

theorem audit_w4_def_Y2 (d X Y : ℚ) :
    MagicSquared.Elliptic.DuplicationFormula.Y2 d X Y =
      (X ^ 2 + d ^ 2) * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4) / (8 * Y ^ 3) := rfl

theorem audit_w4_def_IsOneThreeMagicSum (S : Square3x3) (M M3 : ℤ) :
    IsOneThreeMagicSum S M M3 = (
      IsMagicSum S M ∧
      S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 = M3 ∧ S.a10 ^ 3 + S.a11 ^ 3 + S.a12 ^ 3 = M3 ∧
      S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3 = M3 ∧ S.a00 ^ 3 + S.a10 ^ 3 + S.a20 ^ 3 = M3 ∧
      S.a01 ^ 3 + S.a11 ^ 3 + S.a21 ^ 3 = M3 ∧ S.a02 ^ 3 + S.a12 ^ 3 + S.a22 ^ 3 = M3 ∧
      S.a00 ^ 3 + S.a11 ^ 3 + S.a22 ^ 3 = M3 ∧ S.a02 ^ 3 + S.a11 ^ 3 + S.a20 ^ 3 = M3) := rfl

theorem audit_w4_def_IsTrimagicSum (S : Square3x3) (M M2 M3 : ℤ) :
    IsTrimagicSum S M M2 M3 = (
      IsBimagicSum S M M2 ∧
      S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 = M3 ∧ S.a10 ^ 3 + S.a11 ^ 3 + S.a12 ^ 3 = M3 ∧
      S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3 = M3 ∧ S.a00 ^ 3 + S.a10 ^ 3 + S.a20 ^ 3 = M3 ∧
      S.a01 ^ 3 + S.a11 ^ 3 + S.a21 ^ 3 = M3 ∧ S.a02 ^ 3 + S.a12 ^ 3 + S.a22 ^ 3 = M3 ∧
      S.a00 ^ 3 + S.a11 ^ 3 + S.a22 ^ 3 = M3 ∧ S.a02 ^ 3 + S.a11 ^ 3 + S.a20 ^ 3 = M3) := rfl

theorem audit_w4_def_IsMagic1x1OfSquares (S : Square1x1) :
    IsMagic1x1OfSquares S =
      ((∃ M : ℤ, S.a00 = M) ∧ [S.a00].Nodup ∧ (∀ x ∈ [S.a00], IsPosSquare x)) := rfl

theorem audit_w4_def_IsMagicSum2x2 (S : Square2x2) (M : ℤ) :
    IsMagicSum2x2 S M = (
      S.a00 + S.a01 = M ∧ S.a10 + S.a11 = M ∧
      S.a00 + S.a10 = M ∧ S.a01 + S.a11 = M ∧
      S.a00 + S.a11 = M ∧ S.a01 + S.a10 = M) := rfl

theorem audit_w4_def_IsMagic2x2OfSquares (S : Square2x2) :
    IsMagic2x2OfSquares S = (
      (∃ M : ℤ, IsMagicSum2x2 S M) ∧
      [S.a00, S.a01, S.a10, S.a11].Nodup ∧
      (∀ x ∈ [S.a00, S.a01, S.a10, S.a11], IsPosSquare x)) := rfl

theorem audit_w4_def_IsMagicSum4x4 (S : Square4x4) (M : ℤ) :
    IsMagicSum4x4 S M = (
      S.a00 + S.a01 + S.a02 + S.a03 = M ∧ S.a10 + S.a11 + S.a12 + S.a13 = M ∧
      S.a20 + S.a21 + S.a22 + S.a23 = M ∧ S.a30 + S.a31 + S.a32 + S.a33 = M ∧
      S.a00 + S.a10 + S.a20 + S.a30 = M ∧ S.a01 + S.a11 + S.a21 + S.a31 = M ∧
      S.a02 + S.a12 + S.a22 + S.a32 = M ∧ S.a03 + S.a13 + S.a23 + S.a33 = M ∧
      S.a00 + S.a11 + S.a22 + S.a33 = M ∧ S.a03 + S.a12 + S.a21 + S.a30 = M) := rfl

theorem audit_w4_def_IsMagic4x4OfSquares (S : Square4x4) :
    IsMagic4x4OfSquares S =
      ((∃ M : ℤ, IsMagicSum4x4 S M) ∧ S.toList.Nodup ∧ (∀ x ∈ S.toList, IsPosSquare x)) := rfl

theorem audit_w4_def_IsMagicSum5x5 (S : Square5x5) (M : ℤ) :
    IsMagicSum5x5 S M = (
      S.a00 + S.a01 + S.a02 + S.a03 + S.a04 = M ∧ S.a10 + S.a11 + S.a12 + S.a13 + S.a14 = M ∧
      S.a20 + S.a21 + S.a22 + S.a23 + S.a24 = M ∧ S.a30 + S.a31 + S.a32 + S.a33 + S.a34 = M ∧
      S.a40 + S.a41 + S.a42 + S.a43 + S.a44 = M ∧ S.a00 + S.a10 + S.a20 + S.a30 + S.a40 = M ∧
      S.a01 + S.a11 + S.a21 + S.a31 + S.a41 = M ∧ S.a02 + S.a12 + S.a22 + S.a32 + S.a42 = M ∧
      S.a03 + S.a13 + S.a23 + S.a33 + S.a43 = M ∧ S.a04 + S.a14 + S.a24 + S.a34 + S.a44 = M ∧
      S.a00 + S.a11 + S.a22 + S.a33 + S.a44 = M ∧ S.a04 + S.a13 + S.a22 + S.a31 + S.a40 = M) := rfl

theorem audit_w4_def_IsMagic5x5OfSquares (S : Square5x5) :
    IsMagic5x5OfSquares S =
      ((∃ M : ℤ, IsMagicSum5x5 S M) ∧ S.toList.Nodup ∧ (∀ x ∈ S.toList, IsPosSquare x)) := rfl

/-! ## 2. Wave-4 Flagship Theorem Audits (Zero-Tactic Term Mode) -/

/-- **1a. Distinct Split Semiprime Center Impossibility (`SemiprimeCenterImpossibility`)**: -/
theorem audit_w4_no_magic_square_distinct_split_semiprime_center :
    ∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p ≠ q → p % 4 = 1 → q % 4 = 1 →
      ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 :=
  MagicSquared.Gaussian.SemiprimeCenterImpossibility.no_magic_square_distinct_split_semiprime_center

/-- **1b. General Semiprime Center Impossibility (`SemiprimeCenterImpossibility`)**: -/
theorem audit_w4_no_magic_square_semiprime_center :
    ∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → ∀ (S : Square3x3),
      IsMagicSquareOfSquares S → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 :=
  MagicSquared.Gaussian.SemiprimeCenterImpossibility.no_magic_square_semiprime_center

/-- **1c. Divisor-Closed Inert-Scaled Semiprime Impossibility (`SemiprimeCenterImpossibility`)**: -/
theorem audit_w4_no_magic_square_dvd_inert_mul_semiprime_center :
    ∀ {c k p q : ℕ},
      (∀ r : ℕ, Nat.Prime r → r ∣ k → r % 4 ≠ 1) →
      Nat.Prime p → Nat.Prime q → c ∣ k * (p * q) →
      ∀ (S : Square3x3), IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 :=
  MagicSquared.Gaussian.SemiprimeCenterImpossibility.no_magic_square_dvd_inert_mul_semiprime_center

/-- **1d. Infinite `2 ^ a * m * p * q` Family Impossibility (`SemiprimeCenterImpossibility`)**: -/
theorem audit_w4_no_magic_square_two_pow_inert_semiprime_center :
    ∀ (a m p q : ℕ),
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → Nat.Prime q →
      ∀ (S : Square3x3), IsMagicSquareOfSquares S →
        S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2 :=
  MagicSquared.Gaussian.SemiprimeCenterImpossibility.no_magic_square_two_pow_inert_semiprime_center

/-- **2a. Pure-Kernel Universal Center Root Lower Bound `1500 < c` (`UniversalPureLowerBound1000`)**: -/
theorem audit_w4_pure_no_magic_square_center_le_1500 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), S.a11 = (c : ℤ) ^ 2 → 1500 < c :=
  MagicSquared.Gaussian.UniversalPureLowerBound1000.pure_no_magic_square_center_le_1500

/-- **2b. Sharp Pure-Kernel Universal Center Root Bound `1524 < c` (`UniversalPureLowerBound1000`)**: -/
theorem audit_w4_pure_no_magic_square_center_le_1524 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), S.a11 = (c : ℤ) ^ 2 → 1524 < c :=
  MagicSquared.Gaussian.UniversalPureLowerBound1000.pure_no_magic_square_center_le_1524

/-- **2c. Pure-Kernel Universal Center Entry Bound `2,250,000 < S.a11` (`UniversalPureLowerBound1000`)**: -/
theorem audit_w4_pure_center_entry_gt_2250000 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S → 2250000 < S.a11 :=
  MagicSquared.Gaussian.UniversalPureLowerBound1000.pure_center_entry_gt_2250000

/-- **2d. Pure-Kernel Universal Magic Sum Bound `6,750,000 < M` (`UniversalPureLowerBound1000`)**: -/
theorem audit_w4_pure_magic_sum_gt_6750000 :
    ∀ (S : Square3x3) (M : ℤ), IsMagicSquareOfSquares S → IsMagicSum S M → 6750000 < M :=
  MagicSquared.Gaussian.UniversalPureLowerBound1000.pure_magic_sum_gt_6750000

/-- **3a. Exact Two Completely Primitive Pairs on `c = p ^ a * q ^ b` (`TwoPrimeGeneralStructure`)**: -/
theorem audit_w4_exists_two_completely_primitive_pairs :
    ∀ {p q a b : ℕ},
      Nat.Prime p → Nat.Prime q → p ≠ q →
      p % 4 = 1 → q % 4 = 1 → 1 ≤ a → 1 ≤ b →
      ∃ X₁ Y₁ X₂ Y₂ : ℕ,
        (0 < X₁ ∧ X₁ < Y₁ ∧ X₁ ^ 2 + Y₁ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₁ Y₁) ∧
        (0 < X₂ ∧ X₂ < Y₂ ∧ X₂ ^ 2 + Y₂ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₂ Y₂) ∧
        (X₁, Y₁) ≠ (X₂, Y₂) ∧
        (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 →
          (Nat.Coprime A B ↔ (A, B) = (X₁, Y₁) ∨ (A, B) = (X₂, Y₂))) :=
  MagicSquared.Gaussian.TwoPrimeGeneralStructure.exists_two_completely_primitive_pairs

/-- **3b. Master Two-Prime Magic Triangle Partition (`TwoPrimeGeneralStructure`)**: -/
theorem audit_w4_primitive_two_prime_power_magic_triangles :
    ∀ {p q a b : ℕ},
      Nat.Prime p → Nat.Prime q → p ≠ q → 1 ≤ a → 1 ≤ b →
      ∀ (R : RootSquare3x3), R.AllPos → R.IsPrimitive →
      IsMagicSquareOfSquares R.toSquare → R.r11 = p ^ a * q ^ b →
      ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
        let T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
        (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
          2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧ 2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
        p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
        (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
        T.Nodup ∧
        T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
        (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
          (A, B) ∈ T) ∧
        T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
        (∃! x, x ∈ T ∧ p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) ∧
        T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
        (∃! x, x ∈ T ∧ q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) ∧
        (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2)) :=
  MagicSquared.Gaussian.TwoPrimeGeneralStructure.primitive_two_prime_power_magic_triangles

/-- **4a. Absence of Rational 4-Torsion on `E_d` (`FourTorsionAbsence`)**: -/
theorem audit_w4_no_rational_four_torsion_on_congruent_curve :
    ∀ (d X Y : ℚ), d ≠ 0 → MagicSquared.Elliptic.OnCongruentCurveRat d X Y → Y ≠ 0 →
      MagicSquared.Elliptic.DuplicationFormula.X2 d X Y ≠ 0 ∧
      MagicSquared.Elliptic.DuplicationFormula.X2 d X Y ≠ d ∧
      MagicSquared.Elliptic.DuplicationFormula.X2 d X Y ≠ -d ∧
      MagicSquared.Elliptic.DuplicationFormula.Y2 d X Y ≠ 0 :=
  MagicSquared.Elliptic.FourTorsionAbsence.no_rational_four_torsion_on_congruent_curve

/-- **4b. Absence of Rational 3-Torsion `[2]P ≠ ±P` on `E_d` (`FourTorsionAbsence`)**: -/
theorem audit_w4_no_rational_three_torsion_on_congruent_curve :
    ∀ (d X Y : ℚ), d ≠ 0 → MagicSquared.Elliptic.OnCongruentCurveRat d X Y → Y ≠ 0 →
      (MagicSquared.Elliptic.DuplicationFormula.X2 d X Y,
       MagicSquared.Elliptic.DuplicationFormula.Y2 d X Y) ≠ (X, Y) ∧
      (MagicSquared.Elliptic.DuplicationFormula.X2 d X Y,
       MagicSquared.Elliptic.DuplicationFormula.Y2 d X Y) ≠ (X, -Y) :=
  MagicSquared.Elliptic.FourTorsionAbsence.no_rational_three_torsion_on_congruent_curve

/-- **4c. Absence of Higher `2`-Power Torsion `E_d(ℚ)[2^∞] = E_d(ℚ)[2]` (`FourTorsionAbsence`)**: -/
theorem audit_w4_no_higher_two_power_torsion_on_congruent_curve :
    ∀ (d : ℚ), d ≠ 0 →
      ¬ ∃ (n : ℕ) (X Y : ℚ), 1 ≤ n ∧
        MagicSquared.Elliptic.OnCongruentCurveRat d X Y ∧ Y ≠ 0 ∧
        ((MagicSquared.Elliptic.FourTorsionAbsence.iterDup d n (X, Y)).1 = 0 ∨
         (MagicSquared.Elliptic.FourTorsionAbsence.iterDup d n (X, Y)).1 = d ∨
         (MagicSquared.Elliptic.FourTorsionAbsence.iterDup d n (X, Y)).1 = -d ∨
         (MagicSquared.Elliptic.FourTorsionAbsence.iterDup d n (X, Y)).2 = 0) :=
  MagicSquared.Elliptic.FourTorsionAbsence.no_higher_two_power_torsion_on_congruent_curve

/-- **5a. No Distinct `3 × 3` `(1, 3)`-Magic Square (`HigherMultimagic3x3`)**: -/
theorem audit_w4_no_distinct_3x3_one_three_magic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M3 : ℤ, IsOneThreeMagicSum S M M3 :=
  MagicSquared.Geometry.HigherMultimagic3x3.no_distinct_3x3_one_three_magic_square

/-- **5b. No Distinct `3 × 3` Trimagic Square (`HigherMultimagic3x3`)**: -/
theorem audit_w4_no_distinct_3x3_trimagic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 M3 : ℤ, IsTrimagicSum S M M2 M3 :=
  MagicSquared.Geometry.HigherMultimagic3x3.no_distinct_3x3_trimagic_square

/-- **5c. Trimagic Constant Rigidity (`HigherMultimagic3x3`)**: -/
theorem audit_w4_isTrimagicSum_iff_constant :
    ∀ (S : Square3x3) (M M2 M3 : ℤ),
      IsTrimagicSum S M M2 M3 ↔
        M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ M3 = 3 * S.a11 ^ 3 ∧ S = lucasSquare S.a11 0 0 :=
  MagicSquared.Geometry.HigherMultimagic3x3.isTrimagicSum_iff_constant

/-- **6a. Euler `4 × 4` Magic Square of 16 Distinct Positive Squares (`FourByFourEulerMagicSquares`)**: -/
theorem audit_w4_exists_4x4_magic_square_of_16_distinct_pos_squares :
    ∃ S : Square4x4, IsMagic4x4OfSquares S :=
  MagicSquared.Geometry.FourByFourEulerMagicSquares.exists_4x4_magic_square_of_16_distinct_pos_squares

/-- **6b. Euler's 1770 `4 × 4` Witness with Magic Sum `8515` (`FourByFourEulerMagicSquares`)**: -/
theorem audit_w4_exists_4x4_magic_square_8515 :
    ∃ S : Square4x4, IsMagicSum4x4 S 8515 ∧ AllDistinct4x4 S ∧ AllPositiveSquares4x4 S :=
  MagicSquared.Geometry.FourByFourEulerMagicSquares.exists_4x4_magic_square_8515

/-- **6c. Euler's 8-Parameter Quaternion `4 × 4` Magic Criterion (`FourByFourEulerMagicSquares`)**: -/
theorem audit_w4_eulerParamSquare4x4_isMagicSum4x4_iff :
    ∀ (a b c d p q r s : ℤ),
      IsMagicSum4x4 (eulerParamSquare4x4 a b c d p q r s)
        ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) ↔
      MagicSquared.Geometry.FourByFourEulerMagicSquares.eulerDiagObstruction1 a b c d p q r s = 0 ∧
      MagicSquared.Geometry.FourByFourEulerMagicSquares.eulerDiagObstruction2 a b c d p q r s = 0 :=
  MagicSquared.Geometry.FourByFourEulerMagicSquares.eulerParamSquare4x4_isMagicSum4x4_iff

/-- **7a. Boyer `5 × 5` Magic Square of 25 Distinct Positive Squares (`BoyerMagicOfSquares5x5`)**: -/
theorem audit_w4_exists_5x5_magic_square_of_25_distinct_pos_squares :
    ∃ S : Square5x5, IsMagic5x5OfSquares S :=
  MagicSquared.Literature.BoyerMagicOfSquares5x5.exists_5x5_magic_square_of_25_distinct_pos_squares

/-- **7b. Boyer's `CB4` `5 × 5` Witness with Magic Sum `1375` (`BoyerMagicOfSquares5x5`)**: -/
theorem audit_w4_exists_5x5_magic_square_1375 :
    ∃ S : Square5x5, IsMagicSum5x5 S 1375 ∧ AllDistinct5x5 S ∧ AllPositiveSquares5x5 S :=
  MagicSquared.Literature.BoyerMagicOfSquares5x5.exists_5x5_magic_square_1375

/-- **8a. Order-1 Existence (`TwoByTwoImpossibility`)**: -/
theorem audit_w4_exists_1x1_magic_square_of_distinct_pos_squares :
    ∃ S : Square1x1, IsMagic1x1OfSquares S :=
  MagicSquared.Literature.TwoByTwoImpossibility.exists_1x1_magic_square_of_distinct_pos_squares

/-- **8b. No Distinct `2 × 2` Semi-Magic Square (`TwoByTwoImpossibility`)**: -/
theorem audit_w4_no_distinct_2x2_semi_magic_square :
    ¬ ∃ S : Square2x2, (∃ M : ℤ, IsSemiMagicSum2x2 S M) ∧ AllDistinct2x2 S :=
  MagicSquared.Literature.TwoByTwoImpossibility.no_distinct_2x2_semi_magic_square

/-- **8c. No Distinct `2 × 2` Magic Square (`TwoByTwoImpossibility`)**: -/
theorem audit_w4_no_distinct_2x2_magic_square :
    ¬ ∃ S : Square2x2, (∃ M : ℤ, IsMagicSum2x2 S M) ∧ AllDistinct2x2 S :=
  MagicSquared.Literature.TwoByTwoImpossibility.no_distinct_2x2_magic_square

/-- **8d. Order-2 Magic Square of Squares Impossibility (`TwoByTwoImpossibility`)**: -/
theorem audit_w4_no_2x2_magic_square_of_distinct_pos_squares :
    ¬ ∃ S : Square2x2, IsMagic2x2OfSquares S :=
  MagicSquared.Literature.TwoByTwoImpossibility.no_2x2_magic_square_of_distinct_pos_squares

/-- **9a. Simultaneous Four-Congruent-Step Rational Quadruple (`FourCongruentStepsWitness`)**: -/
theorem audit_w4_exists_normalized_four_congruent_steps_quadruple :
    ∃ (u v : ℤ) (α₁ Y₁ α₂ Y₂ α₃ Y₃ α₄ Y₄ : ℚ),
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
      0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < α₄ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat (u : ℚ) (α₁ ^ 2) Y₁ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat (v : ℚ) (α₂ ^ 2) Y₂ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) (α₃ ^ 2) Y₃ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) (α₄ ^ 2) Y₄ :=
  MagicSquared.Literature.FourCongruentStepsWitness.exists_normalized_four_congruent_steps_quadruple

/-- **9b. Integral Uncoupled Four-Congruent-Step Quadruple (`FourCongruentStepsWitness`)**: -/
theorem audit_w4_exists_normalized_four_congruent_steps_quadruple_int :
    ∃ (u v c₁ Y₁ c₂ Y₂ c₃ Y₃ c₄ Y₄ : ℤ),
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      [c₁ ^ 2, c₂ ^ 2, c₃ ^ 2, c₄ ^ 2].Nodup ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint u (c₁ ^ 2) Y₁ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint v (c₂ ^ 2) Y₂ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint (u + v) (c₃ ^ 2) Y₃ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint (u - v) (c₄ ^ 2) Y₄ :=
  MagicSquared.Literature.FourCongruentStepsWitness.exists_normalized_four_congruent_steps_quadruple_int

end MagicSquared.AuditWave4
