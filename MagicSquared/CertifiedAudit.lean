import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Certificates.CheckerSoundness
import MagicSquared.Certificates.BoundedImpossibility
import MagicSquared.Certificates.BoundedImpossibility150k

/-!
# End-to-End Kernel Audit of Certified Computational Bounds (`MagicSquared.CertifiedAudit`)

This module performs an explicit, zero-tactic Lean 4 kernel audit over the project's
computational certificate pipeline (`CheckerSoundness`, `Shard01`..`Shard30`,
`BoundedImpossibility`, and `BoundedImpossibility150k`):

1. **Definitional Integrity (`rfl` checks)**: verifies that `IsMagicSquareOfSquares`,
   `IsMagicSum`, `AllDistinct`, `AllPositiveSquares`, `IsPosSquare`, `IsSquareInt`,
   `RootSquare3x3.toSquare`, `RootSquare3x3.AllPos`, `RootSquare3x3.IsPrimitive`,
   `pythagoreanAreas`, and `checkCenterCandidate` expand definitionally (`rfl`) to their
   exact unweakened specifications.
2. **Checker Soundness & Lifting Type Checks**: verifies by direct kernel term-mode assignment
   (`:= <theorem>`) that `checkCenterCandidate_sound`, `not_magic_primitive_of_check_false`,
   and `center_gt_of_check_range_false` prove their exact mathematical statements.
3. **Contiguous 30-Shard Coverage Checks (`[1, 150000]`)**: verifies each 5,000-integer shard
   `shard_01_no_candidate`..`shard_30_no_candidate` with zero boundary gaps.
4. **Certified Frontier Theorem Checks (`50,000` and `150,000`)**: verifies
   `no_magic_square_center_root_le_50000`, `no_magic_square_center_root_le_150000`,
   `center_entry_gt_22500000000`, and `magic_sum_gt_67500000000` directly against both the
   canonical predicates (`IsMagicSquareOfSquares`, `IsMagicSum`) and their fully unfolded
   raw-primitive integer equations.
-/

namespace MagicSquared.CertifiedAudit

/-! ## 1. Definitional Integrity Checks (`rfl`) -/

theorem audit_cert_def_toList (S : Square3x3) :
    S.toList = [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22] := rfl

theorem audit_cert_def_IsMagicSum (S : Square3x3) (M : ℤ) :
    IsMagicSum S M = (
      S.a00 + S.a01 + S.a02 = M ∧
      S.a10 + S.a11 + S.a12 = M ∧
      S.a20 + S.a21 + S.a22 = M ∧
      S.a00 + S.a10 + S.a20 = M ∧
      S.a01 + S.a11 + S.a21 = M ∧
      S.a02 + S.a12 + S.a22 = M ∧
      S.a00 + S.a11 + S.a22 = M ∧
      S.a02 + S.a11 + S.a20 = M) := rfl

theorem audit_cert_def_AllDistinct (S : Square3x3) :
    AllDistinct S = S.toList.Nodup := rfl

theorem audit_cert_def_IsSquareInt (n : ℤ) :
    IsSquareInt n = (∃ r : ℤ, n = r ^ 2) := rfl

theorem audit_cert_def_IsPosSquare (n : ℤ) :
    IsPosSquare n = (0 < n ∧ ∃ r : ℤ, n = r ^ 2) := rfl

theorem audit_cert_def_AllPositiveSquares (S : Square3x3) :
    AllPositiveSquares S = (∀ x ∈ S.toList, IsPosSquare x) := rfl

theorem audit_cert_def_IsMagicSquareOfSquares (S : Square3x3) :
    IsMagicSquareOfSquares S = ((∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S) :=
  rfl

/-- Complete raw-primitive definitional unfolding of `IsMagicSquareOfSquares`. -/
theorem audit_cert_def_IsMagicSquareOfSquares_raw (S : Square3x3) :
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

theorem audit_cert_def_RootSquare3x3_toSquare (R : RootSquare3x3) :
    R.toSquare = {
      a00 := (R.r00 : ℤ) ^ 2, a01 := (R.r01 : ℤ) ^ 2, a02 := (R.r02 : ℤ) ^ 2,
      a10 := (R.r10 : ℤ) ^ 2, a11 := (R.r11 : ℤ) ^ 2, a12 := (R.r12 : ℤ) ^ 2,
      a20 := (R.r20 : ℤ) ^ 2, a21 := (R.r21 : ℤ) ^ 2, a22 := (R.r22 : ℤ) ^ 2 } := rfl

theorem audit_cert_def_RootSquare3x3_AllPos (R : RootSquare3x3) :
    R.AllPos = (
      0 < R.r00 ∧ 0 < R.r01 ∧ 0 < R.r02 ∧
      0 < R.r10 ∧ 0 < R.r11 ∧ 0 < R.r12 ∧
      0 < R.r20 ∧ 0 < R.r21 ∧ 0 < R.r22) := rfl

theorem audit_cert_def_RootSquare3x3_IsPrimitive (R : RootSquare3x3) :
    R.IsPrimitive = (
      ∀ p : ℕ, Nat.Prime p → ¬ (
        p ∣ R.r00 ∧ p ∣ R.r01 ∧ p ∣ R.r02 ∧
        p ∣ R.r10 ∧ p ∣ R.r11 ∧ p ∣ R.r12 ∧
        p ∣ R.r20 ∧ p ∣ R.r21 ∧ p ∣ R.r22)) := rfl

theorem audit_cert_def_pythagoreanAreas (c : ℕ) :
    MagicSquared.Certificates.pythagoreanAreas c =
      MagicSquared.Certificates.collectAreasLoop (c * c) 1 (c - 1) [] (2 * c) := rfl

theorem audit_cert_def_checkCenterCandidate (c : ℕ) :
    MagicSquared.Certificates.checkCenterCandidate c = (
      if c % 4 != 1 || c % 3 == 0 || c % 7 == 0 || c % 11 == 0 || c % 19 == 0 || c % 23 == 0 then
        false
      else
        let areas := MagicSquared.Certificates.pythagoreanAreas c
        areas.any fun a1 =>
          areas.any fun a2 =>
            decide (a2 < a1) && areas.contains (a1 + a2) && areas.contains (a1 - a2)) := rfl

/-! ## 2. Unconditional Checker Soundness & Lifting Audits (`CheckerSoundness`) -/

/-- **Checker Soundness**: every primitive positive `3 × 3` magic square of distinct positive
squares satisfies `checkCenterCandidate R.r11 = true`. -/
theorem audit_checkCenterCandidate_sound :
    ∀ (R : RootSquare3x3),
      R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      MagicSquared.Certificates.checkCenterCandidate R.r11 = true :=
  MagicSquared.Certificates.checkCenterCandidate_sound

/-- **Contrapositive Checker Soundness**: `checkCenterCandidate R.r11 = false` rules out any
primitive positive magic square of distinct positive squares with center root `R.r11`. -/
theorem audit_not_magic_primitive_of_check_false :
    ∀ (R : RootSquare3x3),
      MagicSquared.Certificates.checkCenterCandidate R.r11 = false →
      R.AllPos → R.IsPrimitive →
      ¬ IsMagicSquareOfSquares R.toSquare :=
  MagicSquared.Certificates.not_magic_primitive_of_check_false

/-- **Scaled Lifting Principle**: bounded primitive refutation `[1, B]` lifts unconditionally to
every primitive or non-primitive `S : Square3x3` satisfying `IsMagicSquareOfSquares S`. -/
theorem audit_center_gt_of_check_range_false :
    ∀ (B : ℕ),
      (∀ k : ℕ, 1 ≤ k → k ≤ B → MagicSquared.Certificates.checkCenterCandidate k = false) →
      ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), S.a11 = (c : ℤ) ^ 2 → B < c :=
  MagicSquared.Certificates.center_gt_of_check_range_false

/-! ## 3. Contiguous 30-Shard Coverage Audits (`1 ≤ c ≤ 150,000`) -/

theorem audit_shard_01 : ∀ c : ℕ, 1 ≤ c → c ≤ 5000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_01_no_candidate
theorem audit_shard_02 : ∀ c : ℕ, 5001 ≤ c → c ≤ 10000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_02_no_candidate
theorem audit_shard_03 : ∀ c : ℕ, 10001 ≤ c → c ≤ 15000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_03_no_candidate
theorem audit_shard_04 : ∀ c : ℕ, 15001 ≤ c → c ≤ 20000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_04_no_candidate
theorem audit_shard_05 : ∀ c : ℕ, 20001 ≤ c → c ≤ 25000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_05_no_candidate
theorem audit_shard_06 : ∀ c : ℕ, 25001 ≤ c → c ≤ 30000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_06_no_candidate
theorem audit_shard_07 : ∀ c : ℕ, 30001 ≤ c → c ≤ 35000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_07_no_candidate
theorem audit_shard_08 : ∀ c : ℕ, 35001 ≤ c → c ≤ 40000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_08_no_candidate
theorem audit_shard_09 : ∀ c : ℕ, 40001 ≤ c → c ≤ 45000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_09_no_candidate
theorem audit_shard_10 : ∀ c : ℕ, 45001 ≤ c → c ≤ 50000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_10_no_candidate
theorem audit_shard_11 : ∀ c : ℕ, 50001 ≤ c → c ≤ 55000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_11_no_candidate
theorem audit_shard_12 : ∀ c : ℕ, 55001 ≤ c → c ≤ 60000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_12_no_candidate
theorem audit_shard_13 : ∀ c : ℕ, 60001 ≤ c → c ≤ 65000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_13_no_candidate
theorem audit_shard_14 : ∀ c : ℕ, 65001 ≤ c → c ≤ 70000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_14_no_candidate
theorem audit_shard_15 : ∀ c : ℕ, 70001 ≤ c → c ≤ 75000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_15_no_candidate
theorem audit_shard_16 : ∀ c : ℕ, 75001 ≤ c → c ≤ 80000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_16_no_candidate
theorem audit_shard_17 : ∀ c : ℕ, 80001 ≤ c → c ≤ 85000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_17_no_candidate
theorem audit_shard_18 : ∀ c : ℕ, 85001 ≤ c → c ≤ 90000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_18_no_candidate
theorem audit_shard_19 : ∀ c : ℕ, 90001 ≤ c → c ≤ 95000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_19_no_candidate
theorem audit_shard_20 : ∀ c : ℕ, 95001 ≤ c → c ≤ 100000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_20_no_candidate
theorem audit_shard_21 : ∀ c : ℕ, 100001 ≤ c → c ≤ 105000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_21_no_candidate
theorem audit_shard_22 : ∀ c : ℕ, 105001 ≤ c → c ≤ 110000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_22_no_candidate
theorem audit_shard_23 : ∀ c : ℕ, 110001 ≤ c → c ≤ 115000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_23_no_candidate
theorem audit_shard_24 : ∀ c : ℕ, 115001 ≤ c → c ≤ 120000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_24_no_candidate
theorem audit_shard_25 : ∀ c : ℕ, 120001 ≤ c → c ≤ 125000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_25_no_candidate
theorem audit_shard_26 : ∀ c : ℕ, 125001 ≤ c → c ≤ 130000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_26_no_candidate
theorem audit_shard_27 : ∀ c : ℕ, 130001 ≤ c → c ≤ 135000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_27_no_candidate
theorem audit_shard_28 : ∀ c : ℕ, 135001 ≤ c → c ≤ 140000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_28_no_candidate
theorem audit_shard_29 : ∀ c : ℕ, 140001 ≤ c → c ≤ 145000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_29_no_candidate
theorem audit_shard_30 : ∀ c : ℕ, 145001 ≤ c → c ≤ 150000 → MagicSquared.Certificates.checkCenterCandidate c = false := MagicSquared.Certificates.shard_30_no_candidate

/-! ## 4. Wave-3 Certified Impossibility Audits (`BoundedImpossibility`, `c > 50,000`) -/

theorem audit_no_candidate_le_50000 :
    ∀ (c : ℕ), 1 ≤ c → c ≤ 50000 → MagicSquared.Certificates.checkCenterCandidate c = false :=
  MagicSquared.Certificates.no_candidate_le_50000

theorem audit_no_primitive_magic_center_le_50000 :
    ∀ (R : RootSquare3x3),
      R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      50000 < R.r11 :=
  MagicSquared.Certificates.no_primitive_magic_center_le_50000

theorem audit_no_magic_square_center_root_le_50000 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), S.a11 = (c : ℤ) ^ 2 → 50000 < c :=
  MagicSquared.Certificates.no_magic_square_center_root_le_50000

theorem audit_center_entry_gt_2500000000 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S → 2500000000 < S.a11 :=
  MagicSquared.Certificates.center_entry_gt_2500000000

theorem audit_magic_sum_gt_7500000000 :
    ∀ (S : Square3x3) (M : ℤ), IsMagicSquareOfSquares S → IsMagicSum S M → 7500000000 < M :=
  MagicSquared.Certificates.magic_sum_gt_7500000000

/-! ## 5. Wave-4 Certified Impossibility Audits (`BoundedImpossibility150k`, `c > 150,000`) -/

theorem audit_no_candidate_le_150000 :
    ∀ (c : ℕ), 1 ≤ c → c ≤ 150000 → MagicSquared.Certificates.checkCenterCandidate c = false :=
  MagicSquared.Certificates.no_candidate_le_150000

theorem audit_no_candidate_le_150000_of_le :
    ∀ (c : ℕ), c ≤ 150000 → MagicSquared.Certificates.checkCenterCandidate c = false :=
  MagicSquared.Certificates.no_candidate_le_150000_of_le

theorem audit_no_primitive_magic_center_le_150000 :
    ∀ (R : RootSquare3x3),
      R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      150000 < R.r11 :=
  MagicSquared.Certificates.no_primitive_magic_center_le_150000

/-- **Unconditional Certified Center Root Bound (`150,000 < c`)**:
Every `3 × 3` magic square of 9 distinct positive squares with center `(c : ℤ) ^ 2` satisfies
`150000 < c`. -/
theorem audit_no_magic_square_center_root_le_150000 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S →
      ∀ (c : ℕ), S.a11 = (c : ℤ) ^ 2 → 150000 < c :=
  MagicSquared.Certificates.no_magic_square_center_root_le_150000

/-- **Unconditional Certified Center Entry Bound (`22,500,000,000 < S.a11`)**:
Every `3 × 3` magic square of 9 distinct positive squares has center entry strictly greater than
`22,500,000,000`. -/
theorem audit_center_entry_gt_22500000000 :
    ∀ (S : Square3x3), IsMagicSquareOfSquares S → 22500000000 < S.a11 :=
  MagicSquared.Certificates.center_entry_gt_22500000000

/-- **Unconditional Certified Magic Sum Bound (`67,500,000,000 < M`)**:
Every `3 × 3` magic square of 9 distinct positive squares with magic sum `M` satisfies
`67,500,000,000 < M`. -/
theorem audit_magic_sum_gt_67500000000 :
    ∀ (S : Square3x3) (M : ℤ), IsMagicSquareOfSquares S → IsMagicSum S M → 67500000000 < M :=
  MagicSquared.Certificates.magic_sum_gt_67500000000

theorem audit_not_exists_magic_square_center_le_22500000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 22500000000 :=
  MagicSquared.Certificates.not_exists_magic_square_center_le_22500000000

theorem audit_not_exists_magic_square_sum_le_67500000000 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ, IsMagicSquareOfSquares S ∧ IsMagicSum S M ∧ M ≤ 67500000000 :=
  MagicSquared.Certificates.not_exists_magic_square_sum_le_67500000000

/-! ## 6. Raw-Unfolded Primitive Audits (Zero Named-Predicate Indirection) -/

/-- Direct kernel definitional match of `no_magic_square_center_root_le_150000` against the fully
unfolded raw-primitive `Square3x3` equations. -/
theorem audit_raw_no_magic_square_center_root_le_150000 :
    ∀ (S : Square3x3),
      ((∃ M : ℤ,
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
          0 < x ∧ ∃ r : ℤ, x = r ^ 2)) →
      ∀ (c : ℕ), S.a11 = (c : ℤ) ^ 2 → 150000 < c :=
  MagicSquared.Certificates.no_magic_square_center_root_le_150000

/-- Direct kernel definitional match of `center_entry_gt_22500000000` against the fully unfolded
raw-primitive `Square3x3` equations. -/
theorem audit_raw_center_entry_gt_22500000000 :
    ∀ (S : Square3x3),
      ((∃ M : ℤ,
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
          0 < x ∧ ∃ r : ℤ, x = r ^ 2)) →
      22500000000 < S.a11 :=
  MagicSquared.Certificates.center_entry_gt_22500000000

/-- Direct kernel definitional match of `magic_sum_gt_67500000000` against the fully unfolded
raw-primitive `Square3x3` equations for both `IsMagicSquareOfSquares` and `IsMagicSum`. -/
theorem audit_raw_magic_sum_gt_67500000000 :
    ∀ (S : Square3x3) (M : ℤ),
      ((∃ M₀ : ℤ,
          S.a00 + S.a01 + S.a02 = M₀ ∧
          S.a10 + S.a11 + S.a12 = M₀ ∧
          S.a20 + S.a21 + S.a22 = M₀ ∧
          S.a00 + S.a10 + S.a20 = M₀ ∧
          S.a01 + S.a11 + S.a21 = M₀ ∧
          S.a02 + S.a12 + S.a22 = M₀ ∧
          S.a00 + S.a11 + S.a22 = M₀ ∧
          S.a02 + S.a11 + S.a20 = M₀) ∧
        [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
        (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
          0 < x ∧ ∃ r : ℤ, x = r ^ 2)) →
      (S.a00 + S.a01 + S.a02 = M ∧
        S.a10 + S.a11 + S.a12 = M ∧
        S.a20 + S.a21 + S.a22 = M ∧
        S.a00 + S.a10 + S.a20 = M ∧
        S.a01 + S.a11 + S.a21 = M ∧
        S.a02 + S.a12 + S.a22 = M ∧
        S.a00 + S.a11 + S.a22 = M ∧
        S.a02 + S.a11 + S.a20 = M) →
      67500000000 < M :=
  MagicSquared.Certificates.magic_sum_gt_67500000000

end MagicSquared.CertifiedAudit
