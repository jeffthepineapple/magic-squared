import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Mod25
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Descent.StepSumAndDifferenceBounds
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algebraic Octic & Degree-16 SOS Envelope Bounds (`5124 < c` Zero-Sieve, `8404 < c` Pure-Kernel)

This module synthesizes the polynomial sum-of-squares envelope, local ramification/residue jumps at
`5, 13, 17, 29, 37, 41, 53, 61`, and Gaussian prime-power / semiprime center impossibilities into
two complementary pure-kernel results (standard axioms `{propext, Classical.choice, Quot.sound}`):

1. **Degree-16 Sum-of-Squares Envelope (`108 * D² < C⁸ = c¹⁶`)**:
   `(u + v)⁸ - 108 * (u * v * (u + v) * (u - v))² = (u + v)² (u² - 4 u v + v²)² (u² + 14 u v + v²) ≥ 0`
   on `0 < v < u`, sharpening `(4 * D)² < c¹⁶` by a factor of `108 / 16 = 6.75`.
2. **Bidirectional Valuation Jumps (`fullStepDivisor`)**:
   - `¬ (5 ∣ c) ⇒ 625 ∣ P` (`×25` upgrade via `Mod25.lucas_mod25_of_not_five_dvd_C`),
   - `13 ∣ c ⇒ 169 ∣ P` (`×13`) and `17 ∣ c ⇒ 289 ∣ P` (`×17`) via `prime_sq_dvd_step_prod_of_dvd_center_root`,
   - `¬ (p ∣ c) ⇒ p ∣ P` for every `p ∈ {29, 37, 41, 53, 61}`.
3. **Zero-Sieve Pure Algebraic Bounds (`5124 < c`, `5000 < c`, `26,265,625 ≤ S.a11`)**:
   Without evaluating a single Pythagorean pair, every primitive center `c ≤ 8404` satisfies
   `5 ∣ c`, `¬ (13 ∣ c)`, `¬ (17 ∣ c)` (eliminating `5185 = 5·17·61` and `8125 = 5⁴·13` purely
   algebraically) and belongs to `[5125, 5365, 5945, 6625, 6845, 7585, 7625, 7685]`. In particular,
   zero integers `≤ 5124` survive.
4. **8-Survivor `O(√c)` Euclid-Pythagorean Discharge (`8404 < c`, `70,644,025 ≤ S.a11`)**:
   A sound `O(√c)` Euclid divisor scanner `euclidDivScan` discharges the 8 algebraic survivors in
   pure kernel `decide`, lifting universally via `exists_primitive_divisor_of_magic` to `8404 < c`.
-/

namespace MagicSquared.Synthesis.AlgebraicOcticEnvelopeBound

open MagicSquared.Core.CenterParityAndSign
open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Descent.StepSumAndDifferenceBounds
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility

/-! ## 1. Octic (`4 * D < c⁸`) & Sharpened Degree-16 SOS (`108 * D² < c¹⁶`) Envelopes -/

theorem step_sum_pow_eight_sub_108_step_prod_sq (u v : ℤ) :
    (u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by
  ring

theorem one_hundred_eight_mul_step_prod_sq_le_step_sum_pow_eight {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8 := by
  have hid := step_sum_pow_eight_sub_108_step_prod_sq u v
  have h1 : 0 ≤ (u + v) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ u ^ 2 + 14 * u * v + v ^ 2 := by positivity
  have hrhs : 0 ≤ (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) :=
    mul_nonneg (mul_nonneg h1 h2) h3
  linarith

private theorem pow_eight_lt_pow_eight_of_nonneg_of_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 8 < b ^ 8 := by
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  have h4 : (a ^ 2) ^ 2 < (b ^ 2) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have h8 : ((a ^ 2) ^ 2) ^ 2 < ((b ^ 2) ^ 2) ^ 2 := by nlinarith [sq_nonneg (a ^ 2), sq_nonneg (b ^ 2)]
  linarith [show ((a ^ 2) ^ 2) ^ 2 = a ^ 8 by ring, show ((b ^ 2) ^ 2) ^ 2 = b ^ 8 by ring]

theorem one_hundred_eight_mul_dvd_sq_lt_center_pow_eight (C u v D : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hD_pos : 0 < D) (hD_dvd : D ∣ u * v * (u + v) * (u - v)) :
    108 * D ^ 2 < C ^ 8 := by
  have hP_pos : 0 < u * v * (u + v) * (u - v) := normalized_step_prod_pos hv hvu
  obtain ⟨k, hk⟩ := hD_dvd
  have hk_pos : 1 ≤ k := by
    by_contra hle
    have hk0 : k ≤ 0 := by omega
    have hnp : D * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD_pos.le hk0
    linarith
  have hD_le_P : D ≤ u * v * (u + v) * (u - v) := by rw [hk]; nlinarith
  have hsq_le : D ^ 2 ≤ (u * v * (u + v) * (u - v)) ^ 2 := by nlinarith
  have hsos := one_hundred_eight_mul_step_prod_sq_le_step_sum_pow_eight
    (le_of_lt (lt_trans hv hvu)) (le_of_lt hv)
  have hpow8 : (u + v) ^ 8 < C ^ 8 :=
    pow_eight_lt_pow_eight_of_nonneg_of_lt (by omega) (step_sum_lt_center C u v h)
  linarith

/-! ## 2. Conditional Local Valuation Jumps (`5`, `13`, `17`, and `{29, 37, 41, 53, 61}`) -/

private theorem nat_prime_dvd_of_int_dvd_sq {p r : ℕ} (hp : Nat.Prime p)
    (h : (p : ℤ) ∣ (r : ℤ) ^ 2) : p ∣ r :=
  hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h))

private theorem int_prime_not_dvd_sq_of_not_dvd {p r : ℕ} (hp : Nat.Prime p)
    (h : ¬ (p ∣ r)) : ¬ ((p : ℤ) ∣ (r : ℤ) ^ 2) :=
  fun hd => h (nat_prime_dvd_of_int_dvd_sq hp hd)

theorem prime_sq_dvd_step_prod_of_dvd_center_root {p : ℕ} (hp : Nat.Prime p)
    (R : RootSquare3x3) (C u v : ℤ)
    (hluc : R.toSquare = lucasSquare C u v)
    (hcp : p ∣ R.r11) (hPp : (p : ℤ) ∣ u * v * (u + v) * (u - v)) :
    (p : ℤ) ^ 2 ∣ u * v * (u + v) * (u - v) := by
  have e11 : (R.r11 : ℤ) ^ 2 = C := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a11 hluc
  have hCp2 : (p : ℤ) ^ 2 ∣ C := by
    rw [← e11]
    exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hcp) 2
  have hCp : (p : ℤ) ∣ C := dvd_trans ⟨(p : ℤ), sq (p : ℤ)⟩ hCp2
  have hprimeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hstep_lift : ∀ (r : ℕ) (d : ℤ), (r : ℤ) ^ 2 = C - d → (p : ℤ) ∣ d → (p : ℤ) ^ 2 ∣ d := by
    intro r d hrd hdp
    have hrp : p ∣ r := nat_prime_dvd_of_int_dvd_sq hp (hrd ▸ dvd_sub hCp hdp)
    have hrp2 : (p : ℤ) ^ 2 ∣ C - d := by
      rw [← hrd]
      exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hrp) 2
    have hsub := dvd_sub hCp2 hrp2
    rwa [show C - (C - d) = d by ring] at hsub
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a00 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a02 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = C - (u + v) := by
    have h := congrArg Square3x3.a21 hluc
    dsimp [RootSquare3x3.toSquare, lucasSquare] at h; linarith
  have e12 : (R.r12 : ℤ) ^ 2 = C - (u - v) := by
    have h := congrArg Square3x3.a12 hluc
    dsimp [RootSquare3x3.toSquare, lucasSquare] at h; linarith
  rcases hprimeZ.dvd_or_dvd hPp with h123 | hd4
  · rcases hprimeZ.dvd_or_dvd h123 with h12 | hd3
    · rcases hprimeZ.dvd_or_dvd h12 with hd1 | hd2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hstep_lift R.r00 u e00 hd1) v) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hstep_lift R.r02 v e02 hd2) u) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hstep_lift R.r21 (u + v) e21 hd3) (u * v)) _
  · exact dvd_mul_of_dvd_right (hstep_lift R.r12 (u - v) e12 hd4) _

theorem five_pow_four_dvd_step_prod_of_not_dvd_center_root (R : RootSquare3x3) (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hluc : R.toSquare = lucasSquare C u v)
    (hc5 : ¬ (5 ∣ R.r11)) :
    (625 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hp5 : Nat.Prime 5 := by decide
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := fun x hx => (hmagL.2.2 x hx).2
  have e11 : (R.r11 : ℤ) ^ 2 = C := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a11 hluc
  have hC5 : ¬ ((5 : ℤ) ∣ C) := e11 ▸ int_prime_not_dvd_sq_of_not_dvd hp5 hc5
  obtain ⟨⟨au, rfl⟩, ⟨av, rfl⟩, _, _⟩ := MagicSquared.Modular.Mod25.lucas_mod25_of_not_five_dvd_C hsq hC5
  exact ⟨au * av * (au + av) * (au - av), by ring⟩

def coreStepDivisor : ℤ := 1968200008913166336

def condS5 (c : ℕ) : ℤ :=
  (if 29 ∣ c then 1 else 29) *
  (if 37 ∣ c then 1 else 37) *
  (if 41 ∣ c then 1 else 41) *
  (if 53 ∣ c then 1 else 53) *
  (if 61 ∣ c then 1 else 61)

def fullStepDivisor (c : ℕ) : ℤ :=
  coreStepDivisor *
    (if 5 ∣ c then 25 else 625) *
    (if 13 ∣ c then 169 else 13) *
    (if 17 ∣ c then 289 else 17) *
    condS5 c

private theorem mul_dvd_of_bezout_bounds {a b A B P x y : ℤ}
    (haA : a ∣ A) (hbB : b ∣ B) (hbez : x * A + y * B = 1)
    (ha : a ∣ P) (hb : b ∣ P) : a * b ∣ P := by
  obtain ⟨u, rfl⟩ := haA
  obtain ⟨v, rfl⟩ := hbB
  obtain ⟨qa, hqa⟩ := ha
  obtain ⟨qb, hqb⟩ := hb
  refine ⟨x * u * qb + y * v * qa, ?_⟩
  have h1 : x * u * (a * P) = x * u * (a * (b * qb)) := by rw [hqb]
  have h2 : y * v * (b * P) = y * v * (b * (a * qa)) := by rw [hqa]
  calc P = (x * (a * u) + y * (b * v)) * P := by rw [hbez, one_mul]
    _ = x * u * (a * P) + y * v * (b * P) := by ring
    _ = x * u * (a * (b * qb)) + y * v * (b * (a * qa)) := congrArg₂ (· + ·) h1 h2
    _ = a * b * (x * u * qb + y * v * qa) := by ring

private theorem mul_dvd_mul_eq {a b A B C : ℤ}
    (ha : a ∣ A) (hb : b ∣ B) (hC : A * B = C) : a * b ∣ C :=
  hC ▸ mul_dvd_mul ha hb

theorem fullStepDivisor_pos (c : ℕ) : 0 < fullStepDivisor c := by
  unfold fullStepDivisor coreStepDivisor condS5
  have h5 : (0 : ℤ) < if 5 ∣ c then 25 else 625 := by split_ifs <;> norm_num
  have h13 : (0 : ℤ) < if 13 ∣ c then 169 else 13 := by split_ifs <;> norm_num
  have h17 : (0 : ℤ) < if 17 ∣ c then 289 else 17 := by split_ifs <;> norm_num
  have h29 : (0 : ℤ) < if 29 ∣ c then 1 else 29 := by split_ifs <;> norm_num
  have h37 : (0 : ℤ) < if 37 ∣ c then 1 else 37 := by split_ifs <;> norm_num
  have h41 : (0 : ℤ) < if 41 ∣ c then 1 else 41 := by split_ifs <;> norm_num
  have h53 : (0 : ℤ) < if 53 ∣ c then 1 else 53 := by split_ifs <;> norm_num
  have h61 : (0 : ℤ) < if 61 ∣ c then 1 else 61 := by split_ifs <;> norm_num
  positivity

theorem fullStepDivisor_dvd_primitive_step_prod (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hluc : R.toSquare = lucasSquare C u v) :
    fullStepDivisor R.r11 ∣ u * v * (u + v) * (u - v) := by
  set P := u * v * (u + v) * (u - v)
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hall := hmagL.2.2
  have e11 : (R.r11 : ℤ) ^ 2 = C := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a11 hluc
  have hmaster : (10874305049245244006400 : ℤ) ∣ P :=
    master_step_prod_divisor R C u v hpos hprim hmag hluc
  have hcore : coreStepDivisor ∣ P := dvd_trans ⟨5525, by norm_num [coreStepDivisor]⟩ hmaster
  have hP13 : (13 : ℤ) ∣ P := dvd_trans ⟨836485003788095692800, by norm_num⟩ hmaster
  have hP17 : (17 : ℤ) ∣ P := dvd_trans ⟨639665002896779059200, by norm_num⟩ hmaster
  have h5 : (if 5 ∣ R.r11 then (25 : ℤ) else 625) ∣ P := by
    split_ifs with hc5
    · exact dvd_trans ⟨434972201969809760256, by norm_num⟩ hmaster
    · exact five_pow_four_dvd_step_prod_of_not_dvd_center_root R C u v hmag hluc hc5
  have h13 : (if 13 ∣ R.r11 then (169 : ℤ) else 13) ∣ P := by
    split_ifs with hc13
    · simpa using prime_sq_dvd_step_prod_of_dvd_center_root (by decide : Nat.Prime 13) R C u v hluc hc13 hP13
    · exact hP13
  have h17 : (if 17 ∣ R.r11 then (289 : ℤ) else 17) ∣ P := by
    split_ifs with hc17
    · simpa using prime_sq_dvd_step_prod_of_dvd_center_root (by decide : Nat.Prime 17) R C u v hluc hc17 hP17
    · exact hP17
  have h29 : (if 29 ∣ R.r11 then (1 : ℤ) else 29) ∣ P := by
    split_ifs with hc29
    · exact one_dvd _
    · have hC29 : ¬ ((29 : ℤ) ∣ C) := e11 ▸ int_prime_not_dvd_sq_of_not_dvd (by decide) hc29
      rcases (MagicSquared.Modular.Mod29.lucas_dvd_29_of_allPositiveSquares C u v hall).resolve_left hC29 with hu | hv
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) _) _
  have h37 : (if 37 ∣ R.r11 then (1 : ℤ) else 37) ∣ P := by
    split_ifs with hc37
    · exact one_dvd _
    · have hC37 : ¬ ((37 : ℤ) ∣ C) := e11 ▸ int_prime_not_dvd_sq_of_not_dvd (by decide) hc37
      exact MagicSquared.Modular.Mod37.lucas_dvd_37_step_prod_of_not_dvd_center C u v hall hC37
  have h41 : (if 41 ∣ R.r11 then (1 : ℤ) else 41) ∣ P := by
    split_ifs with hc41
    · exact one_dvd _
    · have hC41 : ¬ ((41 : ℤ) ∣ C) := e11 ▸ int_prime_not_dvd_sq_of_not_dvd (by decide) hc41
      rcases MagicSquared.Modular.Mod41.lucas_mod41_step_dvd_of_not_dvd_center C u v hall hC41 with d1 | d2 | d3 | d4
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d1 v) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d2 u) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d3 (u * v)) _
      · exact dvd_mul_of_dvd_right d4 _
  have h53 : (if 53 ∣ R.r11 then (1 : ℤ) else 53) ∣ P := by
    split_ifs with hc53
    · exact one_dvd _
    · have hC53 : ¬ ((53 : ℤ) ∣ C) := e11 ▸ int_prime_not_dvd_sq_of_not_dvd (by decide) hc53
      exact MagicSquared.Modular.Mod53.lucas_dvd_53_step_prod_of_not_dvd_center C u v hall hC53
  have h61 : (if 61 ∣ R.r11 then (1 : ℤ) else 61) ∣ P := by
    split_ifs with hc61
    · exact one_dvd _
    · have hC61 : ¬ ((61 : ℤ) ∣ C) := e11 ▸ int_prime_not_dvd_sq_of_not_dvd (by decide) hc61
      exact MagicSquared.Modular.Mod61.lucas_dvd_61_step_prod_of_not_dvd_center C u v hall hC61
  have b0 : coreStepDivisor ∣ (1968200008913166336 : ℤ) := dvd_refl _
  have b5 : (if 5 ∣ R.r11 then (25 : ℤ) else 625) ∣ 625 := by split_ifs <;> [exact ⟨25, by norm_num⟩; exact dvd_refl _]
  have b13 : (if 13 ∣ R.r11 then (169 : ℤ) else 13) ∣ 169 := by split_ifs <;> [exact dvd_refl _; exact ⟨13, by norm_num⟩]
  have b17 : (if 17 ∣ R.r11 then (289 : ℤ) else 17) ∣ 289 := by split_ifs <;> [exact dvd_refl _; exact ⟨17, by norm_num⟩]
  have b29 : (if 29 ∣ R.r11 then (1 : ℤ) else 29) ∣ 29 := by split_ifs <;> [exact ⟨29, by norm_num⟩; exact dvd_refl _]
  have b37 : (if 37 ∣ R.r11 then (1 : ℤ) else 37) ∣ 37 := by split_ifs <;> [exact ⟨37, by norm_num⟩; exact dvd_refl _]
  have b41 : (if 41 ∣ R.r11 then (1 : ℤ) else 41) ∣ 41 := by split_ifs <;> [exact ⟨41, by norm_num⟩; exact dvd_refl _]
  have b53 : (if 53 ∣ R.r11 then (1 : ℤ) else 53) ∣ 53 := by split_ifs <;> [exact ⟨53, by norm_num⟩; exact dvd_refl _]
  have b61 : (if 61 ∣ R.r11 then (1 : ℤ) else 61) ∣ 61 := by split_ifs <;> [exact ⟨61, by norm_num⟩; exact dvd_refl _]
  have c1 := mul_dvd_mul_eq b29 b37 (C := 1073) (by norm_num)
  have d1 := mul_dvd_of_bezout_bounds b29 b37 (x := -14) (y := 11) (by norm_num) h29 h37
  have c2 := mul_dvd_mul_eq c1 b41 (C := 43993) (by norm_num)
  have d2 := mul_dvd_of_bezout_bounds c1 b41 (x := 6) (y := -157) (by norm_num) d1 h41
  have c3 := mul_dvd_mul_eq c2 b53 (C := 2331629) (by norm_num)
  have d3 := mul_dvd_of_bezout_bounds c2 b53 (x := 18) (y := -14941) (by norm_num) d2 h53
  have c4 : condS5 R.r11 ∣ (142229369 : ℤ) := mul_dvd_mul_eq c3 b61 (by norm_num)
  have hcond : condS5 R.r11 ∣ P :=
    mul_dvd_of_bezout_bounds c3 b61 (x := -7) (y := 267564) (by norm_num) d3 h61
  have u1 := mul_dvd_mul_eq b0 b5 (C := 1230125005570728960000) (by norm_num [coreStepDivisor])
  have m1 := mul_dvd_of_bezout_bounds b0 b5 (x := -109) (y := 343254081554456209) (by norm_num) hcore h5
  have u2 := mul_dvd_mul_eq u1 b13 (C := 207891125941453194240000) (by norm_num)
  have m2 := mul_dvd_of_bezout_bounds u1 b13 (x := -49) (y := 356663463153643307929) (by norm_num) m1 h13
  have u3 := mul_dvd_mul_eq u2 b17 (C := 60080535397079973135360000) (by norm_num)
  have m3 := mul_dvd_of_bezout_bounds u2 b17 (x := 33) (y := -23738433065979084463391) (by norm_num) m2 h17
  exact mul_dvd_of_bezout_bounds u3 c4
    (x := -29189721) (y := 12330323041589171576150729) (by norm_num) m3 hcond

theorem primitive_octic_and_sos_envelope (R₀ : RootSquare3x3)
    (hpos₀ : R₀.AllPos) (hprim₀ : R₀.IsPrimitive) (hmag₀ : IsMagicSquareOfSquares R₀.toSquare) :
    4 * fullStepDivisor R₀.r11 < (R₀.r11 : ℤ) ^ 8 ∧
    108 * (fullStepDivisor R₀.r11) ^ 2 < (R₀.r11 : ℤ) ^ 16 := by
  obtain ⟨R, u, v, hpos, hprim, hmag, hr11, hv, hvu, _, _, hluc_and⟩ :=
    exists_primitive_normalized_rootSquare R₀ hpos₀ hprim₀ hmag₀
  have hluc := hluc_and.1
  have hdvd := fullStepDivisor_dvd_primitive_step_prod R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  have hDpos := fullStepDivisor_pos R.r11
  have hmagL : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc ▸ hmag
  have hoctic := (four_mul_dvd_step_prod_lt_center_root_pow_eight
    ((R.r11 : ℤ) ^ 2) u v (fullStepDivisor R.r11) R.r11 hmagL hv hvu rfl hDpos hdvd).2.2
  have hsos_raw := one_hundred_eight_mul_dvd_sq_lt_center_pow_eight
    ((R.r11 : ℤ) ^ 2) u v (fullStepDivisor R.r11) hmagL hv hvu hDpos hdvd
  have hpow16 : (((R.r11 : ℤ) ^ 2) ^ 8) = (R.r11 : ℤ) ^ 16 := by ring
  rw [hpow16] at hsos_raw
  rw [hr11] at hoctic hsos_raw
  exact ⟨hoctic, hsos_raw⟩

/-! ## 3. Pure-Algebraic Classification `c ≤ 8404` & Zero-Sieve Bound `5124 < c` (`5000 < c`) -/

private theorem split_prime_cases {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    p = 5 ∨ p = 13 ∨ p = 17 ∨ p = 29 ∨ p = 37 ∨ p = 41 ∨ p = 53 ∨ p = 61 ∨ 73 ≤ p := by
  by_cases h73 : 73 ≤ p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h73)))))))
  · have h2 := hp.two_le
    have hmod :
        p = 5 ∨ p = 9 ∨ p = 13 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 29 ∨ p = 33 ∨ p = 37 ∨
        p = 41 ∨ p = 45 ∨ p = 49 ∨ p = 53 ∨ p = 57 ∨ p = 61 ∨ p = 65 ∨ p = 69 := by omega
    revert hp
    rcases hmod with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem not_prime_of_factor {d n : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n)
    (hp : Nat.Prime n) : False := by
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private theorem split_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) : 5 ≤ p := by
  have h2 := hp.two_le; omega

private theorem sos_contra {c B : ℕ} {D₀ : ℤ}
    (hD₀ : 0 < D₀) (hleD : D₀ ≤ fullStepDivisor c)
    (hsos : 108 * (fullStepDivisor c) ^ 2 < (c : ℤ) ^ 16)
    (hcB : c ≤ B) (hnum : (B : ℤ) ^ 16 ≤ 108 * D₀ ^ 2) : False := by
  have hcZ : (c : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hcB
  have hpow : (c : ℤ) ^ 16 ≤ (B : ℤ) ^ 16 := pow_le_pow_left₀ (Nat.cast_nonneg c) hcZ 16
  have hsq : D₀ ^ 2 ≤ (fullStepDivisor c) ^ 2 := by nlinarith
  linarith

private theorem s5_dichotomy (c : ℕ) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1073 ≤ p * q ∧
      Nat.Coprime 65 (p * q) ∧ Nat.Coprime 85 (p * q) ∧ p * q ∣ c) ∨
    condS5 c = 142229369 ∨
    (29 ∣ c ∧ condS5 c = 4904461) ∨
    (37 ∣ c ∧ condS5 c = 3844037) ∨
    (41 ∣ c ∧ condS5 c = 3469009) ∨
    (53 ∣ c ∧ condS5 c = 2683573) ∨
    (61 ∣ c ∧ condS5 c = 2331629) := by
  have pair_hit : ∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → Nat.Coprime p q →
      1073 ≤ p * q → Nat.Coprime 65 (p * q) → Nat.Coprime 85 (p * q) → p ∣ c → q ∣ c →
      ∃ p' q' : ℕ, Nat.Prime p' ∧ Nat.Prime q' ∧ 1073 ≤ p' * q' ∧
        Nat.Coprime 65 (p' * q') ∧ Nat.Coprime 85 (p' * q') ∧ p' * q' ∣ c :=
    fun hp hq hcop hge hc65 hc85 hdp hdq =>
      ⟨_, _, hp, hq, hge, hc65, hc85, hcop.mul_dvd_of_dvd_of_dvd hdp hdq⟩
  by_cases d29 : 29 ∣ c
  · by_cases d37 : 37 ∣ c
    · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d29 d37)
    · by_cases d41 : 41 ∣ c
      · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d29 d41)
      · by_cases d53 : 53 ∣ c
        · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d29 d53)
        · by_cases d61 : 61 ∣ c
          · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d29 d61)
          · exact Or.inr (Or.inr (Or.inl ⟨d29, by unfold condS5; rw [if_pos d29, if_neg d37, if_neg d41, if_neg d53, if_neg d61]; norm_num⟩))
  · by_cases d37 : 37 ∣ c
    · by_cases d41 : 41 ∣ c
      · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d37 d41)
      · by_cases d53 : 53 ∣ c
        · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d37 d53)
        · by_cases d61 : 61 ∣ c
          · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d37 d61)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d37, by unfold condS5; rw [if_neg d29, if_pos d37, if_neg d41, if_neg d53, if_neg d61]; norm_num⟩)))
    · by_cases d41 : 41 ∣ c
      · by_cases d53 : 53 ∣ c
        · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d41 d53)
        · by_cases d61 : 61 ∣ c
          · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d41 d61)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d41, by unfold condS5; rw [if_neg d29, if_neg d37, if_pos d41, if_neg d53, if_neg d61]; norm_num⟩))))
      · by_cases d53 : 53 ∣ c
        · by_cases d61 : 61 ∣ c
          · exact Or.inl (pair_hit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d53 d61)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d53, by unfold condS5; rw [if_neg d29, if_neg d37, if_neg d41, if_pos d53, if_neg d61]; norm_num⟩)))))
        · by_cases d61 : 61 ∣ c
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d61, by unfold condS5; rw [if_neg d29, if_neg d37, if_neg d41, if_neg d53, if_pos d61]; norm_num⟩)))))
          · exact Or.inr (Or.inl (by unfold condS5; rw [if_neg d29, if_neg d37, if_neg d41, if_neg d53, if_neg d61]; norm_num))

/-- Helper lower bound on `fullStepDivisor c` from individual factor bounds. -/
private theorem fullStepDivisor_ge (c : ℕ) (f5 f13 f17 fc : ℤ)
    (hf5 : 0 ≤ f5) (hf13 : 0 ≤ f13) (hf17 : 0 ≤ f17) (hfc : 0 ≤ fc)
    (b5 : f5 ≤ if 5 ∣ c then 25 else 625)
    (b13 : f13 ≤ if 13 ∣ c then 169 else 13)
    (b17 : f17 ≤ if 17 ∣ c then 289 else 17)
    (bc : fc ≤ condS5 c) :
    coreStepDivisor * f5 * f13 * f17 * fc ≤ fullStepDivisor c := by
  unfold fullStepDivisor
  have h0 : (0 : ℤ) ≤ coreStepDivisor := by unfold coreStepDivisor; norm_num
  have m1 : coreStepDivisor * f5 ≤ coreStepDivisor * (if 5 ∣ c then 25 else 625) :=
    mul_le_mul_of_nonneg_left b5 h0
  have m2 : coreStepDivisor * f5 * f13 ≤
      coreStepDivisor * (if 5 ∣ c then 25 else 625) * (if 13 ∣ c then 169 else 13) :=
    mul_le_mul m1 b13 hf13 (mul_nonneg h0 (le_trans hf5 b5))
  have m3 : coreStepDivisor * f5 * f13 * f17 ≤
      coreStepDivisor * (if 5 ∣ c then 25 else 625) *
        (if 13 ∣ c then 169 else 13) * (if 17 ∣ c then 289 else 17) :=
    mul_le_mul m2 b17 hf17 (mul_nonneg (mul_nonneg h0 (le_trans hf5 b5)) (le_trans hf13 b13))
  exact mul_le_mul m3 bc hfc
    (mul_nonneg (mul_nonneg (mul_nonneg h0 (le_trans hf5 b5)) (le_trans hf13 b13)) (le_trans hf17 b17))

private theorem exists_minFac_factor {n : ℕ} (hne1 : n ≠ 1) (hpos : 1 ≤ n) :
    ∃ p m : ℕ, Nat.Prime p ∧ 1 ≤ m ∧ n = p * m ∧ (∀ q : ℕ, Nat.Prime q → q ∣ n → p ≤ q) := by
  refine ⟨n.minFac, n / n.minFac, Nat.minFac_prime hne1, ?_,
    (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm, ?_⟩
  · exact Nat.div_pos (Nat.minFac_le hpos) (Nat.minFac_pos n)
  · intro q hq hqd; exact Nat.minFac_le_of_dvd hq.two_le hqd

private theorem five_dvd_of_le_8404 {c : ℕ} (hc_pos : 1 ≤ c)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ c → p % 4 = 1)
    (hnot_pp : ∀ p k : ℕ, Nat.Prime p → c ≠ p ^ k)
    (hnot_semi : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → c ≠ p * q)
    (hsos : 108 * (fullStepDivisor c) ^ 2 < (c : ℤ) ^ 16)
    (hle : c ≤ 8404) : 5 ∣ c := by
  by_contra hn5
  have hc_ne1 : c ≠ 1 := fun h1 => hnot_pp 2 0 Nat.prime_two (by omega)
  obtain ⟨p₁, m₁, hp₁, hm₁_pos, hm₁, hp₁_min⟩ := exists_minFac_factor hc_ne1 hc_pos
  have hp₁_mod : p₁ % 4 = 1 := hall p₁ hp₁ ⟨m₁, hm₁⟩
  have hm₁_ne1 : m₁ ≠ 1 := fun h1 => hnot_pp p₁ 1 hp₁ (by rw [hm₁, h1, mul_one, pow_one])
  obtain ⟨p₂, m₂, hp₂, hm₂_pos, hm₂, hp₂_min⟩ := exists_minFac_factor hm₁_ne1 hm₁_pos
  have hp₂_dvd_c : p₂ ∣ c := ⟨p₁ * m₂, by rw [hm₁, hm₂]; ring⟩
  have hp₁_le_p₂ : p₁ ≤ p₂ := hp₁_min p₂ hp₂ hp₂_dvd_c
  have hm₂_ne1 : m₂ ≠ 1 := fun h1 => hnot_semi p₁ p₂ hp₁ hp₂ (by rw [hm₁, hm₂, h1, mul_one])
  obtain ⟨p₃, m₃, hp₃, hm₃_pos, hm₃, _⟩ := exists_minFac_factor hm₂_ne1 hm₂_pos
  have hp₃_dvd_m₁ : p₃ ∣ m₁ := ⟨p₂ * m₃, by rw [hm₂, hm₃]; ring⟩
  have hp₂_le_p₃ : p₂ ≤ p₃ := hp₂_min p₃ hp₃ hp₃_dvd_m₁
  have hc_eq : c = p₁ * (p₂ * (p₃ * m₃)) := by rw [hm₁, hm₂, hm₃]
  have hcond_or : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1073 ≤ p * q ∧ p * q ∣ c) ∨
      2331629 ≤ condS5 c := by
    rcases s5_dichotomy c with ⟨p, q, hp, hq, hge, _, _, hd⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl ⟨p, q, hp, hq, hge, hd⟩
    all_goals exact Or.inr (by omega)
  rcases hcond_or with ⟨p, q, hp, hq, hpq_ge, hpq_dvd⟩ | hcond
  · obtain ⟨k, hk⟩ := hpq_dvd
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos ⟨p * q, by rw [hk, mul_comm]⟩ hc_pos
    have hk_ne1 : k ≠ 1 := fun h1 => hnot_semi p q hp hq (by rw [hk, h1, mul_one])
    have hr : Nat.Prime k.minFac := Nat.minFac_prime hk_ne1
    have hr_dvd_c : k.minFac ∣ c := dvd_trans (Nat.minFac_dvd k) ⟨p * q, by rw [hk, mul_comm]⟩
    have hr_ge13 : 13 ≤ k.minFac := by
      rcases split_prime_cases hr (hall _ hr hr_dvd_c) with h5 | _ | _ | _ | _ | _ | _ | _ | _
      · exact absurd (h5 ▸ hr_dvd_c) hn5
      all_goals omega
    have hk_ge13 : 13 ≤ k := le_trans hr_ge13 (Nat.minFac_le hk_pos)
    have hmul : 1073 * 13 ≤ (p * q) * k := Nat.mul_le_mul hpq_ge hk_ge13
    rw [← hk] at hmul
    omega
  · by_cases h13 : 13 ∣ c
    · have hD := fullStepDivisor_ge c 625 169 17 2331629
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [if_neg hn5]) (by rw [if_pos h13]) (by split_ifs <;> norm_num) hcond
      exact sos_contra (by unfold coreStepDivisor; norm_num) hD hsos hle
        (by unfold coreStepDivisor; norm_num)
    · by_cases h17 : 17 ∣ c
      · have hD := fullStepDivisor_ge c 625 13 289 2331629
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [if_neg hn5]) (by rw [if_neg h13]) (by rw [if_pos h17]) hcond
        exact sos_contra (by unfold coreStepDivisor; norm_num) hD hsos hle
          (by unfold coreStepDivisor; norm_num)
      · have hp₁_ge29 : 29 ≤ p₁ := by
          rcases split_prime_cases hp₁ hp₁_mod with e | e | e | _ | _ | _ | _ | _ | _
          · exact absurd (e ▸ ⟨m₁, hm₁⟩) hn5
          · exact absurd (e ▸ ⟨m₁, hm₁⟩) h13
          · exact absurd (e ▸ ⟨m₁, hm₁⟩) h17
          all_goals omega
        have hp₂_ge29 : 29 ≤ p₂ := le_trans hp₁_ge29 hp₁_le_p₂
        have hp₃_ge29 : 29 ≤ p₃ := le_trans hp₂_ge29 hp₂_le_p₃
        have h1 : 29 * 1 ≤ p₃ * m₃ := Nat.mul_le_mul hp₃_ge29 hm₃_pos
        have h2 : 29 * 29 ≤ p₂ * (p₃ * m₃) := Nat.mul_le_mul hp₂_ge29 h1
        have h3 : 29 * (29 * 29) ≤ p₁ * (p₂ * (p₃ * m₃)) := Nat.mul_le_mul hp₁_ge29 h2
        rw [← hc_eq] at h3
        omega

private theorem not_thirteen_dvd_of_le_8404 {c : ℕ} (hc_pos : 1 ≤ c) (h5_dvd : 5 ∣ c)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ c → p % 4 = 1)
    (hsos : 108 * (fullStepDivisor c) ^ 2 < (c : ℤ) ^ 16)
    (hle : c ≤ 8404) : ¬ (13 ∣ c) := by
  intro h13
  have h65 : 65 ∣ c := (by decide : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd h5_dvd h13
  have kill_one : ∀ {p : ℕ}, p ≤ 61 → 29 ≤ p → Nat.Coprime 65 p → p ∣ c → 2331629 ≤ condS5 c → False := by
    intro p hp61 hp29 hcop hp_dvd hcond
    have hD := fullStepDivisor_ge c 25 169 17 2331629
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [if_pos h5_dvd]) (by rw [if_pos h13]) (by split_ifs <;> norm_num) hcond
    have hc_gt : 6559 < c := by
      by_contra hle'
      exact sos_contra (B := 6559) (by unfold coreStepDivisor; norm_num) hD hsos (by omega)
        (by unfold coreStepDivisor; norm_num)
    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h65 hp_dvd
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos ⟨65 * p, by rw [hk, mul_comm]⟩ hc_pos
    rcases eq_or_ne k 1 with rfl | hkne1
    · have hmul : 65 * p ≤ 65 * 61 := Nat.mul_le_mul_left 65 hp61
      rw [mul_one] at hk; omega
    · have hr : Nat.Prime k.minFac := Nat.minFac_prime hkne1
      have hr_dvd_c : k.minFac ∣ c := dvd_trans (Nat.minFac_dvd k) ⟨65 * p, by rw [hk, mul_comm]⟩
      have hk_ge5 : 5 ≤ k := le_trans (split_prime_ge_five hr (hall _ hr hr_dvd_c)) (Nat.minFac_le hk_pos)
      have h1 : 65 * 29 ≤ 65 * p := Nat.mul_le_mul_left 65 hp29
      have h2 : (65 * 29) * 5 ≤ (65 * p) * k := Nat.mul_le_mul h1 hk_ge5
      rw [← hk] at h2
      omega
  rcases s5_dichotomy c with ⟨p, q, _, _, hpq_ge, hcop65, _, hpq_dvd⟩ | h0 | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩
  · have hle_c := Nat.le_of_dvd hc_pos (hcop65.mul_dvd_of_dvd_of_dvd h65 hpq_dvd)
    have : 65 * 1073 ≤ 65 * (p * q) := Nat.mul_le_mul_left 65 hpq_ge
    omega
  · have hD := fullStepDivisor_ge c 25 169 17 142229369
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [if_pos h5_dvd]) (by rw [if_pos h13]) (by split_ifs <;> norm_num) (by omega : (142229369 : ℤ) ≤ condS5 c)
    exact sos_contra (by unfold coreStepDivisor; norm_num) hD hsos hle
      (by unfold coreStepDivisor; norm_num)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)

private theorem not_seventeen_dvd_of_le_8404 {c : ℕ} (hc_pos : 1 ≤ c)
    (h5_dvd : 5 ∣ c) (hn13 : ¬ (13 ∣ c))
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ c → p % 4 = 1)
    (hsos : 108 * (fullStepDivisor c) ^ 2 < (c : ℤ) ^ 16)
    (hle : c ≤ 8404) : ¬ (17 ∣ c) := by
  intro h17
  have h85 : 85 ∣ c := (by decide : Nat.Coprime 5 17).mul_dvd_of_dvd_of_dvd h5_dvd h17
  have kill_one : ∀ {p : ℕ}, p ≤ 61 → 29 ≤ p → Nat.Coprime 85 p → p ∣ c → 2331629 ≤ condS5 c → False := by
    intro p hp61 hp29 hcop hp_dvd hcond
    have hD := fullStepDivisor_ge c 25 13 289 2331629
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [if_pos h5_dvd]) (by rw [if_neg hn13]) (by rw [if_pos h17]) hcond
    have hc_gt : 6782 < c := by
      by_contra hle'
      exact sos_contra (B := 6782) (by unfold coreStepDivisor; norm_num) hD hsos (by omega)
        (by unfold coreStepDivisor; norm_num)
    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h85 hp_dvd
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos ⟨85 * p, by rw [hk, mul_comm]⟩ hc_pos
    rcases eq_or_ne k 1 with rfl | hkne1
    · have hmul : 85 * p ≤ 85 * 61 := Nat.mul_le_mul_left 85 hp61
      rw [mul_one] at hk; omega
    · have hr : Nat.Prime k.minFac := Nat.minFac_prime hkne1
      have hr_dvd_c : k.minFac ∣ c := dvd_trans (Nat.minFac_dvd k) ⟨85 * p, by rw [hk, mul_comm]⟩
      have hk_ge5 : 5 ≤ k := le_trans (split_prime_ge_five hr (hall _ hr hr_dvd_c)) (Nat.minFac_le hk_pos)
      have h1 : 85 * 29 ≤ 85 * p := Nat.mul_le_mul_left 85 hp29
      have h2 : (85 * 29) * 5 ≤ (85 * p) * k := Nat.mul_le_mul h1 hk_ge5
      rw [← hk] at h2
      omega
  rcases s5_dichotomy c with ⟨p, q, _, _, hpq_ge, _, hcop85, hpq_dvd⟩ | h0 | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩
  · have hle_c := Nat.le_of_dvd hc_pos (hcop85.mul_dvd_of_dvd_of_dvd h85 hpq_dvd)
    have : 85 * 1073 ≤ 85 * (p * q) := Nat.mul_le_mul_left 85 hpq_ge
    omega
  · have hD := fullStepDivisor_ge c 25 13 289 142229369
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [if_pos h5_dvd]) (by rw [if_neg hn13]) (by rw [if_pos h17]) (by omega : (142229369 : ℤ) ≤ condS5 c)
    exact sos_contra (by unfold coreStepDivisor; norm_num) hD hsos hle
      (by unfold coreStepDivisor; norm_num)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)
  · exact kill_one (by decide) (by decide) (by decide) d (by omega)

/-- The exact 8 integers `≤ 8404` surviving all pure-algebraic Gaussian, modular, and SOS bounds. -/
def eightAlgebraicSurvivors : List ℕ :=
  [5125, 5365, 5945, 6625, 6845, 7585, 7625, 7685]

/-- **Pure-Algebraic Classification up to `8404` (Zero Pythagorean Sieving).**
Every primitive `3 × 3` magic square of squares `R` with `R.r11 ≤ 8404` has center root `R.r11` in
`[5125, 5365, 5945, 6625, 6845, 7585, 7625, 7685]`. -/
theorem primitive_center_le_8404_mem_eight (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hle : R.r11 ≤ 8404) :
    R.r11 ∈ eightAlgebraicSurvivors := by
  set c := R.r11
  have hc_pos : 1 ≤ c := hpos.2.2.2.2.1
  have hall : ∀ p : ℕ, Nat.Prime p → p ∣ c → p % 4 = 1 :=
    (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hnot_pp : ∀ p k : ℕ, Nat.Prime p → c ≠ p ^ k := by
    intro p k hp heq
    apply no_magic_square_prime_power_center p k hp R.toSquare hmag
    change (c : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2; rw [heq]
  have hnot_semi : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → c ≠ p * q := by
    intro p q hp hq heq
    apply no_magic_square_semiprime_center p q hp hq R.toSquare hmag
    change (c : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2; rw [heq]
  have hsos : 108 * (fullStepDivisor c) ^ 2 < (c : ℤ) ^ 16 :=
    (primitive_octic_and_sos_envelope R hpos hprim hmag).2
  have h5_dvd : 5 ∣ c := five_dvd_of_le_8404 hc_pos hall hnot_pp hnot_semi hsos hle
  have hn13 : ¬ (13 ∣ c) := not_thirteen_dvd_of_le_8404 hc_pos h5_dvd hall hsos hle
  have hn17 : ¬ (17 ∣ c) := not_seventeen_dvd_of_le_8404 hc_pos h5_dvd hn13 hall hsos hle
  have hc_ne1 : c ≠ 1 := fun h1 => hnot_pp 2 0 Nat.prime_two (by omega)
  obtain ⟨p₁, m₁, hp₁, hm₁_pos, hm₁, hp₁_min⟩ := exists_minFac_factor hc_ne1 hc_pos
  have hp₁_mod : p₁ % 4 = 1 := hall p₁ hp₁ ⟨m₁, hm₁⟩
  have hm₁_ne1 : m₁ ≠ 1 := fun h1 => hnot_pp p₁ 1 hp₁ (by rw [hm₁, h1, mul_one, pow_one])
  obtain ⟨p₂, m₂, hp₂, hm₂_pos, hm₂, hp₂_min⟩ := exists_minFac_factor hm₁_ne1 hm₁_pos
  have hp₂_dvd_c : p₂ ∣ c := ⟨p₁ * m₂, by rw [hm₁, hm₂]; ring⟩
  have hm₂_ne1 : m₂ ≠ 1 := fun h1 => hnot_semi p₁ p₂ hp₁ hp₂ (by rw [hm₁, hm₂, h1, mul_one])
  obtain ⟨p₃, m₃, hp₃, hm₃_pos, hm₃, hp₃_min⟩ := exists_minFac_factor hm₂_ne1 hm₂_pos
  have hp₃_dvd_m₁ : p₃ ∣ m₁ := ⟨p₂ * m₃, by rw [hm₂, hm₃]; ring⟩
  have hp₃_dvd_c : p₃ ∣ c := ⟨p₁ * (p₂ * m₃), by rw [hm₁, hm₂, hm₃]; ring⟩
  have hp₃_mod : p₃ % 4 = 1 := hall p₃ hp₃ hp₃_dvd_c
  have hp₂_le_p₃ : p₂ ≤ p₃ := hp₂_min p₃ hp₃ hp₃_dvd_m₁
  have hc_eq : c = p₁ * (p₂ * (p₃ * m₃)) := by rw [hm₁, hm₂, hm₃]
  have prime_of_dvd_c : ∀ {r : ℕ}, Nat.Prime r → r ∣ c →
      r = 5 ∨ r = 29 ∨ r = 37 ∨ r = 41 ∨ r = 53 ∨ r = 61 ∨ 73 ≤ r := by
    intro r hr hrd
    rcases split_prime_cases hr (hall r hr hrd) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h73
    · exact Or.inl rfl
    · exact absurd hrd hn13
    · exact absurd hrd hn17
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h73)))))
  have hp₁_eq5 : p₁ = 5 := by
    have hle5 : p₁ ≤ 5 := hp₁_min 5 (by decide) h5_dvd
    have hge5 := split_prime_ge_five hp₁ hp₁_mod
    omega
  have kill_concrete : ∀ {k : ℕ}, c = k → (k : ℤ) ^ 16 ≤ 108 * (fullStepDivisor k) ^ 2 → False := by
    intro k hk hnum
    exact sos_contra (fullStepDivisor_pos c) (le_refl _) hsos (by omega) (hk ▸ hnum)
  have hp₂_or : p₂ = 5 ∨ 29 ≤ p₂ := by
    rcases prime_of_dvd_c hp₂ hp₂_dvd_c with h5 | _ | _ | _ | _ | _ | _
    · exact Or.inl h5
    all_goals exact Or.inr (by omega)
  rcases hp₂_or with hp₂5 | hp₂_ge29
  · by_cases hm₃1 : m₃ = 1
    · rcases prime_of_dvd_c hp₃ hp₃_dvd_c with hp₃5 | hp₃29 | hp₃37 | hp₃41 | hp₃53 | hp₃61 | hp₃73
      · exact absurd (by rw [hc_eq, hp₁_eq5, hp₂5, hp₃5, hm₃1]; norm_num : c = 5 ^ 3) (hnot_pp 5 3 (by decide))
      · exact (kill_concrete (k := 725) (by rw [hc_eq, hp₁_eq5, hp₂5, hp₃29, hm₃1])
          (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
      · exact (kill_concrete (k := 925) (by rw [hc_eq, hp₁_eq5, hp₂5, hp₃37, hm₃1])
          (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
      · exact (kill_concrete (k := 1025) (by rw [hc_eq, hp₁_eq5, hp₂5, hp₃41, hm₃1])
          (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
      · exact (kill_concrete (k := 1325) (by rw [hc_eq, hp₁_eq5, hp₂5, hp₃53, hm₃1])
          (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
      · exact (kill_concrete (k := 1525) (by rw [hc_eq, hp₁_eq5, hp₂5, hp₃61, hm₃1])
          (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
      · have hc25 : c = 25 * p₃ := by rw [hc_eq, hp₁_eq5, hp₂5, hm₃1]; ring
        have not_dvd_25p₃ : ∀ {q : ℕ}, Nat.Prime q → q ≠ 5 → q < 73 → ¬ (q ∣ c) := by
          intro q hq hq5 hq73 hqd
          rw [hc25] at hqd
          rcases hq.dvd_mul.mp hqd with hq25 | hqp₃
          · exact hq5 (((by decide : Nat.Prime 5).eq_one_or_self_of_dvd q
              (hq.dvd_of_dvd_pow (show q ∣ 5 ^ 2 from hq25))).resolve_left hq.ne_one)
          · have := (hp₃.eq_one_or_self_of_dvd q hqp₃).resolve_left hq.ne_one; omega
        have hcond0 : condS5 c = 142229369 := by
          unfold condS5
          rw [if_neg (not_dvd_25p₃ (by decide) (by decide) (by decide)),
              if_neg (not_dvd_25p₃ (by decide) (by decide) (by decide)),
              if_neg (not_dvd_25p₃ (by decide) (by decide) (by decide)),
              if_neg (not_dvd_25p₃ (by decide) (by decide) (by decide)),
              if_neg (not_dvd_25p₃ (by decide) (by decide) (by decide))]
          norm_num
        have hD0 := fullStepDivisor_ge c 25 13 17 142229369
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [if_pos h5_dvd]) (by rw [if_neg hn13]) (by rw [if_neg hn17])
          (by omega : (142229369 : ℤ) ≤ condS5 c)
        have hc_gt7957 : 7957 < c := by
          by_contra hle'
          exact sos_contra (B := 7957) (by unfold coreStepDivisor; norm_num) hD0 hsos (by omega)
            (by unfold coreStepDivisor; norm_num)
        have hp₃_range : p₃ = 321 ∨ p₃ = 325 ∨ p₃ = 329 ∨ p₃ = 333 := by omega
        exfalso
        rcases hp₃_range with rfl | rfl | rfl | rfl
        · exact not_prime_of_factor (d := 3) (by decide) (by decide) ⟨107, rfl⟩ hp₃
        · exact not_prime_of_factor (d := 5) (by decide) (by decide) ⟨65, rfl⟩ hp₃
        · exact not_prime_of_factor (d := 7) (by decide) (by decide) ⟨47, rfl⟩ hp₃
        · exact not_prime_of_factor (d := 3) (by decide) (by decide) ⟨111, rfl⟩ hp₃
    · obtain ⟨p₄, m₄, hp₄, hm₄_pos, hm₄, hp₄_min⟩ := exists_minFac_factor hm₃1 hm₃_pos
      have hp₄_dvd_m₂ : p₄ ∣ m₂ := ⟨p₃ * m₄, by rw [hm₃, hm₄]; ring⟩
      have hp₄_dvd_c : p₄ ∣ c := dvd_trans hp₄_dvd_m₂ ⟨p₁ * p₂, by rw [hm₁, hm₂]; ring⟩
      have hp₃_le_p₄ : p₃ ≤ p₄ := hp₃_min p₄ hp₄ hp₄_dvd_m₂
      have hp₃_eq5 : p₃ = 5 := by
        rcases prime_of_dvd_c hp₃ hp₃_dvd_c with h5 | _ | _ | _ | _ | _ | _
        · exact h5
        all_goals
          exfalso
          have hp₃29 : 29 ≤ p₃ := by omega
          have hp₄29 : 29 ≤ p₄ := le_trans hp₃29 hp₃_le_p₄
          have h1 : 29 * 1 ≤ p₄ * m₄ := Nat.mul_le_mul hp₄29 hm₄_pos
          rw [← hm₄] at h1
          have h2 : 29 * 29 ≤ p₃ * m₃ := Nat.mul_le_mul hp₃29 h1
          have hc25 : c = 25 * (p₃ * m₃) := by rw [hc_eq, hp₁_eq5, hp₂5]; ring
          omega
      have hc125 : c = 125 * (p₄ * m₄) := by rw [hc_eq, hp₁_eq5, hp₂5, hp₃_eq5, hm₄]; ring
      have hp₄m₄_le67 : p₄ * m₄ ≤ 67 := by omega
      by_cases hm₄1 : m₄ = 1
      · rcases prime_of_dvd_c hp₄ hp₄_dvd_c with hp₄5 | hp₄29 | hp₄37 | hp₄41 | hp₄53 | hp₄61 | hp₄73
        · exact absurd (by rw [hc125, hp₄5, hm₄1]; norm_num : c = 5 ^ 4) (hnot_pp 5 4 (by decide))
        · exact (kill_concrete (k := 3625) (by rw [hc125, hp₄29, hm₄1])
            (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
        · exact (kill_concrete (k := 4625) (by rw [hc125, hp₄37, hm₄1])
            (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
        · rw [show c = 5125 by rw [hc125, hp₄41, hm₄1]]; decide
        · rw [show c = 6625 by rw [hc125, hp₄53, hm₄1]]; decide
        · rw [show c = 7625 by rw [hc125, hp₄61, hm₄1]]; decide
        · rw [hm₄1, mul_one] at hp₄m₄_le67; omega
      · exfalso
        obtain ⟨p₅, m₅, hp₅, hm₅_pos, hm₅, _⟩ := exists_minFac_factor hm₄1 hm₄_pos
        have hp₅_dvd_m₃ : p₅ ∣ m₃ := ⟨p₄ * m₅, by rw [hm₄, hm₅]; ring⟩
        have hp₅_dvd_c : p₅ ∣ c := dvd_trans hp₅_dvd_m₃ ⟨25 * p₃, by rw [hc_eq, hp₁_eq5, hp₂5]; ring⟩
        have hp₅_eq5 : p₅ = 5 := by
          rcases prime_of_dvd_c hp₅ hp₅_dvd_c with h5 | _ | _ | _ | _ | _ | _
          · exact h5
          all_goals
            have hp₅29 : 29 ≤ p₅ := by omega
            have hp₄5 : 5 ≤ p₄ := split_prime_ge_five hp₄ (hall _ hp₄ hp₄_dvd_c)
            have h1 : 29 * 1 ≤ p₅ * m₅ := Nat.mul_le_mul hp₅29 hm₅_pos
            rw [← hm₅] at h1
            have h2 : 5 * 29 ≤ p₄ * m₄ := Nat.mul_le_mul hp₄5 h1
            omega
        have hp₄_eq5 : p₄ = 5 := by
          have := split_prime_ge_five hp₄ (hall _ hp₄ hp₄_dvd_c)
          have := hp₄_min p₅ hp₅ hp₅_dvd_m₃
          omega
        have hm₅_cases : m₅ = 1 ∨ m₅ = 2 := by
          rw [hp₄_eq5, hm₅, hp₅_eq5] at hp₄m₄_le67; omega
        rcases hm₅_cases with rfl | rfl
        · exact hnot_pp 5 5 (by decide) (by rw [hc125, hp₄_eq5, hm₅, hp₅_eq5]; norm_num)
        · have h2mod := hall 2 Nat.prime_two ⟨125 * p₄ * p₅, by rw [hc125, hm₅]; ring⟩
          omega
  · have hp₃_ge29 : 29 ≤ p₃ := le_trans hp₂_ge29 hp₂_le_p₃
    have hm₃_eq1 : m₃ = 1 := by
      by_contra hm₃_ne1
      have hr : Nat.Prime m₃.minFac := Nat.minFac_prime hm₃_ne1
      have hr_dvd_c : m₃.minFac ∣ c := dvd_trans (Nat.minFac_dvd m₃) ⟨p₁ * p₂ * p₃, by rw [hc_eq]; ring⟩
      have hm₃_ge5 : 5 ≤ m₃ := le_trans (split_prime_ge_five hr (hall _ hr hr_dvd_c)) (Nat.minFac_le hm₃_pos)
      have h1 : 29 * 5 ≤ p₃ * m₃ := Nat.mul_le_mul hp₃_ge29 hm₃_ge5
      have h2 : 29 * (29 * 5) ≤ p₂ * (p₃ * m₃) := Nat.mul_le_mul hp₂_ge29 h1
      rw [hc_eq, hp₁_eq5] at hle; omega
    have hc_5p₂p₃ : c = 5 * (p₂ * p₃) := by rw [hc_eq, hp₁_eq5, hm₃_eq1]; ring
    rcases prime_of_dvd_c hp₃ hp₃_dvd_c with hp₃5 | hp₃29 | hp₃37 | hp₃41 | hp₃53 | hp₃61 | hp₃73
    · omega
    · have hp₂_eq29 : p₂ = 29 := by omega
      exact (kill_concrete (k := 4205) (by rw [hc_5p₂p₃, hp₂_eq29, hp₃29])
        (by unfold fullStepDivisor coreStepDivisor condS5; norm_num)).elim
    · rcases prime_of_dvd_c hp₂ hp₂_dvd_c with _ | rfl | rfl | _ | _ | _ | _
      · omega
      · rw [show c = 5365 by rw [hc_5p₂p₃, hp₃37]]; decide
      · rw [show c = 6845 by rw [hc_5p₂p₃, hp₃37]]; decide
      all_goals omega
    · rcases prime_of_dvd_c hp₂ hp₂_dvd_c with _ | rfl | rfl | rfl | _ | _ | _
      · omega
      · rw [show c = 5945 by rw [hc_5p₂p₃, hp₃41]]; decide
      · rw [show c = 7585 by rw [hc_5p₂p₃, hp₃41]]; decide
      all_goals omega
    · rcases prime_of_dvd_c hp₂ hp₂_dvd_c with _ | rfl | _ | _ | _ | _ | _
      · omega
      · rw [show c = 7685 by rw [hc_5p₂p₃, hp₃53]]; decide
      all_goals (rw [hc_5p₂p₃, hp₃53] at hle; omega)
    · rw [hc_5p₂p₃, hp₃61] at hle; omega
    · have hprod : 29 * 73 ≤ p₂ * p₃ := Nat.mul_le_mul hp₂_ge29 hp₃73
      omega

/-- General scaling lift: any universal lower bound `B < R.r11` on primitive `RootSquare3x3`
transfers to every (primitive or scaled) `IsMagicSquareOfSquares S` with `S.a11 = c²`. -/
private theorem lift_primitive_center_bound {B : ℕ}
    (hprim_bound : ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive →
      IsMagicSquareOfSquares R.toSquare → B < R.r11) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → B < c := by
  intro S hS c hc
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : B < R.r11 := hprim_bound R hpos hprim hmagic
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [ha11, hc] at hscale
  have hsq : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by push_cast; linarith
  have hsq_nat : (g * R.r11) ^ 2 = c ^ 2 := by exact_mod_cast hsq
  have hgc : g * R.r11 = c := by
    rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  have hle : R.r11 ≤ c := by rw [← hgc]; exact Nat.le_mul_of_pos_left R.r11 hg
  omega

/-- **Zero-Sieve Pure Algebraic Primitive Lower Bound (`5124 < R.r11`).**
Proved purely from Gaussian prime-power/semiprime impossibilities, local congruences, and the
`108 * D² < c¹⁶` SOS envelope, with zero Pythagorean pair evaluation. -/
theorem algebraic_no_primitive_magic_center_le_5124 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      5124 < R.r11 := by
  intro R hpos hprim hmag
  by_contra hle
  have hmem := primitive_center_le_8404_mem_eight R hpos hprim hmag (by omega)
  simp only [eightAlgebraicSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

/-- **Zero-Sieve Pure Algebraic Universal Center Root Bound (`5124 < c`, i.e. `5125 ≤ c`).** -/
theorem algebraic_no_magic_square_center_le_5124 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5124 < c :=
  lift_primitive_center_bound algebraic_no_primitive_magic_center_le_5124

/-- **Zero-Sieve Pure Algebraic Universal Center Root Bound (`5000 < c`).** -/
theorem algebraic_no_magic_square_center_le_5000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5000 < c := by
  intro S hS c hc
  have h := algebraic_no_magic_square_center_le_5124 S hS c hc
  omega

/-- Zero-sieve pure algebraic universal center root bound `4504 < c`. -/
theorem algebraic_no_magic_square_center_le_4504 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 4504 < c := by
  intro S hS c hc
  have h := algebraic_no_magic_square_center_le_5124 S hS c hc
  omega

/-- Zero-sieve pure algebraic universal center root bound `4224 < c`. -/
theorem algebraic_no_magic_square_center_le_4224 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 4224 < c := by
  intro S hS c hc
  have h := algebraic_no_magic_square_center_le_5124 S hS c hc
  omega

/-- **Zero-Sieve Pure Algebraic Center Entry Bound (`26,265,625 ≤ S.a11`, i.e. `5125² ≤ S.a11`).** -/
theorem algebraic_center_entry_ge_26265625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 26265625 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 5124 < R.r11 := algebraic_no_magic_square_center_le_5124 S hS R.r11 ha11
  have hc_int : (5125 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Zero-Sieve Pure Algebraic Center Entry Bound (`25,000,000 < S.a11`).** -/
theorem algebraic_center_entry_gt_25000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 25000000 < S.a11 := by
  intro S hS
  have h := algebraic_center_entry_ge_26265625 S hS
  linarith

/-- **Zero-Sieve Pure Algebraic Magic Sum Bound (`78,796,875 ≤ M`).** -/
theorem algebraic_magic_sum_ge_78796875 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 78796875 ≤ M := by
  intro S M hS hM
  have hcen : 26265625 ≤ S.a11 := algebraic_center_entry_ge_26265625 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- **Zero-Sieve Pure Algebraic Magic Sum Bound (`75,000,000 < M`).** -/
theorem algebraic_magic_sum_gt_75000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 75000000 < M := by
  intro S M hS hM
  have h := algebraic_magic_sum_ge_78796875 S M hS hM
  linarith

/-! ## 4. `O(√c)` Euclid-Pythagorean Discharge of the 8 Survivors & Pure-Kernel `8404 < c` -/

def sumTwoSqAreas (k d p q : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | fuel + 1 =>
    if p < q then
      if p * p + q * q == d then
        sumTwoSqAreas k d (p + 1) (q - 1) ((k * k * (2 * q * p * (q * q - p * p))) :: acc) fuel
      else if p * p + q * q < d then
        sumTwoSqAreas k d (p + 1) q acc fuel
      else
        sumTwoSqAreas k d p (q - 1) acc fuel
    else
      acc

def euclidDivScan (c B : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let i' := i + 1
    if c % i' == 0 then
      let q := c / i'
      let acc1 := sumTwoSqAreas i' q 1 B acc (2 * B + 1)
      let acc2 := sumTwoSqAreas q i' 1 B acc1 (2 * B + 1)
      euclidDivScan c B i acc2
    else
      euclidDivScan c B i acc

def fastCheckSumFree (c B : ℕ) : Bool :=
  decide (c ≤ B * B) &&
  let areas := euclidDivScan c B B []
  areas.all fun a => areas.all fun b => decide (a + b ∉ areas)

private theorem mem_sumTwoSqAreas_of_mem_acc (k d : ℕ) :
    ∀ (fuel p q : ℕ) (acc : List ℕ) {x : ℕ}, x ∈ acc → x ∈ sumTwoSqAreas k d p q acc fuel
  | 0, _, _, _, _, hx => hx
  | fuel + 1, p, q, acc, x, hx => by
    unfold sumTwoSqAreas
    split_ifs
    · exact mem_sumTwoSqAreas_of_mem_acc k d fuel (p + 1) (q - 1) _ (List.mem_cons_of_mem _ hx)
    · exact mem_sumTwoSqAreas_of_mem_acc k d fuel (p + 1) q acc hx
    · exact mem_sumTwoSqAreas_of_mem_acc k d fuel p (q - 1) acc hx
    · exact hx

private theorem mem_sumTwoSqAreas_of_target {k d p₀ q₀ : ℕ}
    (hpq₀ : p₀ < q₀) (hsum : p₀ * p₀ + q₀ * q₀ = d) :
    ∀ (fuel p q : ℕ) (acc : List ℕ),
      p ≤ p₀ → q₀ ≤ q → (p₀ - p) + (q - q₀) < fuel →
      k * k * (2 * q₀ * p₀ * (q₀ * q₀ - p₀ * p₀)) ∈ sumTwoSqAreas k d p q acc fuel
  | 0, _, _, _, _, _, hfuel => by omega
  | fuel + 1, p, q, acc, hp, hq, hfuel => by
    have hpq : p < q := by omega
    unfold sumTwoSqAreas
    rw [if_pos hpq]
    by_cases hbeq : (p * p + q * q == d) = true
    · rw [if_pos hbeq]
      have hs : p * p + q * q = p₀ * p₀ + q₀ * q₀ := by
        have h1 : p * p + q * q = d := beq_iff_eq.mp hbeq
        omega
      by_cases hp_eq : p = p₀
      · subst hp_eq
        have hq_eq : q = q₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := Nat.mul_self_lt_mul_self hlt; omega
          · have := Nat.mul_self_lt_mul_self hgt; omega
        subst hq_eq
        exact mem_sumTwoSqAreas_of_mem_acc k d fuel (p + 1) (q - 1) _ (List.mem_cons_self _ _)
      · have hp_lt : p < p₀ := by omega
        have hpp : p * p < p₀ * p₀ := Nat.mul_self_lt_mul_self hp_lt
        have hq_lt : q₀ < q := by
          by_contra hge
          have hle : q ≤ q₀ := Nat.le_of_not_lt hge
          have := Nat.mul_le_mul hle hle
          omega
        exact mem_sumTwoSqAreas_of_target hpq₀ hsum fuel (p + 1) (q - 1) _
          (by omega) (by omega) (by omega)
    · rw [if_neg hbeq]
      have hs_ne : p * p + q * q ≠ d := fun heq => hbeq (beq_iff_eq.mpr heq)
      by_cases hslt : p * p + q * q < d
      · rw [if_pos hslt]
        have hqq : q₀ * q₀ ≤ q * q := Nat.mul_le_mul hq hq
        have hp_lt : p < p₀ := by
          by_contra hge
          have hle : p₀ ≤ p := Nat.le_of_not_lt hge
          have := Nat.mul_le_mul hle hle
          omega
        exact mem_sumTwoSqAreas_of_target hpq₀ hsum fuel (p + 1) q acc
          (by omega) hq (by omega)
      · rw [if_neg hslt]
        have hpp : p * p ≤ p₀ * p₀ := Nat.mul_le_mul hp hp
        have hq_lt : q₀ < q := by
          by_contra hge
          have hle : q ≤ q₀ := Nat.le_of_not_lt hge
          have := Nat.mul_le_mul hle hle
          omega
        exact mem_sumTwoSqAreas_of_target hpq₀ hsum fuel p (q - 1) acc
          hp (by omega) (by omega)

private theorem mem_euclidDivScan_of_mem_acc (c B : ℕ) :
    ∀ (i : ℕ) (acc : List ℕ) {x : ℕ}, x ∈ acc → x ∈ euclidDivScan c B i acc
  | 0, _, _, hx => hx
  | i + 1, acc, x, hx => by
    unfold euclidDivScan
    dsimp only
    split_ifs
    · apply mem_euclidDivScan_of_mem_acc c B i
      apply mem_sumTwoSqAreas_of_mem_acc
      exact mem_sumTwoSqAreas_of_mem_acc _ _ _ _ _ _ hx
    · exact mem_euclidDivScan_of_mem_acc c B i acc hx

private theorem mem_euclidDivScan_at (c B : ℕ) {i₀ : ℕ} (hi₀ : 1 ≤ i₀) (hmod : c % i₀ = 0)
    {x : ℕ}
    (hgen : (∀ acc, x ∈ sumTwoSqAreas i₀ (c / i₀) 1 B acc (2 * B + 1)) ∨
            (∀ acc, x ∈ sumTwoSqAreas (c / i₀) i₀ 1 B acc (2 * B + 1))) :
    ∀ (i : ℕ), i₀ ≤ i → ∀ (acc : List ℕ), x ∈ euclidDivScan c B i acc
  | 0, hle, _ => by omega
  | i + 1, hle, acc => by
    unfold euclidDivScan
    dsimp only
    by_cases heq : i + 1 = i₀
    · subst heq
      have hbeq : (c % (i + 1) == 0) = true := beq_iff_eq.mpr hmod
      rw [if_pos hbeq]
      apply mem_euclidDivScan_of_mem_acc
      rcases hgen with h1 | h2
      · exact mem_sumTwoSqAreas_of_mem_acc _ _ _ _ _ _ (h1 acc)
      · exact h2 _
    · split_ifs
      · exact mem_euclidDivScan_at c B hi₀ hmod hgen i (by omega) _
      · exact mem_euclidDivScan_at c B hi₀ hmod hgen i (by omega) acc

private theorem le_of_sq_le_sq {q B : ℕ} (h : q * q ≤ B * B) : q ≤ B := by
  nlinarith

private theorem le_or_le_of_mul_le_sq {K d B : ℕ} (h : K * d ≤ B * B) : K ≤ B ∨ d ≤ B := by
  by_contra hnot
  push_neg at hnot
  nlinarith

theorem mem_euclidDivScan_of_legs {c B p q : ℕ}
    (hcB : c ≤ B * B) (hp : 0 < p) (hpq : p < q) (hpy : p ^ 2 + q ^ 2 = c ^ 2) :
    p * q ∈ euclidDivScan c B B [] := by
  have hq : 0 < q := lt_trans hp hpq
  have hc : 0 < c := by
    by_contra hc0
    have h0 : c = 0 := by omega
    rw [h0] at hpy; nlinarith
  have hpt : PythagoreanTriple (p : ℤ) (q : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa only [pow_two] using hpy)
  obtain ⟨k, m, n, hlegs, hceq⟩ := PythagoreanTriple.classification.mp hpt
  have hprodZ : (p : ℤ) * (q : ℤ) = k ^ 2 * (2 * m * n * (m ^ 2 - n ^ 2)) := by
    rcases hlegs with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;> ring
  set K := k.natAbs
  set M := m.natAbs
  set N := n.natAbs
  have hm2 : (M : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
  have hn2 : (N : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
  have hk2 : (K : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
  have hsumZ : ((K * (M * M + N * N) : ℕ) : ℤ) = (c : ℤ) := by
    have hmn_nonneg : 0 ≤ m ^ 2 + n ^ 2 := by positivity
    have habs_c : (c : ℤ).natAbs = c := rfl
    have habs_rhs : (k * (m ^ 2 + n ^ 2)).natAbs = K * (M * M + N * N) := by
      rw [Int.natAbs_mul]
      congr 1
      have hcast : ((M * M + N * N : ℕ) : ℤ) = m ^ 2 + n ^ 2 := by
        push_cast; linarith
      rw [← hcast]; rfl
    rcases hceq with hc1 | hc2
    · have h := congrArg Int.natAbs hc1
      rw [habs_c, habs_rhs] at h
      exact_mod_cast h.symm
    · have h := congrArg Int.natAbs hc2
      rw [habs_c, show -k * (m ^ 2 + n ^ 2) = -(k * (m ^ 2 + n ^ 2)) by ring,
          Int.natAbs_neg, habs_rhs] at h
      exact_mod_cast h.symm
  have hKd : K * (M * M + N * N) = c := Int.ofNat.inj hsumZ
  have hpq_abs : p * q = K * K * (2 * M * N * (m ^ 2 - n ^ 2).natAbs) := by
    have h := congrArg Int.natAbs hprodZ
    have hlhs : ((p : ℤ) * (q : ℤ)).natAbs = p * q := by
      rw [Int.natAbs_mul]; rfl
    have hrhs : (k ^ 2 * (2 * m * n * (m ^ 2 - n ^ 2))).natAbs =
        K * K * (2 * M * N * (m ^ 2 - n ^ 2).natAbs) := by
      rw [show k ^ 2 = k * k by ring, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
          Int.natAbs_mul, Int.natAbs_mul]
      rfl
    omega
  have hpq_pos : 0 < p * q := Nat.mul_pos hp hq
  have hK_pos : 0 < K := by
    rcases eq_or_ne K 0 with h0 | hne
    · rw [h0] at hpq_abs; simp at hpq_abs; omega
    · exact Nat.pos_of_ne_zero hne
  have hM_pos : 0 < M := by
    rcases eq_or_ne M 0 with h0 | hne
    · rw [h0] at hpq_abs; simp at hpq_abs; omega
    · exact Nat.pos_of_ne_zero hne
  have hN_pos : 0 < N := by
    rcases eq_or_ne N 0 with h0 | hne
    · rw [h0] at hpq_abs; simp at hpq_abs; omega
    · exact Nat.pos_of_ne_zero hne
  have hMN_ne : M ≠ N := by
    intro heq
    have hdiff0 : m ^ 2 - n ^ 2 = 0 := by rw [← hm2, ← hn2, heq, sub_self]
    rw [hdiff0] at hpq_abs; simp at hpq_abs; omega
  have wlog_pair : ∃ p₀ q₀ : ℕ, 0 < p₀ ∧ p₀ < q₀ ∧
      K * (p₀ * p₀ + q₀ * q₀) = c ∧
      p * q = K * K * (2 * q₀ * p₀ * (q₀ * q₀ - p₀ * p₀)) := by
    rcases lt_or_gt_of_ne hMN_ne with hlt | hgt
    · refine ⟨M, N, hM_pos, hlt, hKd, ?_⟩
      have hsub : (m ^ 2 - n ^ 2).natAbs = N * N - M * M := by
        have hle_sq : M * M ≤ N * N := Nat.mul_le_mul hlt.le hlt.le
        have hZ : m ^ 2 - n ^ 2 = -(((N * N - M * M : ℕ) : ℤ)) := by
          rw [← hm2, ← hn2, Nat.cast_sub hle_sq]; push_cast; ring
        rw [hZ, Int.natAbs_neg]; rfl
      rw [hpq_abs, hsub]; ring
    · refine ⟨N, M, hN_pos, hgt, by rw [Nat.add_comm]; exact hKd, ?_⟩
      have hsub : (m ^ 2 - n ^ 2).natAbs = M * M - N * N := by
        have hle_sq : N * N ≤ M * M := Nat.mul_le_mul hgt.le hgt.le
        have hZ : m ^ 2 - n ^ 2 = ((M * M - N * N : ℕ) : ℤ) := by
          rw [← hm2, ← hn2, Nat.cast_sub hle_sq]; push_cast; ring
        rw [hZ]; rfl
      rw [hpq_abs, hsub]
  obtain ⟨p₀, q₀, hp₀, hpq₀, hKd₀, harea₀⟩ := wlog_pair
  set d := p₀ * p₀ + q₀ * q₀
  have hq₀B : q₀ ≤ B := by
    have h1 : q₀ * q₀ ≤ d := Nat.le_add_left (q₀ * q₀) (p₀ * p₀)
    have h2 : d ≤ c := hKd₀ ▸ Nat.le_mul_of_pos_left d hK_pos
    exact le_of_sq_le_sq (le_trans h1 (le_trans h2 hcB))
  have hmem_target : ∀ acc, p * q ∈ sumTwoSqAreas K d 1 B acc (2 * B + 1) := by
    intro acc
    rw [harea₀]
    exact mem_sumTwoSqAreas_of_target hpq₀ rfl (2 * B + 1) 1 B acc
      hp₀ hq₀B (by omega)
  have hK_or_d : K ≤ B ∨ d ≤ B := le_or_le_of_mul_le_sq (hKd₀.symm ▸ hcB)
  rcases hK_or_d with hKB | hdB
  · have hmod : c % K = 0 := by rw [← hKd₀, Nat.mul_mod_right]
    have hdiv : c / K = d := by rw [← hKd₀, Nat.mul_div_right d hK_pos]
    exact mem_euclidDivScan_at c B hK_pos hmod (Or.inl (by rw [hdiv]; exact hmem_target)) B hKB []
  · have hd_pos : 1 ≤ d := by
      have hp2 : 1 ≤ p₀ * p₀ := Nat.mul_pos hp₀ hp₀
      exact le_trans hp2 (Nat.le_add_right (p₀ * p₀) (q₀ * q₀))
    have hmod : c % d = 0 := by rw [← hKd₀, Nat.mul_mod_left]
    have hdiv : c / d = K := by rw [← hKd₀, Nat.mul_comm, Nat.mul_div_right K hd_pos]
    exact mem_euclidDivScan_at c B hd_pos hmod (Or.inr (by rw [hdiv]; exact hmem_target)) B hdB []

theorem no_magic_square_of_fastCheckSumFree {c B : ℕ}
    (hc : 0 < c) (hcert : fastCheckSumFree c B = true) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  unfold fastCheckSumFree at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨hcB, hsf⟩ := hcert
  intro S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, _p₄, _q₄,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, -, -, -, hsum, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  have ha1 := mem_euclidDivScan_of_legs hcB h1p h1q h1c
  have ha2 := mem_euclidDivScan_of_legs hcB h2p h2q h2c
  have ha3 := mem_euclidDivScan_of_legs hcB h3p h3q h3c
  rw [hsum] at ha3
  exact hsf (p₁ * q₁) ha1 (p₂ * q₂) ha2 ha3

set_option maxRecDepth 3000 in
private theorem fastCheck_5125 : fastCheckSumFree 5125 72 = true := by decide
set_option maxRecDepth 3000 in
private theorem fastCheck_5365 : fastCheckSumFree 5365 74 = true := by decide
set_option maxRecDepth 3000 in
private theorem fastCheck_5945 : fastCheckSumFree 5945 78 = true := by decide
set_option maxRecDepth 3000 in
private theorem fastCheck_6625 : fastCheckSumFree 6625 82 = true := by decide
set_option maxRecDepth 3000 in
private theorem fastCheck_6845 : fastCheckSumFree 6845 83 = true := by decide
set_option maxRecDepth 3000 in
private theorem fastCheck_7585 : fastCheckSumFree 7585 88 = true := by decide
set_option maxRecDepth 3000 in
private theorem fastCheck_7625 : fastCheckSumFree 7625 88 = true := by decide
set_option maxRecDepth 3000 in
private theorem fastCheck_7685 : fastCheckSumFree 7685 88 = true := by decide

/-- No `3 × 3` magic square of squares has center root `c` in `eightAlgebraicSurvivors`. -/
theorem no_magic_square_of_mem_eight_survivors {c : ℕ} (hmem : c ∈ eightAlgebraicSurvivors) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  simp only [eightAlgebraicSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_5125
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_5365
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_5945
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_6625
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_6845
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_7585
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_7625
  · exact no_magic_square_of_fastCheckSumFree (by decide) fastCheck_7685

/-- **Pure-Kernel Primitive Center Lower Bound (`8404 < R.r11`, i.e. `8405 ≤ R.r11`).** -/
theorem pure_no_primitive_magic_center_le_8404 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      8404 < R.r11 := by
  intro R hpos hprim hmag
  by_contra hle
  have hmem := primitive_center_le_8404_mem_eight R hpos hprim hmag (by omega)
  exact no_magic_square_of_mem_eight_survivors hmem R.toSquare hmag rfl

/-- **Pure-Kernel Universal Center Root Lower Bound (`8404 < c`, i.e. `8405 ≤ c`).** -/
theorem pure_no_magic_square_center_le_8404 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 8404 < c :=
  lift_primitive_center_bound pure_no_primitive_magic_center_le_8404

/-- **Pure-Kernel Universal Center Root Lower Bound (`8000 < c`).** -/
theorem pure_no_magic_square_center_le_8000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 8000 < c := by
  intro S hS c hc
  have h := pure_no_magic_square_center_le_8404 S hS c hc
  omega

/-- Pure-kernel universal center root lower bound `7957 < c`. -/
theorem pure_no_magic_square_center_le_7957 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 7957 < c := by
  intro S hS c hc
  have h := pure_no_magic_square_center_le_8404 S hS c hc
  omega

/-- Pure-kernel universal center root lower bound `7062 < c`. -/
theorem pure_no_magic_square_center_le_7062 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 7062 < c := by
  intro S hS c hc
  have h := pure_no_magic_square_center_le_8404 S hS c hc
  omega

/-- **Pure-Kernel Universal Center Entry Lower Bound (`70,644,025 ≤ S.a11`, i.e. `8405² ≤ S.a11`).** -/
theorem pure_center_entry_ge_70644025 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 70644025 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 8404 < R.r11 := pure_no_magic_square_center_le_8404 S hS R.r11 ha11
  have hc_int : (8405 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Pure-Kernel Universal Center Entry Lower Bound (`64,000,000 < S.a11`, i.e. `8000² < S.a11`).** -/
theorem pure_center_entry_gt_64000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 64000000 < S.a11 := by
  intro S hS
  have h := pure_center_entry_ge_70644025 S hS
  linarith

/-- **Pure-Kernel Universal Magic Sum Lower Bound (`211,932,075 ≤ M`).** -/
theorem pure_magic_sum_ge_211932075 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 211932075 ≤ M := by
  intro S M hS hM
  have hcen : 70644025 ≤ S.a11 := pure_center_entry_ge_70644025 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- **Pure-Kernel Universal Magic Sum Lower Bound (`192,000,000 < M`).** -/
theorem pure_magic_sum_gt_192000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 192000000 < M := by
  intro S M hS hM
  have h := pure_magic_sum_ge_211932075 S M hS hM
  linarith

end MagicSquared.Synthesis.AlgebraicOcticEnvelopeBound
