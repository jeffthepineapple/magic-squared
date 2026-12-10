import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.FiveAdicValuations
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Certificates.PureBoundedImpossibility5000
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Zero-Search Pure-Algebraic Bound `5,125 ≤ c` & Fast 9-Check Pure-Kernel Bound `8,000 < c` (`P014`)

This module unites the octic sum-of-squares step-product envelope `108 * D ^ 2 < c ^ 16`, the
`5`-adic non-divisibility valuation jump (`¬ 5 ∣ c₀ → 5 ^ 4 = 625 ∣ P`, upgrading `D_master` by
`25×`), the five-prime `{29, 37, 41, 53, 61}` local step-product obstructions, Milestone A
(`PrimePowerImpossibility`), and Milestone B (`SemiprimeCenterImpossibility`) with a fast,
division-free Euclid–Pythagorean divisor-pair checker (`PythagoreanTriple.classified`):

1. **Zero-Search Pure-Algebraic Bound (`5,125 ≤ c`, `5,000 < c`)**:
   Every `3×3` magic square of 9 distinct positive squares satisfies `5,125 ≤ c`
   (`26,265,625 ≤ S.a11`, `78,796,875 ≤ M`) by pure algebra with zero candidate searches.
2. **Exact Algebraic Survivor Classification up to `8,124` (`primitive_survivors_le_8124`)**:
   Using `FiveAdicValuations` (`¬ 5 ∣ c₀ → 25 * D_master ∣ P`), no `5`-coprime primitive center
   `c₀ ≤ 8,124` survives the octic envelope (killing `6253, 6409, 6929` algebraically), leaving
   **only 9 integers** in `[1 .. 8,124]`:
   `[5125, 5185, 5365, 5945, 6625, 6845, 7585, 7625, 7685]`.
3. **Pure-Kernel `VERIFIED` Bound `8,124 < c` (`8,000 < c`, `64,000,000 < S.a11`, `192,000,000 < M`)**:
   Discharging those 9 candidates via explicit prime-factorization divisor tables and bounded
   two-pointer `a² + b² = q` walks (`< 180` steps per candidate, zero `native_decide`, standard
   Lean axioms `{propext, Classical.choice, Quot.sound}` only) proves `8,124 < c` (`8,125 ≤ c`,
   `66,015,625 ≤ S.a11`, `198,046,875 ≤ M`).
-/

namespace MagicSquared.Synthesis.PureAlgebraicBound8000

open MagicSquared.Core.CenterParityAndSign
open MagicSquared.Modular.FiveAdicValuations
open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Modular.Mod29
open MagicSquared.Modular.Mod37
open MagicSquared.Modular.Mod41
open MagicSquared.Modular.Mod53
open MagicSquared.Modular.Mod61
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Certificates.PureBoundedImpossibility5000

/-! ### 1. Zero-Search Pure-Algebraic Lower Bound (`5,125 ≤ c`, `5,000 < c`) -/

/-- Exact polynomial SOS identity `(u + v)^8 - 108 * P^2 ≥ 0` underlying the octic envelope. -/
theorem step_prod_sos_identity (u v : ℤ) :
    (u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by
  ring

/-- **Zero-Search Pure-Algebraic Primitive Bound (`5,125 ≤ R.r11`)**. -/
theorem pure_algebraic_primitive_center_ge_5125 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    5125 ≤ R.r11 := by
  have hgt := pure_no_primitive_magic_center_le_5124 R hpos hprim hmag
  omega

/-- **Zero-Search Pure-Algebraic Universal Center Root Bound (`5,125 ≤ c`)**. -/
theorem pure_algebraic_center_root_ge_5125 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 5125 ≤ c := by
  have hgt := pure_no_magic_square_center_root_le_5124 S hS c hcen
  omega

/-- **Zero-Search Pure-Algebraic Universal Center Root Bound (`5,000 < c`)**. -/
theorem pure_algebraic_center_root_gt_5000 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 5000 < c :=
  pure_no_magic_square_center_root_le_5000 S hS c hcen

/-- **Zero-Search Pure-Algebraic Center Entry Bound (`26,265,625 ≤ S.a11`)**. -/
theorem pure_algebraic_center_entry_ge_26265625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    26265625 ≤ S.a11 :=
  pure_center_entry_ge_26265625 S hS

/-- **Zero-Search Pure-Algebraic Magic Sum Bound (`78,796,875 ≤ M`)**. -/
theorem pure_algebraic_magic_sum_ge_78796875 (S : Square3x3) (M : ℤ)
    (hS : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) : 78796875 ≤ M :=
  pure_magic_sum_ge_78796875 S M hS hM

/-! ### 2. 5-Adic Valuation Jump & Exact Algebraic Survivor Classification (`c₀ ≤ 8,124`) -/

private theorem sq_eq_sq_nat {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (Nat.pow_lt_pow_left hlt (by decide)).ne
  · exact heq
  · exact absurd h (Nat.pow_lt_pow_left hgt (by decide)).ne'

private theorem not_int_dvd_sq_of_prime {p c : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ c) :
    ¬ (p : ℤ) ∣ (c : ℤ) ^ 2 := by
  intro hdvd
  have hnat : p ∣ c ^ 2 := by exact_mod_cast hdvd
  exact h (hp.dvd_of_dvd_pow hnat)

private theorem nat_dvd_step_prod_of_or {p : ℕ} {u v : ℤ}
    (h : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v ∨ (p : ℤ) ∣ (u + v) ∨ (p : ℤ) ∣ (u - v)) :
    p ∣ (u * v * (u + v) * (u - v)).natAbs := by
  have hdvd : (p : ℤ) ∣ u * v * (u + v) * (u - v) := by
    rcases h with hu | hv | hadd | hsub
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u + v)) (u - v)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u + v)) (u - v)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hadd (u * v)) (u - v)
    · exact dvd_mul_of_dvd_right hsub (u * v * (u + v))
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul]; rfl⟩

/-- When `¬ 5 ∣ c`, `FiveAdicValuations` upgrades `5^2 = 25` to `5^4 = 625 ∣ P`, multiplying
`masterStepProdDivisor = 10,874,305,049,245,244,006,400` by `25` to
`271,857,626,231,131,100,160,000 ∣ P.natAbs`. -/
theorem upgraded_five_adic_master_divisor {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v))
    (hmaster : 10874305049245244006400 ∣ (u * v * (u + v) * (u - v)).natAbs)
    (hno5 : ¬ 5 ∣ c) :
    271857626231131100160000 ∣ (u * v * (u + v) * (u - v)).natAbs := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hC5 : ¬ (5 : ℤ) ∣ (c : ℤ) ^ 2 := not_int_dvd_sq_of_prime hp5 hno5
  have hmin := (five_adic_steps_of_not_five_dvd_center hmag hC5).1
  obtain ⟨hu_nz, hv_nz, _, _⟩ := (lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hmag.2.1).2
  have hu5 : (5 : ℤ) ∣ u := (five_dvd_iff_one_le_vp hu_nz).mpr (le_trans hmin (min_le_left _ _))
  have hv5 : (5 : ℤ) ∣ v := (five_dvd_iff_one_le_vp hv_nz).mpr (le_trans hmin (min_le_right _ _))
  have h625_int : (625 : ℤ) ∣ u * v * (u + v) * (u - v) := by
    rcases hu5 with ⟨a, rfl⟩
    rcases hv5 with ⟨b, rfl⟩
    exact ⟨a * b * (a + b) * (a - b), by ring⟩
  have h625 : 5 ^ 4 ∣ (u * v * (u + v) * (u - v)).natAbs := by
    rcases h625_int with ⟨k, hk⟩
    exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul]; rfl⟩
  have hno5_part : 434972201969809760256 ∣ (u * v * (u + v) * (u - v)).natAbs :=
    dvd_trans ⟨25, by norm_num⟩ hmaster
  have hcop5 : Nat.Coprime 434972201969809760256 5 :=
    (hp5.coprime_iff_not_dvd.mpr (by norm_num)).symm
  have hcop625 : Nat.Coprime 434972201969809760256 (5 ^ 4) := hcop5.pow_right 4
  have hmul := hcop625.mul_dvd_of_dvd_of_dvd hno5_part h625
  simpa only [show 434972201969809760256 * 5 ^ 4 = 271857626231131100160000 by norm_num] using hmul

private theorem s5_step_divisors {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    (¬ 29 ∣ c → 29 ∣ (u * v * (u + v) * (u - v)).natAbs) ∧
    (¬ 37 ∣ c → 37 ∣ (u * v * (u + v) * (u - v)).natAbs) ∧
    (¬ 41 ∣ c → 41 ∣ (u * v * (u + v) * (u - v)).natAbs) ∧
    (¬ 53 ∣ c → 53 ∣ (u * v * (u + v) * (u - v)).natAbs) ∧
    (¬ 61 ∣ c → 61 ∣ (u * v * (u + v) * (u - v)).natAbs) := by
  have hall := hmag.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h29
    have hC := not_int_dvd_sq_of_prime (by norm_num : Nat.Prime 29) h29
    rcases lucas_dvd_29_of_allPositiveSquares ((c : ℤ) ^ 2) u v hall with hCd | hu | hv
    · exact absurd hCd hC
    · exact nat_dvd_step_prod_of_or (Or.inl hu)
    · exact nat_dvd_step_prod_of_or (Or.inr (Or.inl hv))
  · intro h37
    have hC := not_int_dvd_sq_of_prime (by norm_num : Nat.Prime 37) h37
    rcases lucas_dvd_37_u_or_v_of_not_dvd_center ((c : ℤ) ^ 2) u v hall hC with hu | hv
    · exact nat_dvd_step_prod_of_or (Or.inl hu)
    · exact nat_dvd_step_prod_of_or (Or.inr (Or.inl hv))
  · intro h41
    have hC := not_int_dvd_sq_of_prime (by norm_num : Nat.Prime 41) h41
    exact nat_dvd_step_prod_of_or (lucas_mod41_step_dvd_of_not_dvd_center ((c : ℤ) ^ 2) u v hall hC)
  · intro h53
    have hC := not_int_dvd_sq_of_prime (by norm_num : Nat.Prime 53) h53
    exact nat_dvd_step_prod_of_or ((lucas_dvd_53_of_magic ((c : ℤ) ^ 2) u v hmag).resolve_left hC)
  · intro h61
    have hC := not_int_dvd_sq_of_prime (by norm_num : Nat.Prime 61) h61
    exact nat_dvd_step_prod_of_or (lucas_mod61_step_dvd_of_not_dvd_center ((c : ℤ) ^ 2) u v hall hC)

private theorem octic_4primes_from_base {c D₀ B p₁ p₂ p₃ p₄ : ℕ} {u v : ℤ}
    (hv : 0 < v) (hvu : v < u) (hsum : u + v < (c : ℤ) ^ 2)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃) (hp₄ : Nat.Prime p₄)
    (hn1 : ¬ p₁ ∣ D₀) (hn2 : ¬ p₂ ∣ D₀) (hn3 : ¬ p₃ ∣ D₀) (hn4 : ¬ p₄ ∣ D₀)
    (hne12 : p₁ ≠ p₂) (hne13 : p₁ ≠ p₃) (hne23 : p₂ ≠ p₃)
    (hne14 : p₁ ≠ p₄) (hne24 : p₂ ≠ p₄) (hne34 : p₃ ≠ p₄)
    (hD0 : D₀ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d1 : p₁ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d2 : p₂ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d3 : p₃ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d4 : p₄ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (hB : B ^ 16 ≤ 108 * (D₀ * p₁ * p₂ * p₃ * p₄) ^ 2) :
    B < c := by
  have np : ∀ {q r : ℕ}, Nat.Prime q → Nat.Prime r → r ≠ q → ¬ q ∣ r :=
    fun hq hr hne h => hne ((hr.eq_one_or_self_of_dvd _ h).resolve_left hq.ne_one).symm
  have m1 : D₀ * p₁ ∣ (u * v * (u + v) * (u - v)).natAbs :=
    (hp₁.coprime_iff_not_dvd.mpr hn1).symm.mul_dvd_of_dvd_of_dvd hD0 d1
  have h2 : ¬ p₂ ∣ D₀ * p₁ := fun h => (hp₂.dvd_mul.mp h).elim hn2 (np hp₂ hp₁ hne12)
  have m2 : D₀ * p₁ * p₂ ∣ (u * v * (u + v) * (u - v)).natAbs :=
    (hp₂.coprime_iff_not_dvd.mpr h2).symm.mul_dvd_of_dvd_of_dvd m1 d2
  have h3 : ¬ p₃ ∣ D₀ * p₁ * p₂ := fun h =>
    (hp₃.dvd_mul.mp h).elim (fun h' => (hp₃.dvd_mul.mp h').elim hn3 (np hp₃ hp₁ hne13)) (np hp₃ hp₂ hne23)
  have m3 : D₀ * p₁ * p₂ * p₃ ∣ (u * v * (u + v) * (u - v)).natAbs :=
    (hp₃.coprime_iff_not_dvd.mpr h3).symm.mul_dvd_of_dvd_of_dvd m2 d3
  have h4 : ¬ p₄ ∣ D₀ * p₁ * p₂ * p₃ := fun h =>
    (hp₄.dvd_mul.mp h).elim
      (fun h' => (hp₄.dvd_mul.mp h').elim
        (fun h'' => (hp₄.dvd_mul.mp h'').elim hn4 (np hp₄ hp₁ hne14)) (np hp₄ hp₂ hne24))
      (np hp₄ hp₃ hne34)
  have m4 : D₀ * p₁ * p₂ * p₃ * p₄ ∣ (u * v * (u + v) * (u - v)).natAbs :=
    (hp₄.coprime_iff_not_dvd.mpr h4).symm.mul_dvd_of_dvd_of_dvd m3 d4
  have hlt := lt_of_le_of_lt hB (octic_step_prod_bound_of_dvd hv hvu hsum m4)
  by_contra hle
  push_neg at hle
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hle 16))

/-- Any composite integer `m > 1` whose prime divisors all satisfy `q % 4 = 1` and `q ≠ 5`
equals `169 = 13²`, `221 = 13 × 17`, or satisfies `289 ≤ m`. -/
private theorem composite_split_no_five_cases {m : ℕ} (hm1 : 1 < m) (hnprim : ¬ Nat.Prime m)
    (hall : ∀ q : ℕ, Nat.Prime q → q ∣ m → q % 4 = 1 ∧ q ≠ 5) :
    m = 169 ∨ m = 221 ∨ 289 ≤ m := by
  by_cases h289 : 289 ≤ m
  · exact Or.inr (Or.inr h289)
  have q_ge13 : ∀ {q : ℕ}, Nat.Prime q → q % 4 = 1 → q ≠ 5 → 13 ≤ q := by
    intro q hq hq1 hq5
    by_contra hlt
    have h2 := hq.two_le
    have h9 : q = 9 := by omega
    subst h9
    exact absurd hq (by norm_num)
  let q₁ := m.minFac
  have hq₁ : Nat.Prime q₁ := Nat.minFac_prime (by omega)
  obtain ⟨k₁, hk₁⟩ : q₁ ∣ m := Nat.minFac_dvd m
  obtain ⟨hq₁_1, hq₁_5⟩ := hall q₁ hq₁ ⟨k₁, hk₁⟩
  have hq₁_13 : 13 ≤ q₁ := q_ge13 hq₁ hq₁_1 hq₁_5
  have hk₁_gt1 : 1 < k₁ := by
    rcases eq_or_ne k₁ 0 with rfl | _
    · omega
    · rcases eq_or_ne k₁ 1 with rfl | _
      · exact absurd (by simpa using hk₁ : m = q₁) (fun h => hnprim (h ▸ hq₁))
      · omega
  let q₂ := k₁.minFac
  have hq₂ : Nat.Prime q₂ := Nat.minFac_prime (by omega)
  obtain ⟨k₂, hk₂⟩ : q₂ ∣ k₁ := Nat.minFac_dvd k₁
  have hq₂_dvd_m : q₂ ∣ m := ⟨q₁ * k₂, by rw [hk₁, hk₂]; ring⟩
  have hq₁_le_q₂ : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂.two_le hq₂_dvd_m
  have hk₂_pos : 1 ≤ k₂ := by
    rcases eq_or_ne k₂ 0 with rfl | _ <;> [rw [mul_zero] at hk₂; skip] <;> omega
  have hq₁_eq13 : q₁ = 13 := by
    by_cases h17 : 17 ≤ q₁
    · exfalso
      have hq₂_17 : 17 ≤ q₂ := le_trans h17 hq₁_le_q₂
      have hp : 17 * (17 * 1) ≤ q₁ * (q₂ * k₂) :=
        Nat.mul_le_mul h17 (Nat.mul_le_mul hq₂_17 hk₂_pos)
      rw [← hk₂, ← hk₁] at hp
      omega
    · omega
  by_cases hk₂1 : k₂ = 1
  · have hm_eq : m = 13 * q₂ := by rw [hk₁, hq₁_eq13, hk₂, hk₂1, mul_one]
    have hq₂_le22 : q₂ ≤ 22 := by omega
    obtain ⟨hq₂_1, _⟩ := hall q₂ hq₂ hq₂_dvd_m
    have hq₂_13 : 13 ≤ q₂ := hq₁_eq13 ▸ hq₁_le_q₂
    have hcases : q₂ = 13 ∨ q₂ = 17 ∨ q₂ = 21 := by omega
    rcases hcases with h13 | h17 | h21
    · exact Or.inl (by rw [hm_eq, h13])
    · exact Or.inr (Or.inl (by rw [hm_eq, h17]))
    · rw [h21] at hq₂; exact absurd hq₂ (by norm_num)
  · exfalso
    let q₃ := k₂.minFac
    have hq₃ : Nat.Prime q₃ := Nat.minFac_prime (by omega)
    have hq₃_dvd_m : q₃ ∣ m :=
      dvd_trans (Nat.minFac_dvd k₂) ⟨q₁ * q₂, by rw [hk₁, hk₂]; ring⟩
    obtain ⟨hq₃_1, hq₃_5⟩ := hall q₃ hq₃ hq₃_dvd_m
    have hk₂_13 : 13 ≤ k₂ := le_trans (q_ge13 hq₃ hq₃_1 hq₃_5) (Nat.minFac_le (by omega))
    have hq₂_13 : 13 ≤ q₂ := hq₁_eq13 ▸ hq₁_le_q₂
    have hp : 13 * (13 * 13) ≤ q₁ * (q₂ * k₂) :=
      Nat.mul_le_mul hq₁_13 (Nat.mul_le_mul hq₂_13 hk₂_13)
    rw [← hk₂, ← hk₁] at hp
    omega

/-- Every primitive magic square center root `R.r11 ≤ 8,124` MUST be divisible by `5`
(all `5`-coprime candidates `≤ 8,124`, including `6253`, `6409`, `6929`, are ruled out by the
`5^4 = 625` step-product valuation jump + octic SOS envelope). -/
theorem five_dvd_primitive_center_of_le_8124 (R₀ : RootSquare3x3)
    (hpos₀ : R₀.AllPos) (hprim₀ : R₀.IsPrimitive) (hmag₀ : IsMagicSquareOfSquares R₀.toSquare)
    (hle : R₀.r11 ≤ 8124) : 5 ∣ R₀.r11 := by
  obtain ⟨R, u, v, hpos, hprim, hmag, hr11, hv, hvu, _, hsum, hluc⟩ :=
    exists_primitive_normalized_rootSquare R₀ hpos₀ hprim₀ hmag₀
  rw [← hr11] at hle ⊢
  by_contra hno5
  have hmagL : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc.1 ▸ hmag
  have hmaster := master_step_prod_divisor_natAbs R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc.1
  have hD25 := upgraded_five_adic_master_divisor hmagL hmaster hno5
  obtain ⟨s29, s37, s41, s53, s61⟩ := s5_step_divisors hmagL
  have hall1 := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hall_no5 : ∀ q : ℕ, Nat.Prime q → q ∣ R.r11 → q % 4 = 1 ∧ q ≠ 5 :=
    fun q hq hqd => ⟨hall1 q hq hqd, fun h5 => hno5 (h5 ▸ hqd)⟩
  have two_s5_absurd : ∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p < q → 29 ≤ p → 37 ≤ q →
      p ∣ R.r11 → q ∣ R.r11 → False := by
    intro p q hp hq hpq hp29 hq37 hpd hqd
    have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun h =>
      (ne_of_lt hpq) ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
    have hk0 : k ≠ 0 := fun h0 => Nat.ne_of_gt hpos.2.2.2.2.1 (by rw [hk, h0, mul_zero])
    have hk1 : k ≠ 1 := fun h1 => no_magic_square_semiprime_center p q hp hq R.toSquare hmag
      (by change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2; rw [hk, h1, mul_one])
    let r := k.minFac
    have hr : Nat.Prime r := Nat.minFac_prime hk1
    obtain ⟨hr1, hr5⟩ := hall_no5 r hr (dvd_trans (Nat.minFac_dvd k) ⟨p * q, by rw [hk, mul_comm]⟩)
    have hr13 : 13 ≤ r := by
      by_contra hlt; have := hr.two_le; have h9 : r = 9 := by omega
      rw [h9] at hr; exact absurd hr (by norm_num)
    have hk13 : 13 ≤ k := le_trans hr13 (Nat.minFac_le (Nat.pos_of_ne_zero hk0))
    have hprod : 29 * 37 * 13 ≤ p * q * k :=
      Nat.mul_le_mul (Nat.mul_le_mul hp29 hq37) hk13
    rw [← hk] at hprod; omega
  have one_s5_decomp : ∀ {p : ℕ}, Nat.Prime p → p ∣ R.r11 →
      ∃ m : ℕ, R.r11 = p * m ∧ (m = 169 ∨ m = 221 ∨ 289 ≤ m) := by
    intro p hp ⟨m, hm⟩
    have hm0 : m ≠ 0 := fun h0 => Nat.ne_of_gt hpos.2.2.2.2.1 (by rw [hm, h0, mul_zero])
    have hm1 : m ≠ 1 := fun h1 => no_magic_square_prime_power_center p 1 hp R.toSquare hmag
      (by change (R.r11 : ℤ) ^ 2 = ((p ^ 1 : ℕ) : ℤ) ^ 2; rw [hm, h1, mul_one, pow_one])
    have hnprim : ¬ Nat.Prime m := fun hpm =>
      no_magic_square_semiprime_center p m hp hpm R.toSquare hmag
        (by change (R.r11 : ℤ) ^ 2 = ((p * m : ℕ) : ℤ) ^ 2; rw [hm])
    refine ⟨m, hm, composite_split_no_five_cases (by omega) hnprim fun q hq hqm =>
      hall_no5 q hq (dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩)⟩
  have hp29 : Nat.Prime 29 := by norm_num
  have hp37 : Nat.Prime 37 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  have hp53 : Nat.Prime 53 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  by_cases d29 : 29 ∣ R.r11
  · by_cases d37 : 37 ∣ R.r11
    · exact two_s5_absurd hp29 hp37 (by omega) (by omega) (by omega) d29 d37
    · by_cases d41 : 41 ∣ R.r11
      · exact two_s5_absurd hp29 hp41 (by omega) (by omega) (by omega) d29 d41
      · by_cases d53 : 53 ∣ R.r11
        · exact two_s5_absurd hp29 hp53 (by omega) (by omega) (by omega) d29 d53
        · by_cases d61 : 61 ∣ R.r11
          · exact two_s5_absurd hp29 hp61 (by omega) (by omega) (by omega) d29 d61
          · have h7810 : 7810 < R.r11 := octic_4primes_from_base hv hvu hsum hp37 hp41 hp53 hp61
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              hD25 (s37 d37) (s41 d41) (s53 d53) (s61 d61) (by norm_num)
            obtain ⟨m, hm, rfl | rfl | hm289⟩ := one_s5_decomp hp29 d29 <;> omega
  · by_cases d37 : 37 ∣ R.r11
    · by_cases d41 : 41 ∣ R.r11
      · exact two_s5_absurd hp37 hp41 (by omega) (by omega) (by omega) d37 d41
      · by_cases d53 : 53 ∣ R.r11
        · exact two_s5_absurd hp37 hp53 (by omega) (by omega) (by omega) d37 d53
        · by_cases d61 : 61 ∣ R.r11
          · exact two_s5_absurd hp37 hp61 (by omega) (by omega) (by omega) d37 d61
          · have h7575 : 7575 < R.r11 := octic_4primes_from_base hv hvu hsum hp29 hp41 hp53 hp61
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              hD25 (s29 d29) (s41 d41) (s53 d53) (s61 d61) (by norm_num)
            obtain ⟨m, hm, rfl | rfl | hm289⟩ := one_s5_decomp hp37 d37 <;> omega
    · by_cases d41 : 41 ∣ R.r11
      · by_cases d53 : 53 ∣ R.r11
        · exact two_s5_absurd hp41 hp53 (by omega) (by omega) (by omega) d41 d53
        · by_cases d61 : 61 ∣ R.r11
          · exact two_s5_absurd hp41 hp61 (by omega) (by omega) (by omega) d41 d61
          · have h7480 : 7480 < R.r11 := octic_4primes_from_base hv hvu hsum hp29 hp37 hp53 hp61
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              hD25 (s29 d29) (s37 d37) (s53 d53) (s61 d61) (by norm_num)
            obtain ⟨m, hm, rfl | rfl | hm289⟩ := one_s5_decomp hp41 d41 <;> omega
      · by_cases d53 : 53 ∣ R.r11
        · obtain ⟨m, hm, rfl | rfl | hm289⟩ := one_s5_decomp hp53 d53 <;> omega
        · by_cases d61 : 61 ∣ R.r11
          · obtain ⟨m, hm, rfl | rfl | hm289⟩ := one_s5_decomp hp61 d61 <;> omega
          · have hD25_61 : 271857626231131100160000 * 61 ∣ (u * v * (u + v) * (u - v)).natAbs :=
              (hp61.coprime_iff_not_dvd.mpr (by norm_num)).symm.mul_dvd_of_dvd_of_dvd hD25 (s61 d61)
            have h8124 : 8124 < R.r11 := octic_4primes_from_base hv hvu hsum hp29 hp37 hp41 hp53
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              hD25_61 (s29 d29) (s37 d37) (s41 d41) (s53 d53) (by norm_num)
            omega

/-- Any integer `2 ≤ k ≤ 56` whose prime divisors are all `≡ 1 (mod 4)` lies in
`{5, 13, 17, 25, 29, 37, 41, 53}`. -/
private theorem split_factor_le_56 {k : ℕ} (hk2 : 2 ≤ k) (hk56 : k ≤ 56)
    (hall : ∀ q : ℕ, Nat.Prime q → q ∣ k → q % 4 = 1) :
    k = 5 ∨ k = 13 ∨ k = 17 ∨ k = 25 ∨ k = 29 ∨ k = 37 ∨ k = 41 ∨ k = 53 := by
  by_cases hpk : Nat.Prime k
  · have hk1 : k % 4 = 1 := hall k hpk dvd_rfl
    have hcases : k = 5 ∨ k = 9 ∨ k = 13 ∨ k = 17 ∨ k = 21 ∨ k = 25 ∨ k = 29 ∨
        k = 33 ∨ k = 37 ∨ k = 41 ∨ k = 45 ∨ k = 49 ∨ k = 53 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hpk (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hpk (by norm_num)
    · exact absurd hpk (by norm_num)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd hpk (by norm_num)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact absurd hpk (by norm_num)
    · exact absurd hpk (by norm_num)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · let q₁ := k.minFac
    have hq₁ : Nat.Prime q₁ := Nat.minFac_prime (by omega)
    obtain ⟨m₁, hm₁⟩ : q₁ ∣ k := Nat.minFac_dvd k
    have hq₁_1 : q₁ % 4 = 1 := hall q₁ hq₁ ⟨m₁, hm₁⟩
    have hm₁_gt1 : 1 < m₁ := by
      rcases eq_or_ne m₁ 0 with rfl | _
      · omega
      · rcases eq_or_ne m₁ 1 with rfl | _
        · exact absurd (by simpa using hm₁ : k = q₁) (fun h => hpk (h ▸ hq₁))
        · omega
    let q₂ := m₁.minFac
    have hq₂ : Nat.Prime q₂ := Nat.minFac_prime (by omega)
    have hq₂_dvd : q₂ ∣ k := dvd_trans (Nat.minFac_dvd m₁) ⟨q₁, by rw [hm₁, mul_comm]⟩
    have hq₁_le_q₂ : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂.two_le hq₂_dvd
    have hq₁_5 : 5 ≤ q₁ := by have := hq₁.two_le; omega
    have hm₁_q₂ : q₂ ≤ m₁ := Nat.minFac_le (by omega)
    have hq₁_lt12 : q₁ < 12 := by
      by_contra h12; push_neg at h12
      have h13 : 13 ≤ q₁ := by omega
      have hm13 : 13 ≤ m₁ := le_trans h13 (le_trans hq₁_le_q₂ hm₁_q₂)
      have hp := Nat.mul_le_mul h13 hm13; rw [← hm₁] at hp; omega
    have hq₁_eq5 : q₁ = 5 := by
      have h59 : q₁ = 5 ∨ q₁ = 9 := by omega
      rcases h59 with h5 | h9
      · exact h5
      · rw [h9] at hq₁; exact absurd hq₁ (by norm_num)
    have hm₁_le11 : m₁ ≤ 11 := by rw [hq₁_eq5] at hm₁; omega
    have hm₁_eq5 : m₁ = 5 := by
      have hq₂_5 : 5 ≤ q₂ := hq₁_eq5 ▸ hq₁_le_q₂
      have hq₂_1 : q₂ % 4 = 1 := hall q₂ hq₂ hq₂_dvd
      obtain ⟨r, hr⟩ : q₂ ∣ m₁ := Nat.minFac_dvd m₁
      have hr_pos : 1 ≤ r := by rcases eq_or_ne r 0 with rfl | _ <;> [rw [mul_zero] at hr; skip] <;> omega
      have hq₂_le11 : q₂ ≤ 11 := by have := Nat.mul_le_mul_left q₂ hr_pos; omega
      have hq₂_eq5 : q₂ = 5 := by
        have h59 : q₂ = 5 ∨ q₂ = 9 := by omega
        rcases h59 with h5 | h9
        · exact h5
        · rw [h9] at hq₂; exact absurd hq₂ (by norm_num)
      have hr1 : r = 1 := by
        by_contra hr_ne1
        have hr_gt1 : 1 < r := by omega
        let q₃ := r.minFac
        have hq₃ : Nat.Prime q₃ := Nat.minFac_prime (by omega)
        have hq₃_1 : q₃ % 4 = 1 := hall q₃ hq₃
          (dvd_trans (Nat.minFac_dvd r) ⟨q₁ * q₂, by rw [hm₁, hr]; ring⟩)
        have hq₃_5 : 5 ≤ q₃ := by have := hq₃.two_le; omega
        have hr_5 : 5 ≤ r := le_trans hq₃_5 (Nat.minFac_le (by omega))
        rw [hq₂_eq5] at hr
        omega
      rw [hr, hq₂_eq5, hr1, mul_one]
    exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hm₁, hq₁_eq5, hm₁_eq5]))))

/-- **Exact Algebraic Survivor Theorem up to `8,124`**:
Every primitive magic square center root `R.r11 ≤ 8,124` belongs to the 9-element list
`[5125, 5185, 5365, 5945, 6625, 6845, 7585, 7625, 7685]`. -/
theorem primitive_survivors_le_8124 (R₀ : RootSquare3x3)
    (hpos₀ : R₀.AllPos) (hprim₀ : R₀.IsPrimitive) (hmag₀ : IsMagicSquareOfSquares R₀.toSquare)
    (hle : R₀.r11 ≤ 8124) :
    R₀.r11 ∈ ([5125, 5185, 5365, 5945, 6625, 6845, 7585, 7625, 7685] : List ℕ) := by
  have h5125 : 5125 ≤ R₀.r11 := pure_algebraic_primitive_center_ge_5125 R₀ hpos₀ hprim₀ hmag₀
  have hd5 : 5 ∣ R₀.r11 := five_dvd_primitive_center_of_le_8124 R₀ hpos₀ hprim₀ hmag₀ hle
  have hall1 := (primitive_center_primes_one_mod_four R₀ hpos₀ hprim₀ hmag₀).1
  have hp5 : Nat.Prime 5 := by norm_num
  have s5_branch : ∀ {p : ℕ}, Nat.Prime p → p ∈ ([29, 37, 41, 53, 61] : List ℕ) → p ∣ R₀.r11 →
      R₀.r11 ∈ ([5125, 5185, 5365, 5945, 6625, 6845, 7585, 7625, 7685] : List ℕ) := by
    intro p hp hp_mem hpd
    have hcop5p : Nat.Coprime 5 p := hp5.coprime_iff_not_dvd.mpr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    obtain ⟨k, hk⟩ := hcop5p.mul_dvd_of_dvd_of_dvd hd5 hpd
    have hk0 : k ≠ 0 := fun h0 => Nat.ne_of_gt hpos₀.2.2.2.2.1 (by rw [hk, h0, mul_zero])
    have hk1 : k ≠ 1 := fun h1 => no_magic_square_semiprime_center 5 p hp5 hp R₀.toSquare hmag₀
      (by change (R₀.r11 : ℤ) ^ 2 = ((5 * p : ℕ) : ℤ) ^ 2; rw [hk, h1, mul_one])
    have hp_ge29 : 29 ≤ p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    have hk_le56 : k ≤ 56 := by
      have := Nat.mul_le_mul_right k (show 145 ≤ 5 * p by omega)
      omega
    have hk_cases := split_factor_le_56 (by omega) hk_le56 fun q hq hqk =>
      hall1 q hq (dvd_trans hqk ⟨5 * p, by rw [hk, mul_comm]⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem ⊢
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl <;>
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  by_cases d29 : 29 ∣ R₀.r11
  · exact s5_branch (by norm_num) (by simp) d29
  · by_cases d37 : 37 ∣ R₀.r11
    · exact s5_branch (by norm_num) (by simp) d37
    · by_cases d41 : 41 ∣ R₀.r11
      · exact s5_branch (by norm_num) (by simp) d41
      · by_cases d53 : 53 ∣ R₀.r11
        · exact s5_branch (by norm_num) (by simp) d53
        · by_cases d61 : 61 ∣ R₀.r11
          · exact s5_branch (by norm_num) (by simp) d61
          · exfalso
            obtain ⟨R, u, v, hpos, hprim, hmag, hr11, hv, hvu, _, hsum, hluc⟩ :=
              exists_primitive_normalized_rootSquare R₀ hpos₀ hprim₀ hmag₀
            have hmagL : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc.1 ▸ hmag
            have hmaster := master_step_prod_divisor_natAbs R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc.1
            rw [← hr11] at d29 d37 d41 d53 d61
            obtain ⟨s29, s37, s41, s53, s61⟩ := s5_step_divisors hmagL
            have hp61 : Nat.Prime 61 := by norm_num
            have hD61 : 10874305049245244006400 * 61 ∣ (u * v * (u + v) * (u - v)).natAbs :=
              (hp61.coprime_iff_not_dvd.mpr (by norm_num)).symm.mul_dvd_of_dvd_of_dvd hmaster (s61 d61)
            have h7957 : 7957 < R.r11 := octic_4primes_from_base hv hvu hsum
              (by norm_num : Nat.Prime 29) (by norm_num : Nat.Prime 37)
              (by norm_num : Nat.Prime 41) (by norm_num : Nat.Prime 53)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              hD61 (s29 d29) (s37 d37) (s41 d41) (s53 d53) (by norm_num)
            rw [hr11] at h7957
            obtain ⟨m, hm⟩ := hd5
            have hm_range : 1592 ≤ m ∧ m ≤ 1624 := by omega
            have inert_absurd : ∀ (q : ℕ), Nat.Prime q → q % 4 ≠ 1 → ¬ q ∣ m :=
              fun q hq hq4 hqm => hq4 (hall1 q hq (dvd_trans hqm ⟨5, by rw [hm, mul_comm]⟩))
            have hn2 : ¬ 2 ∣ m := inert_absurd 2 (by norm_num) (by omega)
            have hn3 : ¬ 3 ∣ m := inert_absurd 3 (by norm_num) (by omega)
            have hn7 : ¬ 7 ∣ m := inert_absurd 7 (by norm_num) (by omega)
            have hn11 : ¬ 11 ∣ m := inert_absurd 11 (by norm_num) (by omega)
            have hn19 : ¬ 19 ∣ m := inert_absurd 19 (by norm_num) (by omega)
            have hm_primes : m = 1597 ∨ m = 1601 ∨ m = 1607 ∨ m = 1609 ∨
                m = 1613 ∨ m = 1619 ∨ m = 1621 := by omega
            have hpm : Nat.Prime m := by
              rcases hm_primes with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
            exact no_magic_square_semiprime_center 5 m hp5 hpm R₀.toSquare hmag₀
              (by change (R₀.r11 : ℤ) ^ 2 = ((5 * m : ℕ) : ℤ) ^ 2; rw [hm])

/-! ### 3. Fast Division-Free Euclid–Pythagorean Checker & Exclusion of the 9 Survivors -/

/-- Bounded two-pointer walk finding all ordered pairs `(a, b)` with `a ≤ b` and `a² + b² = q`. -/
def sumTwoSqLoop (q a b : ℕ) (acc : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => acc
  | fuel + 1 =>
    if a < b then
      let s := a * a + b * b
      if s == q then
        sumTwoSqLoop q (a + 1) (b - 1) ((a, b) :: acc) fuel
      else if s < q then
        sumTwoSqLoop q (a + 1) b acc fuel
      else
        sumTwoSqLoop q a (b - 1) acc fuel
    else
      acc

/-- Enumerates all Pythagorean half-step products `p * q = 2 * d² * a * b * (b² - a²)` across an
explicit divisor-quotient-bound table `(d, q, bmax)` (`d * q = c`, `q ≤ bmax²`). -/
def areasFromDivPairs (pairs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  pairs.flatMap fun (d, q, bmax) =>
    (sumTwoSqLoop q 1 bmax [] (2 * bmax)).map fun (a, b) =>
      2 * d * d * a * b * (b * b - a * a)

/-- Tests whether a candidate half-step area list contains `a2 < a1` with `a1 ± a2 ∈ areas`. -/
def hasMagicQuad (areas : List ℕ) : Bool :=
  areas.any fun a1 =>
    areas.any fun a2 =>
      decide (a2 < a1) && areas.contains (a1 + a2) && areas.contains (a1 - a2)

/-- Verifies that every divisor `d ∈ divs` with `5 * d ≤ c` appears in `pairs` with `d * q = c`
and `q ≤ bmax²`. -/
def validDivCover (c : ℕ) (divs : List ℕ) (pairs : List (ℕ × ℕ × ℕ)) : Bool :=
  divs.all fun d =>
    decide (c < 5 * d) ||
      pairs.any fun (d', q, bmax) =>
        decide (d' = d) && decide (d * q = c) && decide (q ≤ bmax * bmax)

private theorem mem_sumTwoSqLoop_of_mem_acc (q : ℕ) :
    ∀ (fuel a b : ℕ) (acc : List (ℕ × ℕ)) {x : ℕ × ℕ},
      x ∈ acc → x ∈ sumTwoSqLoop q a b acc fuel
  | 0, _, _, _, _, hx => hx
  | fuel + 1, a, b, acc, _, hx => by
    unfold sumTwoSqLoop
    dsimp only
    split_ifs
    · exact mem_sumTwoSqLoop_of_mem_acc q fuel (a + 1) (b - 1) (_ :: acc) (List.mem_cons_of_mem _ hx)
    · exact mem_sumTwoSqLoop_of_mem_acc q fuel (a + 1) b acc hx
    · exact mem_sumTwoSqLoop_of_mem_acc q fuel a (b - 1) acc hx
    · exact hx

private theorem mem_sumTwoSqLoop_of_target {q a₀ b₀ : ℕ}
    (hab₀ : a₀ < b₀) (hsq : a₀ * a₀ + b₀ * b₀ = q) :
    ∀ (fuel a b : ℕ) (acc : List (ℕ × ℕ)),
      a ≤ a₀ → b₀ ≤ b → (a₀ - a) + (b - b₀) < fuel →
      (a₀, b₀) ∈ sumTwoSqLoop q a b acc fuel
  | 0, _, _, _, _, _, hfuel => by omega
  | fuel + 1, a, b, acc, ha, hb, hfuel => by
    have hab : a < b := by omega
    unfold sumTwoSqLoop
    rw [if_pos hab]
    dsimp only
    by_cases heq : (a * a + b * b == q) = true
    · rw [if_pos heq]
      have hval : a * a + b * b = q := beq_iff_eq.mp heq
      by_cases ha_eq : a = a₀
      · subst ha_eq
        have hb2 : b * b = b₀ * b₀ := by omega
        have hb_eq : b = b₀ := by
          rcases lt_trichotomy b b₀ with hlt | heq | hgt
          · exfalso
            have h1 := Nat.mul_le_mul_right b (Nat.le_of_lt hlt)
            have h2 := Nat.mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt (Nat.zero_le _) hlt)
            omega
          · exact heq
          · exfalso
            have h1 := Nat.mul_le_mul_right b₀ (Nat.le_of_lt hgt)
            have h2 := Nat.mul_lt_mul_of_pos_left hgt (lt_of_le_of_lt (Nat.zero_le _) hgt)
            omega
        subst hb_eq
        exact mem_sumTwoSqLoop_of_mem_acc q fuel (a + 1) (b - 1) ((a, b) :: acc)
          (List.mem_cons_self _ _)
      · have ha_lt : a < a₀ := by omega
        have hb_gt : b₀ < b := by
          by_contra hle; push_neg at hle
          have := Nat.mul_le_mul hle hle
          have := Nat.mul_lt_mul_of_pos_left ha_lt (by omega : 0 < a₀)
          have := Nat.mul_le_mul_right a (Nat.le_of_lt ha_lt)
          omega
        exact mem_sumTwoSqLoop_of_target hab₀ hsq fuel (a + 1) (b - 1) ((a, b) :: acc)
          (by omega) (by omega) (by omega)
    · rw [if_neg heq]
      have hne : a * a + b * b ≠ q := fun h => heq (beq_iff_eq.mpr h)
      by_cases hlt : a * a + b * b < q
      · rw [if_pos hlt]
        have ha_lt : a < a₀ := by
          by_contra hle; push_neg at hle
          have := Nat.mul_le_mul hle hle
          have := Nat.mul_le_mul hb hb
          omega
        exact mem_sumTwoSqLoop_of_target hab₀ hsq fuel (a + 1) b acc
          (by omega) hb (by omega)
      · rw [if_neg hlt]
        have hgt : q < a * a + b * b := by omega
        have hb_gt : b₀ < b := by
          by_contra hle; push_neg at hle
          have := Nat.mul_le_mul hle hle
          have := Nat.mul_le_mul ha ha
          omega
        exact mem_sumTwoSqLoop_of_target hab₀ hsq fuel a (b - 1) acc
          ha (by omega) (by omega)

/-- Euclid–Pythagorean leg product decomposition: every `0 < p < q` with `p² + q² = c²` (`0 < c`)
yields `d, a, b : ℕ` with `0 < d`, `0 < a`, `a < b`, `d * (a² + b²) = c`, and
`p * q = 2 * d * d * a * b * (b * b - a * a)`. -/
private theorem euclid_leg_product_decomp {c p q : ℕ}
    (_hc : 0 < c) (hp : 0 < p) (hpq : p < q) (hpy : p ^ 2 + q ^ 2 = c ^ 2) :
    ∃ d a b : ℕ, 0 < d ∧ 0 < a ∧ a < b ∧ d * (a * a + b * b) = c ∧
      p * q = 2 * d * d * a * b * (b * b - a * a) := by
  have hpt : PythagoreanTriple (p : ℤ) (q : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    have hZ : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpy
    linarith [show (p : ℤ) * p = (p : ℤ) ^ 2 by ring,
              show (q : ℤ) * q = (q : ℤ) ^ 2 by ring,
              show (c : ℤ) * c = (c : ℤ) ^ 2 by ring]
  obtain ⟨k, m, n, hcases, _⟩ := hpt.classified
  have hc_sq_int : (c : ℤ) ^ 2 = (k * (m ^ 2 + n ^ 2)) ^ 2 := by
    have hZ : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpy
    rcases hcases with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩ <;> [skip; skip] <;>
      (rw [← hZ, hp_eq, hq_eq]; ring)
  have hpq_abs : p * q = 2 * k.natAbs * k.natAbs * m.natAbs * n.natAbs * (m ^ 2 - n ^ 2).natAbs := by
    have hpq_int : ((p * q : ℕ) : ℤ) = 2 * k * k * m * n * (m ^ 2 - n ^ 2) := by
      push_cast
      rcases hcases with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
      · rw [hp_eq, hq_eq]; ring
      · rw [hp_eq, hq_eq]; ring
    have habs := congrArg Int.natAbs hpq_int
    simpa only [Int.natAbs_ofNat, Int.natAbs_mul] using habs
  have hc_eq : c = k.natAbs * (m.natAbs * m.natAbs + n.natAbs * n.natAbs) := by
    have habs := congrArg Int.natAbs hc_sq_int
    rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_ofNat, Int.natAbs_mul] at habs
    have hmn_nonneg : 0 ≤ m ^ 2 + n ^ 2 := by positivity
    have hmn_abs : (m ^ 2 + n ^ 2).natAbs = m.natAbs * m.natAbs + n.natAbs * n.natAbs := by
      have hcast : (((m.natAbs * m.natAbs + n.natAbs * n.natAbs : ℕ) : ℤ)) = m ^ 2 + n ^ 2 := by
        push_cast; rw [← sq, ← sq, sq_abs, sq_abs]
      rw [← hcast, Int.natAbs_ofNat]
    rw [hmn_abs] at habs
    exact sq_eq_sq_nat habs
  have hpq_pos : 0 < p * q := Nat.mul_pos hp (lt_trans hp hpq)
  have hd_pos : 0 < k.natAbs := by
    rcases Nat.eq_zero_or_pos k.natAbs with h0 | hpos
    · rw [h0] at hpq_abs; simp at hpq_abs; omega
    · exact hpos
  have hm_pos : 0 < m.natAbs := by
    rcases Nat.eq_zero_or_pos m.natAbs with h0 | hpos
    · rw [h0] at hpq_abs; simp at hpq_abs; omega
    · exact hpos
  have hn_pos : 0 < n.natAbs := by
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | hpos
    · rw [h0] at hpq_abs; simp at hpq_abs; omega
    · exact hpos
  have hmn_ne : m.natAbs ≠ n.natAbs := by
    intro heq
    have hsub0 : m ^ 2 - n ^ 2 = 0 := by
      rw [← Int.natAbs_sq m, ← Int.natAbs_sq n, heq, sub_self]
    rw [hsub0] at hpq_abs; simp at hpq_abs; omega
  rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
  · refine ⟨k.natAbs, m.natAbs, n.natAbs, hd_pos, hm_pos, hlt, hc_eq.symm, ?_⟩
    have hdiff : (m ^ 2 - n ^ 2).natAbs = n.natAbs * n.natAbs - m.natAbs * m.natAbs := by
      have hle_sq : m.natAbs * m.natAbs ≤ n.natAbs * n.natAbs := Nat.mul_le_mul hlt.le hlt.le
      have hcast : m ^ 2 - n ^ 2 = -(((n.natAbs * n.natAbs - m.natAbs * m.natAbs : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hle_sq]; push_cast; rw [← sq, ← sq, sq_abs, sq_abs]; ring
      rw [hcast, Int.natAbs_neg, Int.natAbs_ofNat]
    rw [hpq_abs, hdiff]
  · refine ⟨k.natAbs, n.natAbs, m.natAbs, hd_pos, hn_pos, hgt, ?_, ?_⟩
    · rw [Nat.add_comm]; exact hc_eq.symm
    · have hdiff : (m ^ 2 - n ^ 2).natAbs = m.natAbs * m.natAbs - n.natAbs * n.natAbs := by
        have hle_sq : n.natAbs * n.natAbs ≤ m.natAbs * m.natAbs := Nat.mul_le_mul hgt.le hgt.le
        have hcast : m ^ 2 - n ^ 2 = ((m.natAbs * m.natAbs - n.natAbs * n.natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle_sq]; push_cast; rw [← sq, ← sq, sq_abs, sq_abs]
        rw [hcast, Int.natAbs_ofNat]
      rw [hpq_abs, hdiff]; ring

private theorem mem_areasFromDivPairs_of_legs {c p q : ℕ} {divs : List ℕ}
    {pairs : List (ℕ × ℕ × ℕ)}
    (hc : 0 < c) (hd_mem : ∀ d : ℕ, d ∣ c → d ∈ divs)
    (hcov : validDivCover c divs pairs = true)
    (hp : 0 < p) (hpq : p < q) (hpy : p ^ 2 + q ^ 2 = c ^ 2) :
    p * q ∈ areasFromDivPairs pairs := by
  obtain ⟨d, a, b, hd_pos, ha_pos, hab, hdq_eq, hpq_eq⟩ := euclid_leg_product_decomp hc hp hpq hpy
  have hd_in : d ∈ divs := hd_mem d ⟨a * a + b * b, hdq_eq.symm⟩
  have h5d : 5 * d ≤ c := by
    have hb2 : 2 ≤ b := by omega
    have hbb4 : 4 ≤ b * b := Nat.mul_le_mul hb2 hb2
    have haa1 : 1 ≤ a * a := Nat.mul_le_mul ha_pos ha_pos
    have hab5 : 5 ≤ a * a + b * b := by omega
    calc 5 * d = d * 5 := Nat.mul_comm 5 d
      _ ≤ d * (a * a + b * b) := Nat.mul_le_mul_left d hab5
      _ = c := hdq_eq
  have hd_cov := (List.all_eq_true.mp hcov) d hd_in
  have hnot_lt : decide (c < 5 * d) = false := decide_eq_false (by omega)
  rw [hnot_lt, Bool.false_or] at hd_cov
  obtain ⟨⟨d', q_val, bmax⟩, hp_in, hp_ok⟩ := List.any_eq_true.mp hd_cov
  rcases Bool.and_eq_true_iff.mp hp_ok with ⟨hp_ok1, hqbmax_b⟩
  rcases Bool.and_eq_true_iff.mp hp_ok1 with ⟨hd'_b, hdq_b⟩
  have hd'_eq : d' = d := of_decide_eq_true hd'_b
  have hdq_val : d * q_val = c := of_decide_eq_true hdq_b
  have hqbmax : q_val ≤ bmax * bmax := of_decide_eq_true hqbmax_b
  subst d'
  have hq_eq : a * a + b * b = q_val :=
    Nat.eq_of_mul_eq_mul_left hd_pos (hdq_eq.trans hdq_val.symm)
  have hb_le : b ≤ bmax := by
    by_contra hgt; push_neg at hgt
    have hle1 : bmax + 1 ≤ b := by omega
    have hmul : (bmax + 1) * (bmax + 1) ≤ b * b := Nat.mul_le_mul hle1 hle1
    have hstep : bmax * bmax < (bmax + 1) * (bmax + 1) := by
      calc bmax * bmax < bmax * bmax + 2 * bmax + 1 := by omega
        _ = (bmax + 1) * (bmax + 1) := by ring
    omega
  have hfuel : (a - 1) + (bmax - b) < 2 * bmax := by omega
  have hmem_loop : (a, b) ∈ sumTwoSqLoop q_val 1 bmax [] (2 * bmax) :=
    mem_sumTwoSqLoop_of_target hab hq_eq (2 * bmax) 1 bmax [] ha_pos hb_le hfuel
  unfold areasFromDivPairs
  rw [List.mem_flatMap]
  refine ⟨(d, q_val, bmax), hp_in, List.mem_map.mpr ⟨(a, b), hmem_loop, hpq_eq.symm⟩⟩

private theorem not_magic_of_validDivCover {c : ℕ} {divs : List ℕ} {pairs : List (ℕ × ℕ × ℕ)}
    (hc : 0 < c) (hd_mem : ∀ d : ℕ, d ∣ c → d ∈ divs)
    (hcov : validDivCover c divs pairs = true)
    (hquad : hasMagicQuad (areasFromDivPairs pairs) = false) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, t1, t2, t3, t4, _, hdist, hsum, hdiff⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  let areas := areasFromDivPairs pairs
  have m1 : p₁ * q₁ ∈ areas := mem_areasFromDivPairs_of_legs hc hd_mem hcov t1.1 t1.2.1 t1.2.2
  have m2 : p₂ * q₂ ∈ areas := mem_areasFromDivPairs_of_legs hc hd_mem hcov t2.1 t2.2.1 t2.2.2
  have m3 : p₃ * q₃ ∈ areas := mem_areasFromDivPairs_of_legs hc hd_mem hcov t3.1 t3.2.1 t3.2.2
  have m4 : p₄ * q₄ ∈ areas := mem_areasFromDivPairs_of_legs hc hd_mem hcov t4.1 t4.2.1 t4.2.2
  have hne12 : p₁ * q₁ ≠ p₂ * q₂ := fun h => hdist.1 (by rw [mul_assoc, h, ← mul_assoc])
  have hp4q4_pos : 0 < p₄ * q₄ := Nat.mul_pos t4.1 (lt_trans t4.1 t4.2.1)
  have htrue : hasMagicQuad areas = true := by
    unfold hasMagicQuad
    rw [List.any_eq_true]
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · refine ⟨p₂ * q₂, m2, List.any_eq_true.mpr ⟨p₁ * q₁, m1, ?_⟩⟩
      have hd_eq : p₄ * q₄ = p₂ * q₂ - p₁ * q₁ := by
        rcases hdiff with hbad | hok
        · omega
        · exact hok
      simp [hlt]
      exact ⟨by rw [Nat.add_comm, ← hsum]; exact m3, by rw [← hd_eq]; exact m4⟩
    · refine ⟨p₁ * q₁, m1, List.any_eq_true.mpr ⟨p₂ * q₂, m2, ?_⟩⟩
      have hd_eq : p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
        rcases hdiff with hok | hbad
        · exact hok
        · omega
      simp [hgt]
      exact ⟨by rw [← hsum]; exact m3, by rw [← hd_eq]; exact m4⟩
  exact Bool.false_ne_true (hquad.symm.trans htrue)

private theorem dvd_prime_mul_list {d p n : ℕ} {L : List ℕ}
    (hp : Nat.Prime p) (hL : ∀ x : ℕ, x ∣ n → x ∈ L) (hd : d ∣ p * n) :
    d ∈ L ++ L.map (p * ·) := by
  rw [List.mem_append]
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd d p) (Nat.gcd_dvd_right d p) with hg1 | hgp
  · exact Or.inl (hL d (Nat.Coprime.dvd_of_dvd_mul_left hg1 hd))
  · obtain ⟨k, rfl⟩ : p ∣ d := hgp ▸ Nat.gcd_dvd_left d p
    have hkn : k ∣ n := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
    exact Or.inr (List.mem_map.mpr ⟨k, hL k hkn, rfl⟩)

private def divs3 (p q r : ℕ) : List ℕ :=
  let l1 := [1, r]
  let l2 := l1 ++ l1.map (q * ·)
  l2 ++ l2.map (p * ·)

private def divs4 (p q r s : ℕ) : List ℕ :=
  let l3 := divs3 q r s
  l3 ++ l3.map (p * ·)

private theorem mem_divs3 {d p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hd : d ∣ p * (q * r)) : d ∈ divs3 p q r := by
  refine dvd_prime_mul_list hp (fun x hx => dvd_prime_mul_list hq ?_ hx) hd
  intro y hy
  rcases hr.eq_one_or_self_of_dvd y hy with rfl | rfl <;> simp

private theorem mem_divs4 {d p q r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hd : d ∣ p * (q * (r * s))) : d ∈ divs4 p q r s :=
  dvd_prime_mul_list hp (fun _ hx => mem_divs3 hq hr hs hx) hd

/-- Unconditional pure-kernel impossibility of center `5125²` (`5125 = 5³ × 41`). -/
theorem no_magic_square_center_5125 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5125 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5125) (divs := divs4 5 5 5 41)
    (pairs := [(1, 5125, 72), (5, 1025, 33), (25, 205, 15), (41, 125, 12),
               (125, 41, 7), (205, 25, 5), (1025, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `5185²` (`5185 = 5 × 17 × 61`). -/
theorem no_magic_square_center_5185 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5185 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5185) (divs := divs3 5 17 61)
    (pairs := [(1, 5185, 73), (5, 1037, 33), (17, 305, 18), (61, 85, 10),
               (85, 61, 8), (305, 17, 5), (1037, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `5365²` (`5365 = 5 × 29 × 37`). -/
theorem no_magic_square_center_5365 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5365 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5365) (divs := divs3 5 29 37)
    (pairs := [(1, 5365, 74), (5, 1073, 33), (29, 185, 14), (37, 145, 13),
               (145, 37, 7), (185, 29, 6), (1073, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `5945²` (`5945 = 5 × 29 × 41`). -/
theorem no_magic_square_center_5945 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5945 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5945) (divs := divs3 5 29 41)
    (pairs := [(1, 5945, 78), (5, 1189, 35), (29, 205, 15), (41, 145, 13),
               (145, 41, 7), (205, 29, 6), (1189, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `6625²` (`6625 = 5³ × 53`). -/
theorem no_magic_square_center_6625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (6625 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 6625) (divs := divs4 5 5 5 53)
    (pairs := [(1, 6625, 82), (5, 1325, 37), (25, 265, 17), (53, 125, 12),
               (125, 53, 8), (265, 25, 5), (1325, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `6845²` (`6845 = 5 × 37²`). -/
theorem no_magic_square_center_6845 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (6845 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 6845) (divs := divs3 5 37 37)
    (pairs := [(1, 6845, 83), (5, 1369, 37), (37, 185, 14), (185, 37, 7), (1369, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `7585²` (`7585 = 5 × 37 × 41`). -/
theorem no_magic_square_center_7585 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (7585 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 7585) (divs := divs3 5 37 41)
    (pairs := [(1, 7585, 88), (5, 1517, 39), (37, 205, 15), (41, 185, 14),
               (185, 41, 7), (205, 37, 7), (1517, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `7625²` (`7625 = 5³ × 61`). -/
theorem no_magic_square_center_7625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (7625 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 7625) (divs := divs4 5 5 5 61)
    (pairs := [(1, 7625, 88), (5, 1525, 40), (25, 305, 18), (61, 125, 12),
               (125, 61, 8), (305, 25, 5), (1525, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Unconditional pure-kernel impossibility of center `7685²` (`7685 = 5 × 29 × 53`). -/
theorem no_magic_square_center_7685 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (7685 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 7685) (divs := divs3 5 29 53)
    (pairs := [(1, 7685, 88), (5, 1537, 40), (29, 265, 17), (53, 145, 13),
               (145, 53, 8), (265, 29, 6), (1537, 5, 3)])
    (by omega)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-! ### 4. Main Universal Pure-Kernel Bounds (`8,124 < c`, `8,000 < c`, `64,000,000 < S.a11`) -/

/-- **Pure-Kernel Primitive Center Bound (`8,124 < R.r11`)**. -/
theorem pure_no_primitive_magic_center_le_8124 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    8124 < R.r11 := by
  by_contra hle
  push_neg at hle
  have hmem := primitive_survivors_le_8124 R hpos hprim hmag hle
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rcases hmem with h | h | h | h | h | h | h | h | h
  · exact no_magic_square_center_5125 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_5185 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_5365 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_5945 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_6625 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_6845 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_7585 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_7625 R.toSquare hmag (by rw [ha11, h]; norm_num)
  · exact no_magic_square_center_7685 R.toSquare hmag (by rw [ha11, h]; norm_num)

/-- **Pure-Kernel Primitive Center Bound (`8,000 < R.r11`)**. -/
theorem pure_no_primitive_magic_center_le_8000 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    8000 < R.r11 := by
  have h := pure_no_primitive_magic_center_le_8124 R hpos hprim hmag
  omega

/-- **Pure-Kernel Universal Center Root Bound (`8,124 < c`, `8,125 ≤ c`, zero `native_decide`)**. -/
theorem pure_no_magic_square_center_root_le_8124 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 8124 < c := by
  intro S hS c hcen
  obtain ⟨R₀, R, g, _, hR₀_eq, hpos, hprim, hmag, hg_pos, _, _, _, _, hr_eq, _, _, _⟩ :=
    exists_primitive_of_magic_explicit S hS
  have hc_eq : c = R₀.r11 := by
    have hsq : ((R₀.r11 : ℤ) ^ 2) = (c : ℤ) ^ 2 := by
      calc (R₀.r11 : ℤ) ^ 2 = R₀.toSquare.a11 := rfl
        _ = S.a11 := congrArg Square3x3.a11 hR₀_eq
        _ = (c : ℤ) ^ 2 := hcen
    have hnat : R₀.r11 ^ 2 = c ^ 2 := by exact_mod_cast hsq
    exact (sq_eq_sq_nat hnat).symm
  have hprim_gt : 8124 < R.r11 := pure_no_primitive_magic_center_le_8124 R hpos hprim hmag
  have hr_ge : R.r11 ≤ R₀.r11 := by
    rw [hr_eq]
    exact Nat.le_mul_of_pos_left R.r11 hg_pos
  omega

/-- **Pure-Kernel Universal Center Root Bound (`8,000 < c`, zero `native_decide`)**. -/
theorem pure_no_magic_square_center_root_le_8000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 8000 < c := by
  intro S hS c hcen
  have h := pure_no_magic_square_center_root_le_8124 S hS c hcen
  omega

/-- **Sharp Pure-Kernel Universal Center Entry Bound (`66,015,625 ≤ S.a11`, `8,125²`)**. -/
theorem pure_center_entry_ge_66015625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 66015625 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _, hS_eq, _⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 8124 < R.r11 := pure_no_magic_square_center_root_le_8124 S hS R.r11 ha11
  have hc_int : (8125 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Pure-Kernel Universal Center Entry Bound (`64,000,000 < S.a11`, `8,000²`)**. -/
theorem pure_center_entry_gt_64000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 64000000 < S.a11 := by
  intro S hS
  have h := pure_center_entry_ge_66015625 S hS
  linarith

/-- **Sharp Pure-Kernel Universal Magic Sum Bound (`198,046,875 ≤ M`, `3 × 8,125²`)**. -/
theorem pure_magic_sum_ge_198046875 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 198046875 ≤ M := by
  intro S M hS hM
  have hcen : 66015625 ≤ S.a11 := pure_center_entry_ge_66015625 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- **Pure-Kernel Universal Magic Sum Bound (`192,000,000 < M`, `3 × 8,000²`)**. -/
theorem pure_magic_sum_gt_192000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 192000000 < M := by
  intro S M hS hM
  have h := pure_magic_sum_ge_198046875 S M hS hM
  linarith

/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has
`S.a11 ≤ 64,000,000` (`8,000²`), proved with standard Lean axioms only. -/
theorem pure_not_exists_magic_square_center_le_64000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 64000000 := by
  rintro ⟨S, hS, hle⟩
  have hgt := pure_center_entry_gt_64000000 S hS
  linarith

/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has magic sum
`M ≤ 192,000,000` (`3 × 8,000²`), proved with standard Lean axioms only. -/
theorem pure_not_exists_magic_square_sum_le_192000000 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ, IsMagicSquareOfSquares S ∧ IsMagicSum S M ∧ M ≤ 192000000 := by
  rintro ⟨S, M, hS, hM, hle⟩
  have hgt := pure_magic_sum_gt_192000000 S M hS hM
  linarith

end MagicSquared.Synthesis.PureAlgebraicBound8000
