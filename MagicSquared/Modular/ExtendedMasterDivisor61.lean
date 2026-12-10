import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.EntryBounds
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Modular.FiveAdicValuations
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Modular.Mod71And79
import MagicSquared.Modular.Mod81Steps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extended Master Step-Product Divisors and Pure-Algebraic Lower Bound (`c ≥ 3508`)

Synthesizing `MasterStepDivisor` (`10,874,305,049,245,244,006,400 ∣ P`), `FiveAdicValuations`
(`5 ^ 3 ∣ c * P`, `5 ^ 4 ∣ C * P`), split-prime dichotomies `Mod29`, `Mod37`, `Mod41`, `Mod53`,
`Mod61` (`142,229,369 = 29 * 37 * 41 * 53 * 61 ∣ c * P`), `Mod71And79` (`5609 ∣ P * edgeProd`),
and `Mod81Steps` (`3 ^ 9 = 19,683 ∣ P` when `9 ∣ u ∧ 9 ∣ v`), together with the exact octic SOS
envelope `108 * P ^ 2 ≤ (u + v) ^ 8 < C ^ 8`:
- `663,332,608,003,959,884,390,400 = 61 * masterStepProdDivisor ∣ C * P` (and `∣ P` if `61 ∤ C`).
- `7,733,227,727,338,324,906,406,519,808,000 ∣ (c : ℤ) * u * v * (u + v) * (u - v)`.
- `38,666,138,636,691,624,532,032,599,040,000 ∣ C * u * v * (u + v) * (u - v)`.
- **Unconditional pure-algebraic lower bounds (zero candidate enumeration, zero `native_decide`)**:
  `3507 < c` (`3508 ≤ c`), `12,306,064 ≤ S.a11`, and `36,918,192 ≤ M` (and `5715 < c` if `9 ∣ u, v`).
-/

namespace MagicSquared.Modular.ExtendedMasterDivisor61

open MagicSquared.Ultrametric
open MagicSquared.Modular.MasterStepDivisor

/-- `61 * masterStepProdDivisor = 663,332,608,003,959,884,390,400`. -/
def extendedStep61Divisor : ℤ := 663332608003959884390400

/-- Product of the five split-prime center-or-step divisors `29 * 37 * 41 * 53 * 61 = 142,229,369`. -/
def splitFivePrimesProd : ℤ := 142229369

/-- Extended center-root diagonal-step divisor `29 * 37 * masterUVDivisor = 63,769,002,897,600`. -/
def extendedCenterRootUVDivisor : ℤ := 63769002897600

/-- Master universal divisor of `(c : ℤ) * u * v * (u + v) * (u - v)` (`S.a11 = c²`):
`2^13 * 3^5 * 5^3 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 61 * 67`
`= 7,733,227,727,338,324,906,406,519,808,000`. -/
def extendedCenterRootStepDivisor : ℤ := 7733227727338324906406519808000

/-- Master universal divisor of `C * u * v * (u + v) * (u - v)`:
`2^13 * 3^5 * 5^4 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 61 * 67`
`= 38,666,138,636,691,624,532,032,599,040,000`. -/
def extendedCenterSqStepDivisor : ℤ := 38666138636691624532032599040000

/-- Mod-81 second-branch (`9 ∣ u ∧ 9 ∣ v`) divisor `81 * extendedCenterRootStepDivisor`
`= 626,391,445,914,404,317,418,928,104,448,000`. -/
def mod81UpgradedCenterRootStepDivisor : ℤ := 626391445914404317418928104448000

theorem extendedCenterRootStepDivisor_factorization :
    (2 : ℤ) ^ 13 * 3 ^ 5 * 5 ^ 3 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 *
      29 * 31 * 37 * 41 * 43 * 47 * 53 * 61 * 67 = extendedCenterRootStepDivisor := rfl

theorem extendedCenterSqStepDivisor_factorization :
    (2 : ℤ) ^ 13 * 3 ^ 5 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 *
      29 * 31 * 37 * 41 * 43 * 47 * 53 * 61 * 67 = extendedCenterSqStepDivisor := rfl

private theorem mul_dvd_of_bezout {m k n x y : ℤ} (hbez : x * m + y * k = 1)
    (hm : m ∣ n) (hk : k ∣ n) : (m * k) ∣ n := by
  rcases hm with ⟨a, ha⟩; rcases hk with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  calc n = (x * m + y * k) * n := by rw [hbez]; ring
    _ = x * m * n + y * k * n := by ring
    _ = x * m * (k * b) + y * k * (m * a) :=
      congrArg₂ (· + ·) (congrArg (x * m * ·) hb) (congrArg (y * k * ·) ha)
    _ = m * k * (x * b + y * a) := by ring

private theorem dvd_mul_of_or {d a b : ℤ} (h : d ∣ a ∨ d ∣ b) : d ∣ a * b :=
  h.elim (fun ha => dvd_mul_of_dvd_left ha b) (fun hb => dvd_mul_of_dvd_right hb a)

private theorem dvd_step_prod_of_or {d u v : ℤ}
    (h : d ∣ u ∨ d ∣ v ∨ d ∣ (u + v) ∨ d ∣ (u - v)) : d ∣ u * v * (u + v) * (u - v) := by
  rcases h with hu | hv | hadd | hsub
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hadd (u * v)) (u - v)
  · exact dvd_mul_of_dvd_right hsub (u * v * (u + v))

private theorem prime_dvd_of_dvd_sq (p : ℕ) (hsq0 : ∀ r : ZMod p, r ^ 2 = 0 → r = 0)
    {c : ℤ} (hdvd : (p : ℤ) ∣ c ^ 2) : (p : ℤ) ∣ c := by
  have hz : ((c ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (hsq0 (c : ZMod p) (by simpa using hz))

private theorem sq0_5 : ∀ r : ZMod 5, r ^ 2 = 0 → r = 0 := by decide
private theorem sq0_29 : ∀ r : ZMod 29, r ^ 2 = 0 → r = 0 := by decide
private theorem sq0_37 : ∀ r : ZMod 37, r ^ 2 = 0 → r = 0 := by decide
private theorem sq0_41 : ∀ r : ZMod 41, r ^ 2 = 0 → r = 0 := by decide
private theorem sq0_53 : ∀ r : ZMod 53, r ^ 2 = 0 → r = 0 := by decide
private theorem sq0_61 : ∀ r : ZMod 61, r ^ 2 = 0 → r = 0 := by decide

/-- Incorporating `Mod61`: `663,332,608,003,959,884,390,400 ∣ C * u * v * (u + v) * (u - v)`,
and when `¬ (61 : ℤ) ∣ C`, `663,332,608,003,959,884,390,400 ∣ u * v * (u + v) * (u - v)`. -/
theorem extended_61_center_step_divisor (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    extendedStep61Divisor ∣ C * u * v * (u + v) * (u - v) ∧
    (¬ (61 : ℤ) ∣ C → extendedStep61Divisor ∣ u * v * (u + v) * (u - v)) := by
  have hm := master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl
  have hmC : masterStepProdDivisor ∣ C * u * v * (u + v) * (u - v) := by
    rw [show C * u * v * (u + v) * (u - v) = C * (u * v * (u + v) * (u - v)) by ring]
    exact dvd_mul_of_dvd_right hm C
  have h61C := Mod61.lucas_dvd_61_product_of_magic C u v hmag
  refine ⟨by simpa [extendedStep61Divisor] using
      mul_dvd_of_bezout (x := 26) (y := -4634949693120923674859) rfl hmC h61C, fun hnC => ?_⟩
  have h61s := Mod61.lucas_dvd_61_step_prod_of_not_dvd_center C u v hmag.2.2 hnC
  simpa [extendedStep61Divisor] using
    mul_dvd_of_bezout (x := 26) (y := -4634949693120923674859) rfl hm h61s

/-- All five split primes `29, 37, 41, 53, 61` (`product = 142,229,369`) divide both
`C * (u * v * (u + v) * (u - v))` and (when `C = c ^ 2`) `c * (u * v * (u + v) * (u - v))`. -/
theorem split_five_primes_dvd_center_step_prod (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    splitFivePrimesProd ∣ C * (u * v * (u + v) * (u - v)) ∧
    ∀ c : ℤ, C = c ^ 2 → splitFivePrimesProd ∣ c * (u * v * (u + v) * (u - v)) := by
  set P := u * v * (u + v) * (u - v)
  have o29 : (29 : ℤ) ∣ C ∨ (29 : ℤ) ∣ P :=
    (Mod29.lucas_dvd_29_of_allPositiveSquares C u v h).imp id fun h2 =>
      dvd_step_prod_of_or (h2.imp id Or.inl)
  have o37 : (37 : ℤ) ∣ C ∨ (37 : ℤ) ∣ P :=
    (Mod37.lucas_dvd_37_of_allPositiveSquares C u v h).imp id fun h2 =>
      dvd_step_prod_of_or (h2.imp id Or.inl)
  have o41 : (41 : ℤ) ∣ C ∨ (41 : ℤ) ∣ P :=
    (Mod41.lucas_mod41_dichotomy_int C u v h).imp And.left dvd_step_prod_of_or
  have o53 : (53 : ℤ) ∣ C ∨ (53 : ℤ) ∣ P :=
    (Mod53.lucas_dvd_53_of_allPositiveSquares C u v h).imp id dvd_step_prod_of_or
  have o61 : (61 : ℤ) ∣ C ∨ (61 : ℤ) ∣ P :=
    (Mod61.lucas_mod61_dichotomy_int C u v h).imp id dvd_step_prod_of_or
  have combine : ∀ {N : ℤ}, (29 : ℤ) ∣ N → (37 : ℤ) ∣ N → (41 : ℤ) ∣ N →
      (53 : ℤ) ∣ N → (61 : ℤ) ∣ N → splitFivePrimesProd ∣ N := by
    intro N h29 h37 h41 h53 h61
    have d1 : (1073 : ℤ) ∣ N := by simpa using mul_dvd_of_bezout (x := -14) (y := 11) rfl h29 h37
    have d2 : (43993 : ℤ) ∣ N := by simpa using mul_dvd_of_bezout (x := 6) (y := -157) rfl d1 h41
    have d3 : (2331629 : ℤ) ∣ N := by simpa using mul_dvd_of_bezout (x := 18) (y := -14941) rfl d2 h53
    simpa [splitFivePrimesProd] using mul_dvd_of_bezout (x := -7) (y := 267564) rfl d3 h61
  refine ⟨combine (dvd_mul_of_or o29) (dvd_mul_of_or o37) (dvd_mul_of_or o41)
    (dvd_mul_of_or o53) (dvd_mul_of_or o61), fun c hc => ?_⟩
  subst hc
  exact combine
    (dvd_mul_of_or (o29.imp (prime_dvd_of_dvd_sq 29 sq0_29) id))
    (dvd_mul_of_or (o37.imp (prime_dvd_of_dvd_sq 37 sq0_37) id))
    (dvd_mul_of_or (o41.imp (prime_dvd_of_dvd_sq 41 sq0_41) id))
    (dvd_mul_of_or (o53.imp (prime_dvd_of_dvd_sq 53 sq0_53) id))
    (dvd_mul_of_or (o61.imp (prime_dvd_of_dvd_sq 61 sq0_61) id))

/-- Upgraded 5-adic divisors via `FiveAdicValuations.five_adic_mod25_dichotomy`:
`625 = 5 ^ 4 ∣ C * P` and (when `C = c ^ 2`) `125 = 5 ^ 3 ∣ c * P`. -/
theorem five_adic_upgraded_center_step_divisors (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (625 : ℤ) ∣ C * (u * v * (u + v) * (u - v)) ∧
    ∀ c : ℤ, C = c ^ 2 → (125 : ℤ) ∣ c * (u * v * (u + v) * (u - v)) := by
  set P := u * v * (u + v) * (u - v)
  have hm := master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl
  have h25P : (25 : ℤ) ∣ P := dvd_trans ⟨434972201969809760256, rfl⟩ hm
  obtain ⟨_, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct C u v hmag.2.1
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) hadd0) hsub0
  rcases FiveAdicValuations.five_adic_mod25_dichotomy hmag with ⟨_, hsum4⟩ | ⟨hC25, _⟩
  · have hvp4 : 4 ≤ vp 5 P := by
      rwa [FiveAdicValuations.vp_five_step_prod hu0 hv0 hadd0 hsub0]
    have h625P : (625 : ℤ) ∣ P := by
      simpa using (pow_dvd_iff_le_vp (by decide : Nat.Prime 5) hP0 4).mpr hvp4
    exact ⟨dvd_mul_of_dvd_right h625P C,
      fun c _ => dvd_mul_of_dvd_right (dvd_trans ⟨5, rfl⟩ h625P) c⟩
  · refine ⟨by simpa using mul_dvd_mul hC25 h25P, fun c hc => ?_⟩
    subst hc
    have h5c : (5 : ℤ) ∣ c := prime_dvd_of_dvd_sq 5 sq0_5 (dvd_trans ⟨5, rfl⟩ hC25)
    simpa using mul_dvd_mul h5c h25P

/-- Extended diagonal-step divisor: `63,769,002,897,600 = 29 * 37 * masterUVDivisor ∣ c * u * v`. -/
theorem extended_center_root_uv_divisor (C u v c : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) (hc : C = c ^ 2) :
    extendedCenterRootUVDivisor ∣ c * u * v := by
  have huv : masterUVDivisor ∣ c * (u * v) :=
    dvd_mul_of_dvd_right (master_uv_divisor_of_magic (lucasSquare C u v) C u v hmag rfl) c
  have o29 : (29 : ℤ) ∣ c ∨ (29 : ℤ) ∣ u * v :=
    (Mod29.lucas_dvd_29_of_allPositiveSquares C u v hmag.2.2).imp
      (fun hC => prime_dvd_of_dvd_sq 29 sq0_29 (hc ▸ hC)) dvd_mul_of_or
  have o37 : (37 : ℤ) ∣ c ∨ (37 : ℤ) ∣ u * v :=
    (Mod37.lucas_dvd_37_of_allPositiveSquares C u v hmag.2.2).imp
      (fun hC => prime_dvd_of_dvd_sq 37 sq0_37 (hc ▸ hC)) dvd_mul_of_or
  have h1073 : (1073 : ℤ) ∣ c * (u * v) := by
    simpa using mul_dvd_of_bezout (x := -14) (y := 11) rfl (dvd_mul_of_or o29) (dvd_mul_of_or o37)
  rw [mul_assoc]
  simpa [extendedCenterRootUVDivisor] using
    mul_dvd_of_bezout (x := -166) (y := 9194291537) rfl huv h1073

/-- **Extended Center-Squared × Step-Product Universal Divisor (`3.8666 × 10³¹`)**:
`38,666,138,636,691,624,532,032,599,040,000 ∣ C * u * v * (u + v) * (u - v)`. -/
theorem extended_center_sq_step_divisor (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    extendedCenterSqStepDivisor ∣ C * u * v * (u + v) * (u - v) := by
  set P := u * v * (u + v) * (u - v)
  have hm := master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl
  have hno5 : (434972201969809760256 : ℤ) ∣ C * P :=
    dvd_mul_of_dvd_right (dvd_trans ⟨25, rfl⟩ hm) C
  have h625 : (625 : ℤ) ∣ C * P := (five_adic_upgraded_center_step_divisors C u v hmag).1
  have hsp : splitFivePrimesProd ∣ C * P := (split_five_primes_dvd_center_step_prod C u v hmag.2.2).1
  have d1 : (271857626231131100160000 : ℤ) ∣ C * P := by
    simpa using mul_dvd_of_bezout (x := 271) (y := -188603946774109512047) rfl hno5 h625
  rw [show C * u * v * (u + v) * (u - v) = C * P by ring]
  simpa [extendedCenterSqStepDivisor] using
    mul_dvd_of_bezout (x := -50606736) (y := 96729861188272068950729) rfl d1 hsp

/-- **Extended Center-Root × Step-Product Universal Divisor (`7.7332 × 10³⁰`)**:
Whenever `C = c ^ 2`, `7,733,227,727,338,324,906,406,519,808,000 ∣ c * u * v * (u + v) * (u - v)`. -/
theorem extended_center_root_step_divisor (C u v c : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) (hc : C = c ^ 2) :
    extendedCenterRootStepDivisor ∣ c * u * v * (u + v) * (u - v) := by
  set P := u * v * (u + v) * (u - v)
  have hm := master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl
  have hno5 : (434972201969809760256 : ℤ) ∣ c * P :=
    dvd_mul_of_dvd_right (dvd_trans ⟨25, rfl⟩ hm) c
  have h125 : (125 : ℤ) ∣ c * P := (five_adic_upgraded_center_step_divisors C u v hmag).2 c hc
  have hsp : splitFivePrimesProd ∣ c * P :=
    (split_five_primes_dvd_center_step_prod C u v hmag.2.2).2 c hc
  have d1 : (54371525246226220032000 : ℤ) ∣ c * P := by
    simpa using mul_dvd_of_bezout (x := 21) (y := -73075329930928039723) rfl hno5 h125
  rw [show c * u * v * (u + v) * (u - v) = c * P by ring]
  simpa [extendedCenterRootStepDivisor] using
    mul_dvd_of_bezout (x := 31425058) (y := -12013189304180371113271) rfl d1 hsp

/-- Synthesizing `Mod71And79`: `5609 = 71 * 79` divides the product of the 4 steps and 4 edge entries. -/
theorem mod71_79_step_edge_product_divisor (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (5609 : ℤ) ∣ (u * v * (u + v) * (u - v)) *
      ((C + u + v) * (C + u - v) * (C - u + v) * (C - u - v)) := by
  have h71 := dvd_mul_of_or (Mod71And79.seventy_one_dvd_step_prod_or_edge_prod C u v h)
  have h79 := dvd_mul_of_or (Mod71And79.seventy_nine_dvd_step_prod_or_edge_prod C u v h)
  simpa using mul_dvd_of_bezout (x := -10) (y := 9) rfl h71 h79

/-- Synthesizing `Mod81Steps`: either `[vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count 1 = 3`,
or `9 ∣ u ∧ 9 ∣ v` and `mod81UpgradedCenterRootStepDivisor ∣ c * u * v * (u + v) * (u - v)`. -/
theorem mod81_dichotomy_extended_divisor (C u v c : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) (hc : C = c ^ 2) :
    ([vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count 1 = 3) ∨
    ((9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v ∧
      mod81UpgradedCenterRootStepDivisor ∣ c * u * v * (u + v) * (u - v)) := by
  set P := u * v * (u + v) * (u - v)
  rcases Mod81Steps.three_adic_valuation_dichotomy_of_magic C u v hmag with
    ⟨_, hcnt, _⟩ | ⟨_, hu9, hv9, _, h19683⟩
  · exact Or.inl hcnt
  · right
    have hext : extendedCenterRootStepDivisor ∣ c * P := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact extended_center_root_step_divisor C u v c hmag hc
    have hno3 : (31823982417030143647763456000 : ℤ) ∣ c * P := dvd_trans ⟨243, rfl⟩ hext
    have h3_9 : (19683 : ℤ) ∣ c * P := dvd_mul_of_dvd_right h19683 c
    refine ⟨hu9, hv9, ?_⟩
    rw [show c * u * v * (u + v) * (u - v) = c * P by ring]
    simpa [mod81UpgradedCenterRootStepDivisor] using
      mul_dvd_of_bezout (x := -3430) (y := 5545712528090910568095750347) rfl hno3 h3_9

/-- Exact octic sum-of-squares envelope identity:
`(u + v)^8 - 108 * (u * v * (u + v) * (u - v))^2 = (u + v)^2 * (u^2 - 4*u*v + v^2)^2 * (u^2 + 14*u*v + v^2)`. -/
theorem step_prod_octic_sos_identity (u v : ℤ) :
    (u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by ring

/-- Universal octic step-product inequality for `0 ≤ u, 0 ≤ v`:
`108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8`. -/
theorem step_prod_sq_mul_108_le_sum_pow_eight {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8 := by
  have h1 : 0 ≤ (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ u ^ 2 + 14 * u * v + v ^ 2 := by
    have huv : 0 ≤ u * v := mul_nonneg hu hv
    linarith [sq_nonneg u, sq_nonneg v]
  linarith [step_prod_octic_sos_identity u v, mul_nonneg h1 h2]

private theorem sq_lt_sq_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  linarith [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring,
    mul_pos (show 0 < b - a by linarith) (show 0 < b + a by linarith)]

private theorem pow8_lt_pow8_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : a ^ 8 < b ^ 8 := by
  have h2 := sq_lt_sq_nonneg ha hab
  have h4 := sq_lt_sq_nonneg (sq_nonneg a) h2
  have h8 := sq_lt_sq_nonneg (sq_nonneg (a ^ 2)) h4
  linarith [show ((a ^ 2) ^ 2) ^ 2 = a ^ 8 by ring, show ((b ^ 2) ^ 2) ^ 2 = b ^ 8 by ring]

private theorem pow18_le_pow18_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 18 ≤ b ^ 18 := by
  have sq_le : ∀ {x y : ℤ}, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2 := fun {x y} hx hxy => by
    linarith [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring,
      mul_nonneg (show 0 ≤ y - x by linarith) (show 0 ≤ y + x by linarith)]
  have h2 := sq_le ha hab
  have h4 := sq_le (sq_nonneg a) h2
  have h8 := sq_le (sq_nonneg (a ^ 2)) h4
  have h16 := sq_le (sq_nonneg ((a ^ 2) ^ 2)) h8
  have h18 : (((a ^ 2) ^ 2) ^ 2) ^ 2 * a ^ 2 ≤ (((b ^ 2) ^ 2) ^ 2) ^ 2 * b ^ 2 := by
    have t1 := mul_le_mul_of_nonneg_right h16 (sq_nonneg a)
    have t2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (((b ^ 2) ^ 2) ^ 2))
    linarith
  linarith [show (((a ^ 2) ^ 2) ^ 2) ^ 2 * a ^ 2 = a ^ 18 by ring,
    show (((b ^ 2) ^ 2) ^ 2) ^ 2 * b ^ 2 = b ^ 18 by ring]

private theorem le_of_dvd_pos {D N : ℤ} (hD : 0 < D) (hN : 0 < N) (hdvd : D ∣ N) : D ≤ N := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by
    by_contra hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD) (show k ≤ 0 by omega)]
  linarith [show D * k - D = D * (k - 1) by ring, mul_nonneg (le_of_lt hD) (show 0 ≤ k - 1 by linarith)]

/-- On any normalized Lucas magic square of squares with `C = c ^ 2` (`0 < c`), every positive
divisor `D > 0` of `c * u * v * (u + v) * (u - v)` satisfies `108 * D ^ 2 < c ^ 18`. -/
theorem center_root_step_divisor_pow_eighteen_bound (C u v c D : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v))
    (hv : 0 < v) (hvu : v < u) (hc_pos : 0 < c) (hc : C = c ^ 2)
    (hD_pos : 0 < D) (hD_dvd : D ∣ c * u * v * (u + v) * (u - v)) :
    108 * D ^ 2 < c ^ 18 := by
  set P := u * v * (u + v) * (u - v)
  have hu : 0 < u := lt_trans hv hvu
  have hP_pos : 0 < P := mul_pos (mul_pos (mul_pos hu hv) (by linarith)) (by linarith)
  have hcP_pos : 0 < c * P := mul_pos hc_pos hP_pos
  have hD_le : D ≤ c * P := le_of_dvd_pos hD_pos hcP_pos
    (by rwa [show c * P = c * u * v * (u + v) * (u - v) by ring])
  have hD_sq : D ^ 2 ≤ (c * P) ^ 2 := by
    linarith [show (c * P) ^ 2 - D ^ 2 = (c * P - D) * (c * P + D) by ring,
      mul_nonneg (show 0 ≤ c * P - D by linarith) (show 0 ≤ c * P + D by linarith)]
  have hoct1 : 108 * P ^ 2 ≤ (u + v) ^ 8 := step_prod_sq_mul_108_le_sum_pow_eight (le_of_lt hu) (le_of_lt hv)
  have hoct2 : (u + v) ^ 8 < C ^ 8 :=
    pow8_lt_pow8_nonneg (by linarith) (lucas_u_add_v_lt_center C u v hmag.2.2)
  have hP_lt : 108 * P ^ 2 < C ^ 8 := lt_of_le_of_lt hoct1 hoct2
  have hc2_pos : 0 < c ^ 2 := by linarith [mul_pos hc_pos hc_pos, show c ^ 2 = c * c by ring]
  have hmul : c ^ 2 * (108 * P ^ 2) < c ^ 2 * C ^ 8 := mul_lt_mul_of_pos_left hP_lt hc2_pos
  have hid1 : c ^ 2 * (108 * P ^ 2) = 108 * (c * P) ^ 2 := by ring
  have hid2 : c ^ 2 * C ^ 8 = c ^ 18 := by rw [hc]; ring
  linarith

/-- **Unconditional Pure-Algebraic Center-Root Lower Bound (`3507 < c`, `3508 ≤ c`)**:
Proved purely from modular step-product divisibility and the octic SOS envelope, with zero
candidate enumeration and zero `native_decide`. -/
theorem pure_algebraic_center_root_gt_3507 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) : 3507 < c := by
  obtain ⟨C, u, v, hv, hvu, _, hmag, ha11⟩ := exists_normalized_lucas_of_magic S hS
  have hC_eq : C = (c : ℤ) ^ 2 := by
    have h1 : (lucasSquare C u v).a11 = C := rfl
    linarith
  have hC_pos : 0 < C := (hmag.2.2 C (by simp [Square3x3.toList, lucasSquare])).1
  have hc_pos : 0 < (c : ℤ) := by
    by_contra hle
    have hc0 : c = 0 := by omega
    rw [hc0] at hC_eq; norm_num at hC_eq; omega
  have h18 := center_root_step_divisor_pow_eighteen_bound C u v (c : ℤ)
    extendedCenterRootStepDivisor hmag hv hvu hc_pos hC_eq
    (by norm_num [extendedCenterRootStepDivisor])
    (extended_center_root_step_divisor C u v (c : ℤ) hmag hC_eq)
  by_contra hle
  have hc_le : (c : ℤ) ≤ 3507 := by omega
  have hp := pow18_le_pow18_nonneg (le_of_lt hc_pos) hc_le
  have hnum : (3507 : ℤ) ^ 18 < 108 * extendedCenterRootStepDivisor ^ 2 := by
    norm_num [extendedCenterRootStepDivisor]
  linarith

theorem pure_algebraic_center_root_ge_3508 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) : 3508 ≤ c :=
  pure_algebraic_center_root_gt_3507 S hS c hc

/-- Unconditional pure-algebraic center-entry bound: `12,306,064 = 3508² ≤ S.a11`. -/
theorem pure_algebraic_center_entry_ge_12306064 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    12306064 ≤ S.a11 := by
  have ha11_sq : IsPosSquare S.a11 := hS.2.2 S.a11 (by simp [Square3x3.toList])
  rcases ha11_sq.2 with ⟨r, hr⟩
  have heq : S.a11 = (r.natAbs : ℤ) ^ 2 := by
    rcases Int.natAbs_eq r with h | h
    · conv_lhs => rw [hr, h]
    · conv_lhs => rw [hr, h]
      ring
  have hge := pure_algebraic_center_root_ge_3508 S hS r.natAbs heq
  have hc_ge : (3508 : ℤ) ≤ (r.natAbs : ℤ) := by exact_mod_cast hge
  rw [heq]
  linarith [show (r.natAbs : ℤ) ^ 2 - 3508 ^ 2 = ((r.natAbs : ℤ) - 3508) * ((r.natAbs : ℤ) + 3508) by ring,
    mul_nonneg (show 0 ≤ (r.natAbs : ℤ) - 3508 by linarith) (show 0 ≤ (r.natAbs : ℤ) + 3508 by linarith)]

/-- Unconditional pure-algebraic magic-sum bound: `36,918,192 = 3 * 3508² ≤ M`. -/
theorem pure_algebraic_magic_sum_ge_36918192 (S : Square3x3) (M : ℤ)
    (hS : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) : 36918192 ≤ M := by
  linarith [magic_sum_eq_three_center S M hM, pure_algebraic_center_entry_ge_12306064 S hS]

/-- In the `9 ∣ u ∧ 9 ∣ v` branch of `Mod81Steps`, pure algebra forces `5715 < c` (`5716 ≤ c`). -/
theorem mod81_branch_center_root_gt_5715 (C u v : ℤ) (c : ℕ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v))
    (hv : 0 < v) (hvu : v < u) (hc : C = (c : ℤ) ^ 2)
    (hu9 : (9 : ℤ) ∣ u) (hv9 : (9 : ℤ) ∣ v) : 5715 < c := by
  have hC_pos : 0 < C := (hmag.2.2 C (by simp [Square3x3.toList, lucasSquare])).1
  have hc_pos : 0 < (c : ℤ) := by
    by_contra hle; have hc0 : c = 0 := by omega
    rw [hc0] at hc; norm_num at hc; omega
  rcases mod81_dichotomy_extended_divisor C u v (c : ℤ) hmag hc with hcnt | ⟨_, _, hdvd⟩
  · obtain ⟨_, hu0, hv0, _, _⟩ := lucas_four_steps_distinct C u v hmag.2.1
    have hu2 : 2 ≤ vp 3 u := (pow_dvd_iff_le_vp Nat.prime_three hu0 2).mp (by simpa using hu9)
    have hv2 : 2 ≤ vp 3 v := (pow_dvd_iff_le_vp Nat.prime_three hv0 2).mp (by simpa using hv9)
    have hu_ne1 : vp 3 u ≠ 1 := by omega
    have hv_ne1 : vp 3 v ≠ 1 := by omega
    simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcnt
    split_ifs at hcnt <;> omega
  · have h18 := center_root_step_divisor_pow_eighteen_bound C u v (c : ℤ)
      mod81UpgradedCenterRootStepDivisor hmag hv hvu hc_pos hc
      (by norm_num [mod81UpgradedCenterRootStepDivisor]) hdvd
    by_contra hle
    have hp := pow18_le_pow18_nonneg (le_of_lt hc_pos) (show (c : ℤ) ≤ 5715 by omega)
    have hnum : (5715 : ℤ) ^ 18 < 108 * mod81UpgradedCenterRootStepDivisor ^ 2 := by
      norm_num [mod81UpgradedCenterRootStepDivisor]
    linarith

end MagicSquared.Modular.ExtendedMasterDivisor61
