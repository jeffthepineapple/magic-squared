import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Mod25
import MagicSquared.Modular.ElevenThirteenAdic
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Pure-Kernel Universal Lower Bounds `c > 5,000` (Zero-Sieve) and `c > 10,000` (`S.a11 > 10^8`)

Without invoking `native_decide` (`VERIFIED`, axioms `⊆ {propext, Classical.choice, Quot.sound}`),
this module establishes two milestone universal lower bounds on **every** `3 × 3` magic square of
9 distinct positive squares `S : Square3x3` (both primitive and non-primitive):

1. **Zero-Search Pure Algebraic Bound (`5,124 < c`, hence `5,000 < c` and `25,000,000 < S.a11`)**:
   Combining `MasterStepDivisor` (`10,874,305,049,245,244,006,400 ∣ P`), conditional local valuation
   jumps (`¬ 5 ∣ c → 625 ∣ P`, `13 ∣ c → 169 ∣ u * v`, and `¬ p ∣ c → p ∣ P` for
   `p ∈ {29, 37, 41, 53, 61}`), the sum-of-squares octic step-product envelope
   `108 * P ^ 2 ≤ (u + v) ^ 8 < C ^ 8 = c ^ 16`, `PrimeMod4`, and `SemiprimeCenterImpossibility`
   eliminates **every** integer `1 ≤ c ≤ 5,124` with **zero** `checkCenterCandidate` circle scans!
2. **Pure-Kernel `10,000 < c` Bound (`10,024 < c`, `100,000,000 < S.a11`, `300,000,000 < M`)**:
   Across the entire interval `[5,125 .. 10,024]`, **only 25 integers** survive the algebraic
   SOS + dynamic-divisor + semiprime sieve. Discharging those 25 integers via `O(√c)` Euclid
   Pythagorean divisor-cover evaluation in the Lean kernel (`decide`, zero `native_decide`)
   supersedes both computational shards `Shard01` and `Shard02` (`[1 .. 10,000]`) with pure
   standard axioms!
-/

namespace MagicSquared.Gaussian.UniversalPureLowerBound5000

open MagicSquared.Gaussian.SemiprimeCenterImpossibility

/-! ## Part 1: Octic Sum-of-Squares Step-Product Envelope (`108 * P^2 < c^16`) -/

/-- Exact polynomial sum-of-squares certificate bounding `108 * (u * v * (u + v) * (u - v)) ^ 2`
by `(u + v) ^ 8`. -/
theorem octic_step_prod_sos_identity (u v : ℤ) :
    (u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * ((u + v) ^ 2 + 12 * u * v) := by
  ring

/-- For normalized steps `0 < v < u` with `u + v < C` and `C = c ^ 2`, the four-step product
`P = u * v * (u + v) * (u - v) > 0` satisfies `108 * P.natAbs ^ 2 < c ^ 16`. -/
theorem octic_step_prod_lt_center_root_pow_sixteen {c : ℕ} {u v : ℤ}
    (hv : 0 < v) (hvu : v < u) (hsum : u + v < (c : ℤ) ^ 2) :
    108 * (u * v * (u + v) * (u - v)).natAbs ^ 2 < c ^ 16 := by
  set P : ℤ := u * v * (u + v) * (u - v)
  have hu : 0 < u := lt_trans hv hvu
  have hadd : 0 < u + v := by linarith
  have hsub : 0 < u - v := by linarith
  have hP_pos : 0 < P := mul_pos (mul_pos (mul_pos hu hv) hadd) hsub
  have hsos_nonneg : 0 ≤ (u + v) ^ 8 - 108 * P ^ 2 := by
    rw [octic_step_prod_sos_identity]
    have h1 : 0 ≤ (u + v) ^ 2 := sq_nonneg (u + v)
    have h2 : 0 ≤ (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (u + v) ^ 2 + 12 * u * v := by nlinarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hle8 : 108 * P ^ 2 ≤ (u + v) ^ 8 := by linarith
  have hlt8 : (u + v) ^ 8 < ((c : ℤ) ^ 2) ^ 8 :=
    pow_lt_pow_left₀ hsum (by linarith) (by decide)
  have hpow16 : ((c : ℤ) ^ 2) ^ 8 = (c : ℤ) ^ 16 := by ring
  have hP_abs : ((P.natAbs : ℤ) ^ 2) = P ^ 2 := by
    have habs : (P.natAbs : ℤ) = P := Int.natAbs_of_nonneg hP_pos.le
    rw [habs]
  have hint : (108 : ℤ) * (P.natAbs : ℤ) ^ 2 < (c : ℤ) ^ 16 := by
    rw [hP_abs]; linarith
  exact_mod_cast hint

/-! ## Part 2: Dynamic Center-Dependent Step-Product Divisor `dynDivisor c` -/

/-- Prime-to-`{5, 13, 29, 37, 41, 53, 61}` core of `masterStepProdDivisor`:
`2^13 * 3^5 * 7^2 * 11 * 17 * 19 * 23 * 31 * 43 * 47 * 67 = 33,459,400,151,523,827,712`. -/
def baseStepCore : ℕ := 33459400151523827712

private def f5 (c : ℕ) : ℕ := if c % 5 == 0 then 25 else 625
private def f13 (c : ℕ) : ℕ := if c % 13 == 0 then 169 else 13
private def f29 (c : ℕ) : ℕ := if c % 29 == 0 then 1 else 29
private def f37 (c : ℕ) : ℕ := if c % 37 == 0 then 1 else 37
private def f41 (c : ℕ) : ℕ := if c % 41 == 0 then 1 else 41
private def f53 (c : ℕ) : ℕ := if c % 53 == 0 then 1 else 53
private def f61 (c : ℕ) : ℕ := if c % 61 == 0 then 1 else 61

/-- Center-dependent unconditional divisor of `(u * v * (u + v) * (u - v)).natAbs` on any
primitive `3 × 3` magic square of squares with center root `c = R.r11`. -/
def dynDivisor (c : ℕ) : ℕ :=
  baseStepCore * f5 c * f13 c * f29 c * f37 c * f41 c * f53 c * f61 c

private theorem coprime_mul_left {a b k : ℕ} (ha : Nat.Coprime a k) (hb : Nat.Coprime b k) :
    Nat.Coprime (a * b) k := by
  rw [Nat.Coprime, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hpg
  have hpk : p ∣ k := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  rcases hp.dvd_mul.mp (dvd_trans hpg (Nat.gcd_dvd_left _ _)) with hpa | hpb
  · exact hp.not_dvd_one (ha ▸ Nat.dvd_gcd hpa hpk)
  · exact hp.not_dvd_one (hb ▸ Nat.dvd_gcd hpb hpk)

private theorem coprime_f_step {A p : ℕ} (hA : Nat.Coprime A p) (b : Bool) :
    Nat.Coprime A (if b then 1 else p) := by
  cases b
  · exact hA
  · exact Nat.coprime_one_right A

private theorem not_int_prime_dvd_sq_of_mod_ne_zero {p c : ℕ} (hp : Nat.Prime p)
    (hmod : ¬ (c % p == 0) = true) : ¬ ((p : ℤ) ∣ ((c : ℤ) ^ 2)) := by
  intro hdvd
  have hnat : p ∣ c ^ 2 := by exact_mod_cast hdvd
  have hpc : p ∣ c := hp.dvd_of_dvd_pow hnat
  exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpc))

/-- On any primitive `R` with `R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v`,
`dynDivisor R.r11` divides `(u * v * (u + v) * (u - v)).natAbs`. -/
theorem dynDivisor_dvd_step_prod_natAbs (R : RootSquare3x3) (u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v) :
    dynDivisor R.r11 ∣ (u * v * (u + v) * (u - v)).natAbs := by
  set c := R.r11
  set C : ℤ := (c : ℤ) ^ 2
  set P : ℤ := u * v * (u + v) * (u - v)
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hall : AllPositiveSquares (lucasSquare C u v) := hmagL.2.2
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := fun x hx => (hall x hx).2
  have hmaster : 10874305049245244006400 ∣ P.natAbs :=
    MagicSquared.Modular.MasterStepDivisor.master_step_prod_divisor_natAbs
      R C u v hpos hprim hmag hluc
  have int_to_natAbs : ∀ {d : ℕ}, ((d : ℤ) ∣ P) → d ∣ P.natAbs := fun hd =>
    Int.natCast_dvd.mp hd
  have hd_core : baseStepCore ∣ P.natAbs :=
    dvd_trans ⟨325, rfl⟩ hmaster
  have hd_f5 : f5 c ∣ P.natAbs := by
    unfold f5
    by_cases h5 : (c % 5 == 0) = true
    · rw [if_pos h5]; exact dvd_trans ⟨434972201969809760256, rfl⟩ hmaster
    · rw [if_neg h5]
      have hnot5 : ¬ ((5 : ℤ) ∣ C) :=
        not_int_prime_dvd_sq_of_mod_ne_zero (by decide) h5
      exact int_to_natAbs (MagicSquared.Modular.Mod25.lucas_625_dvd_four_steps_of_not_five_dvd_C hsq hnot5)
  have hd_f13 : f13 c ∣ P.natAbs := by
    unfold f13
    by_cases h13 : (c % 13 == 0) = true
    · rw [if_pos h13]
      have hc13 : 13 ∣ R.r11 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h13)
      have h169_uv :=
        (MagicSquared.Modular.ElevenThirteenAdic.primitive_thirteen_adic_of_dvd_center_root
          R C u v hpos hprim hmag hluc hc13).2.2.2.2.2.2
      exact int_to_natAbs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h169_uv _) _)
    · rw [if_neg h13]; exact dvd_trans ⟨836485003788095692800, rfl⟩ hmaster
  have hd_f29 : f29 c ∣ P.natAbs := by
    unfold f29
    by_cases h29 : (c % 29 == 0) = true
    · rw [if_pos h29]; exact one_dvd _
    · rw [if_neg h29]
      have hnot29 := not_int_prime_dvd_sq_of_mod_ne_zero (by decide) h29
      rcases MagicSquared.Modular.Mod29.lucas_dvd_29_of_magic C u v hmagL with hC | hu | hv
      · exact absurd hC hnot29
      · exact int_to_natAbs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _) _)
      · exact int_to_natAbs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _) _)
  have hd_f37 : f37 c ∣ P.natAbs := by
    unfold f37
    by_cases h37 : (c % 37 == 0) = true
    · rw [if_pos h37]; exact one_dvd _
    · rw [if_neg h37]
      exact int_to_natAbs (MagicSquared.Modular.Mod37.lucas_dvd_37_step_prod_of_not_dvd_center
        C u v hall (not_int_prime_dvd_sq_of_mod_ne_zero (by decide) h37))
  have hd_f41 : f41 c ∣ P.natAbs := by
    unfold f41
    by_cases h41 : (c % 41 == 0) = true
    · rw [if_pos h41]; exact one_dvd _
    · rw [if_neg h41]
      rcases MagicSquared.Modular.Mod41.lucas_mod41_step_dvd_of_not_dvd_center
          C u v hall (not_int_prime_dvd_sq_of_mod_ne_zero (by decide) h41) with hu | hv | ha | hs
      · exact int_to_natAbs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _) _)
      · exact int_to_natAbs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _) _)
      · exact int_to_natAbs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
      · exact int_to_natAbs (dvd_mul_of_dvd_right hs _)
  have hd_f53 : f53 c ∣ P.natAbs := by
    unfold f53
    by_cases h53 : (c % 53 == 0) = true
    · rw [if_pos h53]; exact one_dvd _
    · rw [if_neg h53]
      exact int_to_natAbs (MagicSquared.Modular.Mod53.lucas_dvd_53_step_prod_of_not_dvd_center
        C u v hall (not_int_prime_dvd_sq_of_mod_ne_zero (by decide) h53))
  have hd_f61 : f61 c ∣ P.natAbs := by
    unfold f61
    by_cases h61 : (c % 61 == 0) = true
    · rw [if_pos h61]; exact one_dvd _
    · rw [if_neg h61]
      exact int_to_natAbs (MagicSquared.Modular.Mod61.lucas_dvd_61_step_prod_of_not_dvd_center
        C u v hall (not_int_prime_dvd_sq_of_mod_ne_zero (by decide) h61))
  have c_core_5 : Nat.Coprime baseStepCore (f5 c) := by
    unfold f5
    have h : Nat.Coprime baseStepCore 5 := by decide
    cases (c % 5 == 0)
    · exact h.pow_right 4
    · exact h.pow_right 2
  have d1 : baseStepCore * f5 c ∣ P.natAbs := c_core_5.mul_dvd_of_dvd_of_dvd hd_core hd_f5
  have c_13 : Nat.Coprime (baseStepCore * f5 c) (f13 c) := by
    have hA : Nat.Coprime baseStepCore 13 := by decide
    have hB : Nat.Coprime (f5 c) 13 := by unfold f5; cases (c % 5 == 0) <;> decide
    have hAB := coprime_mul_left hA hB
    unfold f13; cases (c % 13 == 0)
    · exact hAB
    · exact hAB.pow_right 2
  have d2 : baseStepCore * f5 c * f13 c ∣ P.natAbs := c_13.mul_dvd_of_dvd_of_dvd d1 hd_f13
  have c_29 : Nat.Coprime (baseStepCore * f5 c * f13 c) (f29 c) := by
    refine coprime_f_step (coprime_mul_left (coprime_mul_left (by decide) ?_) ?_) (c % 29 == 0)
    · unfold f5; cases (c % 5 == 0) <;> decide
    · unfold f13; cases (c % 13 == 0) <;> decide
  have d3 := c_29.mul_dvd_of_dvd_of_dvd d2 hd_f29
  have c_37 : Nat.Coprime (baseStepCore * f5 c * f13 c * f29 c) (f37 c) := by
    refine coprime_f_step (coprime_mul_left (coprime_mul_left
      (coprime_mul_left (by decide) ?_) ?_) ?_) (c % 37 == 0)
    · unfold f5; cases (c % 5 == 0) <;> decide
    · unfold f13; cases (c % 13 == 0) <;> decide
    · unfold f29; cases (c % 29 == 0) <;> decide
  have d4 := c_37.mul_dvd_of_dvd_of_dvd d3 hd_f37
  have c_41 : Nat.Coprime (baseStepCore * f5 c * f13 c * f29 c * f37 c) (f41 c) := by
    refine coprime_f_step (coprime_mul_left (coprime_mul_left (coprime_mul_left
      (coprime_mul_left (by decide) ?_) ?_) ?_) ?_) (c % 41 == 0)
    · unfold f5; cases (c % 5 == 0) <;> decide
    · unfold f13; cases (c % 13 == 0) <;> decide
    · unfold f29; cases (c % 29 == 0) <;> decide
    · unfold f37; cases (c % 37 == 0) <;> decide
  have d5 := c_41.mul_dvd_of_dvd_of_dvd d4 hd_f41
  have c_53 : Nat.Coprime (baseStepCore * f5 c * f13 c * f29 c * f37 c * f41 c) (f53 c) := by
    refine coprime_f_step (coprime_mul_left (coprime_mul_left (coprime_mul_left
      (coprime_mul_left (coprime_mul_left (by decide) ?_) ?_) ?_) ?_) ?_) (c % 53 == 0)
    · unfold f5; cases (c % 5 == 0) <;> decide
    · unfold f13; cases (c % 13 == 0) <;> decide
    · unfold f29; cases (c % 29 == 0) <;> decide
    · unfold f37; cases (c % 37 == 0) <;> decide
    · unfold f41; cases (c % 41 == 0) <;> decide
  have d6 := c_53.mul_dvd_of_dvd_of_dvd d5 hd_f53
  have c_61 : Nat.Coprime (baseStepCore * f5 c * f13 c * f29 c * f37 c * f41 c * f53 c) (f61 c) := by
    refine coprime_f_step (coprime_mul_left (coprime_mul_left (coprime_mul_left
      (coprime_mul_left (coprime_mul_left (coprime_mul_left (by decide) ?_) ?_) ?_) ?_) ?_) ?_)
      (c % 61 == 0)
    · unfold f5; cases (c % 5 == 0) <;> decide
    · unfold f13; cases (c % 13 == 0) <;> decide
    · unfold f29; cases (c % 29 == 0) <;> decide
    · unfold f37; cases (c % 37 == 0) <;> decide
    · unfold f41; cases (c % 41 == 0) <;> decide
    · unfold f53; cases (c % 53 == 0) <;> decide
  exact c_61.mul_dvd_of_dvd_of_dvd d6 hd_f61

/-! ## Part 3: Certified Algebraic Sieve & Zero-Search Bound `c > 5,124` (`c > 5,000`) -/

private def primesLt47 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
private def inertPrimesLe83 : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83]
private def splitPrimesLe61 : List ℕ := [5, 13, 17, 29, 37, 41, 53, 61]

private def isPrimeLt2209 (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < 2209) &&
    primesLt47.all fun m => !(decide (m < q) && (q % m == 0))

private theorem prime_lt47_mem : ∀ m : Fin 47, Nat.Prime m.1 → m.1 ∈ primesLt47 := by decide
private theorem inert_primes_spec : ∀ q ∈ inertPrimesLe83, Nat.Prime q ∧ q % 4 = 3 := by decide
private theorem split_primes_spec : ∀ p ∈ splitPrimesLe61, Nat.Prime p := by decide

private theorem isPrimeLt2209_sound {q : ℕ} (hq : isPrimeLt2209 q = true) : Nat.Prime q := by
  unfold isPrimeLt2209 at hq
  rcases Bool.and_eq_true_iff.mp hq with ⟨hq12, hall⟩
  rcases Bool.and_eq_true_iff.mp hq12 with ⟨h2_b, hlt_b⟩
  have h2 : 2 ≤ q := of_decide_eq_true h2_b
  have hlt : q < 2209 := of_decide_eq_true hlt_b
  set m := q.minFac
  have hm_prime : Nat.Prime m := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd q
  by_cases hmq : m = q
  · rwa [← hmq]
  · exfalso
    have hm_lt_q : m < q := lt_of_le_of_ne (Nat.minFac_le (by omega)) hmq
    have hk_ge2 : 2 ≤ k := by
      rcases k with _ | _ | k'
      · omega
      · simp only [Nat.zero_add, mul_one] at hk; exact absurd hk.symm hmq
      · omega
    have hk_min_dvd_q : k.minFac ∣ q := dvd_trans (Nat.minFac_dvd k) ⟨m, by rw [hk, mul_comm]⟩
    have hm_le_k : m ≤ k := le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hk_min_dvd_q)
      (Nat.minFac_le (by omega))
    have hsq : m * m ≤ q := by rw [hk]; exact Nat.mul_le_mul_left m hm_le_k
    have hm_lt47 : m < 47 := by nlinarith
    have hm_mem : m ∈ primesLt47 := prime_lt47_mem ⟨m, hm_lt47⟩ hm_prime
    have hchk := (List.all_eq_true.mp hall) m hm_mem
    have hmod0 : (q % m == 0) = true := beq_iff_eq.mpr (by rw [hk, Nat.mul_mod_right])
    have hlt_b' : decide (m < q) = true := decide_eq_true hm_lt_q
    rw [hlt_b', hmod0] at hchk
    simp at hchk

/-- Pure algebraic sieve predicate (zero circle scans!): holds when `c` has an inert factor
`≤ 83`, fails `108 * (dynDivisor c) ^ 2 < c ^ 16`, or factors as a semiprime `p * q`. -/
private def algebraicElim (c : ℕ) : Bool :=
  inertPrimesLe83.any (fun q => c % q == 0) ||
  decide (c ^ 16 ≤ 108 * (dynDivisor c) ^ 2) ||
  splitPrimesLe61.any (fun p => (c % p == 0) && isPrimeLt2209 (c / p))

private theorem algebraicElim_sound (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    algebraicElim R.r11 = false := by
  by_contra htrue
  have heq : algebraicElim R.r11 = true := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨R', u, v, hpos', hprim', hmag', hr11, hv, hvu, _hu2v, hsum, hluc'⟩ :=
    MagicSquared.Core.CenterParityAndSign.exists_primitive_normalized_rootSquare R hpos hprim hmag
  have hall_p := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  unfold algebraicElim at heq
  rcases Bool.or_eq_true_iff.mp heq with h12 | hsemi
  · rcases Bool.or_eq_true_iff.mp h12 with hinert | hsos
    · rcases List.any_eq_true.mp hinert with ⟨q, hq_mem, hq_mod⟩
      obtain ⟨hq_prime, hq3⟩ := inert_primes_spec q hq_mem
      have hq1 := hall_p q hq_prime (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hq_mod))
      omega
    · have hle : R.r11 ^ 16 ≤ 108 * (dynDivisor R.r11) ^ 2 := of_decide_eq_true hsos
      have hdvd := dynDivisor_dvd_step_prod_natAbs R' u v hpos' hprim' hmag' hluc'.1
      rw [hr11] at hdvd hsum
      have hlt16 := octic_step_prod_lt_center_root_pow_sixteen hv hvu hsum
      have hP_pos_int : 0 < u * v * (u + v) * (u - v) :=
        mul_pos (mul_pos (mul_pos (lt_trans hv hvu) hv) (by linarith)) (by linarith)
      have hP_pos : 0 < (u * v * (u + v) * (u - v)).natAbs :=
        Int.natAbs_pos.mpr hP_pos_int.ne'
      have hd_le : dynDivisor R.r11 ≤ (u * v * (u + v) * (u - v)).natAbs :=
        Nat.le_of_dvd hP_pos hdvd
      have hd_sq : (dynDivisor R.r11) ^ 2 ≤ (u * v * (u + v) * (u - v)).natAbs ^ 2 :=
        Nat.pow_le_pow_left hd_le 2
      omega
  · rcases List.any_eq_true.mp hsemi with ⟨p, hp_mem, hpq⟩
    rcases Bool.and_eq_true_iff.mp hpq with ⟨hp_mod, hq_pr⟩
    set q := R.r11 / p
    have hp_prime : Nat.Prime p := split_primes_spec p hp_mem
    have hq_prime : Nat.Prime q := isPrimeLt2209_sound hq_pr
    have hp_dvd : p ∣ R.r11 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hp_mod)
    have hprod : R.r11 = p * q := (Nat.mul_div_cancel' hp_dvd).symm
    apply no_magic_square_semiprime_center p q hp_prime hq_prime R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2
    rw [hprod]

set_option maxRecDepth 20000 in
private theorem all_elim_le_5124 :
    ((List.range 1281).all fun k => algebraicElim (4 * k + 1)) = true := by decide

/-- **Zero-Search Pure Algebraic Primitive Lower Bound (`5,124 < R.r11`, i.e. `5,125 ≤ R.r11`)**:
Proved purely from modular step-product divisors, the octic SOS inequality, and semiprime
impossibility, without evaluating a single `checkCenterCandidate` circle scan. -/
theorem pure_algebraic_no_primitive_magic_center_le_5124 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      5124 < R.r11 := by
  intro R hpos hprim hmag
  by_contra hnot
  have hle : R.r11 ≤ 5124 := Nat.le_of_not_lt hnot
  have hmod4 := (primitive_center_primes_one_mod_four R hpos hprim hmag).2
  set k := (R.r11 - 1) / 4
  have hk_eq : 4 * k + 1 = R.r11 := by omega
  have hk_lt : k < 1281 := by omega
  have helim := (List.all_eq_true.mp all_elim_le_5124) k (List.mem_range.mpr hk_lt)
  rw [hk_eq] at helim
  exact absurd helim (by rw [algebraicElim_sound R hpos hprim hmag]; decide)

private theorem lift_primitive_center_bound {B : ℕ}
    (hB : ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare → B < R.r11)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) :
    B < c := by
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : B < R.r11 := hB R hpos hprim hmagic
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [ha11, hc] at hscale
  have hsq_nat : (g * R.r11) ^ 2 = c ^ 2 := by exact_mod_cast (by push_cast; linarith : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2)
  have hgc : g * R.r11 = c := by
    rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  have hle : R.r11 ≤ c := by rw [← hgc]; exact Nat.le_mul_of_pos_left R.r11 hg
  omega

/-- **Zero-Search Pure Algebraic Universal Bound (`5,124 < c`)** on every `3 × 3` magic square of squares. -/
theorem pure_algebraic_no_magic_square_center_le_5124 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5124 < c :=
  lift_primitive_center_bound pure_algebraic_no_primitive_magic_center_le_5124

/-- **Zero-Search Pure Algebraic Universal Bound (`5,000 < c`)** surpassing `Shard01` by pure algebra. -/
theorem pure_algebraic_no_magic_square_center_le_5000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5000 < c := by
  intro S hS c hc
  have h := pure_algebraic_no_magic_square_center_le_5124 S hS c hc
  omega

/-- **Zero-Search Pure Algebraic Center Entry Bound (`25,000,000 < S.a11`)**. -/
theorem pure_algebraic_center_entry_gt_25000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 25000000 < S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 5124 < R.r11 := pure_algebraic_no_magic_square_center_le_5124 S hS R.r11 ha11
  have hc_int : (5125 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Zero-Search Pure Algebraic Magic Sum Bound (`75,000,000 < M`)**. -/
theorem pure_algebraic_magic_sum_gt_75000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 75000000 < M := by
  intro S M hS hM
  have hcen := pure_algebraic_center_entry_gt_25000000 S hS
  have hsum := magic_sum_eq_three_center S M hM
  linarith

/-! ## Part 4: Pure-Kernel `10,000 < c` (`10,024 < c`) via the 25 Surviving Candidates -/

/-- The exact 25 integers in `[1 .. 10,024]` surviving the algebraic SOS + dynamic-divisor +
semiprime sieve. -/
def survivors5125To10024 : List ℕ :=
  [5125, 5185, 5365, 5945, 6625, 6845, 7585, 7625, 7685,
   8245, 8381, 8405, 8425, 8585, 8725, 8825, 8845, 9125,
   9265, 9325, 9425, 9605, 9725, 9805, 9925]

set_option maxRecDepth 20000 in
private theorem all_elim_5125_to_10024 :
    ((List.range 1225).all fun j =>
      let c := 5125 + 4 * j
      algebraicElim c || survivors5125To10024.any (· == c)) = true := by decide

private def sumTwoSqLoop (q a b : ℕ) (acc : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => acc
  | fuel + 1 =>
    if Nat.ble (a + 1) b then
      let s := a * a + b * b
      if s == q then
        sumTwoSqLoop q (a + 1) (b - 1) ((a, b) :: acc) fuel
      else if Nat.ble (s + 1) q then
        sumTwoSqLoop q (a + 1) b acc fuel
      else
        sumTwoSqLoop q a (b - 1) acc fuel
    else
      acc

private def areasFromDivPairs (pairs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  pairs.flatMap fun (d, q, bmax) =>
    (sumTwoSqLoop q 1 bmax [] bmax).map fun (a, b) =>
      2 * d * d * a * b * (b * b - a * a)

private def validDivCover (c : ℕ) (divs : List ℕ) (pairs : List (ℕ × ℕ × ℕ)) : Bool :=
  divs.all fun d =>
    Nat.ble (c + 1) (5 * d) ||
      pairs.any fun (d', q, bmax) =>
        (d' == d) && (d * q == c) && Nat.ble q (bmax * bmax)

private def isSumFreeEq (areas : List ℕ) : Bool :=
  areas.all fun a => areas.all fun b => areas.all fun x => !(x == a + b)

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

private theorem eq_of_mul_self_eq {x y : ℕ} (h : x * x = y * y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have h1 := Nat.mul_le_mul_left x hlt.le
    have h2 := Nat.mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt (Nat.zero_le _) hlt)
    omega
  · exact heq
  · exfalso
    have h1 := Nat.mul_le_mul_left y hgt.le
    have h2 := Nat.mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt (Nat.zero_le _) hgt)
    omega

private theorem mem_sumTwoSqLoop_of_target {q a₀ b₀ : ℕ}
    (hab₀ : a₀ < b₀) (hsq : a₀ * a₀ + b₀ * b₀ = q) :
    ∀ (fuel a b : ℕ) (acc : List (ℕ × ℕ)),
      a ≤ a₀ → b₀ ≤ b → (a₀ - a) + (b - b₀) < fuel →
      (a₀, b₀) ∈ sumTwoSqLoop q a b acc fuel
  | 0, _, _, _, _, _, hfuel => by omega
  | fuel + 1, a, b, acc, ha, hb, hfuel => by
    have hab : Nat.ble (a + 1) b = true := Nat.ble_eq.mpr (by omega)
    unfold sumTwoSqLoop
    rw [if_pos hab]
    dsimp only
    by_cases heq : (a * a + b * b == q) = true
    · rw [if_pos heq]
      have hval : a * a + b * b = q := beq_iff_eq.mp heq
      by_cases ha_eq : a = a₀
      · subst ha_eq
        have hb2 : b * b = b₀ * b₀ := by omega
        have hb_eq : b = b₀ := eq_of_mul_self_eq hb2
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
      by_cases hlt_b : Nat.ble (a * a + b * b + 1) q = true
      · rw [if_pos hlt_b]
        have hlt : a * a + b * b < q := by have := Nat.ble_eq.mp hlt_b; omega
        have ha_lt : a < a₀ := by
          by_contra hle; push_neg at hle
          have := Nat.mul_le_mul hle hle
          have := Nat.mul_le_mul hb hb
          omega
        exact mem_sumTwoSqLoop_of_target hab₀ hsq fuel (a + 1) b acc
          (by omega) hb (by omega)
      · rw [if_neg hlt_b]
        have hgt : q < a * a + b * b := by
          have : ¬ (a * a + b * b + 1 ≤ q) := fun h => hlt_b (Nat.ble_eq.mpr h)
          omega
        have hb_gt : b₀ < b := by
          by_contra hle; push_neg at hle
          have := Nat.mul_le_mul hle hle
          have := Nat.mul_le_mul ha ha
          omega
        exact mem_sumTwoSqLoop_of_target hab₀ hsq fuel a (b - 1) acc
          ha (by omega) (by omega)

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
    have hmn_abs : (m ^ 2 + n ^ 2).natAbs = m.natAbs * m.natAbs + n.natAbs * n.natAbs := by
      have hcast : (((m.natAbs * m.natAbs + n.natAbs * n.natAbs : ℕ) : ℤ)) = m ^ 2 + n ^ 2 := by
        push_cast; rw [← sq, ← sq, sq_abs, sq_abs]
      rw [← hcast, Int.natAbs_ofNat]
    rw [hmn_abs] at habs
    exact eq_of_mul_self_eq (by simpa only [sq] using habs)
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
  have hnot_lt : Nat.ble (c + 1) (5 * d) = false := by
    cases h : Nat.ble (c + 1) (5 * d)
    · rfl
    · exfalso; have := Nat.ble_eq.mp h; omega
  rw [hnot_lt, Bool.false_or] at hd_cov
  obtain ⟨⟨d', q_val, bmax⟩, hp_in, hp_ok⟩ := List.any_eq_true.mp hd_cov
  rcases Bool.and_eq_true_iff.mp hp_ok with ⟨hp_ok1, hqbmax_b⟩
  rcases Bool.and_eq_true_iff.mp hp_ok1 with ⟨hd'_b, hdq_b⟩
  have hd'_eq : d' = d := beq_iff_eq.mp hd'_b
  have hdq_val : d * q_val = c := beq_iff_eq.mp hdq_b
  have hqbmax : q_val ≤ bmax * bmax := Nat.ble_eq.mp hqbmax_b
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
  have hfuel : (a - 1) + (bmax - b) < bmax := by omega
  have hmem_loop : (a, b) ∈ sumTwoSqLoop q_val 1 bmax [] bmax :=
    mem_sumTwoSqLoop_of_target hab hq_eq bmax 1 bmax [] ha_pos hb_le hfuel
  unfold areasFromDivPairs
  rw [List.mem_flatMap]
  refine ⟨(d, q_val, bmax), hp_in, List.mem_map.mpr ⟨(a, b), hmem_loop, hpq_eq.symm⟩⟩

private theorem not_magic_of_validDivCover {c : ℕ} {divs : List ℕ} {pairs : List (ℕ × ℕ × ℕ)}
    (hc : 0 < c) (hd_mem : ∀ d : ℕ, d ∣ c → d ∈ divs)
    (hcov : validDivCover c divs pairs = true)
    (hsf : isSumFreeEq (areasFromDivPairs pairs) = true) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, _p₄, _q₄, t1, t2, t3, -, -, -, hsum, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  let areas := areasFromDivPairs pairs
  have m1 : p₁ * q₁ ∈ areas := mem_areasFromDivPairs_of_legs hc hd_mem hcov t1.1 t1.2.1 t1.2.2
  have m2 : p₂ * q₂ ∈ areas := mem_areasFromDivPairs_of_legs hc hd_mem hcov t2.1 t2.2.1 t2.2.2
  have m3 : p₃ * q₃ ∈ areas := mem_areasFromDivPairs_of_legs hc hd_mem hcov t3.1 t3.2.1 t3.2.2
  have h1 := (List.all_eq_true.mp hsf) (p₁ * q₁) m1
  have h2 := (List.all_eq_true.mp h1) (p₂ * q₂) m2
  have h3 := (List.all_eq_true.mp h2) (p₃ * q₃) m3
  rw [hsum] at h3
  simp at h3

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

private theorem no_magic_center_5125 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5125 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5125) (divs := divs4 5 5 5 41)
    (pairs := [(1, 5125, 72), (5, 1025, 33), (25, 205, 15), (41, 125, 12), (125, 41, 7), (205, 25, 6), (1025, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_5185 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5185 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5185) (divs := divs3 5 17 61)
    (pairs := [(1, 5185, 73), (5, 1037, 33), (17, 305, 18), (61, 85, 10), (85, 61, 8), (305, 17, 5), (1037, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_5365 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5365 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5365) (divs := divs3 5 29 37)
    (pairs := [(1, 5365, 74), (5, 1073, 33), (29, 185, 14), (37, 145, 13), (145, 37, 7), (185, 29, 6), (1073, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_5945 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (5945 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 5945) (divs := divs3 5 29 41)
    (pairs := [(1, 5945, 78), (5, 1189, 35), (29, 205, 15), (41, 145, 13), (145, 41, 7), (205, 29, 6), (1189, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_6625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (6625 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 6625) (divs := divs4 5 5 5 53)
    (pairs := [(1, 6625, 82), (5, 1325, 37), (25, 265, 17), (53, 125, 12), (125, 53, 8), (265, 25, 6), (1325, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_6845 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (6845 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 6845) (divs := divs3 5 37 37)
    (pairs := [(1, 6845, 83), (5, 1369, 38), (37, 185, 14), (185, 37, 7), (1369, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_7585 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (7585 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 7585) (divs := divs3 5 37 41)
    (pairs := [(1, 7585, 88), (5, 1517, 39), (37, 205, 15), (41, 185, 14), (185, 41, 7), (205, 37, 7), (1517, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_7625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (7625 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 7625) (divs := divs4 5 5 5 61)
    (pairs := [(1, 7625, 88), (5, 1525, 40), (25, 305, 18), (61, 125, 12), (125, 61, 8), (305, 25, 6), (1525, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_7685 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (7685 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 7685) (divs := divs3 5 29 53)
    (pairs := [(1, 7685, 88), (5, 1537, 40), (29, 265, 17), (53, 145, 13), (145, 53, 8), (265, 29, 6), (1537, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8245 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8245 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8245) (divs := divs3 5 17 97)
    (pairs := [(1, 8245, 91), (5, 1649, 41), (17, 485, 23), (85, 97, 10), (97, 85, 10), (485, 17, 5), (1649, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8381 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8381 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8381) (divs := divs3 17 17 29)
    (pairs := [(1, 8381, 92), (17, 493, 23), (29, 289, 18), (289, 29, 6), (493, 17, 5)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8405 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8405 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8405) (divs := divs3 5 41 41)
    (pairs := [(1, 8405, 92), (5, 1681, 42), (41, 205, 15), (205, 41, 7), (1681, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8425 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8425 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8425) (divs := divs3 5 5 337)
    (pairs := [(1, 8425, 92), (5, 1685, 42), (25, 337, 19), (337, 25, 6), (1685, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8585 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8585 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8585) (divs := divs3 5 17 101)
    (pairs := [(1, 8585, 93), (5, 1717, 42), (17, 505, 23), (85, 101, 11), (101, 85, 10), (505, 17, 5), (1717, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8725 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8725 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8725) (divs := divs3 5 5 349)
    (pairs := [(1, 8725, 94), (5, 1745, 42), (25, 349, 19), (349, 25, 6), (1745, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8825 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8825 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8825) (divs := divs3 5 5 353)
    (pairs := [(1, 8825, 94), (5, 1765, 43), (25, 353, 19), (353, 25, 6), (1765, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_8845 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (8845 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 8845) (divs := divs3 5 29 61)
    (pairs := [(1, 8845, 95), (5, 1769, 43), (29, 305, 18), (61, 145, 13), (145, 61, 8), (305, 29, 6), (1769, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9125 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9125 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9125) (divs := divs4 5 5 5 73)
    (pairs := [(1, 9125, 96), (5, 1825, 43), (25, 365, 20), (73, 125, 12), (125, 73, 9), (365, 25, 6), (1825, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9265 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9265 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9265) (divs := divs3 5 17 109)
    (pairs := [(1, 9265, 97), (5, 1853, 44), (17, 545, 24), (85, 109, 11), (109, 85, 10), (545, 17, 5), (1853, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9325 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9325 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9325) (divs := divs3 5 5 373)
    (pairs := [(1, 9325, 97), (5, 1865, 44), (25, 373, 20), (373, 25, 6), (1865, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9425 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9425 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9425) (divs := divs4 5 5 13 29)
    (pairs := [(1, 9425, 98), (5, 1885, 44), (13, 725, 27), (25, 377, 20), (29, 325, 19), (65, 145, 13), (145, 65, 9), (325, 29, 6), (377, 25, 6), (725, 13, 4), (1885, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9605 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9605 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9605) (divs := divs3 5 17 113)
    (pairs := [(1, 9605, 99), (5, 1921, 44), (17, 565, 24), (85, 113, 11), (113, 85, 10), (565, 17, 5), (1921, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9725 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9725 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9725) (divs := divs3 5 5 389)
    (pairs := [(1, 9725, 99), (5, 1945, 45), (25, 389, 20), (389, 25, 6), (1945, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9805 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9805 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9805) (divs := divs3 5 37 53)
    (pairs := [(1, 9805, 100), (5, 1961, 45), (37, 265, 17), (53, 185, 14), (185, 53, 8), (265, 37, 7), (1961, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

private theorem no_magic_center_9925 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (9925 : ℤ) ^ 2 :=
  not_magic_of_validDivCover (c := 9925) (divs := divs3 5 5 397)
    (pairs := [(1, 9925, 100), (5, 1985, 45), (25, 397, 20), (397, 25, 6), (1985, 5, 3)])
    (by decide)
    (fun _ hd => mem_divs3 (by norm_num) (by norm_num) (by norm_num) hd)
    (by decide) (by decide)

/-- Every candidate `c ∈ survivors5125To10024` has a strictly sum-free Pythagorean half-step
area set, ruling out **all** `3 × 3` magic squares of squares (primitive or scaled) with center
`S.a11 = (c : ℤ) ^ 2` purely in the Lean kernel (zero `native_decide`). -/
theorem no_magic_square_of_mem_survivors25 {c : ℕ} (hc : c ∈ survivors5125To10024) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  simp only [survivors5125To10024, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact no_magic_center_5125
  · exact no_magic_center_5185
  · exact no_magic_center_5365
  · exact no_magic_center_5945
  · exact no_magic_center_6625
  · exact no_magic_center_6845
  · exact no_magic_center_7585
  · exact no_magic_center_7625
  · exact no_magic_center_7685
  · exact no_magic_center_8245
  · exact no_magic_center_8381
  · exact no_magic_center_8405
  · exact no_magic_center_8425
  · exact no_magic_center_8585
  · exact no_magic_center_8725
  · exact no_magic_center_8825
  · exact no_magic_center_8845
  · exact no_magic_center_9125
  · exact no_magic_center_9265
  · exact no_magic_center_9325
  · exact no_magic_center_9425
  · exact no_magic_center_9605
  · exact no_magic_center_9725
  · exact no_magic_center_9805
  · exact no_magic_center_9925

/-- **Pure-Kernel Primitive Center Root Lower Bound (`10,024 < R.r11`, i.e. `10,025 ≤ R.r11`)**. -/
theorem pure_no_primitive_magic_center_le_10024 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      10024 < R.r11 := by
  intro R hpos hprim hmag
  have hgt5124 := pure_algebraic_no_primitive_magic_center_le_5124 R hpos hprim hmag
  by_contra hnot
  have hle : R.r11 ≤ 10024 := Nat.le_of_not_lt hnot
  have hmod4 := (primitive_center_primes_one_mod_four R hpos hprim hmag).2
  set j := (R.r11 - 5125) / 4
  have hj_eq : 5125 + 4 * j = R.r11 := by omega
  have hj_lt : j < 1225 := by omega
  have hchk := (List.all_eq_true.mp all_elim_5125_to_10024) j (List.mem_range.mpr hj_lt)
  dsimp only at hchk
  rw [hj_eq, algebraicElim_sound R hpos hprim hmag, Bool.false_or] at hchk
  rcases List.any_eq_true.mp hchk with ⟨c, hc_mem, hc_eq⟩
  have hmem : R.r11 ∈ survivors5125To10024 := (beq_iff_eq.mp hc_eq) ▸ hc_mem
  exact no_magic_square_of_mem_survivors25 hmem R.toSquare hmag rfl

/-- Pure-kernel primitive center root lower bound at `5,000` (`5,000 < R.r11`). -/
theorem pure_no_primitive_magic_center_le_5000 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      5000 < R.r11 := by
  intro R hpos hprim hmag
  have h := pure_algebraic_no_primitive_magic_center_le_5124 R hpos hprim hmag
  omega

/-- Pure-kernel primitive center root lower bound at `10,000` (`10,000 < R.r11`). -/
theorem pure_no_primitive_magic_center_le_10000 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      10000 < R.r11 := by
  intro R hpos hprim hmag
  have h := pure_no_primitive_magic_center_le_10024 R hpos hprim hmag
  omega

/-- **Pure-Kernel Universal Center Root Lower Bound (`10,024 < c`, i.e. `10,025 ≤ c`)**. -/
theorem pure_no_magic_square_center_le_10024 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 10024 < c :=
  lift_primitive_center_bound pure_no_primitive_magic_center_le_10024

/-- **Pure-Kernel Universal Center Root Lower Bound (`5,000 < c`)**, superseding `Shard01`. -/
theorem pure_no_magic_square_center_le_5000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5000 < c :=
  pure_algebraic_no_magic_square_center_le_5000

/-- **Pure-Kernel Universal Center Root Lower Bound (`10,000 < c`)**, superseding `Shard01` & `Shard02`. -/
theorem pure_no_magic_square_center_le_10000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 10000 < c := by
  intro S hS c hc
  have h := pure_no_magic_square_center_le_10024 S hS c hc
  omega

/-- **Pure-Kernel Universal Center Entry Lower Bound (`25,000,000 < S.a11`)**. -/
theorem pure_center_entry_gt_25000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 25000000 < S.a11 :=
  pure_algebraic_center_entry_gt_25000000

/-- **Pure-Kernel Universal Center Entry Lower Bound (`100,000,000 < S.a11`)**. -/
theorem pure_center_entry_gt_100000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 100000000 < S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 10024 < R.r11 := pure_no_magic_square_center_le_10024 S hS R.r11 ha11
  have hc_int : (10025 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- Sharp pure-kernel center entry lower bound `100,500,625 ≤ S.a11` (`10025² = 100,500,625`). -/
theorem pure_center_entry_ge_100500625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 100500625 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 10024 < R.r11 := pure_no_magic_square_center_le_10024 S hS R.r11 ha11
  have hc_int : (10025 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Pure-Kernel Universal Magic Sum Lower Bound (`75,000,000 < M`)**. -/
theorem pure_magic_sum_gt_75000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 75000000 < M :=
  pure_algebraic_magic_sum_gt_75000000

/-- **Pure-Kernel Universal Magic Sum Lower Bound (`300,000,000 < M`)**. -/
theorem pure_magic_sum_gt_300000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 300000000 < M := by
  intro S M hS hM
  have hcen := pure_center_entry_gt_100000000 S hS
  have hsum := magic_sum_eq_three_center S M hM
  linarith

/-- Negated existential form: no `3 × 3` magic square of 9 distinct positive squares has center
entry `S.a11 ≤ 100,000,000`, proved with pure standard axioms (`VERIFIED`, zero `native_decide`). -/
theorem pure_not_exists_magic_square_center_le_100000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 100000000 := by
  rintro ⟨S, hS, hle⟩
  have hgt := pure_center_entry_gt_100000000 S hS
  linarith

end MagicSquared.Gaussian.UniversalPureLowerBound5000
