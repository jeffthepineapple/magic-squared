import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.UniversalPureLowerBound1000
import MagicSquared.Gaussian.SmallP2QPureExclusions
import MagicSquared.Certificates.CheckerSoundness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Pure-Gaussian & Kernel-Decided Universal Lower Bounds `c > 2500`, `c > 3000`, `c > 5000` (`P001`)

Without invoking `native_decide` (`VERIFIED`, axioms `⊆ {propext, Classical.choice, Quot.sound}`)
and completely independent of the modular step-product divisor tower (`MasterStepDivisor` /
`Mod29..61`), this module unites `UniversalPureLowerBound1000` (`c ≥ 1525`), Milestone A
(`PrimePowerImpossibility`), Milestone B (`SemiprimeCenterImpossibility`), and
`SmallP2QPureExclusions` (`[1525 .. 5124]`) via exact prime-factorization classification:

1. **Complete `1 (mod 4)`-Only Composite Census (`split_composite_classification_le_3144` &
   `split_composite_classification_le_5124`)**: Every positive integer `r ≤ 3144` (resp. `r ≤ 5124`)
   whose prime divisors are all `≡ 1 (mod 4)` is either a prime power `p ^ k`, a semiprime `p * q`,
   or one of the `9 + 14 = 23` integers in `nineSplitCandidates ++ splitCandidates1525To3144`
   (resp. `9 + 33 = 42` integers in `nineSplitCandidates ++ splitCandidates1525To5124`).
   Because this is a pure number-theoretic classification of `1 (mod 4)`-only integers, it applies
   equally to partial 7-of-9 / 8-of-9 magic configurations (Hourglass, Edge-Missing) wherever
   prime-power and semiprime centers are obstructed.
2. **Pure-Gaussian Universal Bounds (`pure_no_magic_square_center_le_2500`,
   `pure_no_magic_square_center_le_3000`, `pure_no_magic_square_center_le_5000`,
   `pure_no_magic_square_center_le_5124`)**: Every `3×3` magic square of 9 distinct positive squares
   `S` (primitive or scaled) satisfies `5124 < c` (`5125 ≤ c`, so `2500 < c`, `3000 < c`, and
   `5000 < c` — replacing all of `Shard01` purely inside the Lean kernel!), `26,265,625 ≤ S.a11`
   (`25,000,000 < S.a11`, `9,000,000 < S.a11`, `6,250,000 < S.a11`), and `75,000,000 < M`.
-/

namespace MagicSquared.Gaussian.UniversalPureLowerBound2500

open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Gaussian.UniversalPureLowerBound1000
open MagicSquared.Gaussian.SmallP2QPureExclusions

/-! ## Prime-Factorization Census of `1 (mod 4)`-Only Integers up to `3144` and `5124` -/

private def isOddSmallFactorFree (p : ℕ) : Bool :=
  p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0

private def splitPrimes17To204 : List ℕ :=
  [17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197]

private theorem exists_min_prime_dvd {n : ℕ} (hn : 2 ≤ n) :
    ∃ p m : ℕ, Nat.Prime p ∧ n = p * m ∧ 1 ≤ m ∧ (∀ q : ℕ, 2 ≤ q → q ∣ n → p ≤ q) := by
  refine ⟨n.minFac, n / n.minFac, Nat.minFac_prime (by omega),
    (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm, ?_,
    fun q hq hqn => Nat.minFac_le_of_dvd hq hqn⟩
  exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos n)

private theorem split_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) : 5 ≤ p := by
  have h2 := hp.two_le; omega

private theorem split_prime_le_204_mem {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (hle : p ≤ 204) : p = 5 ∨ p = 13 ∨ p ∈ splitPrimes17To204 := by
  by_cases hp5 : p = 5
  · exact Or.inl hp5
  by_cases hp13 : p = 13
  · exact Or.inr (Or.inl hp13)
  right; right
  have hp17 : 17 ≤ p := by
    have h2 := hp.two_le
    by_contra hlt
    have h9 : p = 9 := by omega
    subst h9; exact absurd hp (by decide)
  have hnd : ∀ q : ℕ, Nat.Prime q → q ≠ p → p % q != 0 := by
    intro q hq hqp
    rw [bne_iff_ne]
    intro h0
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl
    · exact hq.ne_one rfl
    · exact hqp rfl
  have hfree : isOddSmallFactorFree p = true := by
    unfold isOddSmallFactorFree
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hnd 3 (by decide) (by omega), hnd 5 (by decide) (Ne.symm hp5)⟩,
      hnd 7 (by decide) (by omega)⟩, hnd 11 (by decide) (by omega)⟩,
      hnd 13 (by decide) (Ne.symm hp13)⟩
  obtain ⟨k, hk47, rfl⟩ : ∃ k : ℕ, k < 47 ∧ p = 4 * k + 17 :=
    ⟨(p - 17) / 4, by omega, by omega⟩
  have hfin : ∀ k : Fin 47, isOddSmallFactorFree (4 * k.1 + 17) = true →
      (4 * k.1 + 17) ∈ splitPrimes17To204 := by decide
  exact hfin ⟨k, hk47⟩ hfree

private theorem ge_17_of_mem_splitPrimes {p : ℕ} (hm : p ∈ splitPrimes17To204) : 17 ≤ p := by
  revert p hm; decide

private theorem le_32_of_mem_splitPrimes {p : ℕ} (hm : p ∈ splitPrimes17To204) (hle : p ≤ 32) :
    p ∈ ([17, 29] : List ℕ) := by
  revert p hm hle; decide

private theorem le_19_of_mem_splitPrimes {p : ℕ} (hm : p ∈ splitPrimes17To204) (hle : p ≤ 19) :
    p = 17 := by
  revert p hm hle; decide

private theorem mul_mem_of_p1_five :
    ∀ p₂ ∈ ([5, 13, 17, 29] : List ℕ), ∀ p₃ ∈ splitPrimes17To204,
      p₂ ≤ p₃ → 305 ≤ p₂ * p₃ → p₂ * p₃ ≤ 1024 →
      5 * (p₂ * p₃) ∈ splitCandidates1525To5124 := by decide

private theorem mul_mem_of_p1_thirteen :
    ∀ p₂ ∈ ([13, 17] : List ℕ), ∀ p₃ ∈ splitPrimes17To204,
      p₂ ≤ p₃ → p₂ * p₃ ≤ 394 →
      13 * (p₂ * p₃) ∈ splitCandidates1525To5124 := by decide

private theorem mul_mem_of_125 :
    ∀ p₄ ∈ (13 :: splitPrimes17To204),
      p₄ ≤ 40 → 5 * (5 * (5 * p₄)) ∈ splitCandidates1525To5124 := by decide

/-- Every integer `r ∈ [1525, 5124]` whose prime divisors are all `≡ 1 (mod 4)` is a prime power
`p ^ k` (`5⁵ = 3125`, `13³ = 2197`, `17³ = 4913`, or primes / prime squares), a semiprime `p * q`,
or one of the 33 explicit integers in `splitCandidates1525To5124`. -/
theorem split_composite_classification_1525_to_5124 (r : ℕ)
    (hr_ge : 1525 ≤ r) (hr_le : r ≤ 5124)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ r → p % 4 = 1) :
    (∃ p k : ℕ, Nat.Prime p ∧ r = p ^ k) ∨
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ r = p * q) ∨
    r ∈ splitCandidates1525To5124 := by
  obtain ⟨p₁, m₁, hp₁, hm₁, hm₁_pos, hp₁_min⟩ := exists_min_prime_dvd (n := r) (by omega)
  have hp₁_mod : p₁ % 4 = 1 := hall p₁ hp₁ ⟨m₁, hm₁⟩
  by_cases hm₁1 : m₁ = 1
  · exact Or.inl ⟨p₁, 1, hp₁, by rw [hm₁, hm₁1, mul_one, pow_one]⟩
  obtain ⟨p₂, m₂, hp₂, hm₂, hm₂_pos, hp₂_min⟩ := exists_min_prime_dvd (n := m₁) (by omega)
  have hp₂_dvd_r : p₂ ∣ r := ⟨p₁ * m₂, by rw [hm₁, hm₂]; ring⟩
  have hp₂_mod : p₂ % 4 = 1 := hall p₂ hp₂ hp₂_dvd_r
  have hp₁_le_p₂ : p₁ ≤ p₂ := hp₁_min p₂ hp₂.two_le hp₂_dvd_r
  by_cases hm₂1 : m₂ = 1
  · exact Or.inr (Or.inl ⟨p₁, p₂, hp₁, hp₂, by rw [hm₁, hm₂, hm₂1, mul_one]⟩)
  obtain ⟨p₃, m₃, hp₃, hm₃, hm₃_pos, hp₃_min⟩ := exists_min_prime_dvd (n := m₂) (by omega)
  have hp₃_dvd_m₁ : p₃ ∣ m₁ := ⟨p₂ * m₃, by rw [hm₂, hm₃]; ring⟩
  have hp₃_dvd_r : p₃ ∣ r := ⟨p₁ * (p₂ * m₃), by rw [hm₁, hm₂, hm₃]; ring⟩
  have hp₃_mod : p₃ % 4 = 1 := hall p₃ hp₃ hp₃_dvd_r
  have hp₂_le_p₃ : p₂ ≤ p₃ := hp₂_min p₃ hp₃.two_le hp₃_dvd_m₁
  have hr_eq : r = p₁ * (p₂ * (p₃ * m₃)) := by rw [hm₁, hm₂, hm₃]
  have hp₁_le17 : p₁ ≤ 17 := by
    by_contra hgt
    have h18 : 18 ≤ p₁ := by omega
    have h1 : 324 * 1 ≤ (p₂ * p₃) * m₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_trans h18 hp₁_le_p₂)
        (le_trans (le_trans h18 hp₁_le_p₂) hp₂_le_p₃)) hm₃_pos
    have h2 : 18 * 324 ≤ p₁ * ((p₂ * p₃) * m₃) := Nat.mul_le_mul h18 h1
    have hassoc : p₁ * ((p₂ * p₃) * m₃) = r := by rw [hr_eq]; ring
    omega
  have hp₁_cases : p₁ = 5 ∨ p₁ = 13 ∨ p₁ = 17 := by
    rcases split_prime_le_204_mem hp₁ hp₁_mod (by omega) with rfl | rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (le_19_of_mem_splitPrimes hmem (by omega)))
  rcases hp₁_cases with rfl | rfl | rfl
  · have hm₁_ge : 305 ≤ p₂ * (p₃ * m₃) := by omega
    have hm₁_le : p₂ * (p₃ * m₃) ≤ 1024 := by omega
    by_cases hm₃1 : m₃ = 1
    · subst hm₃1; rw [mul_one] at hm₁_ge hm₁_le hr_eq
      have hp₂_le32 : p₂ ≤ 32 := by
        by_contra hgt
        have h33 : 33 ≤ p₂ := by omega
        have hsq : 33 * 33 ≤ p₂ * p₃ := Nat.mul_le_mul h33 (le_trans h33 hp₂_le_p₃)
        omega
      have hp₂_mem : p₂ ∈ ([5, 13, 17, 29] : List ℕ) := by
        rcases split_prime_le_204_mem hp₂ hp₂_mod (by omega) with rfl | rfl | hmem
        · decide
        · decide
        · exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem 13
            (le_32_of_mem_splitPrimes hmem hp₂_le32))
      have hp₃_le204 : p₃ ≤ 204 := by
        have h5 : 5 * p₃ ≤ p₂ * p₃ := Nat.mul_le_mul_right p₃ hp₁_le_p₂; omega
      rcases split_prime_le_204_mem hp₃ hp₃_mod hp₃_le204 with rfl | rfl | hp₃_mem
      · have : p₂ * 5 ≤ 5 * 5 := Nat.mul_le_mul_right 5 hp₂_le_p₃; omega
      · have : p₂ * 13 ≤ 13 * 13 := Nat.mul_le_mul_right 13 hp₂_le_p₃; omega
      · exact Or.inr (Or.inr (hr_eq ▸ mul_mem_of_p1_five p₂ hp₂_mem p₃ hp₃_mem
          hp₂_le_p₃ hm₁_ge hm₁_le))
    · obtain ⟨p₄, m₄, hp₄, hm₄, hm₄_pos, _⟩ := exists_min_prime_dvd (n := m₃) (by omega)
      have hp₄_dvd_m₂ : p₄ ∣ m₂ := ⟨p₃ * m₄, by rw [hm₃, hm₄]; ring⟩
      have hp₄_dvd_r : p₄ ∣ r := ⟨5 * p₂ * p₃ * m₄, by rw [hr_eq, hm₄]; ring⟩
      have hp₄_mod : p₄ % 4 = 1 := hall p₄ hp₄ hp₄_dvd_r
      have hp₃_le_p₄ : p₃ ≤ p₄ := hp₃_min p₄ hp₄.two_le hp₄_dvd_m₂
      have hm₃_ge_p₄ : p₄ ≤ m₃ := by rw [hm₄]; exact Nat.le_mul_of_pos_right p₄ hm₄_pos
      have hp₂_le10 : p₂ ≤ 10 := by
        by_contra hgt
        have h11 : 11 ≤ p₂ := by omega
        have hp₃11 : 11 ≤ p₃ := le_trans h11 hp₂_le_p₃
        have hm₃11 : 11 ≤ m₃ := le_trans (le_trans hp₃11 hp₃_le_p₄) hm₃_ge_p₄
        have h1 : 11 * (11 * 11) ≤ p₂ * (p₃ * m₃) :=
          Nat.mul_le_mul h11 (Nat.mul_le_mul hp₃11 hm₃11)
        omega
      have hp₂_eq5 : p₂ = 5 := by
        rcases split_prime_le_204_mem hp₂ hp₂_mod (by omega) with rfl | rfl | hmem
        · rfl
        · omega
        · have := ge_17_of_mem_splitPrimes hmem; omega
      subst hp₂_eq5
      have hm₂_le : p₃ * m₃ ≤ 204 := by omega
      have hp₃_le14 : p₃ ≤ 14 := by
        by_contra hgt
        have h15 : 15 ≤ p₃ := by omega
        have hsq : 15 * 15 ≤ p₃ * m₃ :=
          Nat.mul_le_mul h15 (le_trans (le_trans h15 hp₃_le_p₄) hm₃_ge_p₄)
        omega
      have hp₃_cases : p₃ = 5 ∨ p₃ = 13 := by
        rcases split_prime_le_204_mem hp₃ hp₃_mod (by omega) with rfl | rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have := ge_17_of_mem_splitPrimes hmem; omega
      rcases hp₃_cases with rfl | rfl
      · by_cases hm₄1 : m₄ = 1
        · subst hm₄1; rw [mul_one] at hm₄; subst p₄
          rcases split_prime_le_204_mem hp₄ hp₄_mod (by omega) with rfl | rfl | hmem
          · omega
          · exact Or.inr (Or.inr (hr_eq ▸ mul_mem_of_125 13 (List.mem_cons_self _ _) (by omega)))
          · exact Or.inr (Or.inr (hr_eq ▸ mul_mem_of_125 m₃
              (List.mem_cons_of_mem 13 hmem) (by omega)))
        · obtain ⟨p₅, m₅, hp₅, hm₅, hm₅_pos, _⟩ := exists_min_prime_dvd (n := m₄) (by omega)
          have hp₅_dvd_r : p₅ ∣ r := ⟨125 * p₄ * m₅, by rw [hr_eq, hm₄, hm₅]; ring⟩
          have hm₄_ge5 : 5 ≤ m₄ :=
            le_trans (split_prime_ge_five hp₅ (hall p₅ hp₅ hp₅_dvd_r))
              (by rw [hm₅]; exact Nat.le_mul_of_pos_right p₅ hm₅_pos)
          have hp₄_le8 : p₄ ≤ 8 := by
            by_contra hgt; have := Nat.mul_le_mul (by omega : 9 ≤ p₄) hm₄_ge5; omega
          have hp₄_eq5 : p₄ = 5 := by
            rcases split_prime_le_204_mem hp₄ hp₄_mod (by omega) with rfl | rfl | hmem
            · rfl
            · omega
            · have := ge_17_of_mem_splitPrimes hmem; omega
          subst hp₄_eq5
          have hm₄_eq5 : m₄ = 5 := by
            rcases (by omega : m₄ = 5 ∨ m₄ = 6 ∨ m₄ = 7 ∨ m₄ = 8) with rfl | rfl | rfl | rfl
            · rfl
            · exfalso; have := hall 2 Nat.prime_two ⟨125 * 5 * 3, by rw [hr_eq, hm₄]⟩; omega
            · exfalso; have := hall 7 (by decide) ⟨125 * 5, by rw [hr_eq, hm₄]⟩; omega
            · exfalso; have := hall 2 Nat.prime_two ⟨125 * 5 * 4, by rw [hr_eq, hm₄]⟩; omega
          subst hm₄_eq5
          exact Or.inl ⟨5, 5, by decide, by rw [hr_eq, hm₄]; decide⟩
      · have h1 : 13 * m₄ ≤ p₄ * m₄ := Nat.mul_le_mul_right m₄ hp₃_le_p₄
        have hm₄1 : m₄ = 1 := by omega
        subst hm₄1; rw [mul_one] at hm₄
        have hp₄_eq13 : p₄ = 13 := by omega
        right; right; rw [hr_eq, hm₄, hp₄_eq13]; decide
  · have hm₁_le : p₂ * (p₃ * m₃) ≤ 394 := by omega
    have hp₃13 : 13 ≤ p₃ := le_trans hp₁_le_p₂ hp₂_le_p₃
    have hm₃1 : m₃ = 1 := by
      by_contra hne1
      obtain ⟨p₄, m₄, hp₄, hm₄, hm₄_pos, _⟩ := exists_min_prime_dvd (n := m₃) (by omega)
      have hp₄_dvd_r : p₄ ∣ r := ⟨13 * p₂ * p₃ * m₄, by rw [hr_eq, hm₄]; ring⟩
      have hm₃_ge5 : 5 ≤ m₃ :=
        le_trans (split_prime_ge_five hp₄ (hall p₄ hp₄ hp₄_dvd_r))
          (by rw [hm₄]; exact Nat.le_mul_of_pos_right p₄ hm₄_pos)
      have h1 : 13 * (13 * 5) ≤ p₂ * (p₃ * m₃) :=
        Nat.mul_le_mul hp₁_le_p₂ (Nat.mul_le_mul hp₃13 hm₃_ge5)
      omega
    subst hm₃1; rw [mul_one] at hm₁_le hr_eq
    have hp₂_le19 : p₂ ≤ 19 := by
      by_contra hgt
      have h20 : 20 ≤ p₂ := by omega
      have hsq : 20 * 20 ≤ p₂ * p₃ := Nat.mul_le_mul h20 (le_trans h20 hp₂_le_p₃)
      omega
    have hp₂_mem : p₂ ∈ ([13, 17] : List ℕ) := by
      rcases split_prime_le_204_mem hp₂ hp₂_mod (by omega) with rfl | rfl | hmem
      · omega
      · decide
      · rw [le_19_of_mem_splitPrimes hmem hp₂_le19]; decide
    have hp₃_le30 : p₃ ≤ 30 := by
      have h13 : 13 * p₃ ≤ p₂ * p₃ := Nat.mul_le_mul_right p₃ hp₁_le_p₂; omega
    rcases split_prime_le_204_mem hp₃ hp₃_mod (by omega) with rfl | rfl | hp₃_mem
    · omega
    · have hp₂_eq13 : p₂ = 13 := by omega
      subst hp₂_eq13
      exact Or.inl ⟨13, 3, by decide, by rw [hr_eq]; decide⟩
    · exact Or.inr (Or.inr (hr_eq ▸ mul_mem_of_p1_thirteen p₂ hp₂_mem p₃ hp₃_mem
        hp₂_le_p₃ hm₁_le))
  · have hm₁_le : p₂ * (p₃ * m₃) ≤ 301 := by omega
    have hp₃17 : 17 ≤ p₃ := le_trans hp₁_le_p₂ hp₂_le_p₃
    have hm₃1 : m₃ = 1 := by
      have h1 : 289 * m₃ ≤ (p₂ * p₃) * m₃ :=
        Nat.mul_le_mul_right m₃ (Nat.mul_le_mul hp₁_le_p₂ hp₃17)
      have hassoc : (p₂ * p₃) * m₃ = p₂ * (p₃ * m₃) := by ring
      omega
    subst hm₃1; rw [mul_one] at hm₁_le hr_eq
    have h1 : 17 * p₃ ≤ p₂ * p₃ := Nat.mul_le_mul_right p₃ hp₁_le_p₂
    have hp₃_eq17 : p₃ = 17 := by omega
    have hp₂_eq17 : p₂ = 17 := by omega
    subst hp₂_eq17 hp₃_eq17
    exact Or.inl ⟨17, 3, by decide, by rw [hr_eq]; decide⟩

/-- Specialization of `split_composite_classification_1525_to_5124` to `[1525, 3144]`. -/
theorem split_composite_classification_1525_to_3144 (r : ℕ)
    (hr_ge : 1525 ≤ r) (hr_le : r ≤ 3144)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ r → p % 4 = 1) :
    (∃ p k : ℕ, Nat.Prime p ∧ r = p ^ k) ∨
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ r = p * q) ∨
    r ∈ splitCandidates1525To3144 := by
  rcases split_composite_classification_1525_to_5124 r hr_ge (by omega) hall with hp | hs | hmem
  · exact Or.inl hp
  · exact Or.inr (Or.inl hs)
  · right; right
    rcases List.mem_append.mp hmem with hlo | hhi
    · exact hlo
    · exfalso
      have hgt : ∀ x ∈ splitCandidates3145To5124, 3145 ≤ x := by decide
      have := hgt r hhi; omega

/-- Full `[1, 3144]` census of `1 (mod 4)`-only integers (`23` multi-factor composites). -/
theorem split_composite_classification_le_3144 (r : ℕ) (hr_pos : 1 ≤ r) (hr_le : r ≤ 3144)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ r → p % 4 = 1) :
    (∃ p k : ℕ, Nat.Prime p ∧ r = p ^ k) ∨
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ r = p * q) ∨
    r ∈ nineSplitCandidates ++ splitCandidates1525To3144 := by
  by_cases h1524 : r ≤ 1524
  · exact (split_composite_classification_le_1524 r hr_pos h1524 hall).imp id
      (Or.imp id (List.mem_append_left _))
  · exact (split_composite_classification_1525_to_3144 r (by omega) hr_le hall).imp id
      (Or.imp id (List.mem_append_right _))

/-- Full `[1, 5124]` census of `1 (mod 4)`-only integers (`42` multi-factor composites). -/
theorem split_composite_classification_le_5124 (r : ℕ) (hr_pos : 1 ≤ r) (hr_le : r ≤ 5124)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ r → p % 4 = 1) :
    (∃ p k : ℕ, Nat.Prime p ∧ r = p ^ k) ∨
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ r = p * q) ∨
    r ∈ nineSplitCandidates ++ splitCandidates1525To5124 := by
  by_cases h1524 : r ≤ 1524
  · exact (split_composite_classification_le_1524 r hr_pos h1524 hall).imp id
      (Or.imp id (List.mem_append_left _))
  · exact (split_composite_classification_1525_to_5124 r (by omega) hr_le hall).imp id
      (Or.imp id (List.mem_append_right _))

/-! ## Pure-Gaussian Universal Lower Bounds (`c > 2500`, `c > 3000`, `c > 5000`, `c > 5124`) -/

/-- **Pure-Gaussian Primitive Center Root Lower Bound (`5124 < R.r11`, i.e. `5125 ≤ R.r11`).** -/
theorem pure_no_primitive_magic_center_le_5124 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      5124 < R.r11 := by
  intro R hpos hprim hmagic
  by_contra hnot
  have hr_ge : 1525 ≤ R.r11 := by
    have := pure_no_primitive_magic_center_le_1524 R hpos hprim hmagic; omega
  have hall := (primitive_center_primes_one_mod_four R hpos hprim hmagic).1
  rcases split_composite_classification_1525_to_5124 R.r11 hr_ge (by omega) hall with
      ⟨p, k, hp, hpk⟩ | ⟨p, q, hp, hq, hpq⟩ | hmem
  · apply no_magic_square_prime_power_center p k hp R.toSquare hmagic
    change (R.r11 : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2; rw [hpk]
  · apply no_magic_square_semiprime_center p q hp hq R.toSquare hmagic
    change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2; rw [hpq]
  · exact not_magic_primitive_of_check_false R
      (checkCenterCandidate_false_of_mem_1525_5124 hmem) hpos hprim hmagic

theorem pure_no_primitive_magic_center_le_3144 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      3144 < R.r11 := fun R hpos hprim hmagic =>
  lt_of_le_of_lt (by decide : 3144 ≤ 5124) (pure_no_primitive_magic_center_le_5124 R hpos hprim hmagic)

theorem pure_no_primitive_magic_center_le_2500 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      2500 < R.r11 := fun R hpos hprim hmagic =>
  lt_of_le_of_lt (by decide : 2500 ≤ 5124) (pure_no_primitive_magic_center_le_5124 R hpos hprim hmagic)

/-- **Pure-Gaussian Universal Center Root Lower Bound (`5124 < c`, i.e. `5125 ≤ c`).** -/
theorem pure_no_magic_square_center_le_5124 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5124 < c := by
  intro S hS c hc
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : 5124 < R.r11 := pure_no_primitive_magic_center_le_5124 R hpos hprim hmagic
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [ha11, hc] at hscale
  have hsq_nat : (g * R.r11) ^ 2 = c ^ 2 := by exact_mod_cast (by push_cast; linarith : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2)
  have hgc : g * R.r11 = c := by
    rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  have hle : R.r11 ≤ c := hgc ▸ Nat.le_mul_of_pos_left R.r11 hg
  omega

theorem pure_no_magic_square_center_le_5000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5000 < c :=
  fun S hS c hc => lt_of_le_of_lt (by decide) (pure_no_magic_square_center_le_5124 S hS c hc)

theorem pure_no_magic_square_center_le_3144 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 3144 < c :=
  fun S hS c hc => lt_of_le_of_lt (by decide) (pure_no_magic_square_center_le_5124 S hS c hc)

theorem pure_no_magic_square_center_le_3000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 3000 < c :=
  fun S hS c hc => lt_of_le_of_lt (by decide) (pure_no_magic_square_center_le_5124 S hS c hc)

theorem pure_no_magic_square_center_le_2500 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 2500 < c :=
  fun S hS c hc => lt_of_le_of_lt (by decide) (pure_no_magic_square_center_le_5124 S hS c hc)

/-- **Pure-Gaussian Sharp Center Entry Bound (`26,265,625 ≤ S.a11`, `5125² = 26,265,625`).** -/
theorem pure_center_entry_ge_26265625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 26265625 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _, hS_eq, _⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : (5125 : ℤ) ≤ (R.r11 : ℤ) := by
    have := pure_no_magic_square_center_le_5124 S hS R.r11 ha11; omega
  rw [ha11]; nlinarith

theorem pure_center_entry_gt_25000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 25000000 < S.a11 :=
  fun S hS => by linarith [pure_center_entry_ge_26265625 S hS]

theorem pure_center_entry_ge_9891025 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 9891025 ≤ S.a11 :=
  fun S hS => by linarith [pure_center_entry_ge_26265625 S hS]

theorem pure_center_entry_gt_9000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 9000000 < S.a11 :=
  fun S hS => by linarith [pure_center_entry_ge_26265625 S hS]

theorem pure_center_entry_gt_6250000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 6250000 < S.a11 :=
  fun S hS => by linarith [pure_center_entry_ge_26265625 S hS]

theorem pure_magic_sum_gt_75000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 75000000 < M :=
  fun S M hS hM => by linarith [pure_center_entry_ge_26265625 S hS, magic_sum_eq_three_center S M hM]

theorem pure_magic_sum_gt_27000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 27000000 < M :=
  fun S M hS hM => by linarith [pure_magic_sum_gt_75000000 S M hS hM]

theorem pure_magic_sum_gt_18750000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 18750000 < M :=
  fun S M hS hM => by linarith [pure_magic_sum_gt_75000000 S M hS hM]

end MagicSquared.Gaussian.UniversalPureLowerBound2500
