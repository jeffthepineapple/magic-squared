import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.NoSquareStep
import MagicSquared.Descent.NoDoubleSquareStep
import MagicSquared.Descent.SquarefreeCoreBounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unique Squarefree Core of Lucas Steps and Odd-Exponent Odd Prime Divisors

In any `3 × 3` magic square of distinct positive squares `S = lucasSquare C u v`, each of the
four central lines forms a non-degenerate 3-term arithmetic progression of positive squares
`C - s, C, C + s` with step magnitude `d = s.natAbs > 0`
(`d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]`).

Writing `d = m * t ^ 2` with `Squarefree m` makes `m` a congruent number. Using
`Nat.sq_mul_squarefree` with Fermat's non-congruence of `1` (`NoSquareStep`) and `2`
(`NoDoubleSquareStep`), this module:
1. Defines & characterizes the unique squarefree core (`squarefreeCore d`, `squareRootPart d`) of
   every positive natural `d`, proving uniqueness and `p ∣ squarefreeCore d ↔ Odd (d.factorization p)`.
2. Proves `m ≠ 0`, `m ≠ 1` (`NoSquareStep`), and `m ≠ 2` (`NoDoubleSquareStep`), hence `3 ≤ m`.
3. Proves every step `d` of a magic square of squares has an odd prime (`Nat.Prime p ∧ p % 2 = 1`)
   dividing `squarefreeCore d` — i.e., dividing `d` to an **odd** exponent!
-/

namespace MagicSquared.Descent.NoCongruentStepOneOrTwo

open scoped BigOperators
open MagicSquared.Descent.NoSquareStep
open MagicSquared.Descent.NoDoubleSquareStep

/-! ## 1. Unique Squarefree Core Decomposition of Positive Naturals -/

/-- The canonical squarefree core of `n : ℕ`: `0` when `n = 0`, and for `n > 0` the unique
squarefree natural number `m` such that `n = m * t ^ 2`. -/
def squarefreeCore (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

/-- The maximal square-root factor of `n : ℕ`: `0` when `n = 0`, and for `n > 0` the unique
positive natural number `t` such that `n = squarefreeCore n * t ^ 2`. -/
def squareRootPart (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

@[simp] theorem squarefreeCore_zero : squarefreeCore 0 = 0 := rfl
@[simp] theorem squareRootPart_zero : squareRootPart 0 = 0 := rfl

/-- From `Nat.sq_mul_squarefree`, every `d > 0` decomposes as `d = m * t ^ 2` with `Squarefree m`,
`0 < m`, and `0 < t`. -/
theorem exists_pos_squarefree_core {d : ℕ} (hd : 0 < d) :
    ∃ m t : ℕ, 0 < m ∧ 0 < t ∧ d = m * t ^ 2 ∧ Squarefree m := by
  obtain ⟨m, t, hmt, hsq⟩ := Nat.sq_mul_squarefree d
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmt; omega
  have ht0 : t ≠ 0 := by rintro rfl; simp at hmt; omega
  exact ⟨m, t, Nat.pos_of_ne_zero hm0, Nat.pos_of_ne_zero ht0, by linarith, hsq⟩

/-- Prime-factorization parity characterization of any decomposition `d = m * t ^ 2` (`0 < d`,
`Squarefree m`): `m.factorization p = d.factorization p % 2` and
`t.factorization p = d.factorization p / 2` for every `p : ℕ`. -/
theorem squarefree_decomp_factorization {d m t : ℕ}
    (hd : 0 < d) (hfac : d = m * t ^ 2) (hsq : Squarefree m) :
    0 < m ∧ 0 < t ∧
      (∀ p : ℕ, d.factorization p = m.factorization p + 2 * t.factorization p) ∧
      (∀ p : ℕ, m.factorization p = d.factorization p % 2) ∧
      (∀ p : ℕ, t.factorization p = d.factorization p / 2) := by
  have hm0 : m ≠ 0 := hsq.ne_zero
  have ht2_0 : t ^ 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfac; omega
  have ht0 : t ≠ 0 := fun h0 => ht2_0 (by simp [h0])
  have hexp : ∀ p : ℕ, d.factorization p = m.factorization p + 2 * t.factorization p := fun p => by
    rw [hfac, Nat.factorization_mul hm0 ht2_0, Nat.factorization_pow]
    simp [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨Nat.pos_of_ne_zero hm0, Nat.pos_of_ne_zero ht0, hexp, fun p => ?_, fun p => ?_⟩
  · have := hsq.natFactorization_le_one p; have := hexp p; omega
  · have := hsq.natFactorization_le_one p; have := hexp p; omega

/-- **Uniqueness of the Squarefree Core and Square-Root Part.** -/
theorem squarefree_core_unique {d m₁ t₁ m₂ t₂ : ℕ} (hd : 0 < d)
    (h₁ : d = m₁ * t₁ ^ 2) (hsq₁ : Squarefree m₁)
    (h₂ : d = m₂ * t₂ ^ 2) (hsq₂ : Squarefree m₂) :
    m₁ = m₂ ∧ t₁ = t₂ := by
  obtain ⟨hm₁, ht₁, _, hmod₁, hdiv₁⟩ := squarefree_decomp_factorization hd h₁ hsq₁
  obtain ⟨hm₂, ht₂, _, hmod₂, hdiv₂⟩ := squarefree_decomp_factorization hd h₂ hsq₂
  exact ⟨Nat.eq_of_factorization_eq hm₁.ne' hm₂.ne' (fun p => by rw [hmod₁, hmod₂]),
         Nat.eq_of_factorization_eq ht₁.ne' ht₂.ne' (fun p => by rw [hdiv₁, hdiv₂])⟩

/-- Every positive natural number `d` has a **unique** squarefree core `m` with `d = m * t ^ 2`. -/
theorem existsUnique_squarefree_core {d : ℕ} (hd : 0 < d) :
    ∃! m : ℕ, Squarefree m ∧ ∃ t : ℕ, d = m * t ^ 2 := by
  obtain ⟨m, t, _, _, hfac, hsq⟩ := exists_pos_squarefree_core hd
  exact ⟨m, ⟨hsq, t, hfac⟩, fun m' ⟨hsq', t', hfac'⟩ =>
    (squarefree_core_unique hd hfac' hsq' hfac hsq).1⟩

/-- Any squarefree decomposition `d = m * t ^ 2` (`0 < d`, `Squarefree m`) coincides with
`(squarefreeCore d, squareRootPart d)`. -/
theorem eq_squarefreeCore_and_squareRootPart {d m t : ℕ}
    (hd : 0 < d) (hfac : d = m * t ^ 2) (hsq : Squarefree m) :
    m = squarefreeCore d ∧ t = squareRootPart d := by
  obtain ⟨hm, ht, _, hmod, hdiv⟩ := squarefree_decomp_factorization hd hfac hsq
  have hd0 : d ≠ 0 := hd.ne'
  have hm_sub : m.primeFactors ⊆ d.primeFactors := Nat.primeFactors_mono ⟨t ^ 2, hfac⟩ hd0
  have ht_sub : t.primeFactors ⊆ d.primeFactors :=
    Nat.primeFactors_mono ⟨m * t, by rw [hfac]; ring⟩ hd0
  constructor
  · unfold squarefreeCore; rw [if_neg hd0]
    calc m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
            (Nat.factorization_prod_pow_eq_self hm.ne').symm
      _ = ∏ p ∈ d.primeFactors, p ^ (m.factorization p) :=
            Finset.prod_subset hm_sub (fun p _ hp => by
              rw [Finsupp.not_mem_support_iff.mp hp, pow_zero])
      _ = ∏ p ∈ d.primeFactors, p ^ (d.factorization p % 2) :=
            Finset.prod_congr rfl (fun p _ => by rw [hmod p])
  · unfold squareRootPart; rw [if_neg hd0]
    calc t = ∏ p ∈ t.primeFactors, p ^ (t.factorization p) :=
            (Nat.factorization_prod_pow_eq_self ht.ne').symm
      _ = ∏ p ∈ d.primeFactors, p ^ (t.factorization p) :=
            Finset.prod_subset ht_sub (fun p _ hp => by
              rw [Finsupp.not_mem_support_iff.mp hp, pow_zero])
      _ = ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2) :=
            Finset.prod_congr rfl (fun p _ => by rw [hdiv p])

/-- **Canonical Specification of `squarefreeCore` and `squareRootPart`.** -/
theorem squarefreeCore_spec {d : ℕ} (hd : 0 < d) :
    Squarefree (squarefreeCore d) ∧ 0 < squarefreeCore d ∧ 0 < squareRootPart d ∧
      d = squarefreeCore d * (squareRootPart d) ^ 2 := by
  obtain ⟨m, t, hm, ht, hfac, hsq⟩ := exists_pos_squarefree_core hd
  obtain ⟨rfl, rfl⟩ := eq_squarefreeCore_and_squareRootPart hd hfac hsq
  exact ⟨hsq, hm, ht, hfac⟩

/-- Exact iff characterization of `(squarefreeCore d, squareRootPart d)` for `0 < d`. -/
theorem squarefree_decomp_iff_eq_core {d m t : ℕ} (hd : 0 < d) :
    (d = m * t ^ 2 ∧ Squarefree m) ↔ (m = squarefreeCore d ∧ t = squareRootPart d) := by
  refine ⟨fun ⟨hfac, hsq⟩ => eq_squarefreeCore_and_squareRootPart hd hfac hsq, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨(squarefreeCore_spec hd).2.2.2, (squarefreeCore_spec hd).1⟩

/-- Characterization of `squarefreeCore d` alone (`0 < d`). -/
theorem eq_squarefreeCore_iff {d m : ℕ} (hd : 0 < d) :
    m = squarefreeCore d ↔ Squarefree m ∧ ∃ t : ℕ, d = m * t ^ 2 :=
  ⟨fun h => h ▸ ⟨(squarefreeCore_spec hd).1, squareRootPart d, (squarefreeCore_spec hd).2.2.2⟩,
   fun ⟨hsq, _, hfac⟩ => (eq_squarefreeCore_and_squareRootPart hd hfac hsq).1⟩

/-- Quadratic-scaling invariance of `squarefreeCore` (`d > 0`, `k > 0`). -/
theorem squarefreeCore_mul_sq {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    squarefreeCore (d * k ^ 2) = squarefreeCore d := by
  obtain ⟨hsq, _, _, hfac⟩ := squarefreeCore_spec hd
  have hdk : 0 < d * k ^ 2 := Nat.mul_pos hd (Nat.pow_pos hk)
  have hfac' : d * k ^ 2 = squarefreeCore d * (squareRootPart d * k) ^ 2 := by
    calc d * k ^ 2 = (squarefreeCore d * (squareRootPart d) ^ 2) * k ^ 2 := by rw [← hfac]
      _ = squarefreeCore d * (squareRootPart d * k) ^ 2 := by ring
  exact (eq_squarefreeCore_and_squareRootPart hdk hfac' hsq).1.symm

theorem squarefreeCore_sq_mul {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    squarefreeCore (k ^ 2 * d) = squarefreeCore d := by
  rw [mul_comm]; exact squarefreeCore_mul_sq hd hk

/-- **Prime-Divisor Parity Criterion for `squarefreeCore`.**
For `0 < d` and prime `p`, `p ∣ squarefreeCore d` iff `d.factorization p % 2 = 1`. -/
theorem prime_dvd_squarefreeCore_iff_mod_two {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) :
    p ∣ squarefreeCore d ↔ d.factorization p % 2 = 1 := by
  obtain ⟨hsq, hm_pos, _, hfac⟩ := squarefreeCore_spec hd
  obtain ⟨_, _, _, hmod, _⟩ := squarefree_decomp_factorization hd hfac hsq
  have hle : (squarefreeCore d).factorization p ≤ 1 := hsq.natFactorization_le_one p
  rw [hp.dvd_iff_one_le_factorization hm_pos.ne']
  have hm_eq := hmod p
  omega

/-- Equivalent `Odd` formulation: `p ∣ squarefreeCore d ↔ Odd (d.factorization p)`. -/
theorem prime_dvd_squarefreeCore_iff_odd_factorization {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) :
    p ∣ squarefreeCore d ↔ Odd (d.factorization p) := by
  rw [prime_dvd_squarefreeCore_iff_mod_two hd hp, Nat.odd_iff]

/-- Equivalent `padicValNat` formulation: `p ∣ squarefreeCore d ↔ Odd (padicValNat p d)`. -/
theorem prime_dvd_squarefreeCore_iff_odd_padicValNat {d p : ℕ} (hd : 0 < d) (hp : Nat.Prime p) :
    p ∣ squarefreeCore d ↔ Odd (padicValNat p d) := by
  rw [prime_dvd_squarefreeCore_iff_odd_factorization hd hp, Nat.factorization_def d hp]

/-- Explicit prime-power valuation witness: if `0 < d` and prime `p` divides `squarefreeCore d`,
then `p` divides `d` to an exact odd power `2 * k + 1`. -/
theorem exact_odd_prime_pow_dvd_of_dvd_squarefreeCore {d p : ℕ}
    (hd : 0 < d) (hp : Nat.Prime p) (hdvd : p ∣ squarefreeCore d) :
    p ∣ d ∧ ∃ k : ℕ, p ^ (2 * k + 1) ∣ d ∧ ¬ p ^ (2 * k + 2) ∣ d := by
  obtain ⟨_, _, _, hfac⟩ := squarefreeCore_spec hd
  have hpd : p ∣ d := dvd_trans hdvd ⟨(squareRootPart d) ^ 2, hfac⟩
  obtain ⟨k, hk⟩ := (prime_dvd_squarefreeCore_iff_odd_factorization hd hp).mp hdvd
  refine ⟨hpd, k, ?_, ?_⟩
  · have hord : p ^ (d.factorization p) ∣ d := Nat.ordProj_dvd d p
    rwa [hk] at hord
  · have hnot : ¬ p ^ (d.factorization p + 1) ∣ d := Nat.pow_succ_factorization_not_dvd hd.ne' hp
    rwa [hk] at hnot

/-! ## 2. Odd Prime Divisors of Squarefree Numbers `≥ 3` & 3-Term APs -/

/-- Any squarefree natural number `m ≥ 3` has an odd prime divisor (`Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ m`). -/
theorem squarefree_ge_three_exists_odd_prime {m : ℕ} (hsq : Squarefree m) (hm : 3 ≤ m) :
    ∃ p : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ m := by
  obtain ⟨p, hp, hp3, hdvd⟩ :=
    MagicSquared.Descent.SquarefreeCoreBounds.squarefree_ge_three_has_odd_prime hsq hm
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact ⟨p, hp, hodd, hdvd⟩

/-- In any non-degenerate 3-term AP of positive squares `C - s, C, C + s` (`s ≠ 0`), writing
`s.natAbs = m * t ^ 2` gives `m ≠ 0`, `m ≠ 1`, `m ≠ 2`, and `3 ≤ m`. -/
theorem three_ap_pos_squares_core_exclusions (C s : ℤ)
    (hs : s ≠ 0) (hC : IsPosSquare C) (hm_sq : IsPosSquare (C - s)) (hp_sq : IsPosSquare (C + s))
    (m t : ℕ) (hfac : s.natAbs = m * t ^ 2) :
    m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 ∧ 3 ≤ m := by
  have hd_pos : 0 < s.natAbs := Int.natAbs_pos.mpr hs
  have hm0 : m ≠ 0 := by rintro rfl; simp at hfac; omega
  have hm1 : m ≠ 1 := fun h => by
    subst h; exact no_three_ap_pos_squares_square_step C s hs hC hm_sq hp_sq t (by simpa using hfac)
  have hm2 : m ≠ 2 := fun h => by
    subst h; exact no_three_ap_pos_squares_double_square_step C s hs hC hm_sq hp_sq t hfac
  exact ⟨hm0, hm1, hm2, by omega⟩

/-- For any non-degenerate 3-term AP of positive squares `C - s, C, C + s` (`s ≠ 0`), the unique
squarefree core `m = squarefreeCore s.natAbs` satisfies `3 ≤ m` and has an odd prime divisor. -/
theorem three_ap_pos_squares_squarefreeCore (C s : ℤ)
    (hs : s ≠ 0) (hC : IsPosSquare C) (hm_sq : IsPosSquare (C - s)) (hp_sq : IsPosSquare (C + s)) :
    let m := squarefreeCore s.natAbs
    Squarefree m ∧ m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 ∧ 3 ≤ m ∧
      ∃ p : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ m := by
  dsimp only
  obtain ⟨hsq, _, _, hfac⟩ := squarefreeCore_spec (Int.natAbs_pos.mpr hs)
  obtain ⟨hm0, hm1, hm2, hm3⟩ := three_ap_pos_squares_core_exclusions C s hs hC hm_sq hp_sq
    (squarefreeCore s.natAbs) (squareRootPart s.natAbs) hfac
  exact ⟨hsq, hm0, hm1, hm2, hm3, squarefree_ge_three_exists_odd_prime hsq hm3⟩

/-! ## 3. Congruent Core Exclusions (`m ≠ 0, 1, 2`, `3 ≤ m`) on `3 × 3` Magic Squares of Squares -/

/-- For any step `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` of a `3 × 3` magic
square of squares `S = lucasSquare C u v` and any factorization `d = m * t ^ 2`, one has
`m ≠ 0` (`step_pos`), `m ≠ 1` (`NoSquareStep`), `m ≠ 2` (`NoDoubleSquareStep`), hence `3 ≤ m`. -/
theorem step_core_ne_zero_one_two (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs])
    (m t : ℕ) (hfac : d = m * t ^ 2) :
    m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 ∧ 3 ≤ m := by
  have hd_pos : 0 < d := MagicSquared.Descent.SquarefreeCoreBounds.step_pos S C u v hS hL d hd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hfac; omega
  have hm1 : m ≠ 1 := fun h => by
    subst h; exact no_step_is_square S C u v hS hL d hd t (by simpa using hfac)
  have hm2 : m ≠ 2 := fun h => by
    subst h; exact no_step_is_double_square S C u v hS hL d hd t hfac
  exact ⟨hm0, hm1, hm2, by omega⟩

/-- **Unique Squarefree Core Characterization for Magic Square Steps.**
Every step `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` of `S = lucasSquare C u v`
has unique squarefree core `m = squarefreeCore d` (`d = m * s ^ 2`, `Squarefree m`), satisfying
`m ≠ 0`, `m ≠ 1`, `m ≠ 2`, `3 ≤ m`, and `∃ p, Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ m`. -/
theorem step_squarefreeCore_obstruction (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    let m := squarefreeCore d
    let s := squareRootPart d
    d = m * s ^ 2 ∧ Squarefree m ∧ 0 < s ∧
      m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 ∧ 3 ≤ m ∧
      (∀ m' s' : ℕ, d = m' * s' ^ 2 → Squarefree m' → m' = m ∧ s' = s) ∧
      (∃ p : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ m) := by
  dsimp only
  have hd_pos : 0 < d := MagicSquared.Descent.SquarefreeCoreBounds.step_pos S C u v hS hL d hd
  obtain ⟨hsq, _, hs_pos, hfac⟩ := squarefreeCore_spec hd_pos
  obtain ⟨hm0, hm1, hm2, hm3⟩ :=
    step_core_ne_zero_one_two S C u v hS hL d hd (squarefreeCore d) (squareRootPart d) hfac
  exact ⟨hfac, hsq, hs_pos, hm0, hm1, hm2, hm3,
    fun _ _ hfac' hsq' => eq_squarefreeCore_and_squareRootPart hd_pos hfac' hsq',
    squarefree_ge_three_exists_odd_prime hsq hm3⟩

/-- Direct `squarefreeCore d` exclusion of `0`, `1`, and `2` on every magic square step `d`. -/
theorem no_congruent_step_core_zero_one_two (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    squarefreeCore d ≠ 0 ∧ squarefreeCore d ≠ 1 ∧ squarefreeCore d ≠ 2 ∧ 3 ≤ squarefreeCore d := by
  obtain ⟨_, _, _, hm0, hm1, hm2, hm3, _, _⟩ := step_squarefreeCore_obstruction S C u v hS hL d hd
  exact ⟨hm0, hm1, hm2, hm3⟩

/-- Existential-unique `∃! m` formulation for each positive step `d` of a magic square of squares. -/
theorem existsUnique_step_squarefree_core_with_odd_prime (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    (∃! m : ℕ, Squarefree m ∧ ∃ s : ℕ, d = m * s ^ 2) ∧
      ∀ m s : ℕ, d = m * s ^ 2 → Squarefree m →
        m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 ∧ 3 ≤ m ∧ ∃ p : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ m := by
  have hd_pos : 0 < d := MagicSquared.Descent.SquarefreeCoreBounds.step_pos S C u v hS hL d hd
  refine ⟨existsUnique_squarefree_core hd_pos, fun m s hfac hsq => ?_⟩
  obtain ⟨hm0, hm1, hm2, hm3⟩ := step_core_ne_zero_one_two S C u v hS hL d hd m s hfac
  exact ⟨hm0, hm1, hm2, hm3, squarefree_ge_three_exists_odd_prime hsq hm3⟩

/-! ## 4. Odd Prime Dividing Every Step to an Odd Exponent -/

/-- **Odd-Exponent Odd Prime Divisor Theorem (`factorization` & `padicValNat` form).**
Every step `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` of a `3 × 3` magic square of
squares `S = lucasSquare C u v` has an odd prime `p` (`Nat.Prime p ∧ p % 2 = 1`) dividing
`squarefreeCore d` — equivalently dividing `d` with **odd** multiplicity. -/
theorem step_has_odd_prime_odd_exponent (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    ∃ p : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧
      p ∣ squarefreeCore d ∧ p ∣ d ∧
      d.factorization p % 2 = 1 ∧ Odd (d.factorization p) ∧ Odd (padicValNat p d) := by
  have hd_pos : 0 < d := MagicSquared.Descent.SquarefreeCoreBounds.step_pos S C u v hS hL d hd
  obtain ⟨_, _, _, _, _, _, _, _, ⟨p, hp, hodd_p, hdvd_core⟩⟩ :=
    step_squarefreeCore_obstruction S C u v hS hL d hd
  obtain ⟨hpd, _⟩ := exact_odd_prime_pow_dvd_of_dvd_squarefreeCore hd_pos hp hdvd_core
  exact ⟨p, hp, hodd_p, hdvd_core, hpd,
    (prime_dvd_squarefreeCore_iff_mod_two hd_pos hp).mp hdvd_core,
    (prime_dvd_squarefreeCore_iff_odd_factorization hd_pos hp).mp hdvd_core,
    (prime_dvd_squarefreeCore_iff_odd_padicValNat hd_pos hp).mp hdvd_core⟩

/-- **Odd-Exponent Odd Prime Divisor Theorem (Explicit Prime-Power Form).**
Every step `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` of `S = lucasSquare C u v`
admits an odd prime `p` (`p % 2 = 1`) and `k : ℕ` with `p ^ (2 * k + 1) ∣ d` and `¬ p ^ (2 * k + 2) ∣ d`. -/
theorem step_exists_exact_odd_prime_pow_dvd (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    ∃ p k : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧ p ^ (2 * k + 1) ∣ d ∧ ¬ p ^ (2 * k + 2) ∣ d := by
  have hd_pos : 0 < d := MagicSquared.Descent.SquarefreeCoreBounds.step_pos S C u v hS hL d hd
  obtain ⟨_, _, _, _, _, _, _, _, ⟨p, hp, hodd_p, hdvd_core⟩⟩ :=
    step_squarefreeCore_obstruction S C u v hS hL d hd
  obtain ⟨_, k, hdvd1, hndvd2⟩ := exact_odd_prime_pow_dvd_of_dvd_squarefreeCore hd_pos hp hdvd_core
  exact ⟨p, k, hp, hodd_p, hdvd1, hndvd2⟩

/-- Direct `lucasSquare C u v` version of `step_has_odd_prime_odd_exponent`. -/
theorem lucas_step_has_odd_prime_odd_exponent (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    3 ≤ squarefreeCore d ∧
      ∃ p : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ squarefreeCore d ∧ Odd (d.factorization p) := by
  have h3 := (no_congruent_step_core_zero_one_two (lucasSquare C u v) C u v hS rfl d hd).2.2.2
  obtain ⟨p, hp, hp2, hcore, _, _, hodd, _⟩ :=
    step_has_odd_prime_odd_exponent (lucasSquare C u v) C u v hS rfl d hd
  exact ⟨h3, p, hp, hp2, hcore, hodd⟩

/-- Signed integer step corollary (`s ∈ [u, v, u + v, u - v]`). -/
theorem int_step_exists_exact_odd_prime_pow_dvd (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (s : ℤ) (hs : s ∈ [u, v, u + v, u - v]) :
    ∃ p k : ℕ, Nat.Prime p ∧ p % 2 = 1 ∧
      (p : ℤ) ^ (2 * k + 1) ∣ s ∧ ¬ ((p : ℤ) ^ (2 * k + 2) ∣ s) := by
  have hmem : s.natAbs ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨p, k, hp, hp2, hdvd, hndvd⟩ :=
    step_exists_exact_odd_prime_pow_dvd S C u v hS hL s.natAbs hmem
  refine ⟨p, k, hp, hp2, ?_, ?_⟩
  · have h1 : ((p ^ (2 * k + 1) : ℕ) : ℤ) ∣ (s.natAbs : ℤ) := Int.ofNat_dvd.mpr hdvd
    simpa only [Nat.cast_pow] using Int.dvd_natAbs.mp h1
  · intro h
    have h1 : ((p ^ (2 * k + 2) : ℕ) : ℤ) ∣ (s.natAbs : ℤ) := by
      simpa only [Nat.cast_pow] using Int.dvd_natAbs.mpr h
    exact hndvd (Int.ofNat_dvd.mp h1)

/-- Simultaneous four-step squarefree-core summary for `lucasSquare C u v`. -/
theorem all_four_steps_squarefreeCore_ge_three_and_odd_prime (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v) :
    (3 ≤ squarefreeCore u.natAbs ∧
      ∃ p₁ : ℕ, Nat.Prime p₁ ∧ p₁ % 2 = 1 ∧ p₁ ∣ squarefreeCore u.natAbs) ∧
    (3 ≤ squarefreeCore v.natAbs ∧
      ∃ p₂ : ℕ, Nat.Prime p₂ ∧ p₂ % 2 = 1 ∧ p₂ ∣ squarefreeCore v.natAbs) ∧
    (3 ≤ squarefreeCore (u + v).natAbs ∧
      ∃ p₃ : ℕ, Nat.Prime p₃ ∧ p₃ % 2 = 1 ∧ p₃ ∣ squarefreeCore (u + v).natAbs) ∧
    (3 ≤ squarefreeCore (u - v).natAbs ∧
      ∃ p₄ : ℕ, Nat.Prime p₄ ∧ p₄ % 2 = 1 ∧ p₄ ∣ squarefreeCore (u - v).natAbs) := by
  have h1 := step_squarefreeCore_obstruction S C u v hS hL u.natAbs (by simp)
  have h2 := step_squarefreeCore_obstruction S C u v hS hL v.natAbs (by simp)
  have h3 := step_squarefreeCore_obstruction S C u v hS hL (u + v).natAbs (by simp)
  have h4 := step_squarefreeCore_obstruction S C u v hS hL (u - v).natAbs (by simp)
  exact ⟨⟨h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2⟩, ⟨h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2⟩,
         ⟨h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2⟩, ⟨h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2⟩⟩

end MagicSquared.Descent.NoCongruentStepOneOrTwo
