import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Certificates.CheckerSoundness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Pure-Kernel Universal Lower Bound `c > 1500` (`S.a11 > 2,250,000`)

Without invoking `native_decide` (`VERIFIED`, axioms `⊆ {propext, Classical.choice, Quot.sound}`),
this module establishes an unconditional universal lower bound `c > 1500` (and in fact `c ≥ 1525`,
so `S.a11 ≥ 1525² = 2,325,625 > 2,250,000` and `M > 6,750,000`) on **every** `3×3` magic square of
9 distinct positive squares `S : Square3x3` (both primitive and non-primitive):

1. **Prime-Factorization Classification (`split_composite_classification_le_1524`)**: Every positive
   integer `1 ≤ r ≤ 1524` whose prime divisors are all congruent to `1 (mod 4)` is either:
   - a prime power `p ^ k` (`k = 0` for `r = 1`, `k = 1` for primes, or `5², 5³, 5⁴, 13², 17², 29², 37²`),
   - a semiprime `p * q`, or
   - one of the **exact nine** multi-prime / `(2, 1)`-exponent composites `< 1525 = 5² × 61`:
     `325, 425, 725, 845, 925, 1025, 1105, 1325, 1445`.
2. **Gaussian + Pure-Kernel Elimination (`pure_no_primitive_magic_center_le_1524`)**: For any
   primitive `R`, `PrimeMod4` restricts prime divisors of `R.r11` to `1 (mod 4)`, Milestone A
   (`PrimePowerImpossibility`) rules out `p ^ k`, Milestone B (`SemiprimeCenterImpossibility`) rules
   out `p * q`, and pure-kernel `decide` on `CheckerSoundness.checkCenterCandidate` rules out the
   remaining nine integers.
3. **Universal Scaling Lift (`pure_no_magic_square_center_le_1500`, `pure_center_entry_gt_2250000`)**:
   By `exists_primitive_divisor_of_magic`, any magic square of squares `S` scales a primitive `R`
   by `g² ≥ 1`, so `c = g * R.r11 ≥ R.r11 ≥ 1525 > 1500` and `S.a11 > 2,250,000`.
-/

namespace MagicSquared.Gaussian.UniversalPureLowerBound1000

open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility

/-! ## Pure-Kernel Exclusions of the Nine Multi-Factor Candidates `< 1525` -/

/-- The nine positive integers `≤ 1524` whose prime divisors are all `≡ 1 (mod 4)` that are neither
prime powers `p ^ k` nor semiprimes `p * q`: `325 = 5² × 13`, `425 = 5² × 17`, `725 = 5² × 29`,
`845 = 5 × 13²`, `925 = 5² × 37`, `1025 = 5² × 41`, `1105 = 5 × 13 × 17`, `1325 = 5² × 53`,
and `1445 = 5 × 17²`. -/
def nineSplitCandidates : List ℕ :=
  [325, 425, 725, 845, 925, 1025, 1105, 1325, 1445]

set_option maxRecDepth 10000 in
theorem checkCenterCandidate_325 : checkCenterCandidate 325 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_425 : checkCenterCandidate 425 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_725 : checkCenterCandidate 725 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_845 : checkCenterCandidate 845 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_925 : checkCenterCandidate 925 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_1025 : checkCenterCandidate 1025 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_1105 : checkCenterCandidate 1105 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_1325 : checkCenterCandidate 1325 = false := by decide
set_option maxRecDepth 10000 in
theorem checkCenterCandidate_1445 : checkCenterCandidate 1445 = false := by decide

theorem checkCenterCandidate_false_of_mem_nine {r : ℕ} (hr : r ∈ nineSplitCandidates) :
    checkCenterCandidate r = false := by
  simp only [nineSplitCandidates, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCenterCandidate_325
  · exact checkCenterCandidate_425
  · exact checkCenterCandidate_725
  · exact checkCenterCandidate_845
  · exact checkCenterCandidate_925
  · exact checkCenterCandidate_1025
  · exact checkCenterCandidate_1105
  · exact checkCenterCandidate_1325
  · exact checkCenterCandidate_1445

/-! ## Prime-Factorization Classification of `1 (mod 4)`-Only Integers `≤ 1524` -/

private theorem split_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) : 5 ≤ p := by
  have h2 := hp.two_le; omega

private theorem split_prime_five_or_ge_thirteen {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    p = 5 ∨ 13 ≤ p := by
  by_cases h13 : 13 ≤ p
  · exact Or.inr h13
  · left
    have h2 := hp.two_le
    rcases (by omega : p = 5 ∨ p = 9) with rfl | rfl
    · rfl
    · exact absurd hp (by decide)

private theorem split_prime_le_60_cases {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (hle : p ≤ 60) :
    p = 5 ∨ p = 13 ∨ p = 17 ∨ p = 29 ∨ p = 37 ∨ p = 41 ∨ p = 53 := by
  have h2 := hp.two_le
  have hmod :
      p = 5 ∨ p = 9 ∨ p = 13 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 29 ∨
      p = 33 ∨ p = 37 ∨ p = 41 ∨ p = 45 ∨ p = 49 ∨ p = 53 ∨ p = 57 := by omega
  revert hp
  rcases hmod with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every positive integer `r ≤ 1524` whose prime divisors are all congruent to `1 (mod 4)` is
either a prime power `p ^ k`, a semiprime `p * q`, or one of the nine explicit integers in
`nineSplitCandidates`. -/
theorem split_composite_classification_le_1524 (r : ℕ) (hr_pos : 1 ≤ r) (hr_le : r ≤ 1524)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ r → p % 4 = 1) :
    (∃ p k : ℕ, Nat.Prime p ∧ r = p ^ k) ∨
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ r = p * q) ∨
    r ∈ nineSplitCandidates := by
  by_cases hr1 : r = 1
  · exact Or.inl ⟨2, 0, Nat.prime_two, by omega⟩
  set p₁ := r.minFac
  have hp₁ : Nat.Prime p₁ := Nat.minFac_prime (by omega)
  obtain ⟨m₁, hm₁⟩ := Nat.minFac_dvd r
  have hp₁_mod : p₁ % 4 = 1 := hall p₁ hp₁ ⟨m₁, hm₁⟩
  have hm₁_pos : 1 ≤ m₁ := by rcases eq_or_ne m₁ 0 with rfl | _ <;> omega
  by_cases hm₁1 : m₁ = 1
  · exact Or.inl ⟨p₁, 1, hp₁, by rw [hm₁, hm₁1, mul_one, pow_one]⟩
  set p₂ := m₁.minFac
  have hp₂ : Nat.Prime p₂ := Nat.minFac_prime (by omega)
  obtain ⟨m₂, hm₂⟩ := Nat.minFac_dvd m₁
  have hp₂_dvd_r : p₂ ∣ r := ⟨p₁ * m₂, by rw [hm₁, hm₂]; ring⟩
  have hp₂_mod : p₂ % 4 = 1 := hall p₂ hp₂ hp₂_dvd_r
  have hp₁_le_p₂ : p₁ ≤ p₂ := Nat.minFac_le_of_dvd hp₂.two_le hp₂_dvd_r
  have hm₂_pos : 1 ≤ m₂ := by rcases eq_or_ne m₂ 0 with rfl | _ <;> [rw [mul_zero] at hm₂; skip] <;> omega
  by_cases hm₂1 : m₂ = 1
  · exact Or.inr (Or.inl ⟨p₁, p₂, hp₁, hp₂, by rw [hm₁, hm₂, hm₂1, mul_one]⟩)
  set p₃ := m₂.minFac
  have hp₃ : Nat.Prime p₃ := Nat.minFac_prime (by omega)
  obtain ⟨m₃, hm₃⟩ := Nat.minFac_dvd m₂
  have hp₃_dvd_m₁ : p₃ ∣ m₁ := ⟨p₂ * m₃, by rw [hm₂, hm₃]; ring⟩
  have hp₃_dvd_r : p₃ ∣ r := ⟨p₁ * (p₂ * m₃), by rw [hm₁, hm₂, hm₃]; ring⟩
  have hp₃_mod : p₃ % 4 = 1 := hall p₃ hp₃ hp₃_dvd_r
  have hp₂_le_p₃ : p₂ ≤ p₃ := Nat.minFac_le_of_dvd hp₃.two_le hp₃_dvd_m₁
  have hm₃_pos : 1 ≤ m₃ := by rcases eq_or_ne m₃ 0 with rfl | _ <;> [rw [mul_zero] at hm₃; skip] <;> omega
  have hr_eq : r = p₁ * (p₂ * (p₃ * m₃)) := by rw [hm₁, hm₂, hm₃]
  have hp₁_eq5 : p₁ = 5 := by
    rcases split_prime_five_or_ge_thirteen hp₁ hp₁_mod with h5 | h13
    · exact h5
    · exfalso
      have hp₂13 : 13 ≤ p₂ := le_trans h13 hp₁_le_p₂
      have hp₃13 : 13 ≤ p₃ := le_trans hp₂13 hp₂_le_p₃
      have h1 : 169 * 1 ≤ (p₂ * p₃) * m₃ := Nat.mul_le_mul (Nat.mul_le_mul hp₂13 hp₃13) hm₃_pos
      have h2 : 13 * 169 ≤ p₁ * ((p₂ * p₃) * m₃) := Nat.mul_le_mul h13 h1
      have hassoc : p₁ * ((p₂ * p₃) * m₃) = r := by rw [hr_eq]; ring
      omega
  have hm₁_le : p₂ * (p₃ * m₃) ≤ 304 := by rw [hp₁_eq5] at hr_eq; omega
  have hp₂_ge5 : 5 ≤ p₂ := hp₁_eq5 ▸ hp₁_le_p₂
  have hp₃_ge5 : 5 ≤ p₃ := le_trans hp₂_ge5 hp₂_le_p₃
  by_cases hm₃1 : m₃ = 1
  · have hp₂p₃_le : p₂ * p₃ ≤ 304 := by rw [hm₃1, mul_one] at hm₁_le; exact hm₁_le
    have hp₂_le17 : p₂ ≤ 17 := by
      by_contra hgt
      have h18 : 18 ≤ p₂ := by omega
      have hsq : 18 * 18 ≤ p₂ * p₃ := Nat.mul_le_mul h18 (le_trans h18 hp₂_le_p₃)
      omega
    rcases split_prime_le_60_cases hp₂ hp₂_mod (by omega) with
        hp₂5 | hp₂13 | hp₂17 | hp₂29 | hp₂37 | hp₂41 | hp₂53
    · have hp₃_le60 : p₃ ≤ 60 := by rw [hp₂5] at hp₂p₃_le; omega
      rcases split_prime_le_60_cases hp₃ hp₃_mod hp₃_le60 with
          hp₃5 | hp₃13 | hp₃17 | hp₃29 | hp₃37 | hp₃41 | hp₃53
      · exact Or.inl ⟨5, 3, by decide, by rw [hr_eq, hp₁_eq5, hp₂5, hp₃5, hm₃1]; decide⟩
      · right; right; rw [show r = 325 by rw [hr_eq, hp₁_eq5, hp₂5, hp₃13, hm₃1]]; decide
      · right; right; rw [show r = 425 by rw [hr_eq, hp₁_eq5, hp₂5, hp₃17, hm₃1]]; decide
      · right; right; rw [show r = 725 by rw [hr_eq, hp₁_eq5, hp₂5, hp₃29, hm₃1]]; decide
      · right; right; rw [show r = 925 by rw [hr_eq, hp₁_eq5, hp₂5, hp₃37, hm₃1]]; decide
      · right; right; rw [show r = 1025 by rw [hr_eq, hp₁_eq5, hp₂5, hp₃41, hm₃1]]; decide
      · right; right; rw [show r = 1325 by rw [hr_eq, hp₁_eq5, hp₂5, hp₃53, hm₃1]]; decide
    · have hp₃_le23 : p₃ ≤ 23 := by rw [hp₂13] at hp₂p₃_le; omega
      rcases split_prime_le_60_cases hp₃ hp₃_mod (by omega) with
          hp₃5 | hp₃13 | hp₃17 | hp₃29 | hp₃37 | hp₃41 | hp₃53
      · omega
      · right; right; rw [show r = 845 by rw [hr_eq, hp₁_eq5, hp₂13, hp₃13, hm₃1]]; decide
      · right; right; rw [show r = 1105 by rw [hr_eq, hp₁_eq5, hp₂13, hp₃17, hm₃1]]; decide
      · omega
      · omega
      · omega
      · omega
    · have hp₃_eq17 : p₃ = 17 := by rw [hp₂17] at hp₂p₃_le hp₂_le_p₃; omega
      right; right; rw [show r = 1445 by rw [hr_eq, hp₁_eq5, hp₂17, hp₃_eq17, hm₃1]]; decide
    · omega
    · omega
    · omega
    · omega
  · set p₄ := m₃.minFac
    have hp₄ : Nat.Prime p₄ := Nat.minFac_prime (by omega)
    have hd₄ : p₄ ∣ m₃ := Nat.minFac_dvd m₃
    obtain ⟨m₄, hm₄⟩ := hd₄
    have hp₄_dvd_r : p₄ ∣ r := ⟨p₁ * p₂ * p₃ * m₄, by rw [hr_eq, hm₄]; ring⟩
    have hp₄_mod : p₄ % 4 = 1 := hall p₄ hp₄ hp₄_dvd_r
    have hm₃_le12 : m₃ ≤ 12 := by
      have h25m : 25 * m₃ ≤ (p₂ * p₃) * m₃ :=
        Nat.mul_le_mul_right m₃ (Nat.mul_le_mul hp₂_ge5 hp₃_ge5)
      have hassoc : (p₂ * p₃) * m₃ = p₂ * (p₃ * m₃) := by ring
      omega
    have hp₄_le_m₃ : p₄ ≤ m₃ := Nat.minFac_le (by omega)
    have hp₄_eq5 : p₄ = 5 :=
      (split_prime_five_or_ge_thirteen hp₄ hp₄_mod).resolve_right (by omega)
    have hm₄_eq1 : m₄ = 1 := by
      have hm₄_pos : 1 ≤ m₄ := by
        rcases eq_or_ne m₄ 0 with rfl | _ <;> [rw [mul_zero] at hm₄; skip] <;> omega
      have hm₃5 : m₃ = 5 * m₄ := by rw [hm₄, hp₄_eq5]
      rcases (by omega : m₄ = 1 ∨ m₄ = 2) with h1 | h2
      · exact h1
      · exfalso
        have h2mod := hall 2 Nat.prime_two ⟨p₁ * p₂ * p₃ * p₄, by rw [hr_eq, hm₄, h2]; ring⟩
        omega
    have hm₃_eq5 : m₃ = 5 := by rw [hm₄, hp₄_eq5, hm₄_eq1, mul_one]
    have hp₂p₃_le60 : p₂ * p₃ ≤ 60 := by
      have h5 : (p₂ * p₃) * 5 ≤ 304 := by calc
        (p₂ * p₃) * 5 = p₂ * (p₃ * m₃) := by rw [hm₃_eq5]; ring
        _ ≤ 304 := hm₁_le
      omega
    have hp₃_lt13 : p₃ < 13 := by
      by_contra hge
      have h65 : 5 * 13 ≤ p₂ * p₃ := Nat.mul_le_mul hp₂_ge5 (by omega)
      omega
    have hp₃_eq5 : p₃ = 5 :=
      (split_prime_five_or_ge_thirteen hp₃ hp₃_mod).resolve_right (by omega)
    have hp₂_eq5 : p₂ = 5 := by omega
    exact Or.inl ⟨5, 4, by decide, by rw [hr_eq, hp₁_eq5, hp₂_eq5, hp₃_eq5, hm₃_eq5]; decide⟩

/-- Specialization of `split_composite_classification_le_1524` to `r ≤ 1500`. -/
theorem split_composite_classification_le_1500 (r : ℕ) (hr_pos : 1 ≤ r) (hr_le : r ≤ 1500)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ r → p % 4 = 1) :
    (∃ p k : ℕ, Nat.Prime p ∧ r = p ^ k) ∨
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ r = p * q) ∨
    r ∈ nineSplitCandidates :=
  split_composite_classification_le_1524 r hr_pos (by omega) hall

/-! ## Pure-Kernel Universal Lower Bounds (`c > 1500`, `S.a11 > 2,250,000`) -/

/-- **Pure-Kernel Primitive Center Root Lower Bound (`R.r11 > 1524`, i.e. `R.r11 ≥ 1525`).** -/
theorem pure_no_primitive_magic_center_le_1524 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      1524 < R.r11 := by
  intro R hpos hprim hmagic
  by_contra hnot
  have hr_le : R.r11 ≤ 1524 := Nat.le_of_not_lt hnot
  have hr_pos : 1 ≤ R.r11 := hpos.2.2.2.2.1
  have hall := (primitive_center_primes_one_mod_four R hpos hprim hmagic).1
  rcases split_composite_classification_le_1524 R.r11 hr_pos hr_le hall with
      ⟨p, k, hp, hpk⟩ | ⟨p, q, hp, hq, hpq⟩ | hmem
  · apply no_magic_square_prime_power_center p k hp R.toSquare hmagic
    change (R.r11 : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2; rw [hpk]
  · apply no_magic_square_semiprime_center p q hp hq R.toSquare hmagic
    change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2; rw [hpq]
  · exact not_magic_primitive_of_check_false R
      (checkCenterCandidate_false_of_mem_nine hmem) hpos hprim hmagic

/-- Primitive center root lower bound at `1500`: `1500 < R.r11`. -/
theorem pure_no_primitive_magic_center_le_1500 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      1500 < R.r11 := by
  intro R hpos hprim hmagic
  have h := pure_no_primitive_magic_center_le_1524 R hpos hprim hmagic
  omega

/-- **Pure-Kernel Universal Center Root Lower Bound (`1524 < c`, i.e. `1525 ≤ c`).**
Every `3×3` magic square of 9 distinct positive squares (primitive or scaled) with center
`S.a11 = c²` satisfies `1524 < c`, proved purely in the Lean kernel with zero `native_decide`. -/
theorem pure_no_magic_square_center_le_1524 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1524 < c := by
  intro S hS c hc
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : 1524 < R.r11 := pure_no_primitive_magic_center_le_1524 R hpos hprim hmagic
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

/-- **Pure-Kernel Universal Center Root Lower Bound (`1500 < c`).**
Every `3×3` magic square of 9 distinct positive squares (primitive or scaled) with center
`S.a11 = c²` satisfies `1500 < c`, proved with pure standard axioms (`VERIFIED`, zero `native_decide`). -/
theorem pure_no_magic_square_center_le_1500 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1500 < c := by
  intro S hS c hc
  have h := pure_no_magic_square_center_le_1524 S hS c hc
  omega

/-- Pure-kernel universal center root lower bound at `1000` (`1000 < c`). -/
theorem pure_no_magic_square_center_le_1000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1000 < c := by
  intro S hS c hc
  have h := pure_no_magic_square_center_le_1500 S hS c hc
  omega

/-- **Pure-Kernel Universal Center Entry Lower Bound (`2,250,000 < S.a11`).**
Every `3×3` magic square of 9 distinct positive squares has center entry strictly greater than
`1500² = 2,250,000` (in fact `≥ 1525² = 2,325,625`), proved with zero `native_decide`. -/
theorem pure_center_entry_gt_2250000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 2250000 < S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 1500 < R.r11 := pure_no_magic_square_center_le_1500 S hS R.r11 ha11
  have hc_int : (1501 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- Sharp pure-kernel center entry bound `2,325,625 ≤ S.a11` (`1525² = 2,325,625`). -/
theorem pure_center_entry_ge_2325625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 2325625 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 1524 < R.r11 := pure_no_magic_square_center_le_1524 S hS R.r11 ha11
  have hc_int : (1525 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- Pure-kernel center entry bound at `1000² = 1,000,000`: `1,000,000 < S.a11`. -/
theorem pure_center_entry_gt_1000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 1000000 < S.a11 := by
  intro S hS
  have h := pure_center_entry_gt_2250000 S hS
  linarith

/-- **Pure-Kernel Universal Magic Sum Lower Bound (`6,750,000 < M`).**
Every `3×3` magic square of 9 distinct positive squares with magic sum `M` satisfies
`6,750,000 < M` (`3 × 1500²`), proved purely in the Lean kernel. -/
theorem pure_magic_sum_gt_6750000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 6750000 < M := by
  intro S M hS hM
  have hcen : 2250000 < S.a11 := pure_center_entry_gt_2250000 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has center
entry `S.a11 ≤ 2,250,000`. -/
theorem pure_not_exists_magic_square_center_le_2250000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 2250000 := by
  rintro ⟨S, hS, hle⟩
  have hgt : 2250000 < S.a11 := pure_center_entry_gt_2250000 S hS
  linarith

end MagicSquared.Gaussian.UniversalPureLowerBound1000
