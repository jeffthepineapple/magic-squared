import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Ultrametric
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SingleSplitPrimeImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.PrimitiveValuationZeroTheorem
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Gaussian.UniversalPureLowerBound1000
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Complete Two-Prime Frontier & Pure-Kernel Universal Bound Synthesis

This synthesis module (`MagicSquared.Synthesis.TwoPrimeCompleteFrontier`) unifies the Gaussian
integer, ultrametric valuation, primitive-divisor, and pure-kernel checker theorems from Wave 3 and
Wave 4 (`PrimePowerImpossibility`, `SingleSplitPrimeImpossibility`, `SemiprimeCenterImpossibility`,
`PrimitiveValuationZeroTheorem`, `TwoPrimeGeneralStructure`, and `UniversalPureLowerBound1000`) with
**pure standard axioms only** (`⊆ {propext, Classical.choice, Quot.sound}`, zero `native_decide`):

1. **Infinite Center-Family Impossibilities (`≤ 1` split prime & squarefree split semiprime)**:
   - Every center `c ∣ n * p ^ k` (where `n` has no prime divisor `≡ 1 (mod 4)` and `p` is prime),
     and in particular every `0`-split-prime center `c = 2 ^ a * m` and every `≤ 1`-split-prime
     center `c = 2 ^ a * m * p ^ k` (all primes dividing `m` congruent to `3 (mod 4)`), is
     unconditionally impossible (`no_magic_square_two_pow_inert_prime_pow_center`).
   - Every semiprime center `c = p * q`, divisor `c ∣ n * (p * q)`, and squarefree-split-semiprime
     center `c = 2 ^ a * m * p * q` is unconditionally impossible
     (`no_magic_square_two_pow_inert_semiprime_center`).
2. **Pure-Kernel Universal Lower Bounds (`UniversalPureLowerBound1000`)**:
   - Every `3 × 3` magic square of 9 distinct positive squares `S` satisfies `1500 < c` (and sharp
     `1524 < c`, i.e., `1525 ≤ c`) when `S.a11 = c²`, `2,250,000 < S.a11` (`2,325,625 ≤ S.a11`), and
     `6,750,000 < M` for its magic sum `M`.
3. **General Two-Prime Frontier & Primitive Valuation-Zero Structure (`c = p ^ a * q ^ b`)**:
   - Any magic square of squares with center `(p ^ a * q ^ b)²` (`p, q` primes, `a, b : ℕ`) forces
     `p ≠ q`, `p % 4 = 1`, `q % 4 = 1`, `1 ≤ a`, `1 ≤ b`, and **`a + b ≥ 3`**
     (`two_prime_power_center_exponents_ge_three`).
   - Any **primitive** magic square of squares `R` satisfies `min (vp r u) (vp r v) = 0` and at
     least `3` zero valuations among `[vp r u, vp r v, vp r (u + v), vp r (u - v)]` for every prime
     `r ∣ R.r11`; when `R.r11 = p ^ a * q ^ b`, `a + b ≥ 3`, `1524 < R.r11`, and its `4` magic
     Pythagorean triangles decompose rigidly into **both** completely primitive triangles of
     `p ^ a * q ^ b`, **exact 1** pure `p`-multiple, **exact 1** pure `q`-multiple, and **zero**
     joint `p * q`-multiples (`primitive_two_prime_complete_frontier`,
     `two_prime_and_pure_bound_synthesis`).
-/

namespace MagicSquared.Synthesis.TwoPrimeCompleteFrontier

open RootSquare3x3
open MagicSquared.Ultrametric
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Gaussian.PrimitiveValuationZeroTheorem
open MagicSquared.Gaussian.TwoPrimeGeneralStructure
open MagicSquared.Gaussian.UniversalPureLowerBound1000

/-! ## Part 1: Infinite Family Impossibilities (`≤ 1` Split Prime & Squarefree Semiprime) -/

/-- **Divisor-closed single-split-prime-power impossibility.**
If `n : ℕ` has no prime divisor `≡ 1 (mod 4)` and `p : ℕ` is any prime, then for every `k : ℕ`
and every `c : ℕ` dividing `n * p ^ k`, no `3 × 3` magic square of 9 distinct positive squares
has center `(c : ℤ) ^ 2`. -/
theorem no_magic_square_dvd_inert_mul_prime_pow_center {c n p k : ℕ}
    (hn : ∀ r : ℕ, Nat.Prime r → r ∣ n → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hdvd : c ∣ n * p ^ k)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    norm_num at hcen; omega
  · obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
      no_magic_square_at_most_one_prime_one_mod_four S hS c hc_pos hcen
    have eq_p : ∀ {r : ℕ}, Nat.Prime r → r ∣ c → r % 4 = 1 → r = p := by
      intro r hr hrc hrm
      have hr_mul : r ∣ n * p ^ k := dvd_trans hrc hdvd
      rcases hr.dvd_mul.mp hr_mul with hrn | hrpk
      · exact absurd hrm (hn r hr hrn)
      · exact (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrpk)).resolve_left hr.ne_one
    exact hne ((eq_p hp₁ hd₁ hm₁).trans (eq_p hp₂ hd₂ hm₂).symm)

/-- **Inert-scaled prime-power center impossibility (`c = n * p ^ k`).**
If `n : ℕ` has no prime divisor `≡ 1 (mod 4)` and `p : ℕ` is prime, no `3 × 3` magic square of
9 distinct positive squares has center `((n * p ^ k : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_inert_mul_prime_pow_center {n p k : ℕ}
    (hn : ∀ r : ℕ, Nat.Prime r → r ∣ n → r % 4 ≠ 1)
    (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((n * p ^ k : ℕ) : ℤ) ^ 2 :=
  no_magic_square_dvd_inert_mul_prime_pow_center hn hp (dvd_refl _) S hS

/-- **Infinite `2 ^ a * m * p ^ k` single-split-prime family impossibility.**
For any `a, m, p, k : ℕ` where every prime dividing `m` satisfies `r % 4 = 3` and `p` is any prime,
no `3 × 3` magic square of 9 distinct positive squares has center `((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_two_pow_inert_prime_pow_center (a m p k : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3)
    (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
  · intro hcen
    have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    simp at hcen; omega
  · refine no_magic_square_inert_mul_prime_pow_center (n := 2 ^ a * m) ?_ hp S hS
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hr2 | hrm
    · have hr_eq_2 : r = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
      subst hr_eq_2; decide
    · have hr3 := hm r hr hrm
      omega

/-- **Pure inert `2 ^ a * m` center family impossibility (`0` split primes).**
For any `a, m : ℕ` where every prime dividing `m` satisfies `r % 4 = 3`, no `3 × 3` magic square
of 9 distinct positive squares has center `((2 ^ a * m : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_two_pow_inert_center (a m : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((2 ^ a * m : ℕ) : ℤ) ^ 2 := by
  have h := no_magic_square_two_pow_inert_prime_pow_center a m 2 0 hm Nat.prime_two S hS
  simpa using h

/-! ## Part 2: General Two-Prime Exponent Bound & Primitive Triangle Partition -/

/-- **Exponent and split-prime lower bound for any two-prime-supported center `c = p ^ a * q ^ b`.**
If `S` is a `3 × 3` magic square of 9 distinct positive squares with center
`S.a11 = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2` for primes `p, q : ℕ` and exponents `a, b : ℕ`, then
`p ≠ q`, `p % 4 = 1`, `q % 4 = 1`, `1 ≤ a`, `1 ≤ b`, and **`a + b ≥ 3`**! -/
theorem two_prime_power_center_exponents_ge_three {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (hcen : S.a11 = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2) :
    p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≥ 3 := by
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exfalso
      apply no_magic_square_prime_power_center q b hq S hS
      simpa using hcen
    · exact ha
  have hb_pos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exfalso
      apply no_magic_square_prime_power_center p a hp S hS
      simpa using hcen
    · exact hb
  have hpq : p ≠ q := by
    rintro rfl
    apply no_magic_square_prime_power_center p (a + b) hp S hS
    rw [pow_add]
    exact hcen
  have hab_ge3 : a + b ≥ 3 := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1 hb1
    apply no_magic_square_semiprime_center p q hp hq S hS
    simpa using hcen
  have hc_pos : 0 < p ^ a * q ^ b := mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    no_magic_square_at_most_one_prime_one_mod_four S hS (p ^ a * q ^ b) hc_pos hcen
  have eq_p_or_q : ∀ {r : ℕ}, Nat.Prime r → r ∣ p ^ a * q ^ b → r = p ∨ r = q := by
    intro r hr hd
    rcases hr.dvd_mul.mp hd with hdp | hdq
    · exact Or.inl ((hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hdp)).resolve_left hr.ne_one)
    · exact Or.inr ((hq.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hdq)).resolve_left hr.ne_one)
  rcases eq_p_or_q hp₁ hd₁ with rfl | rfl <;> rcases eq_p_or_q hp₂ hd₂ with h2 | h2
  · exact absurd h2.symm hne
  · subst h2
    exact ⟨hpq, hm₁, hm₂, ha_pos, hb_pos, hab_ge3⟩
  · subst h2
    exact ⟨hpq, hm₂, hm₁, ha_pos, hb_pos, hab_ge3⟩
  · exact absurd h2.symm hne

/-- **Complete Primitive Two-Prime Frontier Theorem (`c = p ^ a * q ^ b`).**
For any primitive magic square of squares `R : RootSquare3x3` whose center root has two-prime
factorization `R.r11 = p ^ a * q ^ b` (`p, q` primes, `a, b : ℕ` — with **no** extra hypotheses on
distinctness, residue mod 4, or positivity of `a, b`):
1. `p ≠ q`, `p % 4 = 1`, `q % 4 = 1`, `1 ≤ a`, `1 ≤ b`, **`a + b ≥ 3`**, and `1524 < R.r11`;
2. In every Lucas presentation `R.toSquare = lucasSquare C u v`, both `p` and `q` have minimum step
   valuation `0` and at least `3` zero valuations among `[u, v, u + v, u - v]`;
3. `p ^ a * q ^ b` admits **exact two** distinct completely primitive ordered Pythagorean pairs
   `(X₁, Y₁) ≠ (X₂, Y₂)`, and the `4` magic Pythagorean triangles
   `T = [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]` contain **both** `(X₁, Y₁)` and `(X₂, Y₂)`
   (`countP Nat.Coprime = 2`), **exact 1** pure `p`-multiple, **exact 1** pure `q`-multiple, and
   **zero** joint `p * q`-multiples. -/
theorem primitive_two_prime_complete_frontier {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b) :
    (p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≥ 3 ∧ 1524 < R.r11) ∧
    (∀ C u v : ℤ, R.toSquare = lucasSquare C u v →
      min (vp p u) (vp p v) = 0 ∧
      [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 ∧
      min (vp q u) (vp q v) = 0 ∧
      [vp q u, vp q v, vp q (u + v), vp q (u - v)].count 0 ≥ 3) ∧
    (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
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
      (∃ X₁ Y₁ X₂ Y₂ : ℕ,
        (0 < X₁ ∧ X₁ < Y₁ ∧ X₁ ^ 2 + Y₁ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₁ Y₁) ∧
        (0 < X₂ ∧ X₂ < Y₂ ∧ X₂ ^ 2 + Y₂ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₂ Y₂) ∧
        (X₁, Y₁) ≠ (X₂, Y₂) ∧ (X₁, Y₁) ∈ T ∧ (X₂, Y₂) ∈ T) ∧
      T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
      (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
        (A, B) ∈ T) ∧
      T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
      (∃! x, x ∈ T ∧ p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) ∧
      T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
      (∃! x, x ∈ T ∧ q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) ∧
      (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2))) := by
  have hcen_sq : R.toSquare.a11 = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2 := by
    change (R.r11 : ℤ) ^ 2 = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2
    rw [hcen]
  obtain ⟨hpq, hp1, hq1, ha, hb, hab⟩ :=
    two_prime_power_center_exponents_ge_three hp hq R.toSquare hmag hcen_sq
  have h1524 : 1524 < R.r11 := pure_no_primitive_magic_center_le_1524 R hpos hprim hmag
  have hpc : p ∣ R.r11 := hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqc : q ∣ R.r11 := hcen ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  obtain ⟨X₁, Y₁, X₂, Y₂, hX₁, hX₂, hXne, _⟩ :=
    exists_two_completely_primitive_pairs hp hq hpq hp1 hq1 ha hb
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      h1, h2, h3, h4, hsteps, hsum, hdiff, hnd, hc_cop, hmem_both,
      hc_p, hex_p, hc_q, hex_q, hno_pq⟩ :=
    primitive_two_prime_power_magic_triangles hp hq hpq ha hb R hpos hprim hmag hcen
  refine ⟨⟨hpq, hp1, hq1, ha, hb, hab, h1524⟩, ?_,
    ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hsteps, hsum, hdiff, hnd,
      ⟨X₁, Y₁, X₂, Y₂, hX₁, hX₂, hXne,
        hmem_both X₁ Y₁ hX₁.1 hX₁.2.1 hX₁.2.2.1 hX₁.2.2.2,
        hmem_both X₂ Y₂ hX₂.1 hX₂.2.1 hX₂.2.2.1 hX₂.2.2.2⟩,
      hc_cop, hmem_both, hc_p, hex_p, hc_q, hex_q, hno_pq⟩⟩
  intro C u v hluc
  obtain ⟨hmp, hcp, _⟩ := primitive_three_steps_vp_eq_zero R hpos hprim hmag hluc hp hpc
  obtain ⟨hmq, hcq, _⟩ := primitive_three_steps_vp_eq_zero R hpos hprim hmag hluc hq hqc
  exact ⟨hmp, hcp, hmq, hcq⟩

/-! ## Part 3: Master Synthesis Theorem (`two_prime_and_pure_bound_synthesis`) -/

/-- **Master Two-Prime & Pure-Kernel Bound Synthesis (`two_prime_and_pure_bound_synthesis`).**
Established purely in the Lean kernel with standard axioms only (`VERIFIED`, zero `native_decide`):
1. **Family Impossibilities (`≤ 1` split prime & squarefree split semiprime)**:
   - Every prime-power center `c = p ^ k`, every `0`-split-prime center `c = 2 ^ a * m`, and every
     `≤ 1`-split-prime center `c = 2 ^ a * m * p ^ k` (primes dividing `m` congruent to `3 mod 4`)
     is impossible;
   - Every semiprime center `c = p * q` and every squarefree-split-semiprime center
     `c = 2 ^ a * m * p * q` (primes dividing `m` congruent to `3 mod 4`) is impossible.
2. **Pure-Kernel Universal Lower Bounds**:
   - Every magic square of squares `S` satisfies `1500 < c` (when `S.a11 = c²`),
     `2,250,000 < S.a11`, and `6,750,000 < M` (when `IsMagicSum S M`).
3. **Primitive Valuation-Zero & General Two-Prime Structure (`c = p ^ a * q ^ b`)**:
   - Every prime `r ∣ R.r11` on any primitive `R` satisfies `min (vp r u) (vp r v) = 0` and has at
     least `3` zero step valuations among `[u, v, u + v, u - v]`;
   - Any primitive `R` with `R.r11 = p ^ a * q ^ b` (`p, q` primes) must satisfy `p ≠ q`,
     `p % 4 = 1`, `q % 4 = 1`, `1 ≤ a`, `1 ≤ b`, **`a + b ≥ 3`**, `1524 < R.r11`, and use **both**
     distinct completely primitive triangles `(X₁, Y₁) ≠ (X₂, Y₂)` of `p ^ a * q ^ b` +
     **exact 1** pure `p`-multiple + **exact 1** pure `q`-multiple (with **zero** `p * q`-multiples)! -/
theorem two_prime_and_pure_bound_synthesis :
    -- (1) ≤ 1 split-prime & squarefree split-semiprime center families are impossible
    ((∀ p k : ℕ, Nat.Prime p → ∀ S : Square3x3,
        IsMagicSquareOfSquares S → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2) ∧
     (∀ a m : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
        ∀ S : Square3x3, IsMagicSquareOfSquares S →
          S.a11 ≠ ((2 ^ a * m : ℕ) : ℤ) ^ 2) ∧
     (∀ a m p k : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p →
        ∀ S : Square3x3, IsMagicSquareOfSquares S →
          S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2) ∧
     (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → ∀ S : Square3x3,
        IsMagicSquareOfSquares S → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2) ∧
     (∀ a m p q : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p → Nat.Prime q →
        ∀ S : Square3x3, IsMagicSquareOfSquares S →
          S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2)) ∧
    -- (2) Pure-kernel universal lower bounds 1500 < c, 2,250,000 < S.a11, 6,750,000 < M
    ((∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1500 < c) ∧
     (∀ S : Square3x3, IsMagicSquareOfSquares S → 2250000 < S.a11) ∧
     (∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 6750000 < M)) ∧
    -- (3) Universal primitive valuation-zero & general two-prime frontier c = p^a * q^b
    ((∀ (R : RootSquare3x3) (C u v : ℤ) (r : ℕ),
        R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
        R.toSquare = lucasSquare C u v → Nat.Prime r → r ∣ R.r11 →
        min (vp r u) (vp r v) = 0 ∧
        [vp r u, vp r v, vp r (u + v), vp r (u - v)].count 0 ≥ 3) ∧
     (∀ (p q a b : ℕ) (R : RootSquare3x3),
        Nat.Prime p → Nat.Prime q →
        R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
        R.r11 = p ^ a * q ^ b →
        (p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≥ 3 ∧ 1524 < R.r11) ∧
        (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
          let T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
          (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧
            2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧ 2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧
            2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧ 2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
          p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
          (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
          T.Nodup ∧
          (∃ X₁ Y₁ X₂ Y₂ : ℕ,
            (0 < X₁ ∧ X₁ < Y₁ ∧ X₁ ^ 2 + Y₁ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₁ Y₁) ∧
            (0 < X₂ ∧ X₂ < Y₂ ∧ X₂ ^ 2 + Y₂ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₂ Y₂) ∧
            (X₁, Y₁) ≠ (X₂, Y₂) ∧ (X₁, Y₁) ∈ T ∧ (X₂, Y₂) ∈ T) ∧
          T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
          (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
            (A, B) ∈ T) ∧
          T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
          (∃! x, x ∈ T ∧ p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) ∧
          T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
          (∃! x, x ∈ T ∧ q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) ∧
          (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2))))) := by
  refine ⟨⟨no_magic_square_prime_power_center,
           no_magic_square_two_pow_inert_center,
           no_magic_square_two_pow_inert_prime_pow_center,
           no_magic_square_semiprime_center,
           no_magic_square_two_pow_inert_semiprime_center⟩,
          ⟨pure_no_magic_square_center_le_1500,
           pure_center_entry_gt_2250000,
           pure_magic_sum_gt_6750000⟩,
          ⟨?_, ?_⟩⟩
  · intro R C u v r hpos hprim hmag hluc hr hrc
    obtain ⟨hm, hc, _⟩ := primitive_three_steps_vp_eq_zero R hpos hprim hmag hluc hr hrc
    exact ⟨hm, hc⟩
  · intro p q a b R hp hq hpos hprim hmag hcen
    obtain ⟨hexp, _, htri⟩ := primitive_two_prime_complete_frontier hp hq R hpos hprim hmag hcen
    exact ⟨hexp, htri⟩

end MagicSquared.Synthesis.TwoPrimeCompleteFrontier

namespace MagicSquared.Synthesis
export TwoPrimeCompleteFrontier (
  no_magic_square_dvd_inert_mul_prime_pow_center
  no_magic_square_inert_mul_prime_pow_center
  no_magic_square_two_pow_inert_prime_pow_center
  no_magic_square_two_pow_inert_center
  two_prime_power_center_exponents_ge_three
  primitive_two_prime_complete_frontier
  two_prime_and_pure_bound_synthesis
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.TwoPrimeCompleteFrontier (two_prime_and_pure_bound_synthesis)
