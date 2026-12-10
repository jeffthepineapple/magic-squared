import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Gaussian.RepresentationCountFormula
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Closed-Form Representation Counts on `m * p ^ a * q ^ b` (`2ab + a + b`)

Uniting `RepresentationCountFormula` and `TwoPrimeGeneralStructure`, we establish the complete
GCD stratification and exact closed-form count of ordered positive Pythagorean pairs
`orderedPythagoreanPairs c = {(A, B) | 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = c ^ 2}` for general
two-split-prime-power hypotenuses `c = p ^ a * q ^ b` (`p ≠ q`, `p % 4 = 1`, `q % 4 = 1`) and
inert-scaled multiples `m * (p ^ a * q ^ b)`:

1. **Exact GCD Stratification (`gcdStratum c g`)**:
   - Scaling invariance: `(gcdStratum (d * m) d).card = (gcdStratum m 1).card` for `0 < d`.
   - Every `(A, B) ∈ orderedPythagoreanPairs (p ^ a * q ^ b)` has a unique `(i, j)` with
     `i ≤ a`, `j ≤ b`, `i < a ∨ j < b`, and `Nat.gcd A B = p ^ i * q ^ j`.
   - Exact stratum sizes for `g = p ^ i * q ^ j`:
     * `(i, j) = (a, b)`: `0` pairs;
     * `i = a, 0 ≤ j < b` (`b` strata, `c / g = q ^ (b - j)`): `1` pair each;
     * `0 ≤ i < a, j = b` (`a` strata, `c / g = p ^ (a - i)`): `1` pair each;
     * `0 ≤ i < a, 0 ≤ j < b` (`a * b` strata, `c / g = p ^ (a - i) * q ^ (b - j)`): `2` pairs each.
2. **Closed-Form `2ab + a + b` Formula & Inert Cofactor Invariance**:
   - `(orderedPythagoreanPairs (p ^ a * q ^ b)).card = 2 * a * b + a + b`
     (`= ((2 * a + 1) * (2 * b + 1) - 1) / 2`).
   - For any `0 < m` free of primes `≡ 1 (mod 4)`,
     `(orderedPythagoreanPairs (m * n)).card = (orderedPythagoreanPairs n).card`, hence
     `(orderedPythagoreanPairs (m * (p ^ a * q ^ b))).card = 2 * a * b + a + b`.
   - Special cases: `(p ^ 2 * q) ↦ 7`, `(p ^ 3 * q) ↦ 10`, `(p ^ 2 * q ^ 2) ↦ 12`.
   - Exact `< 4` threshold: `(orderedPythagoreanPairs (m * (p ^ a * q ^ b))).card < 4 ↔
     (a = 0 ∧ b ≤ 3) ∨ (b = 0 ∧ a ≤ 3)`.
-/

namespace MagicSquared.Gaussian.GeneralRepresentationCounts

open MagicSquared.Gaussian.TwoPrimeGeneralStructure
open MagicSquared.Gaussian.RepresentationCountFormula

/-! ## Section 1: GCD Strata and Scaling Invariance -/

/-- The GCD stratum of `orderedPythagoreanPairs c` consisting of pairs with `Nat.gcd A B = g`. -/
def gcdStratum (c g : ℕ) : Finset (ℕ × ℕ) :=
  (orderedPythagoreanPairs c).filter fun pq => Nat.gcd pq.1 pq.2 = g

@[simp]
theorem mem_gcdStratum {c g : ℕ} {pq : ℕ × ℕ} :
    pq ∈ gcdStratum c g ↔
      (0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) ∧ Nat.gcd pq.1 pq.2 = g := by
  rw [gcdStratum, Finset.mem_filter, mem_orderedPythagoreanPairs]

/-- Scaling invariance of GCD strata: for `0 < d`, `gcdStratum (d * m) d` is in bijection with
the primitive stratum `gcdStratum m 1`. -/
theorem gcdStratum_scale_card {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (gcdStratum (d * m) d).card = (gcdStratum m 1).card := by
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun pq => (pq.1 / d, pq.2 / d)) (fun pq hpq => ?_) ?_
    · rcases pq with ⟨A, B⟩
      obtain ⟨⟨hA, hAB, hsq⟩, hgcd⟩ := mem_gcdStratum.mp hpq
      dsimp only at hA hAB hsq hgcd ⊢
      have hdA : d ∣ A := hgcd ▸ Nat.gcd_dvd_left A B
      have hdB : d ∣ B := hgcd ▸ Nat.gcd_dvd_right A B
      obtain ⟨a, rfl⟩ := hdA
      obtain ⟨b, rfl⟩ := hdB
      rw [Nat.mul_div_cancel_left a hd, Nat.mul_div_cancel_left b hd, mem_gcdStratum]
      have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hA
      have hcop : Nat.gcd a b = 1 := by
        rw [Nat.gcd_mul_left] at hgcd
        exact Nat.eq_of_mul_eq_mul_left hd (hgcd.trans (mul_one d).symm)
      refine ⟨⟨ha, (mul_lt_mul_left hd).mp hAB, Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) ?_⟩, hcop⟩
      calc d ^ 2 * (a ^ 2 + b ^ 2) = (d * a) ^ 2 + (d * b) ^ 2 := by ring
        _ = (d * m) ^ 2 := hsq
        _ = d ^ 2 * m ^ 2 := by ring
    · rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
      have hg1 := (mem_gcdStratum.mp h1).2
      have hg2 := (mem_gcdStratum.mp h2).2
      have hdA₁ : d ∣ A₁ := hg1 ▸ Nat.gcd_dvd_left A₁ B₁
      have hdB₁ : d ∣ B₁ := hg1 ▸ Nat.gcd_dvd_right A₁ B₁
      have hdA₂ : d ∣ A₂ := hg2 ▸ Nat.gcd_dvd_left A₂ B₂
      have hdB₂ : d ∣ B₂ := hg2 ▸ Nat.gcd_dvd_right A₂ B₂
      obtain ⟨a₁, rfl⟩ := hdA₁; obtain ⟨b₁, rfl⟩ := hdB₁
      obtain ⟨a₂, rfl⟩ := hdA₂; obtain ⟨b₂, rfl⟩ := hdB₂
      simp only [Prod.mk.injEq, Nat.mul_div_cancel_left _ hd] at heq
      rw [heq.1, heq.2]
  · refine Finset.card_le_card_of_injOn (fun pq => (d * pq.1, d * pq.2)) (fun pq hpq => ?_)
      (fun pq₁ _ pq₂ _ heq => Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Prod.mk.inj heq).1)
        (Nat.eq_of_mul_eq_mul_left hd (Prod.mk.inj heq).2))
    obtain ⟨⟨ha, hab, hsq⟩, hcop⟩ := mem_gcdStratum.mp hpq
    rw [mem_gcdStratum]
    refine ⟨⟨Nat.mul_pos hd ha, Nat.mul_lt_mul_of_pos_left hab hd, ?_⟩, ?_⟩
    · calc (d * pq.1) ^ 2 + (d * pq.2) ^ 2 = d ^ 2 * (pq.1 ^ 2 + pq.2 ^ 2) := by ring
        _ = d ^ 2 * m ^ 2 := by rw [hsq]
        _ = (d * m) ^ 2 := by ring
    · dsimp only
      rw [Nat.gcd_mul_left, hcop, mul_one]

@[simp]
theorem gcdStratum_one_card : (gcdStratum 1 1).card = 0 := by
  simp [gcdStratum]

/-- Primitive GCD stratum count on `c = p ^ m` (`p % 4 = 1`, `1 ≤ m`): exact `1` pair. -/
theorem gcdStratum_prime_pow_one_card {p m : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1) (hm : 1 ≤ m) :
    (gcdStratum (p ^ m) 1).card = 1 := by
  obtain ⟨P, hP, huniq⟩ := existsUnique_prime_power_primitive_pair hp hp1 hm
  have hiff : ∀ pq : ℕ × ℕ, pq ∈ gcdStratum (p ^ m) 1 ↔ pq = P := by
    intro ⟨A, B⟩
    rw [mem_gcdStratum]
    dsimp only
    constructor
    · rintro ⟨⟨hA, hAB, hsq⟩, hgcd⟩
      have hnp : ¬ p ∣ A := fun hd => by
        have hpg : p ∣ Nat.gcd A B :=
          (prime_dvd_left_iff_dvd_gcd hp (dvd_pow_self p (by omega)) hsq).mp hd
        rw [hgcd] at hpg
        exact hp.not_dvd_one hpg
      exact huniq (A, B) ⟨hA, hAB, hsq, hnp⟩
    · rintro rfl
      refine ⟨⟨hP.1, hP.2.1, hP.2.2.1⟩, ?_⟩
      rw [Nat.eq_one_iff_not_exists_prime_dvd]
      intro r hr hrd
      have hrsum : r ∣ (p ^ m) ^ 2 := by
        rw [← hP.2.2.1]
        exact dvd_add ((hrd.trans (Nat.gcd_dvd_left _ _)).trans (dvd_pow_self _ (by decide)))
          ((hrd.trans (Nat.gcd_dvd_right _ _)).trans (dvd_pow_self _ (by decide)))
      have hrp : r = p :=
        (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow hrsum))).resolve_left
          hr.ne_one
      exact hP.2.2.2 ((hrp ▸ hrd).trans (Nat.gcd_dvd_left _ _))
  have heq : gcdStratum (p ^ m) 1 = {P} := by ext pq; rw [hiff, Finset.mem_singleton]
  rw [heq, Finset.card_singleton]

/-- Primitive GCD stratum count on `c = p ^ a * q ^ b` (`p ≠ q` split primes, `1 ≤ a`, `1 ≤ b`):
exact `2` pairs. -/
theorem gcdStratum_two_prime_pow_one_card {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (gcdStratum (p ^ a * q ^ b) 1).card = 2 := by
  obtain ⟨X₁, Y₁, X₂, Y₂, h1, h2, hne, hiff⟩ :=
    exists_two_completely_primitive_pairs hp hq hpq hp1 hq1 ha hb
  let L : List (ℕ × ℕ) := [(X₁, Y₁), (X₂, Y₂)]
  have hnodup : L.Nodup := by simp [L, hne]
  have heq : gcdStratum (p ^ a * q ^ b) 1 = L.toFinset := by
    ext ⟨A, B⟩
    rw [mem_gcdStratum, List.mem_toFinset]
    dsimp only [L]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨hA, hAB, hsq⟩, hgcd⟩
      exact (hiff A B hA hAB hsq).mp hgcd
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨h1.1, h1.2.1, h1.2.2.1⟩, h1.2.2.2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨h2.1, h2.2.1, h2.2.2.1⟩, h2.2.2.2⟩
  rw [heq]
  exact List.toFinset_card_of_nodup hnodup

/-- **Stratum (1): `(i, j) = (a, b)` has `0` pairs.** -/
theorem gcdStratum_two_prime_top_card {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (a b : ℕ) :
    (gcdStratum (p ^ a * q ^ b) (p ^ a * q ^ b)).card = 0 := by
  have hd : 0 < p ^ a * q ^ b := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  simpa using gcdStratum_scale_card hd 1

/-- **Stratum (2): `i = a, 0 ≤ j < b` has exact `1` pair (`c / g = q ^ (b - j)`).** -/
theorem gcdStratum_two_prime_pure_q_card {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hq1 : q % 4 = 1)
    (a : ℕ) {j b : ℕ} (hj : j < b) :
    (gcdStratum (p ^ a * q ^ b) (p ^ a * q ^ j)).card = 1 := by
  have hd : 0 < p ^ a * q ^ j := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos j)
  have hmul : p ^ a * q ^ b = (p ^ a * q ^ j) * q ^ (b - j) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le]
  rw [hmul, gcdStratum_scale_card hd (q ^ (b - j))]
  exact gcdStratum_prime_pow_one_card hq hq1 (by omega)

/-- **Stratum (3): `0 ≤ i < a, j = b` has exact `1` pair (`c / g = p ^ (a - i)`).** -/
theorem gcdStratum_two_prime_pure_p_card {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp1 : p % 4 = 1)
    {i a : ℕ} (hi : i < a) (b : ℕ) :
    (gcdStratum (p ^ a * q ^ b) (p ^ i * q ^ b)).card = 1 := by
  have hd : 0 < p ^ i * q ^ b := Nat.mul_pos (pow_pos hp.pos i) (pow_pos hq.pos b)
  have hmul : p ^ a * q ^ b = (p ^ i * q ^ b) * p ^ (a - i) := by
    calc p ^ a * q ^ b = p ^ (i + (a - i)) * q ^ b := by rw [Nat.add_sub_cancel' hi.le]
      _ = (p ^ i * q ^ b) * p ^ (a - i) := by rw [pow_add]; ring
  rw [hmul, gcdStratum_scale_card hd (p ^ (a - i))]
  exact gcdStratum_prime_pow_one_card hp hp1 (by omega)

/-- **Stratum (4): `0 ≤ i < a, 0 ≤ j < b` has exact `2` pairs (`c / g = p ^ (a - i) * q ^ (b - j)`).** -/
theorem gcdStratum_two_prime_mixed_card {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1)
    {i a j b : ℕ} (hi : i < a) (hj : j < b) :
    (gcdStratum (p ^ a * q ^ b) (p ^ i * q ^ j)).card = 2 := by
  have hd : 0 < p ^ i * q ^ j := Nat.mul_pos (pow_pos hp.pos i) (pow_pos hq.pos j)
  have hmul : p ^ a * q ^ b = (p ^ i * q ^ j) * (p ^ (a - i) * q ^ (b - j)) := by
    calc p ^ a * q ^ b = p ^ (i + (a - i)) * q ^ (j + (b - j)) := by
          rw [Nat.add_sub_cancel' hi.le, Nat.add_sub_cancel' hj.le]
      _ = (p ^ i * q ^ j) * (p ^ (a - i) * q ^ (b - j)) := by rw [pow_add, pow_add]; ring
  rw [hmul, gcdStratum_scale_card hd (p ^ (a - i) * q ^ (b - j))]
  exact gcdStratum_two_prime_pow_one_card hp hq hpq hp1 hq1 (by omega) (by omega)

/-- **Exhaustive Unique GCD Stratification**: every `(A, B) ∈ orderedPythagoreanPairs (p ^ a * q ^ b)`
belongs to a unique stratum `g = p ^ i * q ^ j` with `i ≤ a`, `j ≤ b`, and `i < a ∨ j < b`. -/
theorem two_prime_pow_gcd_stratification {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    {pq : ℕ × ℕ} (hpq_mem : pq ∈ orderedPythagoreanPairs (p ^ a * q ^ b)) :
    ∃! ij : ℕ × ℕ,
      ij.1 ≤ a ∧ ij.2 ≤ b ∧ (ij.1 < a ∨ ij.2 < b) ∧
      pq ∈ gcdStratum (p ^ a * q ^ b) (p ^ ij.1 * q ^ ij.2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  rcases pq with ⟨A, B⟩
  obtain ⟨hA, hAB, hsq⟩ := mem_orderedPythagoreanPairs.mp hpq_mem
  dsimp only at hA hAB hsq
  set g := Nat.gcd A B with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA
  set i := padicValNat p g with hi_def
  set j := padicValNat q g with hj_def
  have hp_not_q : ¬ p ∣ q := fun hd => hpq ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  have hq_not_p : ¬ q ∣ p := fun hd =>
    hpq.symm ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
  have hcop_pq : Nat.Coprime (p ^ i) (q ^ j) := ((Nat.coprime_primes hp hq).mpr hpq).pow i j
  have hdvd_g : p ^ i * q ^ j ∣ g :=
    hcop_pq.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd
  obtain ⟨m, hm_eq⟩ := hdvd_g
  have hm1 : m = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro r hr hrm
    have hrg : r ∣ g := hm_eq ▸ dvd_mul_of_dvd_right hrm _
    have hrsum : r ∣ (p ^ a * q ^ b) ^ 2 := by
      rw [← hsq]
      exact dvd_add ((hrg.trans (Nat.gcd_dvd_left A B)).trans (dvd_pow_self A (by decide)))
        ((hrg.trans (Nat.gcd_dvd_right A B)).trans (dvd_pow_self B (by decide)))
    rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow hrsum) with hrp | hrq
    · have req : r = p := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrp)).resolve_left hr.ne_one
      obtain ⟨m', rfl⟩ := req ▸ hrm
      have hd1 : p ^ (i + 1) ∣ g := ⟨q ^ j * m', by rw [hm_eq, pow_succ]; ring⟩
      have hle1 := (padicValNat_dvd_iff_le hg_pos.ne').mp hd1
      omega
    · have req : r = q := (hq.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrq)).resolve_left hr.ne_one
      obtain ⟨m', rfl⟩ := req ▸ hrm
      have hd1 : q ^ (j + 1) ∣ g := ⟨p ^ i * m', by rw [hm_eq, pow_succ]; ring⟩
      have hle1 := (padicValNat_dvd_iff_le hg_pos.ne').mp hd1
      omega
  have hg_eq : g = p ^ i * q ^ j := by rw [hm_eq, hm1, mul_one]
  have hg2_dvd : g ^ 2 ∣ (p ^ a * q ^ b) ^ 2 := by
    rw [← hsq]
    exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left A B) 2)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right A B) 2)
  have hc_ne : p ^ a * q ^ b ≠ 0 :=
    mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)
  have hi_le : i ≤ a := by
    have hp2i : p ^ (2 * i) ∣ (p ^ a * q ^ b) ^ 2 := by
      have : p ^ (2 * i) ∣ g ^ 2 := by
        rw [hg_eq, mul_pow, ← pow_mul, mul_comm i 2]
        exact dvd_mul_right _ _
      exact this.trans hg2_dvd
    have hle := (padicValNat_dvd_iff_le (pow_ne_zero 2 hc_ne)).mp hp2i
    have hvp_q : padicValNat p (q ^ b) = 0 :=
      padicValNat.eq_zero_of_not_dvd fun hd => hp_not_q (hp.dvd_of_dvd_pow hd)
    rw [padicValNat.pow 2 hc_ne,
      padicValNat.mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
      padicValNat.prime_pow, hvp_q, add_zero] at hle
    exact Nat.le_of_mul_le_mul_left hle zero_lt_two
  have hj_le : j ≤ b := by
    have hq2j : q ^ (2 * j) ∣ (p ^ a * q ^ b) ^ 2 := by
      have : q ^ (2 * j) ∣ g ^ 2 := by
        rw [hg_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]
        exact dvd_mul_left _ _
      exact this.trans hg2_dvd
    have hle := (padicValNat_dvd_iff_le (pow_ne_zero 2 hc_ne)).mp hq2j
    have hvp_p : padicValNat q (p ^ a) = 0 :=
      padicValNat.eq_zero_of_not_dvd fun hd => hq_not_p (hq.dvd_of_dvd_pow hd)
    rw [padicValNat.pow 2 hc_ne,
      padicValNat.mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
      hvp_p, padicValNat.prime_pow, zero_add] at hle
    exact Nat.le_of_mul_le_mul_left hle zero_lt_two
  have hproper : i < a ∨ j < b := by
    by_contra hnot
    push_neg at hnot
    have heq_ab : i = a ∧ j = b := ⟨le_antisymm hi_le hnot.1, le_antisymm hj_le hnot.2⟩
    have hg_c : g = p ^ a * q ^ b := by rw [hg_eq, heq_ab.1, heq_ab.2]
    have hltB : p ^ a * q ^ b < B :=
      lt_of_le_of_lt (Nat.le_of_dvd hA (hg_c ▸ Nat.gcd_dvd_left A B)) hAB
    have := Nat.pow_lt_pow_left hltB (by decide : 2 ≠ 0)
    omega
  refine ⟨(i, j), ⟨hi_le, hj_le, hproper, mem_gcdStratum.mpr ⟨⟨hA, hAB, hsq⟩, hg_eq⟩⟩, ?_⟩
  rintro ⟨i', j'⟩ ⟨_, _, _, hmem'⟩
  have hg_eq' : g = p ^ i' * q ^ j' := (mem_gcdStratum.mp hmem').2
  have hi_eq : i' = i := by
    have hvp_q' : padicValNat p (q ^ j') = 0 :=
      padicValNat.eq_zero_of_not_dvd fun hd => hp_not_q (hp.dvd_of_dvd_pow hd)
    calc i' = padicValNat p (p ^ i' * q ^ j') := by
          rw [padicValNat.mul (pow_ne_zero i' hp.ne_zero) (pow_ne_zero j' hq.ne_zero),
            padicValNat.prime_pow, hvp_q', add_zero]
      _ = i := by rw [← hg_eq', hi_def]
  have hj_eq : j' = j := by
    have hvp_p' : padicValNat q (p ^ i') = 0 :=
      padicValNat.eq_zero_of_not_dvd fun hd => hq_not_p (hq.dvd_of_dvd_pow hd)
    calc j' = padicValNat q (p ^ i' * q ^ j') := by
          rw [padicValNat.mul (pow_ne_zero i' hp.ne_zero) (pow_ne_zero j' hq.ne_zero),
            hvp_p', padicValNat.prime_pow, zero_add]
      _ = j := by rw [← hg_eq', hj_def]
  exact Prod.ext hi_eq hj_eq

/-! ## Section 2: Closed-Form `2ab + a + b` Formula & Inert Cofactor Invariance -/

private theorem card_filter_dvd_prime_mul {r : ℕ} (hr : Nat.Prime r) (c : ℕ) :
    ((orderedPythagoreanPairs (r * c)).filter fun pq => r ∣ pq.1).card =
      (orderedPythagoreanPairs c).card := by
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun pq => (pq.1 / r, pq.2 / r)) (fun pq hpq => ?_) ?_
    · rcases pq with ⟨A, B⟩
      rw [Finset.mem_filter, mem_orderedPythagoreanPairs] at hpq
      obtain ⟨⟨hA, hAB, hsq⟩, hrA⟩ := hpq
      dsimp only at hA hAB hsq hrA ⊢
      have hrg : r ∣ Nat.gcd A B :=
        (prime_dvd_left_iff_dvd_gcd hr (dvd_mul_right r c) hsq).mp hrA
      obtain ⟨a, rfl⟩ : r ∣ A := hrA
      obtain ⟨b, rfl⟩ : r ∣ B := hrg.trans (Nat.gcd_dvd_right _ _)
      rw [Nat.mul_div_cancel_left a hr.pos, Nat.mul_div_cancel_left b hr.pos,
        mem_orderedPythagoreanPairs]
      have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hA
      exact ⟨ha, (mul_lt_mul_left hr.pos).mp hAB, Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2)
        (by calc r ^ 2 * (a ^ 2 + b ^ 2) = (r * a) ^ 2 + (r * b) ^ 2 := by ring
          _ = (r * c) ^ 2 := hsq
          _ = r ^ 2 * c ^ 2 := by ring)⟩
    · rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_filter, mem_orderedPythagoreanPairs] at h1 h2
      have hg1 := (prime_dvd_left_iff_dvd_gcd hr (dvd_mul_right r c) h1.1.2.2).mp h1.2
      have hg2 := (prime_dvd_left_iff_dvd_gcd hr (dvd_mul_right r c) h2.1.2.2).mp h2.2
      obtain ⟨a₁, rfl⟩ := h1.2
      obtain ⟨b₁, rfl⟩ := hg1.trans (Nat.gcd_dvd_right _ _)
      obtain ⟨a₂, rfl⟩ := h2.2
      obtain ⟨b₂, rfl⟩ := hg2.trans (Nat.gcd_dvd_right _ _)
      simp only [Prod.mk.injEq, Nat.mul_div_cancel_left _ hr.pos] at heq
      rw [heq.1, heq.2]
  · refine Finset.card_le_card_of_injOn (fun pq => (r * pq.1, r * pq.2)) (fun pq hpq => ?_)
      (fun pq₁ _ pq₂ _ heq => Prod.ext (Nat.eq_of_mul_eq_mul_left hr.pos (Prod.mk.inj heq).1)
        (Nat.eq_of_mul_eq_mul_left hr.pos (Prod.mk.inj heq).2))
    obtain ⟨ha, hab, hsq⟩ := mem_orderedPythagoreanPairs.mp hpq
    rw [Finset.mem_filter, mem_orderedPythagoreanPairs]
    exact ⟨⟨Nat.mul_pos hr.pos ha, Nat.mul_lt_mul_of_pos_left hab hr.pos,
      by calc (r * pq.1) ^ 2 + (r * pq.2) ^ 2 = r ^ 2 * (pq.1 ^ 2 + pq.2 ^ 2) := by ring
        _ = (r * c) ^ 2 := by rw [hsq]; ring⟩, dvd_mul_right r pq.1⟩

private theorem card_filter_not_dvd_q {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ a : ℕ, ((orderedPythagoreanPairs (p ^ a * q ^ k)).filter fun pq => ¬ q ∣ pq.1).card =
      2 * a + 1 := by
  have hq_not_p : ¬ q ∣ p := fun hd =>
    hpq.symm ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
  intro a
  induction a with
  | zero =>
    have heq : ((orderedPythagoreanPairs (p ^ 0 * q ^ k)).filter fun pq => ¬ q ∣ pq.1) =
        gcdStratum (q ^ k) 1 := by
      ext ⟨A, B⟩
      simp only [pow_zero, one_mul, Finset.mem_filter, mem_orderedPythagoreanPairs, mem_gcdStratum]
      refine ⟨fun ⟨hpy, hnq⟩ => ⟨hpy, ?_⟩, fun ⟨hpy, hgcd⟩ => ⟨hpy, fun hd => ?_⟩⟩
      · rw [Nat.eq_one_iff_not_exists_prime_dvd]
        intro r hr hrd
        have hrsum : r ∣ (q ^ k) ^ 2 := by
          rw [← hpy.2.2]
          exact dvd_add ((hrd.trans (Nat.gcd_dvd_left _ _)).trans (dvd_pow_self _ (by decide)))
            ((hrd.trans (Nat.gcd_dvd_right _ _)).trans (dvd_pow_self _ (by decide)))
        have req : r = q :=
          (hq.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow hrsum))).resolve_left
            hr.ne_one
        exact hnq ((req ▸ hrd).trans (Nat.gcd_dvd_left _ _))
      · have hqg := (prime_dvd_left_iff_dvd_gcd hq (dvd_pow_self q (by omega)) hpy.2.2).mp hd
        rw [hgcd] at hqg
        exact hq.not_dvd_one hqg
    rw [heq, gcdStratum_prime_pow_one_card hq hq1 hk]
  | succ a ih =>
    set S := (orderedPythagoreanPairs (p ^ (a + 1) * q ^ k)).filter fun pq => ¬ q ∣ pq.1
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun pq => p ∣ pq.1)
    have hdiv_card : (S.filter fun pq => p ∣ pq.1).card = 2 * a + 1 := by
      rw [← ih]
      apply le_antisymm
      · refine Finset.card_le_card_of_injOn (fun pq => (pq.1 / p, pq.2 / p)) (fun pq hpq => ?_) ?_
        · rcases pq with ⟨A, B⟩
          simp only [S, Finset.mem_filter, mem_orderedPythagoreanPairs] at hpq ⊢
          obtain ⟨⟨⟨hA, hAB, hsq⟩, hnq⟩, hpA⟩ := hpq
          have hmul : p ^ (a + 1) * q ^ k = p * (p ^ a * q ^ k) := by rw [pow_succ']; ring
          have hpg := (prime_dvd_left_iff_dvd_gcd hp (hmul ▸ dvd_mul_right p _) hsq).mp hpA
          obtain ⟨a', rfl⟩ := hpA
          obtain ⟨b', rfl⟩ := hpg.trans (Nat.gcd_dvd_right _ _)
          rw [Nat.mul_div_cancel_left a' hp.pos, Nat.mul_div_cancel_left b' hp.pos]
          have ha' : 0 < a' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hA
          refine ⟨⟨ha', (mul_lt_mul_left hp.pos).mp hAB,
            Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ?_⟩, fun hqa' => hnq (dvd_mul_of_dvd_right hqa' p)⟩
          calc p ^ 2 * (a' ^ 2 + b' ^ 2) = (p * a') ^ 2 + (p * b') ^ 2 := by ring
            _ = (p ^ (a + 1) * q ^ k) ^ 2 := hsq
            _ = p ^ 2 * (p ^ a * q ^ k) ^ 2 := by rw [hmul]; ring
        · rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
          simp only [Finset.mem_coe, S, Finset.mem_filter, mem_orderedPythagoreanPairs] at h1 h2
          have hmul : p ^ (a + 1) * q ^ k = p * (p ^ a * q ^ k) := by rw [pow_succ']; ring
          have hg1 := (prime_dvd_left_iff_dvd_gcd hp (hmul ▸ dvd_mul_right p _) h1.1.1.2.2).mp h1.2
          have hg2 := (prime_dvd_left_iff_dvd_gcd hp (hmul ▸ dvd_mul_right p _) h2.1.1.2.2).mp h2.2
          obtain ⟨a₁, rfl⟩ := h1.2; obtain ⟨b₁, rfl⟩ := hg1.trans (Nat.gcd_dvd_right _ _)
          obtain ⟨a₂, rfl⟩ := h2.2; obtain ⟨b₂, rfl⟩ := hg2.trans (Nat.gcd_dvd_right _ _)
          simp only [Prod.mk.injEq, Nat.mul_div_cancel_left _ hp.pos] at heq
          rw [heq.1, heq.2]
      · refine Finset.card_le_card_of_injOn (fun pq => (p * pq.1, p * pq.2)) (fun pq hpq => ?_)
          (fun pq₁ _ pq₂ _ heq => Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj heq).1)
            (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj heq).2))
        simp only [S, Finset.mem_filter, mem_orderedPythagoreanPairs] at hpq ⊢
        obtain ⟨⟨ha', hab', hsq'⟩, hnq'⟩ := hpq
        refine ⟨⟨⟨Nat.mul_pos hp.pos ha', Nat.mul_lt_mul_of_pos_left hab' hp.pos, ?_⟩, ?_⟩,
          dvd_mul_right p pq.1⟩
        · calc (p * pq.1) ^ 2 + (p * pq.2) ^ 2 = p ^ 2 * (pq.1 ^ 2 + pq.2 ^ 2) := by ring
            _ = (p ^ (a + 1) * q ^ k) ^ 2 := by rw [hsq', pow_succ']; ring
        · intro hqp
          exact (hq.dvd_mul.mp hqp).elim hq_not_p hnq'
    have hcop_eq : (S.filter fun pq => ¬ p ∣ pq.1) = gcdStratum (p ^ (a + 1) * q ^ k) 1 := by
      ext ⟨A, B⟩
      simp only [S, Finset.mem_filter, mem_orderedPythagoreanPairs, mem_gcdStratum]
      refine ⟨fun ⟨⟨hpy, hnq⟩, hnp⟩ => ⟨hpy, ?_⟩, fun ⟨hpy, hgcd⟩ => ?_⟩
      · exact (two_prime_power_coprime_iff hp hq (by omega) hk hpy.2.2).2.mpr ⟨hnp, hnq⟩
      · obtain ⟨hnp, hnq⟩ := (two_prime_power_coprime_iff hp hq (by omega) hk hpy.2.2).2.mp hgcd
        exact ⟨⟨hpy, hnq⟩, hnp⟩
    have hcop_card : (S.filter fun pq => ¬ p ∣ pq.1).card = 2 := by
      rw [hcop_eq]
      exact gcdStratum_two_prime_pow_one_card hp hq hpq hp1 hq1 (by omega) hk
    omega

/-- **Closed-Form Two-Split-Prime-Power Representation Count (`2 * a * b + a + b`).**
For any distinct primes `p ≠ q` with `p % 4 = 1`, `q % 4 = 1` and any exponents `a, b : ℕ`,
`(orderedPythagoreanPairs (p ^ a * q ^ b)).card = 2 * a * b + a + b`. -/
theorem orderedPythagoreanPairs_card_two_prime_pow {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (a b : ℕ) :
    (orderedPythagoreanPairs (p ^ a * q ^ b)).card = 2 * a * b + a + b := by
  induction b with
  | zero =>
    simp [orderedPythagoreanPairs_card_prime_pow_eq hp hp1 a]
  | succ b ih =>
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card
      (s := orderedPythagoreanPairs (p ^ a * q ^ (b + 1))) (fun pq => q ∣ pq.1)
    have hmul : p ^ a * q ^ (b + 1) = q * (p ^ a * q ^ b) := by rw [pow_succ]; ring
    have hdiv : ((orderedPythagoreanPairs (p ^ a * q ^ (b + 1))).filter fun pq => q ∣ pq.1).card =
        2 * a * b + a + b := by
      rw [hmul, card_filter_dvd_prime_mul hq (p ^ a * q ^ b), ih]
    have hndiv := card_filter_not_dvd_q hp hq hpq hp1 hq1 (by omega : 1 ≤ b + 1) a
    rw [hdiv, hndiv] at hpart
    linarith

/-- Half-product form `((2 * a + 1) * (2 * b + 1) - 1) / 2` of the representation count. -/
theorem orderedPythagoreanPairs_card_two_prime_pow_half_prod {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (a b : ℕ) :
    (orderedPythagoreanPairs (p ^ a * q ^ b)).card = ((2 * a + 1) * (2 * b + 1) - 1) / 2 ∧
      2 * (orderedPythagoreanPairs (p ^ a * q ^ b)).card + 1 = (2 * a + 1) * (2 * b + 1) := by
  rw [orderedPythagoreanPairs_card_two_prime_pow hp hq hpq hp1 hq1 a b]
  have hprod : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
  refine ⟨?_, hprod.symm⟩
  rw [hprod]
  omega

/-- Arbitrary inert/ramified cofactor invariance: if `0 < m` has no prime divisor `≡ 1 (mod 4)`,
then `(orderedPythagoreanPairs (m * n)).card = (orderedPythagoreanPairs n).card` for all `n`. -/
theorem orderedPythagoreanPairs_card_inert_cofactor_mul :
    ∀ {m : ℕ}, 0 < m → (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 ≠ 1) → ∀ n : ℕ,
      (orderedPythagoreanPairs (m * n)).card = (orderedPythagoreanPairs n).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm_pos hm_inert n
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with rfl | hm_gt1
    · simp
    · set r := m.minFac
      have hr : Nat.Prime r := Nat.minFac_prime (by omega)
      have hrm : r ∣ m := Nat.minFac_dvd m
      have hr_inert : r = 2 ∨ r % 4 = 3 := by
        have hne1 := hm_inert r hr hrm
        rcases hr.eq_two_or_odd with hr2 | _
        · exact Or.inl hr2
        · omega
      obtain ⟨m', hm_eq⟩ := hrm
      have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
      have hm'_lt : m' < m := by
        have hr2 := hr.two_le
        nlinarith
      have hm'_inert : ∀ q : ℕ, Nat.Prime q → q ∣ m' → q % 4 ≠ 1 :=
        fun q hq hqm' => hm_inert q hq (hm_eq ▸ dvd_mul_of_dvd_right hqm' r)
      rw [hm_eq, mul_assoc, orderedPythagoreanPairs_card_inert_mul hr hr_inert (m' * n),
        ih m' hm'_lt hm'_pos hm'_inert n]

/-- **General Closed-Form Formula on `m * (p ^ a * q ^ b)`**:
For any `0 < m` free of primes `≡ 1 (mod 4)` and distinct split primes `p ≠ q`,
`(orderedPythagoreanPairs (m * (p ^ a * q ^ b))).card = 2 * a * b + a + b`. -/
theorem orderedPythagoreanPairs_card_inert_mul_two_prime_pow {m p q : ℕ}
    (hm_pos : 0 < m) (hm_inert : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (a b : ℕ) :
    (orderedPythagoreanPairs (m * (p ^ a * q ^ b))).card = 2 * a * b + a + b := by
  rw [orderedPythagoreanPairs_card_inert_cofactor_mul hm_pos hm_inert,
    orderedPythagoreanPairs_card_two_prime_pow hp hq hpq hp1 hq1 a b]

/-! ## Section 3: Small-Exponent Corollaries (`7, 10, 12`) & `< 4` Threshold Characterization -/

/-- Minimal open exponent shape `(2, 1)`: `(orderedPythagoreanPairs (p ^ 2 * q)).card = 7`. -/
theorem orderedPythagoreanPairs_card_p2_q {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    (orderedPythagoreanPairs (p ^ 2 * q)).card = 7 := by
  simpa using orderedPythagoreanPairs_card_two_prime_pow hp hq hpq hp1 hq1 2 1

/-- Exponent shape `(3, 1)`: `(orderedPythagoreanPairs (p ^ 3 * q)).card = 10`. -/
theorem orderedPythagoreanPairs_card_p3_q {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    (orderedPythagoreanPairs (p ^ 3 * q)).card = 10 := by
  simpa using orderedPythagoreanPairs_card_two_prime_pow hp hq hpq hp1 hq1 3 1

/-- Exponent shape `(2, 2)`: `(orderedPythagoreanPairs (p ^ 2 * q ^ 2)).card = 12`. -/
theorem orderedPythagoreanPairs_card_p2_q2 {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    (orderedPythagoreanPairs (p ^ 2 * q ^ 2)).card = 12 := by
  simpa using orderedPythagoreanPairs_card_two_prime_pow hp hq hpq hp1 hq1 2 2

/-- **Exact `< 4` Representation Threshold on `p ^ a * q ^ b`**:
`p ^ a * q ^ b` has fewer than `4` ordered Pythagorean pairs iff one exponent is `0` and the other
is `≤ 3` (`c ∈ {1, p, p², p³, q, q², q³}`). -/
theorem orderedPythagoreanPairs_card_two_prime_pow_lt_four_iff {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (a b : ℕ) :
    (orderedPythagoreanPairs (p ^ a * q ^ b)).card < 4 ↔
      (a = 0 ∧ b ≤ 3) ∨ (b = 0 ∧ a ≤ 3) := by
  rw [orderedPythagoreanPairs_card_two_prime_pow hp hq hpq hp1 hq1 a b]
  rcases a with _ | a <;> rcases b with _ | b <;> constructor <;> intro h <;> try omega
  exfalso; nlinarith

/-- Inert-scaled `< 4` representation threshold on `m * (p ^ a * q ^ b)`. -/
theorem orderedPythagoreanPairs_card_inert_mul_two_prime_pow_lt_four_iff {m p q : ℕ}
    (hm_pos : 0 < m) (hm_inert : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (a b : ℕ) :
    (orderedPythagoreanPairs (m * (p ^ a * q ^ b))).card < 4 ↔
      (a = 0 ∧ b ≤ 3) ∨ (b = 0 ∧ a ≤ 3) := by
  rw [orderedPythagoreanPairs_card_inert_cofactor_mul hm_pos hm_inert]
  exact orderedPythagoreanPairs_card_two_prime_pow_lt_four_iff hp hq hpq hp1 hq1 a b

/-- Pure counting impossibility for inert-scaled prime-power centers `m * p ^ k` with `k ≤ 3`. -/
theorem no_magic_square_inert_mul_prime_pow_le_three_by_counting {m p k : ℕ}
    (hm_pos : 0 < m) (hm_inert : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hk : k ≤ 3)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((m * p ^ k : ℕ) : ℤ) ^ 2 := by
  apply no_magic_square_of_orderedPythagoreanPairs_card_lt_four _ S hS
  rw [orderedPythagoreanPairs_card_inert_cofactor_mul hm_pos hm_inert]
  exact orderedPythagoreanPairs_card_prime_pow_lt_four hp hk

end MagicSquared.Gaussian.GeneralRepresentationCounts
