import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.BrahmaguptaFibonacci
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Explicit Representation Count Formulas for Ordered Pythagorean Pairs

For any hypotenuse `c : ℕ`, `orderedPythagoreanPairs c` is the canonical `Finset (ℕ × ℕ)` of
ordered positive Pythagorean pairs `{(A, B) | 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = c ^ 2}`:
1. Any `3 × 3` magic square of distinct positive squares with center `(c : ℤ) ^ 2` requires
   `4 ≤ (orderedPythagoreanPairs c).card` (`four_le_orderedPythagoreanPairs_card_of_magic`).
2. For `c = p ^ k`: cardinality is `0` when `p = 2` or `p % 4 = 3`, and `= k` (hence `≤ k`) when
   `p % 4 = 1` via `prime_mod_four_eq_one_pythagorean_unique_of_vp`. Thus `k ≤ 3` (`c = 1, p, p², p³`)
   has `< 4` pairs, giving a pure counting proof of `no_magic_square_prime_power_center` for `k ≤ 3`
   without ultrametric step valuations.
3. For `c = p * q` (`p ≠ q` split primes `p % 4 = 1, q % 4 = 1`): cardinality is `= 4` (and `≤ 4`
   for any two primes `p, q`).
-/

namespace MagicSquared.Gaussian.RepresentationCountFormula

open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.PurePowerCoprime
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Gaussian.BrahmaguptaFibonacci

/-! ## Canonical Finset of Ordered Pythagorean Pairs & Magic-Square Counting Obstruction -/

/-- Canonical `Finset (ℕ × ℕ)` of ordered pairs `(A, B)` with `0 < A < B` and `A² + B² = c²`. -/
def orderedPythagoreanPairs (c : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range c ×ˢ Finset.range c).filter
    fun pq => 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2

@[simp]
theorem mem_orderedPythagoreanPairs {c : ℕ} {pq : ℕ × ℕ} :
    pq ∈ orderedPythagoreanPairs c ↔
      0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2 := by
  simp only [orderedPythagoreanPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h => h.2, fun ⟨hA, hAB, hsq⟩ => ?_⟩
  have hBc : pq.2 < c := by
    by_contra hge; push_neg at hge
    have hle := Nat.pow_le_pow_left hge 2; have hA2 := pow_pos hA 2; omega
  exact ⟨⟨lt_trans hAB hBc, hBc⟩, hA, hAB, hsq⟩

theorem subset_orderedPythagoreanPairs {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) :
    F ⊆ orderedPythagoreanPairs c :=
  fun pq hpq => mem_orderedPythagoreanPairs.mpr (hF pq hpq)

theorem card_le_orderedPythagoreanPairs_card {c : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2) :
    F.card ≤ (orderedPythagoreanPairs c).card :=
  Finset.card_le_card (subset_orderedPythagoreanPairs hF)

@[simp]
theorem orderedPythagoreanPairs_zero : orderedPythagoreanPairs 0 = ∅ := by
  ext pq; simp only [mem_orderedPythagoreanPairs, Finset.not_mem_empty, iff_false, not_and]
  intro hA hAB hsq; have := pow_pos (lt_trans hA hAB) 2; omega

@[simp]
theorem orderedPythagoreanPairs_one : orderedPythagoreanPairs 1 = ∅ := by
  ext pq; simp only [mem_orderedPythagoreanPairs, Finset.not_mem_empty, iff_false, not_and]
  intro hA hAB hsq; have := Nat.pow_le_pow_left (by omega : 2 ≤ pq.2) 2; omega

theorem orderedPythagoreanPairs_card_zero : (orderedPythagoreanPairs 0).card = 0 := by simp
theorem orderedPythagoreanPairs_card_one : (orderedPythagoreanPairs 1).card = 0 := by simp

/-- Any `3 × 3` magic square of distinct positive squares with center `(c : ℤ) ^ 2` requires at
least `4` ordered positive Pythagorean pairs of hypotenuse `c`. -/
theorem four_le_orderedPythagoreanPairs_card_of_magic (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) :
    4 ≤ (orderedPythagoreanPairs c).card := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    subst h0; have := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1; omega
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, ⟨n12, n13, n14, n23, n24, n34⟩, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  let L : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
  have hnodup : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  have hcardL : L.toFinset.card = 4 := List.toFinset_card_of_nodup hnodup
  rw [← hcardL]
  refine card_le_orderedPythagoreanPairs_card fun pq hpq => ?_
  rw [List.mem_toFinset] at hpq
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with rfl | rfl | rfl | rfl <;> assumption

theorem no_magic_square_of_orderedPythagoreanPairs_card_lt_four {c : ℕ}
    (hcard : (orderedPythagoreanPairs c).card < 4)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) : S.a11 ≠ (c : ℤ) ^ 2 :=
  fun hcen => not_lt_of_ge (four_le_orderedPythagoreanPairs_card_of_magic S hS c hcen) hcard

/-! ## Part (1): Prime-Power Hypotenuses `c = p ^ k` -/

private theorem inert_prime_dvd_legs {p m A B : ℕ} (hp : Nat.Prime p) (hi : p = 2 ∨ p % 4 = 3)
    (hsq : A ^ 2 + B ^ 2 = (p * m) ^ 2) : p ∣ A ∧ p ∣ B := by
  rcases hi with rfl | hp3
  · have hmod4 : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 4 = 1 := fun x hx => by
      obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
      have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
      omega
    have hsum4 : (A ^ 2 + B ^ 2) % 4 = 0 := by
      have h4 : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    have hA2 : A % 2 = 0 := by
      by_contra hA1; have h1 := hmod4 A (by omega)
      rcases Nat.mod_two_eq_zero_or_one B with hB0 | hB1
      · obtain ⟨t, rfl⟩ : ∃ t, B = 2 * t := ⟨B / 2, by omega⟩
        have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        omega
      · have := hmod4 B hB1; omega
    have hB2 : B % 2 = 0 := by
      by_contra hB1; have := hmod4 B (by omega)
      obtain ⟨t, rfl⟩ : ∃ t, A = 2 * t := ⟨A / 2, by omega⟩
      have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
      omega
    exact ⟨Nat.dvd_of_mod_eq_zero hA2, Nat.dvd_of_mod_eq_zero hB2⟩
  · have hZ : (p : ℤ) ∣ (A : ℤ) ^ 2 + (B : ℤ) ^ 2 := by
      have hcast : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = ((p * m : ℕ) : ℤ) ^ 2 := by exact_mod_cast hsq
      rw [hcast]; exact ⟨(p : ℤ) * (m : ℤ) ^ 2, by push_cast; ring⟩
    obtain ⟨hdA, hdB⟩ := sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 (A : ℤ) (B : ℤ) hZ
    exact ⟨Int.natCast_dvd_natCast.mp hdA, Int.natCast_dvd_natCast.mp hdB⟩

theorem orderedPythagoreanPairs_card_inert_mul {p : ℕ} (hp : Nat.Prime p)
    (hi : p = 2 ∨ p % 4 = 3) (m : ℕ) :
    (orderedPythagoreanPairs (p * m)).card = (orderedPythagoreanPairs m).card := by
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun pq => (pq.1 / p, pq.2 / p)) (fun pq hpq => ?_) ?_
    · rcases pq with ⟨A, B⟩
      obtain ⟨hA, hAB, hsq⟩ := mem_orderedPythagoreanPairs.mp hpq
      dsimp only at hA hAB hsq ⊢
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := inert_prime_dvd_legs hp hi hsq
      rw [Nat.mul_div_cancel_left a hp.pos, Nat.mul_div_cancel_left b hp.pos,
        mem_orderedPythagoreanPairs]
      have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hA
      exact ⟨ha, (mul_lt_mul_left hp.pos).mp hAB, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        (by calc p ^ 2 * (a ^ 2 + b ^ 2) = (p * a) ^ 2 + (p * b) ^ 2 := by ring
          _ = (p * m) ^ 2 := hsq
          _ = p ^ 2 * m ^ 2 := by ring)⟩
    · rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
      obtain ⟨⟨a₁, rfl⟩, ⟨b₁, rfl⟩⟩ := inert_prime_dvd_legs hp hi (mem_orderedPythagoreanPairs.mp h1).2.2
      obtain ⟨⟨a₂, rfl⟩, ⟨b₂, rfl⟩⟩ := inert_prime_dvd_legs hp hi (mem_orderedPythagoreanPairs.mp h2).2.2
      simp only [Prod.mk.injEq, Nat.mul_div_cancel_left _ hp.pos] at heq
      rw [heq.1, heq.2]
  · refine Finset.card_le_card_of_injOn (fun pq => (p * pq.1, p * pq.2)) (fun pq hpq => ?_)
      (fun pq₁ _ pq₂ _ heq => Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj heq).1)
        (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj heq).2))
    obtain ⟨hA, hAB, hsq⟩ := mem_orderedPythagoreanPairs.mp hpq
    exact mem_orderedPythagoreanPairs.mpr ⟨Nat.mul_pos hp.pos hA,
      Nat.mul_lt_mul_of_pos_left hAB hp.pos,
      by calc (p * pq.1) ^ 2 + (p * pq.2) ^ 2 = p ^ 2 * (pq.1 ^ 2 + pq.2 ^ 2) := by ring
        _ = p ^ 2 * m ^ 2 := by rw [hsq]
        _ = (p * m) ^ 2 := by ring⟩

theorem orderedPythagoreanPairs_card_inert_prime_pow {p : ℕ} (hp : Nat.Prime p)
    (hi : p = 2 ∨ p % 4 = 3) (k : ℕ) : (orderedPythagoreanPairs (p ^ k)).card = 0 := by
  induction k with
  | zero => exact orderedPythagoreanPairs_card_one
  | succ k ih => rw [pow_succ', orderedPythagoreanPairs_card_inert_mul hp hi (p ^ k), ih]

theorem orderedPythagoreanPairs_inert_prime_pow_eq_empty {p : ℕ} (hp : Nat.Prime p)
    (hi : p = 2 ∨ p % 4 = 3) (k : ℕ) : orderedPythagoreanPairs (p ^ k) = ∅ :=
  Finset.card_eq_zero.mp (orderedPythagoreanPairs_card_inert_prime_pow hp hi k)

private theorem padicValNat_step_eq_two_mul {p k A B : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (hA : 0 < A) (hAB : A < B) (hsq : A ^ 2 + B ^ 2 = (p ^ k) ^ 2) :
    padicValNat p A < k ∧ padicValNat p (2 * A * B) = 2 * padicValNat p A := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv_eq⟩ : ∃ v, padicValNat p A = v := ⟨padicValNat p A, rfl⟩
  have hB : 0 < B := lt_trans hA hAB
  have hv_lt : v < k := by
    by_contra hge; push_neg at hge
    have hdvd : p ^ k ∣ A := (padicValNat_dvd_iff_le hA.ne').mpr (hv_eq ▸ hge)
    have hltB := lt_of_le_of_lt (Nat.le_of_dvd hA hdvd) hAB
    have := Nat.pow_lt_pow_left hltB (by decide : 2 ≠ 0); omega
  have hdvdC : ∀ t ≤ k, (p ^ t) ^ 2 ∣ (p ^ k) ^ 2 := fun t ht => pow_dvd_pow_of_dvd (pow_dvd_pow p ht) 2
  have hv_le_B : v ≤ padicValNat p B := by
    have hdvdA : p ^ v ∣ A := hv_eq ▸ pow_padicValNat_dvd
    have hdvdB2 : p ^ (2 * v) ∣ B ^ 2 := by
      have hpow : p ^ (2 * v) = (p ^ v) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hpow]; exact (Nat.dvd_add_right (pow_dvd_pow_of_dvd hdvdA 2)).mp (hsq ▸ hdvdC v hv_lt.le)
    have h2 := (padicValNat_dvd_iff_le (pow_ne_zero 2 hB.ne')).mp hdvdB2
    rw [padicValNat.pow 2 hB.ne'] at h2
    exact Nat.le_of_mul_le_mul_left h2 zero_lt_two
  have hvB_le : padicValNat p B ≤ v := by
    by_contra hgt; push_neg at hgt
    have hdvdB1 : p ^ (v + 1) ∣ B := (padicValNat_dvd_iff_le hB.ne').mpr hgt
    have hdvdA2 : p ^ (2 * (v + 1)) ∣ A ^ 2 := by
      have hpow : p ^ (2 * (v + 1)) = (p ^ (v + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hpow]; exact (Nat.dvd_add_left (pow_dvd_pow_of_dvd hdvdB1 2)).mp (hsq ▸ hdvdC (v + 1) hv_lt)
    have h2 := (padicValNat_dvd_iff_le (pow_ne_zero 2 hA.ne')).mp hdvdA2
    rw [padicValNat.pow 2 hA.ne', hv_eq] at h2
    exact Nat.not_succ_le_self v (Nat.le_of_mul_le_mul_left h2 zero_lt_two)
  have hvB : padicValNat p B = v := le_antisymm hvB_le hv_le_B
  have hvp2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd fun hd2 => by
    have hp2 := hp.two_le; have := Nat.le_of_dvd (by decide) hd2; omega
  rw [hv_eq]
  refine ⟨hv_lt, ?_⟩
  rw [padicValNat.mul (mul_ne_zero (by decide) hA.ne') hB.ne',
    padicValNat.mul (by decide) hA.ne', hvp2, hv_eq, hvB, zero_add, two_mul]

/-- **Part (1a): Split Prime-Power Upper Bound (`≤ k`).** -/
theorem orderedPythagoreanPairs_card_prime_pow_le {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (k : ℕ) : (orderedPythagoreanPairs (p ^ k)).card ≤ k := by
  calc (orderedPythagoreanPairs (p ^ k)).card ≤ (Finset.range k).card := ?_
    _ = k := Finset.card_range k
  refine Finset.card_le_card_of_injOn (fun pq => padicValNat p pq.1) (fun pq hpq => ?_) ?_
  · obtain ⟨hA, hAB, hsq⟩ := mem_orderedPythagoreanPairs.mp hpq
    exact Finset.mem_range.mpr (padicValNat_step_eq_two_mul hp hp1 hA hAB hsq).1
  · intro pq₁ h1 pq₂ h2 heq
    dsimp only at heq
    obtain ⟨hA₁, hAB₁, hsq₁⟩ := mem_orderedPythagoreanPairs.mp h1
    obtain ⟨hA₂, hAB₂, hsq₂⟩ := mem_orderedPythagoreanPairs.mp h2
    have hvp₁ := (padicValNat_step_eq_two_mul hp hp1 hA₁ hAB₁ hsq₁).2
    have hvp₂ := (padicValNat_step_eq_two_mul hp hp1 hA₂ hAB₂ hsq₂).2
    obtain ⟨hfst, hsnd⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp
      hp hp1 hA₁ hAB₁ hsq₁ hA₂ hAB₂ hsq₂ (by omega)
    exact Prod.ext hfst hsnd

theorem finset_card_prime_pow_le {p k : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = (p ^ k) ^ 2) : F.card ≤ k :=
  (card_le_orderedPythagoreanPairs_card hF).trans (orderedPythagoreanPairs_card_prime_pow_le hp hp1 k)

private theorem exists_coprime_pair_prime_pow {p m : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (hm : 1 ≤ m) : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a ^ 2 + b ^ 2 = (p ^ m) ^ 2 ∧ ¬ p ∣ a := by
  obtain ⟨π, hπ, _, _⟩ := exists_gaussian_split_prime hp hp1
  let z := π ^ (2 * m)
  have hsqZ : z.re ^ 2 + z.im ^ 2 = (p : ℤ) ^ (2 * m) := gaussian_pow_re_sq_add_im_sq hπ (2 * m)
  obtain ⟨hnre, hnim⟩ := gaussian_pow_parts_coprime hp hp1 hπ (by omega : 1 ≤ 2 * m)
  let x := z.re.natAbs; let y := z.im.natAbs
  have hx0 : 0 < x := Nat.pos_of_ne_zero fun h0 => hnre ((Int.natAbs_eq_zero.mp h0) ▸ dvd_zero _)
  have hy0 : 0 < y := Nat.pos_of_ne_zero fun h0 => hnim ((Int.natAbs_eq_zero.mp h0) ▸ dvd_zero _)
  have hsq : x ^ 2 + y ^ 2 = (p ^ m) ^ 2 := by
    have hcast : ((x ^ 2 + y ^ 2 : ℕ) : ℤ) = (((p ^ m) ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.natAbs_sq, Int.natAbs_sq, hsqZ, ← pow_mul, mul_comm]
    exact_mod_cast hcast
  have hne : x ≠ y := fun heq => by
    rw [heq] at hsq
    obtain ⟨t, ht⟩ : Odd ((p ^ m) ^ 2) := ((Nat.odd_iff.mpr (by omega)).pow).pow
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x, y, hx0, hlt, hsq, fun hd => hnre (Int.ofNat_dvd_left.mpr hd)⟩
  · exact ⟨y, x, hy0, hgt, by linarith, fun hd => hnim (Int.ofNat_dvd_left.mpr hd)⟩

/-- **Part (1b): Exact Split Prime-Power Representation Count (`= k`).** -/
theorem orderedPythagoreanPairs_card_prime_pow_eq {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (k : ℕ) : (orderedPythagoreanPairs (p ^ k)).card = k := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply le_antisymm (orderedPythagoreanPairs_card_prime_pow_le hp hp1 k)
  have hex : ∀ v < k, ∃ pq ∈ orderedPythagoreanPairs (p ^ k), padicValNat p pq.1 = v := by
    intro v hv
    obtain ⟨a, b, ha, hab, hsq, hpa⟩ := exists_coprime_pair_prime_pow hp hp1 (by omega : 1 ≤ k - v)
    refine ⟨(p ^ v * a, p ^ v * b), mem_orderedPythagoreanPairs.mpr
      ⟨Nat.mul_pos (pow_pos hp.pos v) ha, Nat.mul_lt_mul_of_pos_left hab (pow_pos hp.pos v), ?_⟩, ?_⟩
    · calc (p ^ v * a) ^ 2 + (p ^ v * b) ^ 2 = (p ^ v) ^ 2 * (a ^ 2 + b ^ 2) := by ring
        _ = (p ^ v * p ^ (k - v)) ^ 2 := by rw [hsq]; ring
        _ = (p ^ k) ^ 2 := by rw [← pow_add, Nat.add_sub_cancel' hv.le]
    · rw [padicValNat.mul (pow_ne_zero v hp.ne_zero) ha.ne', padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hpa, add_zero]
  let g : ℕ → ℕ × ℕ := fun v => if hv : v < k then Classical.choose (hex v hv) else (0, 0)
  calc k = (Finset.range k).card := (Finset.card_range k).symm
    _ ≤ (orderedPythagoreanPairs (p ^ k)).card :=
      Finset.card_le_card_of_injOn g (fun v hv => by
        have hlt := Finset.mem_range.mp hv; dsimp [g]; rw [dif_pos hlt]
        exact (Classical.choose_spec (hex v hlt)).1)
      (fun v₁ hv₁ v₂ hv₂ heq => by
        have hlt₁ := Finset.mem_range.mp hv₁; have hlt₂ := Finset.mem_range.mp hv₂
        have hv1 : padicValNat p (g v₁).1 = v₁ := by
          dsimp [g]; rw [dif_pos hlt₁]; exact (Classical.choose_spec (hex v₁ hlt₁)).2
        have hv2 : padicValNat p (g v₂).1 = v₂ := by
          dsimp [g]; rw [dif_pos hlt₂]; exact (Classical.choose_spec (hex v₂ hlt₂)).2
        rw [← hv1, ← hv2, heq])

theorem orderedPythagoreanPairs_card_split_prime {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    (orderedPythagoreanPairs p).card = 1 := by
  simpa using orderedPythagoreanPairs_card_prime_pow_eq hp hp1 1

theorem orderedPythagoreanPairs_card_split_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    (orderedPythagoreanPairs (p ^ 2)).card = 2 :=
  orderedPythagoreanPairs_card_prime_pow_eq hp hp1 2

theorem orderedPythagoreanPairs_card_split_prime_cube {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    (orderedPythagoreanPairs (p ^ 3)).card = 3 :=
  orderedPythagoreanPairs_card_prime_pow_eq hp hp1 3

theorem orderedPythagoreanPairs_card_any_prime_pow_le {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (orderedPythagoreanPairs (p ^ k)).card ≤ k := by
  have hmod : (p = 2 ∨ p % 4 = 3) ∨ p % 4 = 1 := by
    rcases hp.eq_two_or_odd with rfl | _
    · exact Or.inl (Or.inl rfl)
    · omega
  rcases hmod with hi | hp1
  · rw [orderedPythagoreanPairs_card_inert_prime_pow hp hi k]; exact Nat.zero_le k
  · exact orderedPythagoreanPairs_card_prime_pow_le hp hp1 k

theorem orderedPythagoreanPairs_card_prime_pow_lt_four {p k : ℕ} (hp : Nat.Prime p)
    (hk : k ≤ 3) : (orderedPythagoreanPairs (p ^ k)).card < 4 :=
  lt_of_le_of_lt (orderedPythagoreanPairs_card_any_prime_pow_le hp k) (by omega)

/-- **Pure Counting Proof of `no_magic_square_prime_power_center` for `k ≤ 3` (`c = 1, p, p², p³`).** -/
theorem no_magic_square_prime_power_center_le_three (p k : ℕ) (hp : Nat.Prime p) (hk : k ≤ 3)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) : S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2 :=
  no_magic_square_of_orderedPythagoreanPairs_card_lt_four
    (orderedPythagoreanPairs_card_prime_pow_lt_four hp hk) S hS

theorem no_magic_square_prime_center_by_counting (p : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) : S.a11 ≠ (p : ℤ) ^ 2 := by
  simpa using no_magic_square_prime_power_center_le_three p 1 hp (by decide) S hS

theorem no_magic_square_prime_sq_center_by_counting (p : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) : S.a11 ≠ ((p ^ 2 : ℕ) : ℤ) ^ 2 :=
  no_magic_square_prime_power_center_le_three p 2 hp (by decide) S hS

theorem no_magic_square_prime_cube_center_by_counting (p : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) : S.a11 ≠ ((p ^ 3 : ℕ) : ℤ) ^ 2 :=
  no_magic_square_prime_power_center_le_three p 3 hp (by decide) S hS

/-! ## Part (2): Split Semiprime Hypotenuses `c = p * q` (`≤ 4` and `= 4`) -/

/-- **Part (2a): Split Semiprime Upper Bound (`≤ 4`).** -/
theorem orderedPythagoreanPairs_card_split_semiprime_le {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    (orderedPythagoreanPairs (p * q)).card ≤ 4 := by
  obtain ⟨a₁, b₁, a₂, b₂, -, -, -, -, -, -, hareas⟩ :=
    semiprime_pythagorean_areas_mem_twoPrimeAreas hp hq hpq hp1 hq1
  refine le_trans (Finset.card_le_card_of_injOn (fun pq : ℕ × ℕ => ((pq.1 * pq.2 : ℕ) : ℤ))
    (fun pq hpq_mem => List.mem_toFinset.mpr
      (hareas pq.1 pq.2 (mem_orderedPythagoreanPairs.mp hpq_mem).1
        (mem_orderedPythagoreanPairs.mp hpq_mem).2.1 (mem_orderedPythagoreanPairs.mp hpq_mem).2.2))
    (fun pq₁ h1 pq₂ h2 heq => ?_))
    (List.toFinset_card_le (twoPrimeAreas a₁ b₁ (p : ℤ) a₂ b₂ (q : ℤ)))
  obtain ⟨hr₁, hrs₁, hsq₁⟩ := mem_orderedPythagoreanPairs.mp h1
  obtain ⟨hr₂, hrs₂, hsq₂⟩ := mem_orderedPythagoreanPairs.mp h2
  have hmul : pq₁.1 * pq₁.2 = pq₂.1 * pq₂.2 := Nat.cast_inj.mp heq
  obtain ⟨hfst, hsnd⟩ := pythagorean_legs_unique_of_prod hsq₁ hsq₂ hr₁ hrs₁ hr₂ hrs₂
    (by calc 2 * pq₁.1 * pq₁.2 = 2 * (pq₁.1 * pq₁.2) := by ring
      _ = 2 * (pq₂.1 * pq₂.2) := by rw [hmul]
      _ = 2 * pq₂.1 * pq₂.2 := by ring)
  exact Prod.ext hfst hsnd

theorem finset_card_split_semiprime_le {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) {F : Finset (ℕ × ℕ)}
    (hF : ∀ pq ∈ F, 0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = (p * q) ^ 2) : F.card ≤ 4 :=
  (card_le_orderedPythagoreanPairs_card hF).trans
    (orderedPythagoreanPairs_card_split_semiprime_le hp hq hpq hp1 hq1)

theorem orderedPythagoreanPairs_card_any_semiprime_le {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) : (orderedPythagoreanPairs (p * q)).card ≤ 4 := by
  by_cases hpq : p = q
  · subst hpq; rw [← sq]
    exact (orderedPythagoreanPairs_card_any_prime_pow_le hp 2).trans (by decide)
  · have hp_c : (p = 2 ∨ p % 4 = 3) ∨ p % 4 = 1 := by
      rcases hp.eq_two_or_odd with rfl | _; exact Or.inl (Or.inl rfl); omega
    have hq_c : (q = 2 ∨ q % 4 = 3) ∨ q % 4 = 1 := by
      rcases hq.eq_two_or_odd with rfl | _; exact Or.inl (Or.inl rfl); omega
    rcases hp_c with hip | hp1
    · rw [orderedPythagoreanPairs_card_inert_mul hp hip q]
      simpa using (orderedPythagoreanPairs_card_any_prime_pow_le hq 1).trans (by decide)
    · rcases hq_c with hiq | hq1
      · rw [mul_comm, orderedPythagoreanPairs_card_inert_mul hq hiq p]
        simpa using (orderedPythagoreanPairs_card_any_prime_pow_le hp 1).trans (by decide)
      · exact orderedPythagoreanPairs_card_split_semiprime_le hp hq hpq hp1 hq1

private theorem not_dvd_min_composed {r m a c : ℕ} {X Y u w : ℤ}
    (hr : Nat.Prime r) (hrc : r ∣ c) (hrm : ¬ r ∣ m) (hra : ¬ r ∣ a)
    (hsq : X.natAbs ^ 2 + Y.natAbs ^ 2 = c ^ 2)
    (hlin : u * Y + w * X = (a : ℤ) * (m : ℤ) ^ 2) : ¬ r ∣ min X.natAbs Y.natAbs := by
  intro hd
  have hsum : (min X.natAbs Y.natAbs) ^ 2 + (max X.natAbs Y.natAbs) ^ 2 = c ^ 2 := by
    rcases le_total X.natAbs Y.natAbs with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hsq
    · rw [min_eq_right h, max_eq_left h]; linarith
  have hc2 : r ^ 2 ∣ (min X.natAbs Y.natAbs) ^ 2 + (max X.natAbs Y.natAbs) ^ 2 :=
    hsum ▸ pow_dvd_pow_of_dvd hrc 2
  have hd2 : r ∣ max X.natAbs Y.natAbs := hr.dvd_of_dvd_pow (dvd_trans
    (dvd_pow_self r (by decide : 2 ≠ 0)) ((Nat.dvd_add_right (pow_dvd_pow_of_dvd hd 2)).mp hc2))
  have hboth : r ∣ X.natAbs ∧ r ∣ Y.natAbs := by
    rcases le_total X.natAbs Y.natAbs with h | h
    · rw [min_eq_left h] at hd; rw [max_eq_right h] at hd2; exact ⟨hd, hd2⟩
    · rw [min_eq_right h] at hd; rw [max_eq_left h] at hd2; exact ⟨hd2, hd⟩
  have hd_prod : (r : ℤ) ∣ ((a * m ^ 2 : ℕ) : ℤ) := by
    push_cast; rw [← hlin]
    exact dvd_add (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hboth.2) _)
      (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hboth.1) _)
  rcases hr.dvd_mul.mp (Int.natCast_dvd_natCast.mp hd_prod) with h1 | h2
  · exact hra h1
  · exact hrm (hr.dvd_of_dvd_pow h2)

/-- **Part (2b): Exact Split Semiprime Representation Count (`= 4`).** -/
theorem orderedPythagoreanPairs_card_split_semiprime_eq {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    (orderedPythagoreanPairs (p * q)).card = 4 := by
  apply le_antisymm (orderedPythagoreanPairs_card_split_semiprime_le hp hq hpq hp1 hq1)
  obtain ⟨⟨a₁, b₁⟩, hmem₁⟩ := Finset.card_pos.mp
    (by rw [orderedPythagoreanPairs_card_split_prime hp hp1]; decide)
  obtain ⟨⟨a₂, b₂⟩, hmem₂⟩ := Finset.card_pos.mp
    (by rw [orderedPythagoreanPairs_card_split_prime hq hq1]; decide)
  obtain ⟨ha₁, hab₁, hsq₁⟩ := mem_orderedPythagoreanPairs.mp hmem₁
  obtain ⟨ha₂, hab₂, hsq₂⟩ := mem_orderedPythagoreanPairs.mp hmem₂
  dsimp only at ha₁ hab₁ hsq₁ ha₂ hab₂ hsq₂
  have hpa₁ : ¬ p ∣ a₁ := fun hd => by
    have := Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.le_of_dvd ha₁ hd) hab₁) (by decide : 2 ≠ 0); omega
  have hqa₂ : ¬ q ∣ a₂ := fun hd => by
    have := Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.le_of_dvd ha₂ hd) hab₂) (by decide : 2 ≠ 0); omega
  have hp_not_q : ¬ p ∣ q := fun hd => hpq ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  have hq_not_p : ¬ q ∣ p := fun hd => hpq.symm ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
  have hsq₁Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast hsq₁
  have hsq₂Z : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = (q : ℤ) ^ 2 := by exact_mod_cast hsq₂
  have ha₁Z : (0 : ℤ) < a₁ := Int.ofNat_pos.mpr ha₁; have hab₁Z : (a₁ : ℤ) < b₁ := Int.ofNat_lt.mpr hab₁
  have ha₂Z : (0 : ℤ) < a₂ := Int.ofNat_pos.mpr ha₂; have hab₂Z : (a₂ : ℤ) < b₂ := Int.ofNat_lt.mpr hab₂
  let pq₁ : ℕ × ℕ := (p * a₂, p * b₂); let pq₂ : ℕ × ℕ := (q * a₁, q * b₁)
  let X₃ : ℤ := (b₁ : ℤ) * b₂ - (a₁ : ℤ) * a₂; let Y₃ : ℤ := (a₁ : ℤ) * b₂ + (b₁ : ℤ) * a₂
  let pq₃ : ℕ × ℕ := (min X₃.natAbs Y₃.natAbs, max X₃.natAbs Y₃.natAbs)
  let X₄ : ℤ := (a₁ : ℤ) * b₂ - (b₁ : ℤ) * a₂; let Y₄ : ℤ := (a₁ : ℤ) * a₂ + (b₁ : ℤ) * b₂
  let pq₄ : ℕ × ℕ := (min X₄.natAbs Y₄.natAbs, max X₄.natAbs Y₄.natAbs)
  have hm₁ : pq₁ ∈ orderedPythagoreanPairs (p * q) := mem_orderedPythagoreanPairs.mpr
    ⟨Nat.mul_pos hp.pos ha₂, Nat.mul_lt_mul_of_pos_left hab₂ hp.pos,
      by calc (p * a₂) ^ 2 + (p * b₂) ^ 2 = p ^ 2 * (a₂ ^ 2 + b₂ ^ 2) := by ring
        _ = (p * q) ^ 2 := by rw [hsq₂]; ring⟩
  have hm₂ : pq₂ ∈ orderedPythagoreanPairs (p * q) := mem_orderedPythagoreanPairs.mpr
    ⟨Nat.mul_pos hq.pos ha₁, Nat.mul_lt_mul_of_pos_left hab₁ hq.pos,
      by calc (q * a₁) ^ 2 + (q * b₁) ^ 2 = q ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by ring
        _ = (p * q) ^ 2 := by rw [hsq₁]; ring⟩
  have hX₃_pos : 0 < X₃ := bd_sub_ac_pos ha₁Z hab₁Z ha₂Z hab₂Z
  have hY₃_pos : 0 < Y₃ := ad_add_bc_pos ha₁Z hab₁Z ha₂Z hab₂Z
  have hsq₃ : X₃.natAbs ^ 2 + Y₃.natAbs ^ 2 = (p * q) ^ 2 := by
    have hZ : ((X₃.natAbs ^ 2 + Y₃.natAbs ^ 2 : ℕ) : ℤ) = (((p * q) ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
      calc X₃ ^ 2 + Y₃ ^ 2 = ((a₁ : ℤ) ^ 2 + b₁ ^ 2) * ((a₂ : ℤ) ^ 2 + b₂ ^ 2) :=
            brahmagupta_fibonacci_sub' a₁ b₁ a₂ b₂
        _ = (((p * q) ^ 2 : ℕ) : ℤ) := by rw [hsq₁Z, hsq₂Z]; push_cast; ring
    exact_mod_cast hZ
  have hX₄_ne : X₄ ≠ 0 := fun h0 => by
    have heq : (a₁ : ℤ) * b₂ = (b₁ : ℤ) * a₂ := by dsimp [X₄] at h0; linarith
    have hId : (p : ℤ) ^ 2 * (a₂ : ℤ) ^ 2 = (q : ℤ) ^ 2 * (a₁ : ℤ) ^ 2 := by
      rw [← hsq₁Z, ← hsq₂Z]
      calc ((a₁ : ℤ) ^ 2 + b₁ ^ 2) * a₂ ^ 2 = (a₁ : ℤ) ^ 2 * a₂ ^ 2 + ((b₁ : ℤ) * a₂) ^ 2 := by ring
        _ = ((a₂ : ℤ) ^ 2 + b₂ ^ 2) * a₁ ^ 2 := by rw [← heq]; ring
    have hIdN : (p * a₂) ^ 2 = (q * a₁) ^ 2 := by
      exact_mod_cast (by push_cast; linarith : (((p * a₂) ^ 2 : ℕ) : ℤ) = (((q * a₁) ^ 2 : ℕ) : ℤ))
    have hmul_eq : p * a₂ = q * a₁ := by
      rcases lt_trichotomy (p * a₂) (q * a₁) with hlt | h | hgt
      · exact absurd hIdN (Nat.pow_lt_pow_left hlt (by decide)).ne
      · exact h
      · exact absurd hIdN (Nat.pow_lt_pow_left hgt (by decide)).ne'
    exact (hp.dvd_mul.mp ⟨a₂, hmul_eq.symm⟩).elim hp_not_q hpa₁
  have hY₄_pos : 0 < Y₄ := ac_add_bd_pos ha₁Z hab₁Z ha₂Z hab₂Z
  have hsq₄ : X₄.natAbs ^ 2 + Y₄.natAbs ^ 2 = (p * q) ^ 2 := by
    have hZ : ((X₄.natAbs ^ 2 + Y₄.natAbs ^ 2 : ℕ) : ℤ) = (((p * q) ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
      calc X₄ ^ 2 + Y₄ ^ 2 = ((a₁ : ℤ) ^ 2 + b₁ ^ 2) * ((a₂ : ℤ) ^ 2 + b₂ ^ 2) := by
            rw [add_comm]; exact brahmagupta_fibonacci_add a₁ b₁ a₂ b₂
        _ = (((p * q) ^ 2 : ℕ) : ℤ) := by rw [hsq₁Z, hsq₂Z]; push_cast; ring
    exact_mod_cast hZ
  have hmem_ord : ∀ {X Y : ℤ}, 0 < X.natAbs → 0 < Y.natAbs → X.natAbs ^ 2 + Y.natAbs ^ 2 = (p * q) ^ 2 →
      (min X.natAbs Y.natAbs, max X.natAbs Y.natAbs) ∈ orderedPythagoreanPairs (p * q) := by
    intro X Y hx hy hsq
    have hne : X.natAbs ≠ Y.natAbs := fun heq => by
      rw [heq] at hsq
      obtain ⟨t, ht⟩ : Odd ((p * q) ^ 2) :=
        ((Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))).pow
      omega
    rw [mem_orderedPythagoreanPairs]
    refine ⟨lt_min hx hy, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with h | h
      · dsimp only; rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · dsimp only; rw [min_eq_right h.le, max_eq_left h.le]; exact h
    · dsimp only; rcases le_total X.natAbs Y.natAbs with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hsq
      · rw [min_eq_right h, max_eq_left h]; linarith
  have hm₃ := hmem_ord (Int.natAbs_pos.mpr hX₃_pos.ne') (Int.natAbs_pos.mpr hY₃_pos.ne') hsq₃
  have hm₄ := hmem_ord (Int.natAbs_pos.mpr hX₄_ne) (Int.natAbs_pos.mpr hY₄_pos.ne') hsq₄
  have hnp₂ : ¬ p ∣ pq₂.1 := fun hd => (hp.dvd_mul.mp hd).elim hp_not_q hpa₁
  have hnp₃ : ¬ p ∣ pq₃.1 := not_dvd_min_composed hp (dvd_mul_right p q) hp_not_q hpa₁ hsq₃
    (u := b₂) (w := -a₂) (by rw [← hsq₂Z]; dsimp [X₃, Y₃]; ring)
  have hnq₃ : ¬ q ∣ pq₃.1 := not_dvd_min_composed hq (dvd_mul_left q p) hq_not_p hqa₂ hsq₃
    (u := b₁) (w := -a₁) (by rw [← hsq₁Z]; dsimp [X₃, Y₃]; ring)
  have hnp₄ : ¬ p ∣ pq₄.1 := not_dvd_min_composed hp (dvd_mul_right p q) hp_not_q hpa₁ hsq₄
    (u := a₂) (w := b₂) (by rw [← hsq₂Z]; dsimp [X₄, Y₄]; ring)
  have hnq₄ : ¬ q ∣ pq₄.1 := not_dvd_min_composed hq (dvd_mul_left q p) hq_not_p hqa₂ hsq₄
    (u := a₁) (w := -b₁) (by rw [← hsq₁Z]; dsimp [X₄, Y₄]; ring)
  have hne₃₄ : pq₃ ≠ pq₄ := fun heq => by
    have min_max_mul : ∀ x y : ℕ, min x y * max x y = x * y := fun x y => by
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    have hprod3 : ((pq₃.1 * pq₃.2 : ℕ) : ℤ) = X₃ * Y₃ := by
      dsimp [pq₃]; rw [min_max_mul, Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_pos hX₃_pos, abs_of_pos hY₃_pos]
    have hprod4 : ((pq₄.1 * pq₄.2 : ℕ) : ℤ) = |Y₄ * X₄| := by
      dsimp [pq₄]; rw [min_max_mul, Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_pos hY₄_pos, abs_mul, abs_of_pos hY₄_pos, mul_comm]
    have hlt_area := abs_composed_area_add_lt_pos_sub ha₁Z hab₁Z ha₂Z hab₂Z
    change |Y₄ * X₄| < X₃ * Y₃ at hlt_area
    rw [← hprod4, ← hprod3, heq] at hlt_area
    exact lt_irrefl _ hlt_area
  have hp₁ : p ∣ pq₁.1 := dvd_mul_right p a₂
  have hq₂ : q ∣ pq₂.1 := dvd_mul_right q a₁
  let L : List (ℕ × ℕ) := [pq₁, pq₂, pq₃, pq₄]
  have hnodup : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨fun h => hnp₂ (h ▸ hp₁), fun h => hnp₃ (h ▸ hp₁), fun h => hnp₄ (h ▸ hp₁)⟩,
      ⟨fun h => hnq₃ (h ▸ hq₂), fun h => hnq₄ (h ▸ hq₂)⟩, hne₃₄⟩
  have hcardL : L.toFinset.card = 4 := List.toFinset_card_of_nodup hnodup
  rw [← hcardL]
  refine Finset.card_le_card fun pq hpq_mem => ?_
  rw [List.mem_toFinset] at hpq_mem
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hpq_mem
  rcases hpq_mem with rfl | rfl | rfl | rfl <;> assumption

end MagicSquared.Gaussian.RepresentationCountFormula
