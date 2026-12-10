import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Gaussian.ThreePrimeAreaStructure
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Gaussian.RepresentationCountFormula
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Three-Prime Representation Catalog (`card = 13`) and Magic GCD Stratification (`c = p * q * r`)

For pairwise distinct split primes `p, q, r` (`p % 4 = 1`, `q % 4 = 1`, `r % 4 = 1`), let
`c = p * q * r`. Combining `ThreePrimeAreaStructure`, `TwoPrimeGeneralStructure`, and
`RepresentationCountFormula`, this module establishes:

1. **Exact 7-Stratum Decomposition & `13`-Triangle Catalog**
   (`orderedPythagoreanPairs_card_three_split_primes`,
   `primitiveOrderedPythagoreanPairs_three_primes_eq_trilinear`):
   Every `(A, B) ∈ orderedPythagoreanPairs (p * q * r)` has proper divisor `g = Nat.gcd A B` in the
   `7`-element `Nodup` list `[1, p, q, r, p * q, p * r, q * r]`, with exact stratum sizes
   `4 + 2 + 2 + 2 + 1 + 1 + 1 = 13`. In particular, the `4` trilinear Brahmagupta–Fibonacci
   compositions `(P₁, Q₁) .. (P₄, Q₄)` of `ThreePrimeAreaStructure` have pairwise distinct areas and
   exhaust **all** completely primitive ordered Pythagorean pairs of `p * q * r`.
2. **Rigid 4-Triangle GCD Stratification on Primitive Magic Squares**
   (`primitive_three_prime_magic_triangles_stratification`):
   On any primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
   `IsMagicSquareOfSquares R.toSquare`) with `R.r11 = p * q * r`, the `4` magic triangles
   `(p₁, q₁) .. (p₄, q₄)` (`p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, `p₄ * q₄ = |p₁ * q₁ - p₂ * q₂|`) have
   leg-GCDs `G = [g₁, g₂, g₃, g₄]` satisfying:
   - Each `gᵢ` is a proper divisor of `p * q * r` (`gᵢ ∈ [1, p, q, r, p * q, p * r, q * r]`);
   - `G.Pairwise Nat.Coprime` and `g₁ * g₂ * g₃ * g₄ ∣ p * q * r`;
   - **At most `1`** magic triangle is a two-prime multiple (`gᵢ ∈ [p * q, p * r, q * r]`);
   - `1 + count(two-prime) ≤ count(gcd = 1)`, so if `1` two-prime multiple occurs then
     **at least `2`** magic triangles are completely primitive (`gcd = 1`).
-/

namespace MagicSquared.Gaussian.ThreePrimeMagicStratification

open MagicSquared.Gaussian.ThreePrimeAreaStructure
open MagicSquared.Gaussian.TwoPrimeGeneralStructure
open MagicSquared.Gaussian.RepresentationCountFormula

/-! ## Section 1: GCD Strata of `orderedPythagoreanPairs` and Proper Divisors of `p * q * r` -/

/-- Completely primitive ordered positive Pythagorean pairs `0 < A < B`, `A² + B² = m²`,
`Nat.Coprime A B`. -/
def primitiveOrderedPythagoreanPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (orderedPythagoreanPairs m).filter fun pq => Nat.Coprime pq.1 pq.2

/-- Stratum of `orderedPythagoreanPairs c` with fixed leg GCD `Nat.gcd A B = g`. -/
def gcdStratumPairs (c g : ℕ) : Finset (ℕ × ℕ) :=
  (orderedPythagoreanPairs c).filter fun pq => Nat.gcd pq.1 pq.2 = g

/-- Ordered unsigned coordinate pair `(min |X| |Y|, max |X| |Y|)` of `(X, Y) : ℤ × ℤ`. -/
def ordPairZ (X Y : ℤ) : ℕ × ℕ :=
  (min X.natAbs Y.natAbs, max X.natAbs Y.natAbs)

@[simp]
theorem mem_primitiveOrderedPythagoreanPairs {m : ℕ} {pq : ℕ × ℕ} :
    pq ∈ primitiveOrderedPythagoreanPairs m ↔
      0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = m ^ 2 ∧ Nat.Coprime pq.1 pq.2 := by
  simp [primitiveOrderedPythagoreanPairs, mem_orderedPythagoreanPairs, and_assoc]

@[simp]
theorem mem_gcdStratumPairs {c g : ℕ} {pq : ℕ × ℕ} :
    pq ∈ gcdStratumPairs c g ↔
      0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2 ∧ Nat.gcd pq.1 pq.2 = g := by
  simp [gcdStratumPairs, mem_orderedPythagoreanPairs, and_assoc]

/-- For any `(A, B) ∈ orderedPythagoreanPairs c`, `g = Nat.gcd A B` is a positive proper divisor
of `c` (`0 < g`, `g ∣ c`, `g < c`). -/
theorem gcd_dvd_and_lt_of_mem_orderedPythagoreanPairs {c : ℕ} {pq : ℕ × ℕ}
    (h : pq ∈ orderedPythagoreanPairs c) :
    0 < Nat.gcd pq.1 pq.2 ∧ Nat.gcd pq.1 pq.2 ∣ c ∧ Nat.gcd pq.1 pq.2 < c := by
  obtain ⟨hA, hAB, hsq⟩ := mem_orderedPythagoreanPairs.mp h
  have hg_pos : 0 < Nat.gcd pq.1 pq.2 := Nat.gcd_pos_of_pos_left pq.2 hA
  have hg_sq : (Nat.gcd pq.1 pq.2) ^ 2 ∣ c ^ 2 := by
    rw [← hsq]
    exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
  have hg_dvd : Nat.gcd pq.1 pq.2 ∣ c := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg_sq
  have hg_le : Nat.gcd pq.1 pq.2 ≤ pq.1 := Nat.le_of_dvd hA (Nat.gcd_dvd_left _ _)
  have hB_lt : pq.2 < c := by
    by_contra hge; push_neg at hge
    have := Nat.pow_le_pow_left hge 2; have := pow_pos hA 2; omega
  exact ⟨hg_pos, hg_dvd, lt_trans (lt_of_le_of_lt hg_le hAB) hB_lt⟩

/-- Scaling bijection: for `0 < g`, the `g`-stratum of `g * m` has the exact same cardinality as
`primitiveOrderedPythagoreanPairs m`. -/
theorem gcdStratumPairs_card_eq_primitive {g m : ℕ} (hg : 0 < g) :
    (gcdStratumPairs (g * m) g).card = (primitiveOrderedPythagoreanPairs m).card := by
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun pq : ℕ × ℕ => (pq.1 / g, pq.2 / g))
      (fun pq hpq => ?_) (fun pq₁ h1 pq₂ h2 heq => ?_)
    · rcases pq with ⟨A, B⟩
      dsimp only at hpq ⊢
      obtain ⟨hA, hAB, hsq, hgcd⟩ := mem_gcdStratumPairs.mp hpq
      dsimp only at hA hAB hsq hgcd
      have hdA : g ∣ A := hgcd ▸ Nat.gcd_dvd_left A B
      have hdB : g ∣ B := hgcd ▸ Nat.gcd_dvd_right A B
      obtain ⟨a, rfl⟩ := hdA
      obtain ⟨b, rfl⟩ := hdB
      rw [Nat.mul_div_cancel_left a hg, Nat.mul_div_cancel_left b hg,
        mem_primitiveOrderedPythagoreanPairs]
      have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hA
      have hab : a < b := (mul_lt_mul_left hg).mp hAB
      have hsqm : a ^ 2 + b ^ 2 = m ^ 2 := Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
        (by calc g ^ 2 * (a ^ 2 + b ^ 2) = (g * a) ^ 2 + (g * b) ^ 2 := by ring
          _ = (g * m) ^ 2 := hsq
          _ = g ^ 2 * m ^ 2 := by ring)
      have hcop : Nat.Coprime a b := by
        rw [Nat.Coprime]
        apply Nat.eq_of_mul_eq_mul_left hg
        rw [← Nat.gcd_mul_left, hgcd, mul_one]
      exact ⟨ha, hab, hsqm, hcop⟩
    · rcases pq₁ with ⟨A₁, B₁⟩
      rcases pq₂ with ⟨A₂, B₂⟩
      dsimp only at h1 h2 heq ⊢
      have g1 := (mem_gcdStratumPairs.mp h1).2.2.2
      have g2 := (mem_gcdStratumPairs.mp h2).2.2.2
      have hdA₁ : g ∣ A₁ := g1 ▸ Nat.gcd_dvd_left A₁ B₁
      have hdB₁ : g ∣ B₁ := g1 ▸ Nat.gcd_dvd_right A₁ B₁
      have hdA₂ : g ∣ A₂ := g2 ▸ Nat.gcd_dvd_left A₂ B₂
      have hdB₂ : g ∣ B₂ := g2 ▸ Nat.gcd_dvd_right A₂ B₂
      obtain ⟨a₁, rfl⟩ := hdA₁
      obtain ⟨b₁, rfl⟩ := hdB₁
      obtain ⟨a₂, rfl⟩ := hdA₂
      obtain ⟨b₂, rfl⟩ := hdB₂
      simp only [Prod.mk.injEq, Nat.mul_div_cancel_left _ hg] at heq
      rw [heq.1, heq.2]
  · refine Finset.card_le_card_of_injOn (fun pq => (g * pq.1, g * pq.2)) (fun pq hpq => ?_)
      (fun pq₁ _ pq₂ _ heq => Prod.ext (Nat.eq_of_mul_eq_mul_left hg (Prod.mk.inj heq).1)
        (Nat.eq_of_mul_eq_mul_left hg (Prod.mk.inj heq).2))
    obtain ⟨ha, hab, hsq, hcop⟩ := mem_primitiveOrderedPythagoreanPairs.mp hpq
    rw [mem_gcdStratumPairs]
    refine ⟨Nat.mul_pos hg ha, Nat.mul_lt_mul_of_pos_left hab hg, ?_, ?_⟩
    · calc (g * pq.1) ^ 2 + (g * pq.2) ^ 2 = g ^ 2 * (pq.1 ^ 2 + pq.2 ^ 2) := by ring
        _ = g ^ 2 * m ^ 2 := by rw [hsq]
        _ = (g * m) ^ 2 := by ring
    · rw [Nat.gcd_mul_left, hcop, mul_one]

/-- Every divisor of `p * q` for primes `p, q` lies in `{1, p, q, p * q}`. -/
private theorem dvd_two_primes_cases {d p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : d ∣ p * q) : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  rcases hq.eq_one_or_self_of_dvd (Nat.gcd d q) (Nat.gcd_dvd_right d q) with h1 | hq'
  · have hcop : Nat.Coprime d q := h1
    rcases hp.eq_one_or_self_of_dvd d (hcop.dvd_of_dvd_mul_right hd) with hd1 | hdp
    · exact Or.inl hd1
    · exact Or.inr (Or.inl hdp)
  · obtain ⟨k, rfl⟩ : q ∣ d := hq' ▸ Nat.gcd_dvd_left d q
    have hkp : k ∣ p := (mul_dvd_mul_iff_left hq.ne_zero).mp (by rw [mul_comm p q] at hd; exact hd)
    rcases hp.eq_one_or_self_of_dvd k hkp with hk1 | hkp'
    · rw [hk1, mul_one]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hkp', mul_comm]; exact Or.inr (Or.inr (Or.inr rfl))

/-- Proper divisors of `p * q * r` (`d ∣ p * q * r`, `d < p * q * r`) lie in
`[1, p, q, r, p * q, p * r, q * r]`, and for pairwise distinct primes `p, q, r` those `7` values
are pairwise distinct (`Nodup`). -/
theorem three_prime_proper_divisors_spec {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    [1, p, q, r, p * q, p * r, q * r].Nodup ∧
      ∀ d : ℕ, d ∣ p * q * r → d < p * q * r →
        d ∈ [1, p, q, r, p * q, p * r, q * r] := by
  have ne_mul : ∀ {x y z : ℕ}, Nat.Prime x → Nat.Prime y → Nat.Prime z → x ≠ y * z := by
    intro x y z hx hy hz heq
    rcases hx.eq_one_or_self_of_dvd y ⟨z, heq⟩ with hy1 | hyx
    · exact hy.ne_one hy1
    · subst hyx
      have : z = 1 := Nat.eq_of_mul_eq_mul_left hx.pos (by linarith : y * z = y * 1)
      exact hz.ne_one this
  have gt1 : ∀ {x y : ℕ}, Nat.Prime x → Nat.Prime y → 1 ≠ x * y := by
    intro x y hx hy; have := hx.two_le; have := hy.two_le; intro h; nlinarith
  refine ⟨?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    refine ⟨⟨hp.ne_one.symm, hq.ne_one.symm, hr.ne_one.symm, gt1 hp hq, gt1 hp hr, gt1 hq hr⟩,
      ⟨hpq, hpr, ne_mul hp hp hq, ne_mul hp hp hr, ne_mul hp hq hr⟩,
      ⟨hqr, ne_mul hq hp hq, ne_mul hq hp hr, ne_mul hq hq hr⟩,
      ⟨ne_mul hr hp hq, ne_mul hr hp hr, ne_mul hr hq hr⟩,
      ⟨fun h => hqr (mul_left_cancel₀ hp.ne_zero h),
        fun h => hpr (mul_right_cancel₀ hq.ne_zero (by linarith))⟩,
      fun h => hpq (mul_right_cancel₀ hr.ne_zero h)⟩
  · intro d hd hlt
    rcases hr.eq_one_or_self_of_dvd (Nat.gcd d r) (Nat.gcd_dvd_right d r) with h1 | hr'
    · have hcop : Nat.Coprime d r := h1
      rcases dvd_two_primes_cases hp hq (hcop.dvd_of_dvd_mul_right hd) with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨k, hd_eq⟩ : r ∣ d := hr' ▸ Nat.gcd_dvd_left d r
      have hk : k ∣ p * q := (mul_dvd_mul_iff_right hr.ne_zero).mp
        (by rw [mul_comm r k] at hd_eq; rwa [← hd_eq])
      rcases dvd_two_primes_cases hp hq hk with rfl | rfl | rfl | rfl
      · rw [mul_one] at hd_eq; subst hd_eq; simp
      · rw [mul_comm] at hd_eq; subst hd_eq; simp
      · rw [mul_comm] at hd_eq; subst hd_eq; simp
      · exfalso; rw [mul_comm] at hd_eq; omega

/-! ## Section 2: Exact Primitive Counts (`1`, `2`, `4`) and Total Count `13` -/

/-- For a split prime `p ≡ 1 (mod 4)`, `primitiveOrderedPythagoreanPairs p` equals
`orderedPythagoreanPairs p` and has cardinality `1`. -/
theorem primitiveOrderedPythagoreanPairs_card_prime {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    primitiveOrderedPythagoreanPairs p = orderedPythagoreanPairs p ∧
      (primitiveOrderedPythagoreanPairs p).card = 1 := by
  have heq : primitiveOrderedPythagoreanPairs p = orderedPythagoreanPairs p := by
    ext pq
    simp only [primitiveOrderedPythagoreanPairs, Finset.mem_filter, and_iff_left_iff_imp]
    intro hmem
    obtain ⟨_, hgdvd, hglt⟩ := gcd_dvd_and_lt_of_mem_orderedPythagoreanPairs hmem
    exact (hp.eq_one_or_self_of_dvd _ hgdvd).resolve_right hglt.ne
  exact ⟨heq, heq.symm ▸ orderedPythagoreanPairs_card_split_prime hp hp4⟩

/-- For distinct split primes `p ≠ q`, `(primitiveOrderedPythagoreanPairs (p * q)).card = 2`. -/
theorem primitiveOrderedPythagoreanPairs_card_semiprime {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) :
    (primitiveOrderedPythagoreanPairs (p * q)).card = 2 := by
  obtain ⟨X₁, Y₁, X₂, Y₂, h1, h2, hne, hiff⟩ :=
    exists_two_completely_primitive_pairs hp hq hpq hp4 hq4 (le_refl 1) (le_refl 1)
  simp only [pow_one] at h1 h2 hiff
  have heq : primitiveOrderedPythagoreanPairs (p * q) = {(X₁, Y₁), (X₂, Y₂)} := by
    ext ⟨A, B⟩
    simp only [mem_primitiveOrderedPythagoreanPairs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, hAB, hpy, hcop⟩
      exact (hiff A B hA hAB hpy).mp hcop
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact h1
      · exact h2
  rw [heq, Finset.card_pair hne]

private theorem ordPairZ_symm_props (X Y : ℤ) :
    ordPairZ (-X) Y = ordPairZ X Y ∧
    ordPairZ X (-Y) = ordPairZ X Y ∧
    ordPairZ Y X = ordPairZ X Y ∧
    (ordPairZ X Y).1 * (ordPairZ X Y).2 = (X * Y).natAbs := by
  refine ⟨by simp [ordPairZ], by simp [ordPairZ], by simp [ordPairZ, min_comm, max_comm], ?_⟩
  dsimp [ordPairZ]
  rw [Int.natAbs_mul]
  rcases le_total X.natAbs Y.natAbs with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h, mul_comm]

private theorem ordPairZ_bf_of_ordPairZ_eq {U V U₀ V₀ c d : ℤ}
    (heq : ordPairZ U V = ordPairZ U₀ V₀) :
    let E₁ := ordPairZ (U₀ * c - V₀ * d) (U₀ * d + V₀ * c)
    let E₂ := ordPairZ (U₀ * c + V₀ * d) (U₀ * d - V₀ * c)
    (ordPairZ (U * c - V * d) (U * d + V * c) = E₁ ∨
      ordPairZ (U * c - V * d) (U * d + V * c) = E₂) ∧
    (ordPairZ (U * c + V * d) (U * d - V * c) = E₁ ∨
      ordPairZ (U * c + V * d) (U * d - V * c) = E₂) := by
  obtain ⟨hmin, hmax⟩ := Prod.mk.inj heq
  have habs_cases : (U.natAbs = U₀.natAbs ∧ V.natAbs = V₀.natAbs) ∨
      (U.natAbs = V₀.natAbs ∧ V.natAbs = U₀.natAbs) := by
    rcases le_total U.natAbs V.natAbs with h1 | h1 <;>
    rcases le_total U₀.natAbs V₀.natAbs with h2 | h2
    · rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hmin
      rw [Nat.max_eq_right h1, Nat.max_eq_right h2] at hmax
      exact Or.inl ⟨hmin, hmax⟩
    · rw [Nat.min_eq_left h1, Nat.min_eq_right h2] at hmin
      rw [Nat.max_eq_right h1, Nat.max_eq_left h2] at hmax
      exact Or.inr ⟨hmin, hmax⟩
    · rw [Nat.min_eq_right h1, Nat.min_eq_left h2] at hmin
      rw [Nat.max_eq_left h1, Nat.max_eq_right h2] at hmax
      exact Or.inr ⟨hmax, hmin⟩
    · rw [Nat.min_eq_right h1, Nat.min_eq_right h2] at hmin
      rw [Nat.max_eq_left h1, Nat.max_eq_left h2] at hmax
      exact Or.inl ⟨hmax, hmin⟩
  have sign_eq : ∀ {x y : ℤ}, x.natAbs = y.natAbs → x = y ∨ x = -y :=
    fun h => Int.natAbs_eq_natAbs_iff.mp h
  have eq_ord : ∀ {x₁ y₁ x₂ y₂ : ℤ},
      ((x₁ = x₂ ∨ x₁ = -x₂) ∧ (y₁ = y₂ ∨ y₁ = -y₂)) ∨
      ((x₁ = y₂ ∨ x₁ = -y₂) ∧ (y₁ = x₂ ∨ y₁ = -x₂)) →
      ordPairZ x₁ y₁ = ordPairZ x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ h
    rcases h with ⟨hx | hx, hy | hy⟩ | ⟨hx | hx, hy | hy⟩ <;>
      simp [ordPairZ, hx, hy, min_comm, max_comm]
  intro E₁ E₂
  rcases habs_cases with ⟨hU, hV⟩ | ⟨hU, hV⟩
  · rcases sign_eq hU with hU' | hU' <;> rcases sign_eq hV with hV' | hV'
    · exact ⟨Or.inl (eq_ord (Or.inl ⟨Or.inl (by rw [hU', hV']), Or.inl (by rw [hU', hV'])⟩)),
        Or.inr (eq_ord (Or.inl ⟨Or.inl (by rw [hU', hV']), Or.inl (by rw [hU', hV'])⟩))⟩
    · exact ⟨Or.inr (eq_ord (Or.inl ⟨Or.inl (by rw [hU', hV']; ring), Or.inl (by rw [hU', hV']; ring)⟩)),
        Or.inl (eq_ord (Or.inl ⟨Or.inl (by rw [hU', hV']; ring), Or.inl (by rw [hU', hV']; ring)⟩))⟩
    · exact ⟨Or.inr (eq_ord (Or.inl ⟨Or.inr (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩)),
        Or.inl (eq_ord (Or.inl ⟨Or.inr (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩))⟩
    · exact ⟨Or.inl (eq_ord (Or.inl ⟨Or.inr (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩)),
        Or.inr (eq_ord (Or.inl ⟨Or.inr (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩))⟩
  · rcases sign_eq hU with hU' | hU' <;> rcases sign_eq hV with hV' | hV'
    · exact ⟨Or.inr (eq_ord (Or.inr ⟨Or.inr (by rw [hU', hV']; ring), Or.inl (by rw [hU', hV']; ring)⟩)),
        Or.inl (eq_ord (Or.inr ⟨Or.inl (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩))⟩
    · exact ⟨Or.inl (eq_ord (Or.inr ⟨Or.inl (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩)),
        Or.inr (eq_ord (Or.inr ⟨Or.inr (by rw [hU', hV']; ring), Or.inl (by rw [hU', hV']; ring)⟩))⟩
    · exact ⟨Or.inl (eq_ord (Or.inr ⟨Or.inr (by rw [hU', hV']; ring), Or.inl (by rw [hU', hV']; ring)⟩)),
        Or.inr (eq_ord (Or.inr ⟨Or.inl (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩))⟩
    · exact ⟨Or.inr (eq_ord (Or.inr ⟨Or.inl (by rw [hU', hV']; ring), Or.inr (by rw [hU', hV']; ring)⟩)),
        Or.inl (eq_ord (Or.inr ⟨Or.inr (by rw [hU', hV']; ring), Or.inl (by rw [hU', hV']; ring)⟩))⟩

/-- Elementary Brahmagupta–Fibonacci prime-factor peeling: every completely primitive pair
`A² + B² = (m * r)²` (`r` odd prime, `a² + b² = r²`, `0 < a < b`) factors as one of the two BF
compositions with `(a, b)` of a primitive integer pair `U² + V² = m²`. -/
private theorem bf_peel_prime {m r a b A B : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (ha : 0 < a) (hab : a < b) (hr_sq : a ^ 2 + b ^ 2 = r ^ 2)
    (hAB_sq : A ^ 2 + B ^ 2 = (m * r) ^ 2) (hcop : Nat.Coprime A B) :
    ∃ U V : ℤ, U ^ 2 + V ^ 2 = (m : ℤ) ^ 2 ∧ Nat.gcd U.natAbs V.natAbs = 1 ∧
      (ordPairZ (A : ℤ) (B : ℤ) = ordPairZ (U * (a : ℤ) - V * (b : ℤ)) (U * (b : ℤ) + V * (a : ℤ)) ∨
        ordPairZ (A : ℤ) (B : ℤ) = ordPairZ (U * (a : ℤ) + V * (b : ℤ)) (U * (b : ℤ) - V * (a : ℤ))) := by
  have hr_not_2 : ¬ r ∣ 2 := fun h2 => (Nat.prime_two.eq_one_or_self_of_dvd r h2).elim hr.ne_one hr2
  have hr_not_a : ¬ r ∣ a := fun hd => by
    have := Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.le_of_dvd ha hd) hab) (by decide : 2 ≠ 0); omega
  have hr_not_B : ¬ r ∣ B := fun hd => by
    have hsum : r ^ 2 ∣ A ^ 2 + B ^ 2 := hAB_sq ▸ pow_dvd_pow_of_dvd (dvd_mul_left r m) 2
    have hrA : r ∣ A := hr.dvd_of_dvd_pow
      ((dvd_pow_self r (by decide : 2 ≠ 0)).trans ((Nat.dvd_add_left (pow_dvd_pow_of_dvd hd 2)).mp hsum))
    exact hr.not_dvd_one (hcop ▸ Nat.dvd_gcd hrA hd)
  let X₁ : ℤ := (A : ℤ) * a + (B : ℤ) * b
  let Y₁ : ℤ := (B : ℤ) * a - (A : ℤ) * b
  let X₂ : ℤ := (A : ℤ) * a - (B : ℤ) * b
  let Y₂ : ℤ := (B : ℤ) * a + (A : ℤ) * b
  have hr_sqZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (r : ℤ) ^ 2 := by exact_mod_cast hr_sq
  have hAB_sqZ : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = (m : ℤ) ^ 2 * (r : ℤ) ^ 2 := by
    have hZ : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = ((m * r : ℕ) : ℤ) ^ 2 := by exact_mod_cast hAB_sq
    rw [hZ]; push_cast; ring
  have hYprod : Y₁ * Y₂ = (r : ℤ) ^ 2 * ((B : ℤ) ^ 2 - (m : ℤ) ^ 2 * (b : ℤ) ^ 2) := by
    have hb2 : (a : ℤ) ^ 2 = (r : ℤ) ^ 2 - (b : ℤ) ^ 2 := by linarith
    calc Y₁ * Y₂ = (B : ℤ) ^ 2 * (a : ℤ) ^ 2 - (A : ℤ) ^ 2 * (b : ℤ) ^ 2 := by dsimp [Y₁, Y₂]; ring
      _ = (B : ℤ) ^ 2 * ((r : ℤ) ^ 2 - (b : ℤ) ^ 2) - (A : ℤ) ^ 2 * (b : ℤ) ^ 2 := by rw [hb2]
      _ = (B : ℤ) ^ 2 * (r : ℤ) ^ 2 - ((A : ℤ) ^ 2 + (B : ℤ) ^ 2) * (b : ℤ) ^ 2 := by ring
      _ = (r : ℤ) ^ 2 * ((B : ℤ) ^ 2 - (m : ℤ) ^ 2 * (b : ℤ) ^ 2) := by rw [hAB_sqZ]; ring
  have hnot_both : ¬ ((r : ℤ) ∣ Y₁ ∧ (r : ℤ) ∣ Y₂) := by
    rintro ⟨d1, d2⟩
    have hsum : (r : ℤ) ∣ ((2 * (B * a) : ℕ) : ℤ) := by
      have heq : ((2 * (B * a) : ℕ) : ℤ) = Y₁ + Y₂ := by dsimp [Y₁, Y₂]; push_cast; ring
      rw [heq]; exact dvd_add d1 d2
    have hnat : r ∣ 2 * (B * a) := Int.ofNat_dvd.mp hsum
    exact (hr.dvd_mul.mp ((hr.dvd_mul.mp hnat).resolve_left hr_not_2)).elim hr_not_B hr_not_a
  have hr2_Y : (r : ℤ) ^ 2 ∣ Y₁ ∨ (r : ℤ) ^ 2 ∣ Y₂ := by
    have hprodN : r ^ 2 ∣ Y₁.natAbs * Y₂.natAbs := by
      rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left, Nat.cast_pow]
      exact ⟨_, hYprod⟩
    by_cases hd1 : (r : ℤ) ∣ Y₁
    · left
      have hnd2 : ¬ r ∣ Y₂.natAbs := fun h => hnot_both ⟨hd1, Int.ofNat_dvd_left.mpr h⟩
      have hc2 : Nat.Coprime (r ^ 2) Y₂.natAbs := (hr.coprime_iff_not_dvd.mpr hnd2).pow_left 2
      have hdY1 : r ^ 2 ∣ Y₁.natAbs := hc2.dvd_of_dvd_mul_right hprodN
      simpa [Nat.cast_pow] using Int.ofNat_dvd_left.mpr hdY1
    · right
      have hnd1 : ¬ r ∣ Y₁.natAbs := fun h => hd1 (Int.ofNat_dvd_left.mpr h)
      have hc1 : Nat.Coprime (r ^ 2) Y₁.natAbs := (hr.coprime_iff_not_dvd.mpr hnd1).pow_left 2
      have hdY2 : r ^ 2 ∣ Y₂.natAbs := hc1.dvd_of_dvd_mul_left hprodN
      simpa [Nat.cast_pow] using Int.ofNat_dvd_left.mpr hdY2
  have extract_UV : ∀ {X Y : ℤ}, X ^ 2 + Y ^ 2 = (m : ℤ) ^ 2 * (r : ℤ) ^ 4 → (r : ℤ) ^ 2 ∣ Y →
      ∃ U V : ℤ, X = (r : ℤ) ^ 2 * U ∧ Y = (r : ℤ) ^ 2 * V ∧ U ^ 2 + V ^ 2 = (m : ℤ) ^ 2 := by
    intro X Y hXY ⟨V, hY⟩
    have hX2_dvd : ((r ^ 2) ^ 2 : ℕ) ∣ X.natAbs ^ 2 := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq]
      refine ⟨(m : ℤ) ^ 2 - V ^ 2, ?_⟩
      rw [hY] at hXY
      linear_combination hXY
    have hr2_X : (r : ℤ) ^ 2 ∣ X := by
      have hN : r ^ 2 ∣ X.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hX2_dvd
      simpa [Nat.cast_pow] using Int.ofNat_dvd_left.mpr hN
    obtain ⟨U, hX⟩ := hr2_X
    refine ⟨U, V, hX, hY, ?_⟩
    have hr4_ne : ((r : ℤ) ^ 4) ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr hr.ne_zero)
    apply mul_left_cancel₀ hr4_ne
    rw [hX, hY] at hXY
    linear_combination hXY
  have hr2_ne : ((r : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr.ne_zero)
  have gcd_one_of_lin : ∀ {U V : ℤ},
      (∀ d : ℕ, (d : ℤ) ∣ U → (d : ℤ) ∣ V → (d : ℤ) ∣ (A : ℤ) ∧ (d : ℤ) ∣ (B : ℤ)) →
      Nat.gcd U.natAbs V.natAbs = 1 := by
    intro U V hlin
    set g := Nat.gcd U.natAbs V.natAbs
    have hgU : (g : ℤ) ∣ U := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hgV : (g : ℤ) ∣ V := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    obtain ⟨hgA, hgB⟩ := hlin g hgU hgV
    exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp hgA) (Int.ofNat_dvd.mp hgB))
  rcases hr2_Y with hdY1 | hdY2
  · have hXY1 : X₁ ^ 2 + Y₁ ^ 2 = (m : ℤ) ^ 2 * (r : ℤ) ^ 4 := by
      calc X₁ ^ 2 + Y₁ ^ 2 = ((A : ℤ) ^ 2 + (B : ℤ) ^ 2) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by
            dsimp [X₁, Y₁]; ring
        _ = (m : ℤ) ^ 2 * (r : ℤ) ^ 4 := by rw [hAB_sqZ, hr_sqZ]; ring
    obtain ⟨U, V, hX1, hY1, hUV_sq⟩ := extract_UV hXY1 hdY1
    have hA_eq : (A : ℤ) = U * (a : ℤ) - V * (b : ℤ) := mul_left_cancel₀ hr2_ne (by
      calc (r : ℤ) ^ 2 * (A : ℤ) = (A : ℤ) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by rw [hr_sqZ]; ring
        _ = X₁ * (a : ℤ) - Y₁ * (b : ℤ) := by dsimp [X₁, Y₁]; ring
        _ = (r : ℤ) ^ 2 * (U * (a : ℤ) - V * (b : ℤ)) := by rw [hX1, hY1]; ring)
    have hB_eq : (B : ℤ) = U * (b : ℤ) + V * (a : ℤ) := mul_left_cancel₀ hr2_ne (by
      calc (r : ℤ) ^ 2 * (B : ℤ) = (B : ℤ) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by rw [hr_sqZ]; ring
        _ = X₁ * (b : ℤ) + Y₁ * (a : ℤ) := by dsimp [X₁, Y₁]; ring
        _ = (r : ℤ) ^ 2 * (U * (b : ℤ) + V * (a : ℤ)) := by rw [hX1, hY1]; ring)
    refine ⟨U, V, hUV_sq, gcd_one_of_lin (fun d hdU hdV => ⟨hA_eq ▸ dvd_sub (dvd_mul_of_dvd_left hdU _)
      (dvd_mul_of_dvd_left hdV _), hB_eq ▸ dvd_add (dvd_mul_of_dvd_left hdU _)
      (dvd_mul_of_dvd_left hdV _)⟩), Or.inl (by rw [hA_eq, hB_eq])⟩
  · have hXY2 : X₂ ^ 2 + Y₂ ^ 2 = (m : ℤ) ^ 2 * (r : ℤ) ^ 4 := by
      calc X₂ ^ 2 + Y₂ ^ 2 = ((A : ℤ) ^ 2 + (B : ℤ) ^ 2) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by
            dsimp [X₂, Y₂]; ring
        _ = (m : ℤ) ^ 2 * (r : ℤ) ^ 4 := by rw [hAB_sqZ, hr_sqZ]; ring
    obtain ⟨U, V, hX2, hY2, hUV_sq⟩ := extract_UV hXY2 hdY2
    have hA_eq : (A : ℤ) = U * (a : ℤ) + V * (b : ℤ) := mul_left_cancel₀ hr2_ne (by
      calc (r : ℤ) ^ 2 * (A : ℤ) = (A : ℤ) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by rw [hr_sqZ]; ring
        _ = X₂ * (a : ℤ) + Y₂ * (b : ℤ) := by dsimp [X₂, Y₂]; ring
        _ = (r : ℤ) ^ 2 * (U * (a : ℤ) + V * (b : ℤ)) := by rw [hX2, hY2]; ring)
    have hB_eq : (B : ℤ) = -(U * (b : ℤ) - V * (a : ℤ)) := mul_left_cancel₀ hr2_ne (by
      calc (r : ℤ) ^ 2 * (B : ℤ) = (B : ℤ) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by rw [hr_sqZ]; ring
        _ = Y₂ * (a : ℤ) - X₂ * (b : ℤ) := by dsimp [X₂, Y₂]; ring
        _ = (r : ℤ) ^ 2 * (-(U * (b : ℤ) - V * (a : ℤ))) := by rw [hX2, hY2]; ring)
    refine ⟨U, V, hUV_sq, gcd_one_of_lin (fun d hdU hdV => ⟨hA_eq ▸ dvd_add (dvd_mul_of_dvd_left hdU _)
      (dvd_mul_of_dvd_left hdV _), hB_eq ▸ dvd_neg.mpr (dvd_sub (dvd_mul_of_dvd_left hdU _)
      (dvd_mul_of_dvd_left hdV _))⟩), Or.inr ?_⟩
    rw [hA_eq, hB_eq, (ordPairZ_symm_props _ _).2.1]

private theorem ordPairZ_mem_primitive_of_coprime {c : ℕ} (hc1 : 1 < c) (hcodd : c % 2 = 1)
    {X Y : ℤ} (hsq : X ^ 2 + Y ^ 2 = (c : ℤ) ^ 2) (hcop : Nat.gcd X.natAbs Y.natAbs = 1) :
    X ≠ 0 ∧ Y ≠ 0 ∧ X ^ 2 ≠ Y ^ 2 ∧ ordPairZ X Y ∈ primitiveOrderedPythagoreanPairs c := by
  have hsqN : X.natAbs ^ 2 + Y.natAbs ^ 2 = c ^ 2 := by
    have hZ : ((X.natAbs ^ 2 + Y.natAbs ^ 2 : ℕ) : ℤ) = (c : ℤ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, hsq]
    exact Nat.cast_inj.mp hZ
  have hX0 : X ≠ 0 := by
    rintro rfl; simp only [Int.natAbs_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hsqN hcop
    have hc_eq : Y.natAbs = c := by
      rcases lt_trichotomy Y.natAbs c with h | h | h
      · exact absurd hsqN (Nat.pow_lt_pow_left h (by decide)).ne
      · exact h
      · exact absurd hsqN (Nat.pow_lt_pow_left h (by decide)).ne'
    rw [Nat.gcd_zero_left, hc_eq] at hcop; omega
  have hY0 : Y ≠ 0 := by
    rintro rfl; simp only [Int.natAbs_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hsqN hcop
    have hc_eq : X.natAbs = c := by
      rcases lt_trichotomy X.natAbs c with h | h | h
      · exact absurd hsqN (Nat.pow_lt_pow_left h (by decide)).ne
      · exact h
      · exact absurd hsqN (Nat.pow_lt_pow_left h (by decide)).ne'
    rw [Nat.gcd_zero_right, hc_eq] at hcop; omega
  have hXY_sq : X ^ 2 ≠ Y ^ 2 := by
    intro heq
    have heqN : X.natAbs ^ 2 = Y.natAbs ^ 2 := by
      exact_mod_cast (by rw [Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, heq] :
        ((X.natAbs ^ 2 : ℕ) : ℤ) = ((Y.natAbs ^ 2 : ℕ) : ℤ))
    have h2 : 2 * X.natAbs ^ 2 = c ^ 2 := by omega
    have h2dvd : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow ⟨X.natAbs ^ 2, h2.symm⟩
    omega
  have hneN : X.natAbs ≠ Y.natAbs := fun h => hXY_sq (by
    have hZ : (X.natAbs : ℤ) ^ 2 = (Y.natAbs : ℤ) ^ 2 := by rw [h]
    rwa [Int.natAbs_sq, Int.natAbs_sq] at hZ)
  refine ⟨hX0, hY0, hXY_sq, ?_⟩
  rw [mem_primitiveOrderedPythagoreanPairs]
  dsimp [ordPairZ]
  refine ⟨lt_min (Int.natAbs_pos.mpr hX0) (Int.natAbs_pos.mpr hY0), ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hneN with h | h
    · rw [Nat.min_eq_left h.le, Nat.max_eq_right h.le]; exact h
    · rw [Nat.min_eq_right h.le, Nat.max_eq_left h.le]; exact h
  · rcases le_total X.natAbs Y.natAbs with h | h
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]; exact hsqN
    · rw [Nat.min_eq_right h, Nat.max_eq_left h]; linarith
  · rw [Nat.Coprime]
    rcases le_total X.natAbs Y.natAbs with h | h
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]; exact hcop
    · rw [Nat.min_eq_right h, Nat.max_eq_left h, Nat.gcd_comm]; exact hcop

private theorem bf_composed_areas_natAbs_ne {U V a b P Q P' Q' : ℤ}
    (hU : U ≠ 0) (hV : V ≠ 0) (hUV : U ^ 2 ≠ V ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (h1 : (P * Q) ^ 2 = ((U * a - V * b) * (U * b + V * a)) ^ 2)
    (h2 : (P' * Q') ^ 2 = ((U * a + V * b) * (U * b - V * a)) ^ 2) :
    (P * Q).natAbs ≠ (P' * Q').natAbs := by
  intro heq
  have hsq_eq : (P * Q) ^ 2 = (P' * Q') ^ 2 := by
    have hZ : ((P * Q).natAbs : ℤ) ^ 2 = ((P' * Q').natAbs : ℤ) ^ 2 := by rw [heq]
    rwa [Int.natAbs_sq, Int.natAbs_sq] at hZ
  rw [h1, h2] at hsq_eq
  have hdiff : ((U * a - V * b) * (U * b + V * a)) ^ 2 -
      ((U * a + V * b) * (U * b - V * a)) ^ 2 =
      4 * U * V * a * b * (U ^ 2 - V ^ 2) * (a ^ 2 - b ^ 2) := by ring
  have h0 : 4 * U * V * a * b * (U ^ 2 - V ^ 2) * (a ^ 2 - b ^ 2) = 0 := by linarith
  have hnz : 4 * U * V * a * b * (U ^ 2 - V ^ 2) * (a ^ 2 - b ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hU) hV)
      ha) hb) (sub_ne_zero.mpr hUV)) (sub_ne_zero.mpr hab)
  exact hnz h0

/-- The `4` ordered completely primitive pairs constructed from `ThreePrimeAreaStructure`. -/
def trilinearPrimitivePairs (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : List (ℕ × ℕ) :=
  [ordPairZ (P₁ a₁ b₁ a₂ b₂ a₃ b₃) (Q₁ a₁ b₁ a₂ b₂ a₃ b₃),
   ordPairZ (P₂ a₁ b₁ a₂ b₂ a₃ b₃) (Q₂ a₁ b₁ a₂ b₂ a₃ b₃),
   ordPairZ (P₃ a₁ b₁ a₂ b₂ a₃ b₃) (Q₃ a₁ b₁ a₂ b₂ a₃ b₃),
   ordPairZ (P₄ a₁ b₁ a₂ b₂ a₃ b₃) (Q₄ a₁ b₁ a₂ b₂ a₃ b₃)]

private theorem nodup_four {α : Type*} {x₁ x₂ x₃ x₄ : α}
    (n12 : x₁ ≠ x₂) (n13 : x₁ ≠ x₃) (n14 : x₁ ≠ x₄)
    (n23 : x₂ ≠ x₃) (n24 : x₂ ≠ x₄) (n34 : x₃ ≠ x₄) : [x₁, x₂, x₃, x₄].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_false_eq_true, and_true, not_or]
  exact ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩

private theorem finset_eq_and_card_of_nodup_list {α : Type*} [DecidableEq α]
    (S : Finset α) {L : List α} (hnd : L.Nodup) (hiff : ∀ x, x ∈ S ↔ x ∈ L) :
    S = L.toFinset ∧ S.card = L.length := by
  have heq : S = L.toFinset := by
    ext x
    rw [List.mem_toFinset]
    exact hiff x
  exact ⟨heq, by rw [heq, List.toFinset_card_of_nodup hnd]⟩

/-- **Exact Trilinear Characterization of `primitiveOrderedPythagoreanPairs (p * q * r)`**:
Given `(a₁, b₁) ∈ orderedPythagoreanPairs p`, `(a₂, b₂) ∈ orderedPythagoreanPairs q`, and
`(a₃, b₃) ∈ orderedPythagoreanPairs r` for pairwise distinct split primes `p, q, r`, the `4`
trilinear compositions `(P₁, Q₁) .. (P₄, Q₄)` of `ThreePrimeAreaStructure` have pairwise distinct
unsigned areas, form `4` distinct completely primitive ordered pairs, and exhaust **all** of
`primitiveOrderedPythagoreanPairs (p * q * r)` (`card = 4`). -/
theorem primitiveOrderedPythagoreanPairs_three_primes_eq_trilinear {p q r a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1)
    (hm₁ : (a₁, b₁) ∈ orderedPythagoreanPairs p)
    (hm₂ : (a₂, b₂) ∈ orderedPythagoreanPairs q)
    (hm₃ : (a₃, b₃) ∈ orderedPythagoreanPairs r) :
    [(P₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃ * Q₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃).natAbs,
     (P₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃ * Q₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃).natAbs,
     (P₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃ * Q₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃).natAbs,
     (P₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃ * Q₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃).natAbs].Nodup ∧
      (trilinearPrimitivePairs (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃).Nodup ∧
      (∀ pq, pq ∈ primitiveOrderedPythagoreanPairs (p * q * r) ↔
        pq ∈ trilinearPrimitivePairs (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) ∧
      (primitiveOrderedPythagoreanPairs (p * q * r)).card = 4 := by
  have hm₁p : (a₁, b₁) ∈ primitiveOrderedPythagoreanPairs p :=
    (primitiveOrderedPythagoreanPairs_card_prime hp hp4).1.symm ▸ hm₁
  have hm₂p : (a₂, b₂) ∈ primitiveOrderedPythagoreanPairs q :=
    (primitiveOrderedPythagoreanPairs_card_prime hq hq4).1.symm ▸ hm₂
  have hm₃p : (a₃, b₃) ∈ primitiveOrderedPythagoreanPairs r :=
    (primitiveOrderedPythagoreanPairs_card_prime hr hr4).1.symm ▸ hm₃
  obtain ⟨ha₁, hab₁, hsq₁, hc₁⟩ := mem_primitiveOrderedPythagoreanPairs.mp hm₁p
  obtain ⟨ha₂, hab₂, hsq₂, hc₂⟩ := mem_primitiveOrderedPythagoreanPairs.mp hm₂p
  obtain ⟨ha₃, hab₃, hsq₃, hc₃⟩ := mem_primitiveOrderedPythagoreanPairs.mp hm₃p
  have h₁Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast hsq₁
  have h₂Z : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = (q : ℤ) ^ 2 := by exact_mod_cast hsq₂
  have h₃Z : (a₃ : ℤ) ^ 2 + (b₃ : ℤ) ^ 2 = (r : ℤ) ^ 2 := by exact_mod_cast hsq₃
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  obtain ⟨s₁, s₂, s₃, s₄⟩ := four_three_prime_sq_sums h₁Z h₂Z h₃Z
  obtain ⟨k₁, k₂, k₃, k₄⟩ := four_three_prime_coprime cpq cpr cqr h₁Z h₂Z h₃Z
    (by simpa using hc₁) (by simpa using hc₂) (by simpa using hc₃)
  have hpqr_cast : ((p : ℤ) * q * r) ^ 2 = ((p * q * r : ℕ) : ℤ) ^ 2 := by push_cast; ring
  have hpq_gt : 1 < p * q := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p hq.pos)
  have hqr_gt : 1 < q * r := lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_right q hr.pos)
  have hpr_gt : 1 < p * r := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p hr.pos)
  have hpqr_gt1 : 1 < p * q * r := lt_of_lt_of_le hpq_gt (Nat.le_mul_of_pos_right _ hr.pos)
  have hpq_odd : (p * q) % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega)))
  have hqr_odd : (q * r) % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega)))
  have hpr_odd : (p * r) % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega)))
  have hpqr_odd : (p * q * r) % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr hpq_odd).mul (Nat.odd_iff.mpr (by omega)))
  have mT₁ := (ordPairZ_mem_primitive_of_coprime hpqr_gt1 hpqr_odd (hpqr_cast ▸ s₁) k₁).2.2.2
  have mT₂ := (ordPairZ_mem_primitive_of_coprime hpqr_gt1 hpqr_odd (hpqr_cast ▸ s₂) k₂).2.2.2
  have mT₃ := (ordPairZ_mem_primitive_of_coprime hpqr_gt1 hpqr_odd (hpqr_cast ▸ s₃) k₃).2.2.2
  have mT₄ := (ordPairZ_mem_primitive_of_coprime hpqr_gt1 hpqr_odd (hpqr_cast ▸ s₄) k₄).2.2.2
  have two_ok : ∀ {u₁ v₁ u₂ v₂ : ℤ} {m₁ m₂ : ℕ}, 1 < m₁ * m₂ → (m₁ * m₂) % 2 = 1 →
      Nat.Coprime m₁ m₂ → u₁ ^ 2 + v₁ ^ 2 = (m₁ : ℤ) ^ 2 → u₂ ^ 2 + v₂ ^ 2 = (m₂ : ℤ) ^ 2 →
      Nat.gcd u₁.natAbs v₁.natAbs = 1 → Nat.gcd u₂.natAbs v₂.natAbs = 1 →
      (u₁ * u₂ - v₁ * v₂) ≠ 0 ∧ (u₁ * v₂ + v₁ * u₂) ≠ 0 ∧
      (u₁ * u₂ - v₁ * v₂) ^ 2 ≠ (u₁ * v₂ + v₁ * u₂) ^ 2 := by
    intro u₁ v₁ u₂ v₂ m₁ m₂ hgt hodd hcm g1 g2 c1 c2
    have hsq : (u₁ * u₂ - v₁ * v₂) ^ 2 + (u₁ * v₂ + v₁ * u₂) ^ 2 = ((m₁ * m₂ : ℕ) : ℤ) ^ 2 := by
      calc (u₁ * u₂ - v₁ * v₂) ^ 2 + (u₁ * v₂ + v₁ * u₂) ^ 2 = (u₁ ^ 2 + v₁ ^ 2) * (u₂ ^ 2 + v₂ ^ 2) := by ring
        _ = ((m₁ * m₂ : ℕ) : ℤ) ^ 2 := by rw [g1, g2]; push_cast; ring
    have hcp : Nat.gcd (u₁ * u₂ - v₁ * v₂).natAbs (u₁ * v₂ + v₁ * u₂).natAbs = 1 := by
      have hc0 := (four_three_prime_coprime hcm (Nat.coprime_one_right m₁) (Nat.coprime_one_right m₂)
        g1 g2 (a₃ := 1) (b₃ := 0) (by ring) c1 c2 (by decide)).1
      have eP : P₁ u₁ v₁ u₂ v₂ 1 0 = u₁ * u₂ - v₁ * v₂ := by simp [P₁]
      have eQ : Q₁ u₁ v₁ u₂ v₂ 1 0 = u₁ * v₂ + v₁ * u₂ := by simp [Q₁]
      rwa [eP, eQ] at hc0
    obtain ⟨h1, h2, h3, -⟩ := ordPairZ_mem_primitive_of_coprime hgt hodd hsq hcp
    exact ⟨h1, h2, h3⟩
  have h1Z' : (a₁ : ℤ) ^ 2 + (-(b₁ : ℤ)) ^ 2 = (p : ℤ) ^ 2 := by linear_combination h₁Z
  have h2Z' : (a₂ : ℤ) ^ 2 + (-(b₂ : ℤ)) ^ 2 = (q : ℤ) ^ 2 := by linear_combination h₂Z
  have c1N : Nat.gcd (a₁ : ℤ).natAbs (b₁ : ℤ).natAbs = 1 := by simpa using hc₁
  have c2N : Nat.gcd (a₂ : ℤ).natAbs (b₂ : ℤ).natAbs = 1 := by simpa using hc₂
  have c3N : Nat.gcd (a₃ : ℤ).natAbs (b₃ : ℤ).natAbs = 1 := by simpa using hc₃
  have c1N' : Nat.gcd (a₁ : ℤ).natAbs (-(b₁ : ℤ)).natAbs = 1 := by simpa using hc₁
  have c2N' : Nat.gcd (a₂ : ℤ).natAbs (-(b₂ : ℤ)).natAbs = 1 := by simpa using hc₂
  obtain ⟨ha10, hb10, hab1sq, -⟩ := ordPairZ_mem_primitive_of_coprime hp.one_lt (by omega) h₁Z c1N
  obtain ⟨ha20, hb20, hab2sq, -⟩ := ordPairZ_mem_primitive_of_coprime hq.one_lt (by omega) h₂Z c2N
  obtain ⟨ha30, hb30, hab3sq, -⟩ := ordPairZ_mem_primitive_of_coprime hr.one_lt (by omega) h₃Z c3N
  obtain ⟨u14, v14, s14⟩ := two_ok hpq_gt hpq_odd cpq h₁Z h₂Z c1N c2N
  obtain ⟨u23, v23, s23⟩ := two_ok hpq_gt hpq_odd cpq h1Z' h₂Z c1N' c2N
  obtain ⟨u12, v12, s12⟩ := two_ok hqr_gt hqr_odd cqr h₂Z h₃Z c2N c3N
  obtain ⟨u34, v34, s34⟩ := two_ok hqr_gt hqr_odd cqr h2Z' h₃Z c2N' c3N
  obtain ⟨u13, v13, s13⟩ := two_ok hpr_gt hpr_odd cpr h₁Z h₃Z c1N c3N
  obtain ⟨u24, v24, s24⟩ := two_ok hpr_gt hpr_odd cpr h1Z' h₃Z c1N' c3N
  have ne14 := bf_composed_areas_natAbs_ne u14 v14 s14 ha30 hb30 hab3sq
    (P := P₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q := Q₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (P' := P₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q' := Q₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (by simp only [P₁, Q₁]; ring) (by simp only [P₄, Q₄]; ring)
  have ne23 := bf_composed_areas_natAbs_ne u23 v23 s23 ha30 hb30 hab3sq
    (P := P₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q := Q₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (P' := P₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q' := Q₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (by simp only [P₂, Q₂]; ring) (by simp only [P₃, Q₃]; ring)
  have ne12 := bf_composed_areas_natAbs_ne u12 v12 s12 ha10 hb10 hab1sq
    (P := P₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q := Q₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (P' := P₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q' := Q₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (by simp only [P₁, Q₁]; ring) (by simp only [P₂, Q₂]; ring)
  have ne34 := bf_composed_areas_natAbs_ne u34 v34 s34 ha10 hb10 hab1sq
    (P := P₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q := Q₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (P' := P₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q' := Q₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (by simp only [P₃, Q₃]; ring) (by simp only [P₄, Q₄]; ring)
  have ne13 := bf_composed_areas_natAbs_ne u13 v13 s13 ha20 hb20 hab2sq
    (P := P₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q := Q₁ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (P' := P₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q' := Q₃ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (by simp only [P₁, Q₁]; ring) (by simp only [P₃, Q₃]; ring)
  have ne24 := bf_composed_areas_natAbs_ne u24 v24 s24 ha20 hb20 hab2sq
    (P := P₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q := Q₂ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (P' := P₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q' := Q₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃)
    (by simp only [P₂, Q₂]; ring) (by simp only [P₄, Q₄]; ring)
  have pair_ne : ∀ {A B C D : ℤ}, (A * B).natAbs ≠ (C * D).natAbs → ordPairZ A B ≠ ordPairZ C D := by
    intro A B C D hne heq
    exact hne (by rw [← (ordPairZ_symm_props A B).2.2.2, ← (ordPairZ_symm_props C D).2.2.2, heq])
  have hareas_nd := nodup_four ne12 ne13 ne14 ne23 ne24 ne34
  have hT_nd : (trilinearPrimitivePairs (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃).Nodup :=
    nodup_four (pair_ne ne12) (pair_ne ne13) (pair_ne ne14)
      (pair_ne ne23) (pair_ne ne24) (pair_ne ne34)
  have hiff : ∀ pq, pq ∈ primitiveOrderedPythagoreanPairs (p * q * r) ↔
      pq ∈ trilinearPrimitivePairs (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃ := by
    rintro ⟨A, B⟩
    constructor
    · intro hmem
      obtain ⟨hA, hAB, hAB_sq, hcop⟩ := mem_primitiveOrderedPythagoreanPairs.mp hmem
      have hAB_ord : (A, B) = ordPairZ (A : ℤ) (B : ℤ) := by
        simp [ordPairZ, Nat.min_eq_left hAB.le, Nat.max_eq_right hAB.le]
      obtain ⟨U, V, hUV_sq, hUV_cop, hAB_bf⟩ :=
        bf_peel_prime hr (by omega) ha₃ hab₃ hsq₃ hAB_sq hcop
      have hUV_mem := (ordPairZ_mem_primitive_of_coprime hpq_gt hpq_odd hUV_sq hUV_cop).2.2.2
      obtain ⟨hu₀, huv₀, hu₀v₀_sq, hu₀v₀_cop⟩ := mem_primitiveOrderedPythagoreanPairs.mp hUV_mem
      have ord_of_lt : ∀ {x y : ℕ}, x < y → ordPairZ (x : ℤ) (y : ℤ) = (x, y) := by
        intro x y hxy
        simp [ordPairZ, Nat.min_eq_left hxy.le, Nat.max_eq_right hxy.le]
      have hu₀_ord : ordPairZ U V = ordPairZ ((ordPairZ U V).1 : ℤ) ((ordPairZ U V).2 : ℤ) :=
        (ord_of_lt huv₀).symm
      obtain ⟨U₁, V₁, hU₁_sq, hU₁_cop, hUV_bf⟩ :=
        bf_peel_prime hq (by omega) ha₂ hab₂ hsq₂ hu₀v₀_sq hu₀v₀_cop
      have hU₁_mem := (ordPairZ_mem_primitive_of_coprime hp.one_lt (by omega) hU₁_sq hU₁_cop).2.2.2
      have hU₁_eq : ordPairZ U₁ V₁ = ordPairZ (a₁ : ℤ) (b₁ : ℤ) := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (primitiveOrderedPythagoreanPairs_card_prime hp hp4).2
        have e1 : ordPairZ U₁ V₁ = z := Finset.mem_singleton.mp (hz ▸ hU₁_mem)
        have e2 : (a₁, b₁) = z := Finset.mem_singleton.mp (hz ▸ hm₁p)
        have e3 : (a₁, b₁) = ordPairZ (a₁ : ℤ) (b₁ : ℤ) := by
          simp [ordPairZ, Nat.min_eq_left hab₁.le, Nat.max_eq_right hab₁.le]
        exact e1.trans (e2.symm.trans e3)
      have hbf₁ := ordPairZ_bf_of_ordPairZ_eq (c := (a₂ : ℤ)) (d := (b₂ : ℤ)) hU₁_eq
      have hUV_two : ordPairZ U V = ordPairZ ((a₁ : ℤ) * a₂ - (b₁ : ℤ) * b₂) ((a₁ : ℤ) * b₂ + (b₁ : ℤ) * a₂) ∨
          ordPairZ U V = ordPairZ ((a₁ : ℤ) * a₂ + (b₁ : ℤ) * b₂) ((a₁ : ℤ) * b₂ - (b₁ : ℤ) * a₂) := by
        rw [← hu₀_ord] at hUV_bf
        rcases hUV_bf with h | h
        · rw [h]; exact hbf₁.1
        · rw [h]; exact hbf₁.2
      obtain ⟨⟨eP1, eQ1⟩, ⟨eP2, eQ2⟩, ⟨eP3, eQ3⟩, ⟨eP4, _⟩⟩ :=
        iterated_bf_decompositions (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃
      have hT4_eq : ordPairZ (((a₁ : ℤ) * a₂ - (b₁ : ℤ) * b₂) * a₃ + ((a₁ : ℤ) * b₂ + (b₁ : ℤ) * a₂) * b₃)
          (((a₁ : ℤ) * a₂ - (b₁ : ℤ) * b₂) * b₃ - ((a₁ : ℤ) * b₂ + (b₁ : ℤ) * a₂) * a₃) =
          ordPairZ (P₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) (Q₄ (a₁ : ℤ) b₁ a₂ b₂ a₃ b₃) := by
        rw [← (ordPairZ_symm_props _ _).2.1]
        congr 1
        · exact eP4.symm
        · simp only [Q₄]; ring
      rw [hAB_ord]
      unfold trilinearPrimitivePairs
      rcases hUV_two with h12 | h12'
      · have hbf₂ := ordPairZ_bf_of_ordPairZ_eq (c := (a₃ : ℤ)) (d := (b₃ : ℤ)) h12
        rcases hAB_bf with h | h
        · rw [h]; rcases hbf₂.1 with h' | h'
          · rw [h', ← eP1, ← eQ1]; exact List.Mem.head _
          · rw [h', hT4_eq]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        · rw [h]; rcases hbf₂.2 with h' | h'
          · rw [h', ← eP1, ← eQ1]; exact List.Mem.head _
          · rw [h', hT4_eq]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      · have hbf₂ := ordPairZ_bf_of_ordPairZ_eq (c := (a₃ : ℤ)) (d := (b₃ : ℤ)) h12'
        rcases hAB_bf with h | h
        · rw [h]; rcases hbf₂.1 with h' | h'
          · rw [h', ← eP2, ← eQ2]; exact List.Mem.tail _ (List.Mem.head _)
          · rw [h', ← eP3, ← eQ3]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        · rw [h]; rcases hbf₂.2 with h' | h'
          · rw [h', ← eP2, ← eQ2]; exact List.Mem.tail _ (List.Mem.head _)
          · rw [h', ← eP3, ← eQ3]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    · intro hmem
      unfold trilinearPrimitivePairs at hmem
      rcases List.mem_cons.mp hmem with h | hmem
      · rw [h]; exact mT₁
      · rcases List.mem_cons.mp hmem with h | hmem
        · rw [h]; exact mT₂
        · rcases List.mem_cons.mp hmem with h | hmem
          · rw [h]; exact mT₃
          · rcases List.mem_cons.mp hmem with h | hmem
            · rw [h]; exact mT₄
            · cases hmem
  have hcard : (primitiveOrderedPythagoreanPairs (p * q * r)).card = 4 :=
    (finset_eq_and_card_of_nodup_list _ hT_nd hiff).2
  exact ⟨hareas_nd, hT_nd, hiff, hcard⟩

/-- Unconditional cardinality `(primitiveOrderedPythagoreanPairs (p * q * r)).card = 4` for
pairwise distinct split primes `p, q, r`. -/
theorem primitiveOrderedPythagoreanPairs_card_three_primes {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1) :
    (primitiveOrderedPythagoreanPairs (p * q * r)).card = 4 := by
  obtain ⟨⟨a₁, b₁⟩, hm₁⟩ := Finset.card_pos.mp (by rw [orderedPythagoreanPairs_card_split_prime hp hp4]; decide)
  obtain ⟨⟨a₂, b₂⟩, hm₂⟩ := Finset.card_pos.mp (by rw [orderedPythagoreanPairs_card_split_prime hq hq4]; decide)
  obtain ⟨⟨a₃, b₃⟩, hm₃⟩ := Finset.card_pos.mp (by rw [orderedPythagoreanPairs_card_split_prime hr hr4]; decide)
  exact (primitiveOrderedPythagoreanPairs_three_primes_eq_trilinear
    hp hq hr hpq hpr hqr hp4 hq4 hr4 hm₁ hm₂ hm₃).2.2.2

private theorem card_eq_sum_filter_of_nodup {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (L : List ℕ) (S : Finset α), L.Nodup → (∀ x ∈ S, f x ∈ L) →
      S.card = (L.map (fun g => (S.filter (fun x => f x = g)).card)).sum
  | [], S, _, hmem => by
    have h0 : S = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun x hx => by simpa using hmem x hx)
    simp [h0]
  | g :: tl, S, hnd, hmem => by
    obtain ⟨hg_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x => f x = g)
    have htl_mem : ∀ x ∈ S.filter (fun x => ¬ f x = g), f x ∈ tl := by
      intro x hx
      obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
      exact (List.mem_cons.mp (hmem x hxS)).resolve_left hne
    have ih := card_eq_sum_filter_of_nodup f tl (S.filter (fun x => ¬ f x = g)) hnd_tl htl_mem
    have hfilt_eq : ∀ h ∈ tl,
        ((S.filter (fun x => ¬ f x = g)).filter (fun x => f x = h)) =
          S.filter (fun x => f x = h) := by
      intro h hh
      ext x
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨hxS, _⟩, hxh⟩ => ⟨hxS, hxh⟩, fun ⟨hxS, hxh⟩ => ⟨⟨hxS, ?_⟩, hxh⟩⟩
      rintro hxg
      exact hg_not (hxg ▸ hxh ▸ hh)
    have hmap_eq : tl.map (fun h => ((S.filter (fun x => ¬ f x = g)).filter (fun x => f x = h)).card) =
        tl.map (fun h => (S.filter (fun x => f x = h)).card) :=
      List.map_congr_left (fun h hh => by rw [hfilt_eq h hh])
    rw [hmap_eq] at ih
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Exact 7-Stratum Decomposition and `13`-Triangle Catalog (`c = p * q * r`)**:
For pairwise distinct split primes `p, q, r` (`≡ 1 mod 4`), the `7` proper divisor GCD strata of
`orderedPythagoreanPairs (p * q * r)` have exact sizes `4, 2, 2, 2, 1, 1, 1`, summing to `13`. -/
theorem orderedPythagoreanPairs_card_three_split_primes {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1) :
    (gcdStratumPairs (p * q * r) 1).card = 4 ∧
    (gcdStratumPairs (p * q * r) p).card = 2 ∧
    (gcdStratumPairs (p * q * r) q).card = 2 ∧
    (gcdStratumPairs (p * q * r) r).card = 2 ∧
    (gcdStratumPairs (p * q * r) (p * q)).card = 1 ∧
    (gcdStratumPairs (p * q * r) (p * r)).card = 1 ∧
    (gcdStratumPairs (p * q * r) (q * r)).card = 1 ∧
    (orderedPythagoreanPairs (p * q * r)).card = 13 := by
  have c1 : (gcdStratumPairs (p * q * r) 1).card = 4 := by
    have heq : p * q * r = 1 * (p * q * r) := (one_mul _).symm
    rw [heq, gcdStratumPairs_card_eq_primitive zero_lt_one,
      primitiveOrderedPythagoreanPairs_card_three_primes hp hq hr hpq hpr hqr hp4 hq4 hr4]
  have cp : (gcdStratumPairs (p * q * r) p).card = 2 := by
    have heq : p * q * r = p * (q * r) := by ring
    rw [heq, gcdStratumPairs_card_eq_primitive hp.pos,
      primitiveOrderedPythagoreanPairs_card_semiprime hq hr hqr hq4 hr4]
  have cq : (gcdStratumPairs (p * q * r) q).card = 2 := by
    have heq : p * q * r = q * (p * r) := by ring
    rw [heq, gcdStratumPairs_card_eq_primitive hq.pos,
      primitiveOrderedPythagoreanPairs_card_semiprime hp hr hpr hp4 hr4]
  have cr : (gcdStratumPairs (p * q * r) r).card = 2 := by
    have heq : p * q * r = r * (p * q) := by ring
    rw [heq, gcdStratumPairs_card_eq_primitive hr.pos,
      primitiveOrderedPythagoreanPairs_card_semiprime hp hq hpq hp4 hq4]
  have cpq : (gcdStratumPairs (p * q * r) (p * q)).card = 1 := by
    rw [gcdStratumPairs_card_eq_primitive (Nat.mul_pos hp.pos hq.pos),
      (primitiveOrderedPythagoreanPairs_card_prime hr hr4).2]
  have cpr : (gcdStratumPairs (p * q * r) (p * r)).card = 1 := by
    have heq : p * q * r = (p * r) * q := by ring
    rw [heq, gcdStratumPairs_card_eq_primitive (Nat.mul_pos hp.pos hr.pos),
      (primitiveOrderedPythagoreanPairs_card_prime hq hq4).2]
  have cqr : (gcdStratumPairs (p * q * r) (q * r)).card = 1 := by
    have heq : p * q * r = (q * r) * p := by ring
    rw [heq, gcdStratumPairs_card_eq_primitive (Nat.mul_pos hq.pos hr.pos),
      (primitiveOrderedPythagoreanPairs_card_prime hp hp4).2]
  obtain ⟨hnd, hdiv⟩ := three_prime_proper_divisors_spec hp hq hr hpq hpr hqr
  have hsum := card_eq_sum_filter_of_nodup (fun pq : ℕ × ℕ => Nat.gcd pq.1 pq.2)
    [1, p, q, r, p * q, p * r, q * r] (orderedPythagoreanPairs (p * q * r)) hnd
    (fun pq hpq_mem => by
      obtain ⟨_, hdvd, hlt⟩ := gcd_dvd_and_lt_of_mem_orderedPythagoreanPairs hpq_mem
      exact hdiv _ hdvd hlt)
  change (orderedPythagoreanPairs (p * q * r)).card =
    ([1, p, q, r, p * q, p * r, q * r].map
      (fun g => (gcdStratumPairs (p * q * r) g).card)).sum at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    c1, cp, cq, cr, cpq, cpr, cqr] at hsum
  exact ⟨c1, cp, cq, cr, cpq, cpr, cqr, hsum⟩

/-- Inert-cofactor invariance: multiplying `p * q * r` by any positive `m` with only primes `2` or
`≡ 3 (mod 4)` preserves the exact count `13`. -/
theorem orderedPythagoreanPairs_card_inert_mul_three_split_primes {m p q r : ℕ}
    (hm_pos : 0 < m) (hm : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ m → ℓ = 2 ∨ ℓ % 4 = 3)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1) :
    (orderedPythagoreanPairs (m * (p * q * r))).card = 13 := by
  have inert_ind : ∀ k : ℕ, 0 < k → (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ k → ℓ = 2 ∨ ℓ % 4 = 3) →
      ∀ n : ℕ, (orderedPythagoreanPairs (k * n)).card = (orderedPythagoreanPairs n).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hkp n
      by_cases hk1 : k = 1
      · subst hk1; simp
      · set p₀ := k.minFac
        have hmf_p : Nat.Prime p₀ := Nat.minFac_prime hk1
        have hmf_dvd : p₀ ∣ k := Nat.minFac_dvd k
        obtain ⟨k', hk'_eq⟩ := hmf_dvd
        have hk'_pos : 0 < k' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk'_eq; omega
        have hk'_lt : k' < k := by
          have := hmf_p.two_le
          nlinarith
        have hmul : k * n = p₀ * (k' * n) := by rw [hk'_eq, mul_assoc]
        rw [hmul, orderedPythagoreanPairs_card_inert_mul hmf_p (hkp p₀ hmf_p ⟨k', hk'_eq⟩),
          ih k' hk'_lt hk'_pos (fun ℓ hℓ hd => hkp ℓ hℓ (hd.trans ⟨p₀, by rw [hk'_eq, mul_comm]⟩))]
  rw [inert_ind m hm_pos hm,
    (orderedPythagoreanPairs_card_three_split_primes hp hq hr hpq hpr hqr hp4 hq4 hr4).2.2.2.2.2.2.2]

/-! ## Section 3: Exact 4-Triangle GCD Stratification on Primitive Magic Squares (`R.r11 = p * q * r`) -/

private theorem proper_divisor_prime_weight {p q r g : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hg : g ∈ [1, p, q, r, p * q, p * r, q * r]) :
    (if g = 1 then 1 else 0) +
        (if decide (g ∈ [p, q, r]) = true then 1 else 0) +
        (if decide (g ∈ [p * q, p * r, q * r]) = true then 1 else 0) = 1 ∧
      (if decide (g ∈ [p, q, r]) = true then 1 else 0) +
        2 * (if decide (g ∈ [p * q, p * r, q * r]) = true then 1 else 0) =
        (if decide (p ∣ g) = true then 1 else 0) +
          (if decide (q ∣ g) = true then 1 else 0) +
          (if decide (r ∣ g) = true then 1 else 0) := by
  obtain ⟨hnd, -⟩ := three_prime_proper_divisors_spec hp hq hr hpq hpr hqr
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_false_eq_true, and_true, not_or] at hnd
  obtain ⟨⟨n1p, n1q, n1r, n1pq, n1pr, n1qr⟩,
    ⟨_, _, nppq, nppr, npqr⟩,
    ⟨_, nqpq, nqpr, nqqr⟩,
    ⟨nrpq, nrpr, nrqr⟩,
    ⟨npq_pr, npq_qr⟩, npr_qr⟩ := hnd
  have nd_pq : ¬ p ∣ q := fun h => hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  have nd_pr : ¬ p ∣ r := fun h => hpr ((hr.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  have nd_qp : ¬ q ∣ p := fun h => hpq.symm ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)
  have nd_qr : ¬ q ∣ r := fun h => hqr ((hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)
  have nd_rp : ¬ r ∣ p := fun h => hpr.symm ((hp.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)
  have nd_rq : ¬ r ∣ q := fun h => hqr.symm ((hq.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)
  have nd_r_pq : ¬ r ∣ p * q := fun h => (hr.dvd_mul.mp h).elim nd_rp nd_rq
  have nd_q_pr : ¬ q ∣ p * r := fun h => (hq.dvd_mul.mp h).elim nd_qp nd_qr
  have nd_p_qr : ¬ p ∣ q * r := fun h => (hp.dvd_mul.mp h).elim nd_pq nd_pr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [n1p, n1q, n1r, n1pq, n1pr, n1qr, hp.not_dvd_one, hq.not_dvd_one, hr.not_dvd_one]
  · simp [hp.ne_one, nppq, nppr, npqr, nd_qp, nd_rp]
  · simp [hq.ne_one, nqpq, nqpr, nqqr, nd_pq, nd_rq]
  · simp [hr.ne_one, nrpq, nrpr, nrqr, nd_pr, nd_qr]
  · simp [hp.ne_one, Ne.symm nppq, Ne.symm nqpq, Ne.symm nrpq, dvd_mul_right, dvd_mul_left, nd_r_pq]
  · simp [hp.ne_one, Ne.symm nppr, Ne.symm nqpr, Ne.symm nrpr, dvd_mul_right, dvd_mul_left, nd_q_pr]
  · simp [hq.ne_one, Ne.symm npqr, Ne.symm nqqr, Ne.symm nrqr, dvd_mul_right, dvd_mul_left, nd_p_qr]

private theorem coprime_of_three_prime_dvd_le_one {p q r x y : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hx : x ∣ p * q * r)
    (hp1 : (if decide (p ∣ x) = true then 1 else 0) + (if decide (p ∣ y) = true then 1 else 0) ≤ 1)
    (hq1 : (if decide (q ∣ x) = true then 1 else 0) + (if decide (q ∣ y) = true then 1 else 0) ≤ 1)
    (hr1 : (if decide (r ∣ x) = true then 1 else 0) + (if decide (r ∣ y) = true then 1 else 0) ≤ 1) :
    Nat.Coprime x y := by
  rw [Nat.Coprime, Nat.eq_one_iff_not_exists_prime_dvd]
  intro ℓ hℓ hdvd
  obtain ⟨hℓx, hℓy⟩ := Nat.dvd_gcd_iff.mp hdvd
  rcases hℓ.dvd_mul.mp (hℓx.trans hx) with hpq_d | hr_d
  · rcases hℓ.dvd_mul.mp hpq_d with hp_d | hq_d
    · have req : ℓ = p := (hp.eq_one_or_self_of_dvd ℓ hp_d).resolve_left hℓ.ne_one
      subst req; simp [hℓx, hℓy] at hp1
    · have req : ℓ = q := (hq.eq_one_or_self_of_dvd ℓ hq_d).resolve_left hℓ.ne_one
      subst req; simp [hℓx, hℓy] at hq1
  · have req : ℓ = r := (hr.eq_one_or_self_of_dvd ℓ hr_d).resolve_left hℓ.ne_one
    subst req; simp [hℓx, hℓy] at hr1

private theorem abs_combo (α β : ℤ) :
    (|α + β| = |α| + |β| ∧ (|α - β| + |β| = |α| ∨ |α - β| + |α| = |β|)) ∨
    (|α - β| = |α| + |β| ∧ (|α + β| + |β| = |α| ∨ |α + β| + |α| = |β|)) := by
  rcases abs_cases α with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases β with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases abs_cases (α + β) with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
  rcases abs_cases (α - β) with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
  first
  | (exfalso; linarith)
  | (left; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (left; exact ⟨by linarith, Or.inr (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inr (by linarith)⟩)

private theorem gcd_list_stratification {p q r g₁ g₂ g₃ g₄ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hd1 : g₁ ∣ p * q * r ∧ g₁ < p * q * r)
    (hd2 : g₂ ∣ p * q * r ∧ g₂ < p * q * r)
    (hd3 : g₃ ∣ p * q * r ∧ g₃ < p * q * r)
    (hd4 : g₄ ∣ p * q * r ∧ g₄ < p * q * r)
    (hcp : [g₁, g₂, g₃, g₄].countP (fun g => decide (p ∣ g)) ≤ 1)
    (hcq : [g₁, g₂, g₃, g₄].countP (fun g => decide (q ∣ g)) ≤ 1)
    (hcr : [g₁, g₂, g₃, g₄].countP (fun g => decide (r ∣ g)) ≤ 1) :
    let G := [g₁, g₂, g₃, g₄]
    (∀ g ∈ G, g ∈ [1, p, q, r, p * q, p * r, q * r]) ∧
      G.Pairwise Nat.Coprime ∧
      g₁ * g₂ * g₃ * g₄ ∣ p * q * r ∧
      G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ 1 ∧
      1 + G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ G.count 1 ∧
      ((∃ g ∈ G, g ∈ [p * q, p * r, q * r]) → 2 ≤ G.count 1) := by
  intro G
  obtain ⟨_, hspec⟩ := three_prime_proper_divisors_spec hp hq hr hpq hpr hqr
  have hm1 := hspec g₁ hd1.1 hd1.2
  have hm2 := hspec g₂ hd2.1 hd2.2
  have hm3 := hspec g₃ hd3.1 hd3.2
  have hm4 := hspec g₄ hd4.1 hd4.2
  have hall_mem : ∀ g ∈ G, g ∈ [1, p, q, r, p * q, p * r, q * r] := by
    intro g hg
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption
  have hcp' := hcp; have hcq' := hcq; have hcr' := hcr
  simp only [List.countP_cons, List.countP_nil] at hcp' hcq' hcr'
  have c12 : Nat.Coprime g₁ g₂ := coprime_of_three_prime_dvd_le_one hp hq hr hd1.1
    (by omega) (by omega) (by omega)
  have c13 : Nat.Coprime g₁ g₃ := coprime_of_three_prime_dvd_le_one hp hq hr hd1.1
    (by omega) (by omega) (by omega)
  have c14 : Nat.Coprime g₁ g₄ := coprime_of_three_prime_dvd_le_one hp hq hr hd1.1
    (by omega) (by omega) (by omega)
  have c23 : Nat.Coprime g₂ g₃ := coprime_of_three_prime_dvd_le_one hp hq hr hd2.1
    (by omega) (by omega) (by omega)
  have c24 : Nat.Coprime g₂ g₄ := coprime_of_three_prime_dvd_le_one hp hq hr hd2.1
    (by omega) (by omega) (by omega)
  have c34 : Nat.Coprime g₃ g₄ := coprime_of_three_prime_dvd_le_one hp hq hr hd3.1
    (by omega) (by omega) (by omega)
  have hpw : G.Pairwise Nat.Coprime := by
    dsimp [G]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)))
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact c12
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact c13
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact c14
          · cases hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact c23
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact c24
        · cases hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact c34
      · cases hx
  have d12 : g₁ * g₂ ∣ p * q * r := c12.mul_dvd_of_dvd_of_dvd hd1.1 hd2.1
  have d123 : g₁ * g₂ * g₃ ∣ p * q * r :=
    (Nat.coprime_mul_iff_left.mpr ⟨c13, c23⟩).mul_dvd_of_dvd_of_dvd d12 hd3.1
  have d1234 : g₁ * g₂ * g₃ * g₄ ∣ p * q * r :=
    (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨c14, c24⟩, c34⟩).mul_dvd_of_dvd_of_dvd
      d123 hd4.1
  obtain ⟨w1a, w1b⟩ := proper_divisor_prime_weight hp hq hr hpq hpr hqr hm1
  obtain ⟨w2a, w2b⟩ := proper_divisor_prime_weight hp hq hr hpq hpr hqr hm2
  obtain ⟨w3a, w3b⟩ := proper_divisor_prime_weight hp hq hr hpq hpr hqr hm3
  obtain ⟨w4a, w4b⟩ := proper_divisor_prime_weight hp hq hr hpq hpr hqr hm4
  have htwo_le : G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ 1 ∧
      1 + G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ G.count 1 := by
    dsimp [G]
    simp only [List.countP_cons, List.countP_nil, List.count_cons, List.count_nil, beq_iff_eq]
    omega
  refine ⟨hall_mem, hpw, d1234, htwo_le.1, htwo_le.2, ?_⟩
  rintro ⟨g, hgG, hg2⟩
  have hpos_two : 1 ≤ G.countP (fun x => decide (x ∈ [p * q, p * r, q * r])) := by
    by_contra h0
    have hz : G.countP (fun x => decide (x ∈ [p * q, p * r, q * r])) = 0 := by omega
    exact absurd (decide_eq_true hg2) (List.countP_eq_zero.mp hz g hgG)
  omega

/-- **Master Theorem (`primitive_three_prime_magic_triangles_stratification`)**:
On ANY primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
`IsMagicSquareOfSquares R.toSquare`) with `R.r11 = p * q * r` (`p, q, r` pairwise distinct split
primes `≡ 1 mod 4`), there exist `4` magic Pythagorean triangles
`(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)` (`0 < pᵢ < qᵢ`, `pᵢ² + qᵢ² = (p * q * r)²`, pairwise
distinct `2 * pᵢ * qᵢ`, `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, `p₄ * q₄ = |p₁ * q₁ - p₂ * q₂|`) whose
leg-GCDs `G = [g₁, g₂, g₃, g₄]` satisfy:
1. Every `gᵢ` is a proper divisor in `[1, p, q, r, p * q, p * r, q * r]`;
2. `G.Pairwise Nat.Coprime` and `g₁ * g₂ * g₃ * g₄ ∣ p * q * r`;
3. `G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ 1` (**at most `1`** two-prime multiple);
4. `1 + G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ G.count 1`, so if `1` two-prime
   multiple occurs then **at least `2`** magic triangles are completely primitive (`gcd = 1`). -/
theorem primitive_three_prime_magic_triangles_stratification {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (_hp4 : p % 4 = 1) (_hq4 : q % 4 = 1) (_hr4 : r % 4 = 1)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hr11 : R.r11 = p * q * r) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      let G : List ℕ := [Nat.gcd p₁ q₁, Nat.gcd p₂ q₂, Nat.gcd p₃ q₃, Nat.gcd p₄ q₄]
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p * q * r) ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p * q * r) ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p * q * r) ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = (p * q * r) ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧ 2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
      (∀ g ∈ G, g ∈ [1, p, q, r, p * q, p * r, q * r]) ∧
      G.Pairwise Nat.Coprime ∧
      Nat.gcd p₁ q₁ * Nat.gcd p₂ q₂ * Nat.gcd p₃ q₃ * Nat.gcd p₄ q₄ ∣ p * q * r ∧
      G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ 1 ∧
      1 + G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ G.count 1 ∧
      ((∃ g ∈ G, g ∈ [p * q, p * r, q * r]) → 2 ≤ G.count 1) := by
  have hmag' := hmag
  obtain ⟨⟨M, hM⟩, hdist, hsqpos⟩ := hmag'
  set C := R.toSquare.a11
  set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have hC : C = (R.r11 : ℤ) ^ 2 := rfl
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  obtain ⟨hnd_s, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct C u v (hluc ▸ hdist)
  have hLpos : ∀ x ∈ (lucasSquare C u v).toList, IsPosSquare x := hluc ▸ hsqpos
  have mk_tri : ∀ (x y d : ℤ), x ∈ (lucasSquare C u v).toList →
      y ∈ (lucasSquare C u v).toList → x + y = 2 * (R.r11 : ℤ) ^ 2 → x - (R.r11 : ℤ) ^ 2 = -d →
      d ≠ 0 → ∃ A B : ℕ, 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = R.r11 ^ 2 ∧ 2 * (A : ℤ) * B = |d| := by
    intro x y d hx hy hsum hxd hd0
    obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair R.r11 hc_pos x y hsum
      (hLpos x hx) (hLpos y hy) (by omega)
    exact ⟨A, B, hA, hAB, hpy, by rw [hs, hxd, abs_neg]⟩
  obtain ⟨A₁, B₁, h1A, h1B, h1c, h1s⟩ := mk_tri (C - u) (C + u) u
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hu0
  obtain ⟨A₂, B₂, h2A, h2B, h2c, h2s⟩ := mk_tri (C - v) (C + v) v
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hv0
  obtain ⟨A₃, B₃, h3A, h3B, h3c, h3s⟩ := mk_tri (C - u - v) (C + u + v) (u + v)
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hadd0
  obtain ⟨A₄, B₄, h4A, h4B, h4c, h4s⟩ := mk_tri (C - u + v) (C + u - v) (u - v)
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hsub0
  have hpc : p ∣ R.r11 := hr11 ▸ dvd_mul_of_dvd_left (dvd_mul_right p q) r
  have hqc : q ∣ R.r11 := hr11 ▸ dvd_mul_of_dvd_left (dvd_mul_left q p) r
  have hrc : r ∣ R.r11 := hr11 ▸ dvd_mul_left r (p * q)
  have lp := primitive_lucas_triangles_dvd_gcd_le_one hp R hpos hprim hmag hluc hpc
    h1c h2c h3c h4c h1s h2s h3s h4s
  have lq := primitive_lucas_triangles_dvd_gcd_le_one hq R hpos hprim hmag hluc hqc
    h1c h2c h3c h4c h1s h2s h3s h4s
  have lr := primitive_lucas_triangles_dvd_gcd_le_one hr R hpos hprim hmag hluc hrc
    h1c h2c h3c h4c h1s h2s h3s h4s
  have gd_of : ∀ {A B : ℕ}, 0 < A → A < B → A ^ 2 + B ^ 2 = R.r11 ^ 2 →
      Nat.gcd A B ∣ p * q * r ∧ Nat.gcd A B < p * q * r := by
    intro A B hA hB hc_eq
    have hm : (A, B) ∈ orderedPythagoreanPairs (p * q * r) :=
      mem_orderedPythagoreanPairs.mpr ⟨hA, hB, hr11 ▸ hc_eq⟩
    exact ⟨(gcd_dvd_and_lt_of_mem_orderedPythagoreanPairs hm).2.1,
      (gcd_dvd_and_lt_of_mem_orderedPythagoreanPairs hm).2.2⟩
  have gd1 := gd_of h1A h1B h1c
  have gd2 := gd_of h2A h2B h2c
  have gd3 := gd_of h3A h3B h3c
  have gd4 := gd_of h4A h4B h4c
  have step_nat : ∀ {A B : ℕ} {d : ℤ}, 2 * (A : ℤ) * B = |d| → 2 * A * B = d.natAbs := by
    intro A B d hs
    exact Nat.cast_inj.mp (by rw [Int.natCast_natAbs, ← hs]; push_cast; ring)
  have s1 := step_nat h1s; have s2 := step_nat h2s; have s3 := step_nat h3s; have s4 := step_nat h4s
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnd_s
  rw [← s1, ← s2, ← s3, ← s4] at hnd_s
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hnd_s
  rcases abs_combo u v with ⟨hsum, hdiff⟩ | ⟨hsum, hdiff⟩
  · have k3 : A₃ * B₃ = A₁ * B₁ + A₂ * B₂ := by
      exact_mod_cast (by push_cast; linarith : ((A₃ * B₃ : ℕ) : ℤ) = ((A₁ * B₁ + A₂ * B₂ : ℕ) : ℤ))
    have k4 : A₄ * B₄ = A₁ * B₁ - A₂ * B₂ ∨ A₄ * B₄ = A₂ * B₂ - A₁ * B₁ := by
      rcases hdiff with hd | hd
      · have : A₄ * B₄ + A₂ * B₂ = A₁ * B₁ :=
          by exact_mod_cast (by push_cast; linarith : ((A₄ * B₄ + A₂ * B₂ : ℕ) : ℤ) = ((A₁ * B₁ : ℕ) : ℤ))
        omega
      · have : A₄ * B₄ + A₁ * B₁ = A₂ * B₂ :=
          by exact_mod_cast (by push_cast; linarith : ((A₄ * B₄ + A₁ * B₁ : ℕ) : ℤ) = ((A₂ * B₂ : ℕ) : ℤ))
        omega
    have hstrat := gcd_list_stratification hp hq hr hpq hpr hqr gd1 gd2 gd3 gd4
      (by simpa [List.countP_cons, List.countP_nil] using lp)
      (by simpa [List.countP_cons, List.countP_nil] using lq)
      (by simpa [List.countP_cons, List.countP_nil] using lr)
    exact ⟨A₁, B₁, A₂, B₂, A₃, B₃, A₄, B₄,
      ⟨h1A, h1B, hr11 ▸ h1c⟩, ⟨h2A, h2B, hr11 ▸ h2c⟩,
      ⟨h3A, h3B, hr11 ▸ h3c⟩, ⟨h4A, h4B, hr11 ▸ h4c⟩,
      ⟨n12, n13, n14, n23, n24, n34⟩, k3, k4, hstrat⟩
  · have k3 : A₄ * B₄ = A₁ * B₁ + A₂ * B₂ := by
      exact_mod_cast (by push_cast; linarith : ((A₄ * B₄ : ℕ) : ℤ) = ((A₁ * B₁ + A₂ * B₂ : ℕ) : ℤ))
    have k4 : A₃ * B₃ = A₁ * B₁ - A₂ * B₂ ∨ A₃ * B₃ = A₂ * B₂ - A₁ * B₁ := by
      rcases hdiff with hd | hd
      · have : A₃ * B₃ + A₂ * B₂ = A₁ * B₁ :=
          by exact_mod_cast (by push_cast; linarith : ((A₃ * B₃ + A₂ * B₂ : ℕ) : ℤ) = ((A₁ * B₁ : ℕ) : ℤ))
        omega
      · have : A₃ * B₃ + A₁ * B₁ = A₂ * B₂ :=
          by exact_mod_cast (by push_cast; linarith : ((A₃ * B₃ + A₁ * B₁ : ℕ) : ℤ) = ((A₂ * B₂ : ℕ) : ℤ))
        omega
    have lp_sw : [Nat.gcd A₁ B₁, Nat.gcd A₂ B₂, Nat.gcd A₄ B₄, Nat.gcd A₃ B₃].countP
        (fun g => decide (p ∣ g)) ≤ 1 := by
      simp only [List.countP_cons, List.countP_nil] at lp ⊢; omega
    have lq_sw : [Nat.gcd A₁ B₁, Nat.gcd A₂ B₂, Nat.gcd A₄ B₄, Nat.gcd A₃ B₃].countP
        (fun g => decide (q ∣ g)) ≤ 1 := by
      simp only [List.countP_cons, List.countP_nil] at lq ⊢; omega
    have lr_sw : [Nat.gcd A₁ B₁, Nat.gcd A₂ B₂, Nat.gcd A₄ B₄, Nat.gcd A₃ B₃].countP
        (fun g => decide (r ∣ g)) ≤ 1 := by
      simp only [List.countP_cons, List.countP_nil] at lr ⊢; omega
    have hstrat := gcd_list_stratification hp hq hr hpq hpr hqr gd1 gd2 gd4 gd3 lp_sw lq_sw lr_sw
    exact ⟨A₁, B₁, A₂, B₂, A₄, B₄, A₃, B₃,
      ⟨h1A, h1B, hr11 ▸ h1c⟩, ⟨h2A, h2B, hr11 ▸ h2c⟩,
      ⟨h4A, h4B, hr11 ▸ h4c⟩, ⟨h3A, h3B, hr11 ▸ h3c⟩,
      ⟨n12, n14, n13, n24, n23, fun h => n34 h.symm⟩, k3, k4, hstrat⟩

end MagicSquared.Gaussian.ThreePrimeMagicStratification
