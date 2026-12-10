import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.PushNeg
-- `omega` is provided by Lean core (no `Mathlib.Tactic.Omega` olean exists in this build).

/-!
# p-adic ultrametric valuation facts

For an integer `n`, `vp p n` is the `p`-adic valuation of `|n|`. We prove the strict
ultrametric property, the "one of `u+v`, `u-v` keeps the valuation" property for odd
primes, and the consequence that among `vp u, vp v, vp (u+v), vp (u-v)` the minimum
value appears at least three times (so the four values are never pairwise distinct).
-/

namespace MagicSquared.Ultrametric

/-- `p`-adic valuation of an integer, via its absolute value. -/
def vp (p : ℕ) (n : ℤ) : ℕ := padicValNat p n.natAbs

theorem vp_eq_padicValInt (p : ℕ) (n : ℤ) : vp p n = padicValInt p n := rfl

theorem vp_neg (p : ℕ) (n : ℤ) : vp p (-n) = vp p n := by
  simp [vp]

/-- Divisibility characterisation of `vp` for nonzero integers. -/
theorem pow_dvd_iff_le_vp {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    (p : ℤ) ^ n ∣ a ↔ n ≤ vp p a := by
  haveI := Fact.mk hp
  rw [vp_eq_padicValInt, padicValInt_dvd_iff]
  constructor
  · rintro (h | h)
    · exact absurd h ha
    · exact h
  · exact fun h => Or.inr h

theorem pow_vp_dvd {p : ℕ} (hp : p.Prime) (a : ℤ) : (p : ℤ) ^ vp p a ∣ a := by
  haveI := Fact.mk hp
  exact padicValInt_dvd a

/-- Weak ultrametric inequality. -/
theorem min_le_vp_add {p : ℕ} (hp : p.Prime) {u v : ℤ} (huv : u + v ≠ 0) :
    min (vp p u) (vp p v) ≤ vp p (u + v) := by
  rw [← pow_dvd_iff_le_vp hp huv]
  exact dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans (pow_vp_dvd hp u))
    ((pow_dvd_pow _ (min_le_right _ _)).trans (pow_vp_dvd hp v))

theorem vp_add_le_of_lt {p : ℕ} (hp : p.Prime) {u v : ℤ} (hu : u ≠ 0)
    (_huv : u + v ≠ 0) (hlt : vp p u < vp p v) : vp p (u + v) ≤ vp p u := by
  by_contra h
  push_neg at h
  have h1 : (p : ℤ) ^ (vp p u + 1) ∣ u + v :=
    (pow_dvd_pow _ (by omega)).trans (pow_vp_dvd hp (u + v))
  have h2 : (p : ℤ) ^ (vp p u + 1) ∣ v :=
    (pow_dvd_pow _ (by omega)).trans (pow_vp_dvd hp v)
  have h3 : (p : ℤ) ^ (vp p u + 1) ∣ u := by
    have := dvd_sub h1 h2
    simpa using this
  rw [pow_dvd_iff_le_vp hp hu] at h3
  omega

/-- 1. Strict ultrametric property. -/
theorem vp_add_eq_min_of_ne {p : ℕ} (hp : p.Prime) {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u + v ≠ 0) (hne : vp p u ≠ vp p v) :
    vp p (u + v) = min (vp p u) (vp p v) := by
  have hmin := min_le_vp_add hp huv
  rcases lt_or_gt_of_ne hne with h | h
  · have := vp_add_le_of_lt hp hu huv h
    omega
  · have := vp_add_le_of_lt hp hv (by rwa [add_comm]) h
    rw [add_comm] at this
    omega

theorem vp_two_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : vp p 2 = 0 := by
  unfold vp
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have h1 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using h)
  have h2 := hp.two_le
  omega

/-- 2. For odd primes, equal valuations: one of `u ± v` keeps the valuation. -/
theorem vp_add_or_sub_eq_of_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u v : ℤ}
    (hu : u ≠ 0) (_hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0)
    (heq : vp p u = vp p v) :
    (vp p (u + v) = vp p u ∨ vp p (u - v) = vp p u) ∧
      vp p u ≤ vp p (u + v) ∧ vp p u ≤ vp p (u - v) := by
  have h1 := min_le_vp_add hp hadd
  have h2 := min_le_vp_add hp (u := u) (v := -v) (by rwa [← sub_eq_add_neg])
  rw [vp_neg, ← sub_eq_add_neg] at h2
  rw [← heq, min_self] at h1 h2
  refine ⟨?_, h1, h2⟩
  by_contra hc
  push_neg at hc
  have d1 : (p : ℤ) ^ (vp p u + 1) ∣ u + v :=
    (pow_dvd_pow _ (by omega)).trans (pow_vp_dvd hp (u + v))
  have d2 : (p : ℤ) ^ (vp p u + 1) ∣ u - v :=
    (pow_dvd_pow _ (by omega)).trans (pow_vp_dvd hp (u - v))
  have d3 : (p : ℤ) ^ (vp p u + 1) ∣ 2 * u := by
    have := dvd_add d1 d2
    have e : u + v + (u - v) = 2 * u := by ring
    rwa [e] at this
  have h2u : (2 : ℤ) * u ≠ 0 := mul_ne_zero (by norm_num) hu
  rw [pow_dvd_iff_le_vp hp h2u] at d3
  haveI := Fact.mk hp
  have hm : vp p (2 * u) = vp p 2 + vp p u := by
    simp only [vp_eq_padicValInt]
    exact padicValInt.mul (by norm_num) hu
  rw [hm, vp_two_eq_zero hp hp2] at d3
  omega

/-- 3. The minimum valuation occurs at least three times, and is the minimum. -/
theorem odd_prime_valuation_three_min {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    ([vp p u, vp p v, vp p (u + v), vp p (u - v)].count (min (vp p u) (vp p v)) ≥ 3) ∧
      (∀ x ∈ [vp p u, vp p v, vp p (u + v), vp p (u - v)],
        min (vp p u) (vp p v) ≤ x) := by
  have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
  have hsub' : u + -v ≠ 0 := by rwa [← sub_eq_add_neg]
  by_cases heq : vp p u = vp p v
  · obtain ⟨hor, h1, h2⟩ := vp_add_or_sub_eq_of_eq hp hp2 hu hv hadd hsub heq
    rw [← heq, min_self]
    refine ⟨?_, ?_⟩
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      rcases hor with h | h <;> split_ifs <;> omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · have e1 := vp_add_eq_min_of_ne hp hu hv hadd heq
    have e2 := vp_add_eq_min_of_ne hp hu hnv hsub' (by rwa [vp_neg])
    rw [vp_neg, ← sub_eq_add_neg] at e2
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega

/-- 4. The four valuations are never pairwise distinct. -/
theorem odd_prime_valuation_not_all_distinct {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    ¬ [vp p u, vp p v, vp p (u + v), vp p (u - v)].Nodup := by
  intro hnd
  have h := (odd_prime_valuation_three_min hp hp2 hu hv hadd hsub).1
  have := (List.nodup_iff_count_le_one.mp hnd) (min (vp p u) (vp p v))
  omega

/-- Strengthening of 4: the four valuations take at most two distinct values
(so in particular there are never three distinct values). -/
theorem odd_prime_valuation_at_most_two_values {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    ∃ b : ℕ, ∀ x ∈ [vp p u, vp p v, vp p (u + v), vp p (u - v)],
      x = min (vp p u) (vp p v) ∨ x = b := by
  have h := (odd_prime_valuation_three_min hp hp2 hu hv hadd hsub).1
  generalize min (vp p u) (vp p v) = a at h ⊢
  generalize vp p u = w at h ⊢
  generalize vp p v = x at h ⊢
  generalize vp p (u + v) = y at h ⊢
  generalize vp p (u - v) = z at h ⊢
  simp only [List.count_cons, List.count_nil, beq_iff_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  by_cases hw : w = a
  · by_cases hx : x = a
    · by_cases hy : y = a
      · refine ⟨z, ?_⟩
        rintro t (rfl | rfl | rfl | rfl) <;> simp_all
      · refine ⟨y, ?_⟩
        rintro t (rfl | rfl | rfl | rfl) <;> split_ifs at h <;> simp_all
    · refine ⟨x, ?_⟩
      rintro t (rfl | rfl | rfl | rfl) <;> split_ifs at h <;> simp_all
  · refine ⟨w, ?_⟩
    rintro t (rfl | rfl | rfl | rfl) <;> split_ifs at h <;> simp_all

end MagicSquared.Ultrametric
