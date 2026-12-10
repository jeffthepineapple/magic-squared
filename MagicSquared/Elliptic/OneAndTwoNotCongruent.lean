import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fermat Non-Congruence of `1` and `2`

This file proves the classical Fermat non-congruence of `2` and `1` in both integer-scaled
3-term arithmetic progression (3-AP) form and rational congruent-number elliptic curve form:

1. **Non-congruence of `2` (`two_not_congruent_three_ap`, `two_not_congruent_curve`)**:
   Using `not_fermat_42` from `Mathlib.NumberTheory.FLT.Four`, there do not exist positive
   integers `x, c, z, k` with `c ^ 2 - 2 * k ^ 2 = x ^ 2` and `c ^ 2 + 2 * k ^ 2 = z ^ 2`, and
   `E_2 : Y ^ 2 = X ^ 3 - 4 * X` has no rational point `(X, Y)` with `Y ≠ 0`.
2. **Non-congruence of `1` (`one_not_congruent_three_ap`, `one_not_congruent_curve`)**:
   By Fermat infinite descent, there do not exist positive integers `x, c, z, k` with
   `c ^ 2 - k ^ 2 = x ^ 2` and `c ^ 2 + k ^ 2 = z ^ 2`, `E_1 : Y ^ 2 = X ^ 3 - X` has no rational
   point `(X, Y)` with `Y ≠ 0`, and `a ^ 4 - b ^ 4 ≠ c ^ 2` for nonzero `a, b, c : ℤ`.
-/

namespace MagicSquared.Elliptic.OneAndTwoNotCongruent

private theorem pos_of_mul_eq_left {a b m : ℕ} (hm : 0 < m) (h : m = a * b) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at h; omega
  · exact ha

private theorem pos_of_mul_eq_right {a b m : ℕ} (hm : 0 < m) (h : m = a * b) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at h; omega
  · exact hb

private theorem lt_of_sq_lt_sq {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge
  have hle : b ≤ a := Nat.le_of_not_lt hge
  have hpow : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hle 2
  omega

private theorem sq_mod_four_eq_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> · rw [sq, Nat.mul_mod, h]; omega

/-- Coprime natural numbers with square product are each squares. -/
theorem nat_sq_of_coprime {p q k : ℕ} (hcop : Nat.Coprime p q) (hprod : p * q = k ^ 2) :
    ∃ a b : ℕ, p = a ^ 2 ∧ q = b ^ 2 := by
  have one_side : ∀ {u v : ℕ}, Nat.Coprime u v → u * v = k ^ 2 → ∃ a : ℕ, u = a ^ 2 := by
    intro u v hc hp
    have hgcd : Int.gcd (u : ℤ) (v : ℤ) = 1 := hc
    have heq : (u : ℤ) * (v : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hp
    obtain ⟨a0, ha0 | ha0⟩ := Int.sq_of_gcd_eq_one hgcd heq
    · refine ⟨a0.natAbs, ?_⟩
      have hcast : ((u : ℕ) : ℤ) = ((a0.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; simp only [sq_abs]; exact ha0
      exact Int.ofNat_inj.mp hcast
    · have hu_nn : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
      have hu0 : (u : ℤ) = 0 := by linarith [sq_nonneg a0]
      exact ⟨0, by exact_mod_cast hu0⟩
  obtain ⟨a, ha⟩ := one_side hcop hprod
  obtain ⟨b, hb⟩ := one_side hcop.symm (by rw [mul_comm]; exact hprod)
  exact ⟨a, b, ha, hb⟩

/-- No positive natural number `b` satisfies `a ^ 2 = 2 * b ^ 2`. -/
theorem nat_sq_ne_two_mul_sq {a b : ℕ} (hb : 0 < b) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right a hb)
  have h' : a' ^ 2 = 2 * b' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg (n := 2))
    linear_combination h
  have ha2 : 2 ∣ a' := by
    rcases Nat.mod_two_eq_zero_or_one a' with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have : a' ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h1]
      omega
  rcases ha2 with ⟨m, rfl⟩
  have hb2 : 2 ∣ b' := by
    have : b' ^ 2 = 2 * m ^ 2 := by linarith
    rcases Nat.mod_two_eq_zero_or_one b' with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have : b' ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h1]
      omega
  have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨m, rfl⟩ hb2
  omega

/-- Over `ℤ`, `a ^ 2 ≠ 2 * b ^ 2` whenever `b ≠ 0`. -/
theorem int_sq_ne_two_mul_sq {a b : ℤ} (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  apply nat_sq_ne_two_mul_sq (a := a.natAbs) (Int.natAbs_pos.mpr hb)
  have hcast : ((a.natAbs ^ 2 : ℕ) : ℤ) = ((2 * b.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast; simp only [sq_abs]; exact h
  exact Int.ofNat_inj.mp hcast

/-- Natural-number form of Fermat's non-congruence of `2`. -/
theorem two_not_congruent_three_ap_nat :
    ¬ ∃ x c z k : ℕ, 0 < x ∧ 0 < c ∧ 0 < z ∧ 0 < k ∧
      x ^ 2 + 2 * k ^ 2 = c ^ 2 ∧ c ^ 2 + 2 * k ^ 2 = z ^ 2 := by
  rintro ⟨x, c, z, k, hx, _hc, _hz, hk, hxc, hcz⟩
  have hxz_sum : x ^ 2 + z ^ 2 = 2 * c ^ 2 := by linarith
  have hk2_pos : 0 < k ^ 2 := Nat.pow_pos hk
  have hxz_lt : x < z := lt_of_sq_lt_sq (by omega)
  have hsame : x % 2 = z % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2
    · omega
    · exfalso
      have : (x ^ 2 + z ^ 2) % 2 = 1 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod x, Nat.mul_mod z, hx2, hz2]
      omega
    · exfalso
      have : (x ^ 2 + z ^ 2) % 2 = 1 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod x, Nat.mul_mod z, hx2, hz2]
      omega
    · omega
  obtain ⟨p, hp_mul⟩ : ∃ p, 2 * p = z - x := ⟨(z - x) / 2, by omega⟩
  obtain ⟨q, hq_mul⟩ : ∃ q, 2 * q = z + x := ⟨(z + x) / 2, by omega⟩
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hx_eq : x + p = q := by omega
  have hz_eq : z = q + p := by omega
  have hpq_sq : p ^ 2 + q ^ 2 = c ^ 2 := by
    have h2 : 2 * (p ^ 2 + q ^ 2) = 2 * c ^ 2 := by
      calc 2 * (p ^ 2 + q ^ 2) = x ^ 2 + ((x + p) + p) ^ 2 := by rw [← hx_eq]; ring
        _ = x ^ 2 + z ^ 2 := by rw [hx_eq, ← hz_eq]
        _ = 2 * c ^ 2 := hxz_sum
    omega
  have hpq_prod : p * q = k ^ 2 := by
    have h4 : 4 * (p * q) = 4 * k ^ 2 := by
      have hdiff : x ^ 2 + 4 * (p * q) = z ^ 2 := by
        rw [hz_eq, ← hx_eq]; ring
      linarith
    omega
  obtain ⟨g, p', q', hg, hcop, hp_def, hq_def⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q hp_pos)
  have hp'_pos : 0 < p' := pos_of_mul_eq_left hp_pos hp_def
  have hq'_pos : 0 < q' := pos_of_mul_eq_left hq_pos hq_def
  obtain ⟨k', hk_def⟩ : g ∣ k := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    ⟨p' * q', by rw [← hpq_prod, hp_def, hq_def]; ring⟩
  have hp'q'_prod : p' * q' = k' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg (n := 2))
    calc p' * q' * g ^ 2 = p * q := by rw [hp_def, hq_def]; ring
      _ = k' ^ 2 * g ^ 2 := by rw [hpq_prod, hk_def]; ring
  obtain ⟨c', hc_def⟩ : g ∣ c := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    ⟨p' ^ 2 + q' ^ 2, by rw [← hpq_sq, hp_def, hq_def]; ring⟩
  have hp'q'_sq : p' ^ 2 + q' ^ 2 = c' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg (n := 2))
    calc (p' ^ 2 + q' ^ 2) * g ^ 2 = p ^ 2 + q ^ 2 := by rw [hp_def, hq_def]; ring
      _ = c' ^ 2 * g ^ 2 := by rw [hpq_sq, hc_def]; ring
  obtain ⟨a, b, ha_eq, hb_eq⟩ := nat_sq_of_coprime hcop hp'q'_prod
  have ha_pos : 0 < a := pos_of_mul_eq_left hp'_pos (by rw [ha_eq, sq])
  have hb_pos : 0 < b := pos_of_mul_eq_left hq'_pos (by rw [hb_eq, sq])
  have hf42 : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c' : ℤ) ^ 2 := by
    have hnat : a ^ 4 + b ^ 4 = c' ^ 2 := by
      calc a ^ 4 + b ^ 4 = p' ^ 2 + q' ^ 2 := by rw [ha_eq, hb_eq]; ring
        _ = c' ^ 2 := hp'q'_sq
    exact_mod_cast hnat
  exact not_fermat_42 (Int.natCast_ne_zero.mpr (Nat.ne_of_gt ha_pos))
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hb_pos)) hf42

/-- Fermat's non-congruence of `2` in integer-scaled 3-AP form: there do not exist positive
integers `x, c, z, k` with `c ^ 2 - 2 * k ^ 2 = x ^ 2` and `c ^ 2 + 2 * k ^ 2 = z ^ 2`. -/
theorem two_not_congruent_three_ap :
    ¬ ∃ x c z k : ℤ, 0 < x ∧ 0 < c ∧ 0 < z ∧ 0 < k ∧
      c ^ 2 - 2 * k ^ 2 = x ^ 2 ∧ c ^ 2 + 2 * k ^ 2 = z ^ 2 := by
  rintro ⟨x, c, z, k, hx, hc, hz, hk, hminus, hplus⟩
  exact two_not_congruent_three_ap_nat ⟨x.natAbs, c.natAbs, z.natAbs, k.natAbs,
    Int.natAbs_pos.mpr (ne_of_gt hx), Int.natAbs_pos.mpr (ne_of_gt hc),
    Int.natAbs_pos.mpr (ne_of_gt hz), Int.natAbs_pos.mpr (ne_of_gt hk),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith)⟩

/-- General integer 3-AP impossibility for `d = 2` (`k ≠ 0`). -/
theorem two_not_congruent_three_ap_int_general {x c z k : ℤ} (hk : k ≠ 0)
    (hminus : c ^ 2 - 2 * k ^ 2 = x ^ 2) (hplus : c ^ 2 + 2 * k ^ 2 = z ^ 2) : False := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc_ne : c ≠ 0 := by intro h; subst h; linarith [sq_nonneg x]
  have hz_ne : z ≠ 0 := by intro h; subst h; linarith [sq_nonneg c]
  have hx_ne : x ≠ 0 := by
    intro h; subst h; exact int_sq_ne_two_mul_sq (a := c) hk (by linear_combination hminus)
  exact two_not_congruent_three_ap ⟨|x|, |c|, |z|, |k|,
    abs_pos.mpr hx_ne, abs_pos.mpr hc_ne, abs_pos.mpr hz_ne, abs_pos.mpr hk,
    by simp only [sq_abs]; exact hminus, by simp only [sq_abs]; exact hplus⟩

private theorem mul_eq_mul_param {m n r s : ℕ} (hm : 0 < m) (_hn : 0 < n) (_hr : 0 < r) (hs : 0 < s)
    (heq : m * n = r * s) (hcop : Nat.Coprime m n) :
    ∃ a b d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧
      Nat.Coprime d e ∧ Nat.Coprime a b ∧
      m = d * a ∧ r = e * a ∧ s = d * b ∧ n = e * b := by
  obtain ⟨a, d, e, ha_pos, hcop_de, hm_da, hr_ea⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left r hm)
  have hd_pos : 0 < d := pos_of_mul_eq_left hm hm_da
  have he_pos : 0 < e := pos_of_mul_eq_left _hr hr_ea
  have hdn_es : d * n = e * s := by
    apply Nat.eq_of_mul_eq_mul_left ha_pos
    calc a * (d * n) = m * n := by rw [hm_da]; ring
      _ = r * s := heq
      _ = a * (e * s) := by rw [hr_ea]; ring
  obtain ⟨b, hs_db⟩ : d ∣ s := hcop_de.dvd_of_dvd_mul_left ⟨n, hdn_es.symm⟩
  have hb_pos : 0 < b := pos_of_mul_eq_right hs hs_db
  have hn_eb : n = e * b := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    calc d * n = e * s := hdn_es
      _ = d * (e * b) := by rw [hs_db]; ring
  have hcop_ab : Nat.Coprime a b :=
    Nat.Coprime.of_dvd ⟨d, by rw [hm_da, mul_comm]⟩ ⟨e, by rw [hn_eb, mul_comm]⟩ hcop
  exact ⟨a, b, d, e, ha_pos, hb_pos, hd_pos, he_pos, hcop_de, hcop_ab, hm_da, hr_ea, hs_db, hn_eb⟩

private theorem one_ap_coprime_descent {x c z k : ℕ}
    (hx : 0 < x) (hc : 0 < c) (_hz : 0 < z) (hk : 0 < k) (hcop_ck : Nat.Coprime c k)
    (hxc : x ^ 2 + k ^ 2 = c ^ 2) (hcz : c ^ 2 + k ^ 2 = z ^ 2) :
    ∃ x' c' z' k' : ℕ, 0 < x' ∧ 0 < c' ∧ 0 < z' ∧ 0 < k' ∧ c' < c ∧
      x' ^ 2 + k' ^ 2 = c' ^ 2 ∧ c' ^ 2 + k' ^ 2 = z' ^ 2 := by
  have hk_mod2 : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · exact hk0
    · exfalso
      have hk4 : k ^ 2 % 4 = 1 := by
        have h : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rcases h with h | h <;> rw [sq, Nat.mul_mod, h]
      have hx4 := sq_mod_four_eq_zero_or_one x
      have hc4 := sq_mod_four_eq_zero_or_one c
      have hz4 := sq_mod_four_eq_zero_or_one z
      omega
  have hc_mod2 : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · exfalso
      have h2 : 2 ∣ 1 := hcop_ck.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hc0) (Nat.dvd_of_mod_eq_zero hk_mod2)
      omega
    · exact hc1
  have hx_mod2 : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
    · exfalso
      have : (x ^ 2 + k ^ 2) % 2 = 0 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod x, Nat.mul_mod k, hx0, hk_mod2]
      have : c ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hc_mod2]
      omega
    · exact hx1
  have hz_mod2 : z % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
    · exfalso
      have : (c ^ 2 + k ^ 2) % 2 = 1 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod c, Nat.mul_mod k, hc_mod2, hk_mod2]
      have : z ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hz0]
      omega
    · exact hz1
  have hk2_pos : 0 < k ^ 2 := Nat.pow_pos hk
  have hxc_lt : x < c := lt_of_sq_lt_sq (by omega)
  have hcz_lt : c < z := lt_of_sq_lt_sq (by omega)
  obtain ⟨u₁, hu1_eq⟩ : ∃ u₁, 2 * u₁ = c + x := ⟨(c + x) / 2, by omega⟩
  obtain ⟨v₁, hv1_eq⟩ : ∃ v₁, 2 * v₁ = c - x := ⟨(c - x) / 2, by omega⟩
  obtain ⟨u₂, hu2_eq⟩ : ∃ u₂, 2 * u₂ = z + c := ⟨(z + c) / 2, by omega⟩
  obtain ⟨v₂, hv2_eq⟩ : ∃ v₂, 2 * v₂ = z - c := ⟨(z - c) / 2, by omega⟩
  obtain ⟨k', hk'_eq⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
  have hv1_pos : 0 < v₁ := by omega
  have hu1_pos : 0 < u₁ := by omega
  have hv2_pos : 0 < v₂ := by omega
  have hu2_pos : 0 < u₂ := by omega
  have hc_u1v1 : u₁ + v₁ = c := by omega
  have hx_u1v1 : v₁ + x = u₁ := by omega
  have hz_u2v2 : u₂ + v₂ = z := by omega
  have hc_u2v2 : v₂ + c = u₂ := by omega
  have hu1v1_prod : u₁ * v₁ = k' ^ 2 := by
    have h4 : 4 * (u₁ * v₁) = 4 * k' ^ 2 := by
      have hdiff : x ^ 2 + 4 * (u₁ * v₁) = c ^ 2 := by
        rw [← hc_u1v1, ← hx_u1v1]; ring
      have hk2_eq : k ^ 2 = 4 * k' ^ 2 := by rw [hk'_eq]; ring
      linarith
    omega
  have hu2v2_prod : u₂ * v₂ = k' ^ 2 := by
    have h4 : 4 * (u₂ * v₂) = 4 * k' ^ 2 := by
      have hdiff : c ^ 2 + 4 * (u₂ * v₂) = z ^ 2 := by
        rw [← hz_u2v2, ← hc_u2v2]; ring
      have hk2_eq : k ^ 2 = 4 * k' ^ 2 := by rw [hk'_eq]; ring
      linarith
    omega
  have hcop1 : Nat.Coprime u₁ v₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdu : Nat.gcd u₁ v₁ ∣ u₁ := Nat.gcd_dvd_left u₁ v₁
    have hdv : Nat.gcd u₁ v₁ ∣ v₁ := Nat.gcd_dvd_right u₁ v₁
    have hdc : Nat.gcd u₁ v₁ ∣ c := hc_u1v1 ▸ Nat.dvd_add hdu hdv
    have hdk' : Nat.gcd u₁ v₁ ∣ k' := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hu1v1_prod, sq]
      exact mul_dvd_mul hdu hdv
    exact Nat.eq_one_of_dvd_coprimes hcop_ck hdc (hk'_eq ▸ dvd_mul_of_dvd_right hdk' 2)
  have hcop2 : Nat.Coprime u₂ v₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdu : Nat.gcd u₂ v₂ ∣ u₂ := Nat.gcd_dvd_left u₂ v₂
    have hdv : Nat.gcd u₂ v₂ ∣ v₂ := Nat.gcd_dvd_right u₂ v₂
    have hdc : Nat.gcd u₂ v₂ ∣ c := by
      have hsub : u₂ - v₂ = c := by omega
      exact hsub ▸ Nat.dvd_sub' hdu hdv
    have hdk' : Nat.gcd u₂ v₂ ∣ k' := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hu2v2_prod, sq]
      exact mul_dvd_mul hdu hdv
    exact Nat.eq_one_of_dvd_coprimes hcop_ck hdc (hk'_eq ▸ dvd_mul_of_dvd_right hdk' 2)
  obtain ⟨m, n, hm_sq, hn_sq⟩ := nat_sq_of_coprime hcop1 hu1v1_prod
  obtain ⟨r, s, hr_sq, hs_sq⟩ := nat_sq_of_coprime hcop2 hu2v2_prod
  have hm_pos : 0 < m := pos_of_mul_eq_left hu1_pos (by rw [hm_sq, sq])
  have hn_pos : 0 < n := pos_of_mul_eq_left hv1_pos (by rw [hn_sq, sq])
  have hr_pos : 0 < r := pos_of_mul_eq_left hu2_pos (by rw [hr_sq, sq])
  have hs_pos : 0 < s := pos_of_mul_eq_left hv2_pos (by rw [hs_sq, sq])
  have hmn_rs : m * n = r * s := by
    apply Nat.pow_left_injective two_ne_zero
    calc (m * n) ^ 2 = u₁ * v₁ := by rw [hm_sq, hn_sq]; ring
      _ = u₂ * v₂ := hu1v1_prod.trans hu2v2_prod.symm
      _ = (r * s) ^ 2 := by rw [hr_sq, hs_sq]; ring
  have hcop_mn : Nat.Coprime m n := by
    have : Nat.Coprime (m ^ 2) (n ^ 2) := by rwa [← hm_sq, ← hn_sq]
    exact (Nat.coprime_pow_left_iff (by norm_num) m _).mp
      ((Nat.coprime_pow_right_iff (by norm_num) _ n).mp this)
  obtain ⟨a, b, d, e, ha_pos, hb_pos, hd_pos, he_pos, hcop_de, hcop_ab,
    hm_da, hr_ea, hs_db, hn_eb⟩ := mul_eq_mul_param hm_pos hn_pos hr_pos hs_pos hmn_rs hcop_mn
  have hc_mn : (d * a) ^ 2 + (e * b) ^ 2 = c := by rw [← hm_da, ← hn_eb, ← hm_sq, ← hn_sq, hc_u1v1]
  have hrel : (d * a) ^ 2 + (e * b) ^ 2 + (d * b) ^ 2 = (e * a) ^ 2 := by
    rw [hc_mn, ← hs_db, ← hr_ea, ← hs_sq, ← hr_sq, ← hc_u2v2]; ring
  have hd2_le_e2 : d ^ 2 ≤ e ^ 2 := by
    have hmul : d ^ 2 * a ^ 2 ≤ e ^ 2 * a ^ 2 := by
      have : (d * a) ^ 2 ≤ (e * a) ^ 2 := by omega
      rwa [mul_pow, mul_pow] at this
    exact le_of_mul_le_mul_right hmul (Nat.pow_pos ha_pos (n := 2))
  have ha2_ed : a ^ 2 * (e ^ 2 - d ^ 2) = b ^ 2 * (e ^ 2 + d ^ 2) := by
    zify [hd2_le_e2] at hrel ⊢; linarith
  obtain ⟨t, ht_add⟩ : a ^ 2 ∣ e ^ 2 + d ^ 2 :=
    (hcop_ab.pow 2 2).dvd_of_dvd_mul_left ⟨e ^ 2 - d ^ 2, ha2_ed.symm⟩
  have he2d2_pos : 0 < e ^ 2 + d ^ 2 := Nat.add_pos_left (Nat.pow_pos he_pos) _
  have ht_pos : 0 < t := pos_of_mul_eq_right he2d2_pos ht_add
  have ht_sub : e ^ 2 - d ^ 2 = b ^ 2 * t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ha_pos (n := 2))
    calc a ^ 2 * (e ^ 2 - d ^ 2) = b ^ 2 * (a ^ 2 * t) := by rw [ha2_ed, ht_add]
      _ = a ^ 2 * (b ^ 2 * t) := by ring
  have ht_dvd_2e2 : t ∣ 2 * e ^ 2 := by
    refine ⟨a ^ 2 + b ^ 2, ?_⟩
    have hsum : 2 * e ^ 2 = a ^ 2 * t + b ^ 2 * t := by omega
    rw [hsum]; ring
  have ht_dvd_2d2 : t ∣ 2 * d ^ 2 := by
    refine ⟨a ^ 2 - b ^ 2, ?_⟩
    rw [mul_comm t, Nat.sub_mul]
    omega
  have ht_dvd_2 : t ∣ 2 := by
    have hgcd2 : Nat.gcd (2 * e ^ 2) (2 * d ^ 2) = 2 := by
      rw [Nat.gcd_mul_left, (hcop_de.symm.pow 2 2).gcd_eq_one, mul_one]
    exact hgcd2 ▸ Nat.dvd_gcd ht_dvd_2e2 ht_dvd_2d2
  have ht_le_2 : t ≤ 2 := Nat.le_of_dvd (by norm_num) ht_dvd_2
  have hda_pos : 0 < (d * a) ^ 2 := Nat.pow_pos (Nat.mul_pos hd_pos ha_pos)
  have heb_pos : 0 < (e * b) ^ 2 := Nat.pow_pos (Nat.mul_pos he_pos hb_pos)
  have he_le_eb2 : e ≤ (e * b) ^ 2 :=
    le_trans (Nat.le_mul_of_pos_right e hb_pos) (Nat.le_self_pow two_ne_zero _)
  have ha_le_da2 : a ≤ (d * a) ^ 2 :=
    le_trans (Nat.le_mul_of_pos_left a hd_pos) (Nat.le_self_pow two_ne_zero _)
  have ht_cases : t = 1 ∨ t = 2 := by omega
  rcases ht_cases with rfl | rfl
  · exact ⟨b, e, a, d, hb_pos, he_pos, ha_pos, hd_pos, by omega, by omega, by linarith⟩
  · exact ⟨d, a, e, b, hd_pos, ha_pos, he_pos, hb_pos, by omega, by omega, by omega⟩

/-- Natural-number form of Fermat's non-congruence of `1`. -/
theorem one_not_congruent_three_ap_nat :
    ¬ ∃ x c z k : ℕ, 0 < x ∧ 0 < c ∧ 0 < z ∧ 0 < k ∧
      x ^ 2 + k ^ 2 = c ^ 2 ∧ c ^ 2 + k ^ 2 = z ^ 2 := by
  suffices hdesc : ∀ c : ℕ, ∀ x z k : ℕ,
      0 < x → 0 < c → 0 < z → 0 < k →
      x ^ 2 + k ^ 2 = c ^ 2 → c ^ 2 + k ^ 2 = z ^ 2 → False by
    rintro ⟨x, c, z, k, hx, hc, hz, hk, hxc, hcz⟩
    exact hdesc c x z k hx hc hz hk hxc hcz
  intro c
  induction' c using Nat.strong_induction_on with c ih
  intro x z k hx hc hz hk hxc hcz
  obtain ⟨g, c1, k1, hg_pos, hcop_ck1, hc_def, hk_def⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left k hc)
  have hc1_pos : 0 < c1 := pos_of_mul_eq_left hc hc_def
  have hk1_pos : 0 < k1 := pos_of_mul_eq_left hk hk_def
  have hle_kc : k1 ^ 2 ≤ c1 ^ 2 := by
    have : k1 ^ 2 * g ^ 2 ≤ c1 ^ 2 * g ^ 2 := by
      calc k1 ^ 2 * g ^ 2 = k ^ 2 := by rw [hk_def]; ring
        _ ≤ x ^ 2 + k ^ 2 := Nat.le_add_left _ _
        _ = c1 ^ 2 * g ^ 2 := by rw [hxc, hc_def]; ring
    exact le_of_mul_le_mul_right this (Nat.pow_pos hg_pos (n := 2))
  obtain ⟨x1, hx_def⟩ : g ∣ x := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    refine ⟨c1 ^ 2 - k1 ^ 2, ?_⟩
    have hx_eq : x ^ 2 + (k1 * g) ^ 2 = (c1 * g) ^ 2 := by rwa [← hk_def, ← hc_def]
    zify [hle_kc] at hx_eq ⊢; linarith
  obtain ⟨z1, hz_def⟩ : g ∣ z := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    ⟨c1 ^ 2 + k1 ^ 2, by rw [← hcz, hc_def, hk_def]; ring⟩
  have hx1_pos : 0 < x1 := pos_of_mul_eq_right hx hx_def
  have hz1_pos : 0 < z1 := pos_of_mul_eq_right hz hz_def
  have hxc1 : x1 ^ 2 + k1 ^ 2 = c1 ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos (n := 2))
    calc g ^ 2 * (x1 ^ 2 + k1 ^ 2) = x ^ 2 + k ^ 2 := by rw [hx_def, hk_def]; ring
      _ = g ^ 2 * c1 ^ 2 := by rw [hxc, hc_def]; ring
  have hcz1 : c1 ^ 2 + k1 ^ 2 = z1 ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos (n := 2))
    calc g ^ 2 * (c1 ^ 2 + k1 ^ 2) = c ^ 2 + k ^ 2 := by rw [hc_def, hk_def]; ring
      _ = g ^ 2 * z1 ^ 2 := by rw [hcz, hz_def]; ring
  have hc1_le : c1 ≤ c := by rw [hc_def]; exact Nat.le_mul_of_pos_right c1 hg_pos
  obtain ⟨x2, c2, z2, k2, hx2, hc2, hz2, hk2, hc2_lt, hxc2, hcz2⟩ :=
    one_ap_coprime_descent hx1_pos hc1_pos hz1_pos hk1_pos hcop_ck1 hxc1 hcz1
  exact ih c2 (lt_of_lt_of_le hc2_lt hc1_le) x2 z2 k2 hx2 hc2 hz2 hk2 hxc2 hcz2

/-- Fermat's non-congruence of `1` in integer-scaled 3-AP form. -/
theorem one_not_congruent_three_ap :
    ¬ ∃ x c z k : ℤ, 0 < x ∧ 0 < c ∧ 0 < z ∧ 0 < k ∧
      c ^ 2 - k ^ 2 = x ^ 2 ∧ c ^ 2 + k ^ 2 = z ^ 2 := by
  rintro ⟨x, c, z, k, hx, hc, hz, hk, hminus, hplus⟩
  exact one_not_congruent_three_ap_nat ⟨x.natAbs, c.natAbs, z.natAbs, k.natAbs,
    Int.natAbs_pos.mpr (ne_of_gt hx), Int.natAbs_pos.mpr (ne_of_gt hc),
    Int.natAbs_pos.mpr (ne_of_gt hz), Int.natAbs_pos.mpr (ne_of_gt hk),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith)⟩

/-- General integer 3-AP impossibility for `d = 1` (`k ≠ 0`). -/
theorem one_not_congruent_three_ap_int_general {x c z k : ℤ} (hk : k ≠ 0)
    (hminus : c ^ 2 - k ^ 2 = x ^ 2) (hplus : c ^ 2 + k ^ 2 = z ^ 2) : False := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc_ne : c ≠ 0 := by intro h; subst h; linarith [sq_nonneg x]
  have hz_ne : z ≠ 0 := by intro h; subst h; linarith [sq_nonneg c]
  have hx_ne : x ≠ 0 := by
    intro h; subst h; exact int_sq_ne_two_mul_sq (a := z) hk (by linear_combination hplus.symm + hminus)
  exact one_not_congruent_three_ap ⟨|x|, |c|, |z|, |k|,
    abs_pos.mpr hx_ne, abs_pos.mpr hc_ne, abs_pos.mpr hz_ne, abs_pos.mpr hk,
    by simp only [sq_abs]; exact hminus, by simp only [sq_abs]; exact hplus⟩

/-- Bachet-Fermat reduction from any non-2-torsion rational point `(X, Y)` on
`E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X` (`Y ≠ 0`) to a non-degenerate integer-scaled 3-AP. -/
theorem congruent_curve_rat_to_int_three_ap (d : ℤ) {X Y : ℚ}
    (hcurve : Y ^ 2 = X ^ 3 - (d : ℚ) ^ 2 * X) (hY : Y ≠ 0) :
    ∃ x c z k : ℤ, k ≠ 0 ∧ c ^ 2 - d * k ^ 2 = x ^ 2 ∧ c ^ 2 + d * k ^ 2 = z ^ 2 := by
  have hdx_ne : (X.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Rat.den_nz X)
  have hdy_ne : (Y.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Rat.den_nz Y)
  have hny_ne : Y.num ≠ 0 := by
    intro h0; apply hY; rw [← Rat.num_div_den Y, h0]; simp
  let u : ℤ := X.num * (Y.den : ℤ)
  let v : ℤ := Y.num * (X.den : ℤ)
  let s : ℤ := (X.den : ℤ) * (Y.den : ℤ)
  have hs_ne : s ≠ 0 := mul_ne_zero hdx_ne hdy_ne
  have hv_ne : v ≠ 0 := mul_ne_zero hny_ne hdx_ne
  have hdx_q : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz X)
  have hdy_q : (Y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz Y)
  have hs_q : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs_ne
  have hX_eq : X = (u : ℚ) / (s : ℚ) := by
    rw [← Rat.num_div_den X]
    change (X.num : ℚ) / (X.den : ℚ) = ((X.num * (Y.den : ℤ) : ℤ) : ℚ) /
      (((X.den : ℤ) * (Y.den : ℤ) : ℤ) : ℚ)
    push_cast; field_simp [hdx_q, hdy_q]; ring
  have hY_eq : Y = (v : ℚ) / (s : ℚ) := by
    rw [← Rat.num_div_den Y]
    change (Y.num : ℚ) / (Y.den : ℚ) = ((Y.num * (X.den : ℤ) : ℤ) : ℚ) /
      (((X.den : ℤ) * (Y.den : ℤ) : ℤ) : ℚ)
    push_cast; field_simp [hdx_q, hdy_q]; ring
  have hhom_q : ((s * v ^ 2 : ℤ) : ℚ) = ((u ^ 3 - d ^ 2 * u * s ^ 2 : ℤ) : ℚ) := by
    push_cast
    calc
      (s : ℚ) * (v : ℚ) ^ 2 = (s : ℚ) ^ 3 * ((v : ℚ) / (s : ℚ)) ^ 2 := by
        field_simp [hs_q]; ring
      _ = (s : ℚ) ^ 3 * Y ^ 2 := by rw [← hY_eq]
      _ = (s : ℚ) ^ 3 * (X ^ 3 - (d : ℚ) ^ 2 * X) := by rw [hcurve]
      _ = (s : ℚ) ^ 3 * (((u : ℚ) / (s : ℚ)) ^ 3 - (d : ℚ) ^ 2 * ((u : ℚ) / (s : ℚ))) := by
        rw [hX_eq]
      _ = (u : ℚ) ^ 3 - (d : ℚ) ^ 2 * (u : ℚ) * (s : ℚ) ^ 2 := by
        field_simp [hs_q]; ring
  have hhom : s * v ^ 2 = u ^ 3 - d ^ 2 * u * s ^ 2 := Int.cast_injective hhom_q
  exact ⟨u ^ 2 - 2 * d * u * s - d ^ 2 * s ^ 2,
    u ^ 2 + d ^ 2 * s ^ 2,
    u ^ 2 + 2 * d * u * s - d ^ 2 * s ^ 2,
    2 * s * v,
    mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) hv_ne,
    by linear_combination -4 * d * s * hhom,
    by linear_combination 4 * d * s * hhom⟩

/-- No rational point `(X, Y)` with `Y ≠ 0` exists on `E_2 : Y ^ 2 = X ^ 3 - 4 * X`. -/
theorem two_not_congruent_curve :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 4 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hcurve2 : Y ^ 2 = X ^ 3 - ((2 : ℤ) : ℚ) ^ 2 * X := by push_cast; linarith
  obtain ⟨x, c, z, k, hk, hminus, hplus⟩ := congruent_curve_rat_to_int_three_ap 2 hcurve2 hY
  exact two_not_congruent_three_ap_int_general hk hminus hplus

/-- Integral corollary on `E_2 : Y ^ 2 = X ^ 3 - 4 * X`. -/
theorem two_not_congruent_curve_int :
    ¬ ∃ X Y : ℤ, Y ^ 2 = X ^ 3 - 4 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  exact two_not_congruent_curve ⟨(X : ℚ), (Y : ℚ), by exact_mod_cast hcurve, Int.cast_ne_zero.mpr hY⟩

/-- Complete classification of rational points on `E_2 : Y ^ 2 = X ^ 3 - 4 * X`. -/
theorem rational_points_E2_iff (X Y : ℚ) :
    Y ^ 2 = X ^ 3 - 4 * X ↔ Y = 0 ∧ (X = 0 ∨ X = 2 ∨ X = -2) := by
  constructor
  · intro hcurve
    have hY : Y = 0 := by by_contra hne; exact two_not_congruent_curve ⟨X, Y, hcurve, hne⟩
    have hfac : X * (X - 2) * (X + 2) = 0 := by linear_combination -hcurve + Y * hY
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | hm2
      · exact ⟨hY, Or.inl h0⟩
      · exact ⟨hY, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨hY, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨rfl, rfl | rfl | rfl⟩ <;> ring

/-- No rational point `(X, Y)` with `Y ≠ 0` exists on `E_1 : Y ^ 2 = X ^ 3 - X`. -/
theorem one_not_congruent_curve :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hcurve1 : Y ^ 2 = X ^ 3 - ((1 : ℤ) : ℚ) ^ 2 * X := by push_cast; linarith
  obtain ⟨x, c, z, k, hk, hminus, hplus⟩ := congruent_curve_rat_to_int_three_ap 1 hcurve1 hY
  have hminus' : c ^ 2 - k ^ 2 = x ^ 2 := by linarith
  have hplus' : c ^ 2 + k ^ 2 = z ^ 2 := by linarith
  exact one_not_congruent_three_ap_int_general hk hminus' hplus'

/-- Integral corollary on `E_1 : Y ^ 2 = X ^ 3 - X`. -/
theorem one_not_congruent_curve_int :
    ¬ ∃ X Y : ℤ, Y ^ 2 = X ^ 3 - X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  exact one_not_congruent_curve ⟨(X : ℚ), (Y : ℚ), by exact_mod_cast hcurve, Int.cast_ne_zero.mpr hY⟩

/-- Complete classification of rational points on `E_1 : Y ^ 2 = X ^ 3 - X`. -/
theorem rational_points_E1_iff (X Y : ℚ) :
    Y ^ 2 = X ^ 3 - X ↔ Y = 0 ∧ (X = 0 ∨ X = 1 ∨ X = -1) := by
  constructor
  · intro hcurve
    have hY : Y = 0 := by by_contra hne; exact one_not_congruent_curve ⟨X, Y, hcurve, hne⟩
    have hfac : X * (X - 1) * (X + 1) = 0 := by linear_combination -hcurve + Y * hY
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | hm1
      · exact ⟨hY, Or.inl h0⟩
      · exact ⟨hY, Or.inr (Or.inl (by linarith))⟩
    · exact ⟨hY, Or.inr (Or.inr (by linarith))⟩
  · rintro ⟨rfl, rfl | rfl | rfl⟩ <;> ring

/-- Fermat's difference-of-fourth-powers impossibility `a ^ 4 - b ^ 4 ≠ c ^ 2` for nonzero
integers `a, b, c`, deduced directly from `one_not_congruent_curve`. -/
theorem not_fermat_diff_fourth {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro h
  apply one_not_congruent_curve
  have ha_q : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hc_q : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  refine ⟨(a : ℚ) ^ 2 / (b : ℚ) ^ 2, (a : ℚ) * (c : ℚ) / (b : ℚ) ^ 3, ?_, ?_⟩
  · have hq : (a : ℚ) ^ 4 - (b : ℚ) ^ 4 = (c : ℚ) ^ 2 := by exact_mod_cast h
    calc
      ((a : ℚ) * (c : ℚ) / (b : ℚ) ^ 3) ^ 2
          = (a : ℚ) ^ 2 * (c : ℚ) ^ 2 / (b : ℚ) ^ 6 := by ring
      _ = (a : ℚ) ^ 2 * ((a : ℚ) ^ 4 - (b : ℚ) ^ 4) / (b : ℚ) ^ 6 := by rw [← hq]
      _ = ((a : ℚ) ^ 2 / (b : ℚ) ^ 2) ^ 3 - ((a : ℚ) ^ 2 / (b : ℚ) ^ 2) := by
          field_simp [hb_q]; ring
  · exact div_ne_zero (mul_ne_zero ha_q hc_q) (pow_ne_zero 3 hb_q)

end MagicSquared.Elliptic.OneAndTwoNotCongruent
