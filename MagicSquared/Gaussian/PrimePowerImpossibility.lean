import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Ultrametric
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

/-!
# Prime-Power Center Impossibility (Milestone A)

No `3×3` magic square of 9 distinct positive squares can have center `((p ^ k : ℕ) : ℤ) ^ 2`
for any prime `p` and any exponent `k : ℕ`:
- For `k = 0`, `c = 1` admits no Pythagorean pair `0 < p₁ < q₁` with `p₁ ^ 2 + q₁ ^ 2 = 1`.
- For `p = 2` or `p % 4 = 3`, induction on `k` via `even_center_dvd_legs` and
  `prime_three_mod_four_dvd_three_ap_legs` forces `x = z` in `x ^ 2 + z ^ 2 = 2 * (p ^ k) ^ 2`,
  contradicting `four_pythagorean_triangles_of_magic`.
- For `p % 4 = 1`, splitting `p = π * star π` in the Euclidean domain `GaussianInt` shows that
  every Pythagorean pair `0 < A < B` with `A ^ 2 + B ^ 2 = (p ^ k) ^ 2` factors out `p ^ v`
  (`v = padicValNat p A < k`) leaving a unique primitive representation of `p ^ (2 * (k - v))`,
  so `v_p(2 * A * B) = 2 * v` takes four distinct values on the four Lucas steps `u, v, u + v, u - v`,
  contradicting `MagicSquared.Ultrametric.odd_prime_valuation_not_all_distinct`.
-/

namespace MagicSquared.Gaussian.PrimePowerImpossibility

open MagicSquared.Ultrametric

/-! ## Units and first-quadrant associates in `GaussianInt` -/

private theorem gaussian_unit_coords {u : GaussianInt} (hu : IsUnit u) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have hn1 : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  rw [GaussianInt.natAbs_norm_eq] at hn1
  have hcases : (u.re.natAbs = 1 ∧ u.im.natAbs = 0) ∨ (u.re.natAbs = 0 ∧ u.im.natAbs = 1) := by
    rcases hx : u.re.natAbs with _ | _ | x <;> rcases hy : u.im.natAbs with _ | _ | y
    · exfalso; rw [hx, hy] at hn1; omega
    · right; exact ⟨rfl, rfl⟩
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · left; exact ⟨rfl, rfl⟩
    · exfalso; rw [hx, hy] at hn1; omega
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
  rcases hcases with ⟨hre, him⟩ | ⟨hre, him⟩ <;> omega

private theorem associated_pos_eq {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : Associated (⟨a, b⟩ : GaussianInt) ⟨c, d⟩) : a = c ∧ b = d := by
  obtain ⟨u, hu⟩ := h
  have hre : (⟨a, b⟩ * (u : GaussianInt)).re = c := congrArg Zsqrtd.re hu
  have him : (⟨a, b⟩ * (u : GaussianInt)).im = d := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] at hre him
  rcases gaussian_unit_coords u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ <;>
    rw [ux, uy] at hre him <;> omega

private theorem not_associated_swap {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hc : 0 < c) (hd : 0 < d) (hcd : c < d)
    (h : Associated (⟨a, b⟩ : GaussianInt) ⟨d, c⟩) : False := by
  obtain ⟨u, hu⟩ := h
  have hre : (⟨a, b⟩ * (u : GaussianInt)).re = d := congrArg Zsqrtd.re hu
  have him : (⟨a, b⟩ * (u : GaussianInt)).im = c := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] at hre him
  rcases gaussian_unit_coords u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ <;>
    rw [ux, uy] at hre him <;> omega

private theorem associated_swap_star (c d : ℤ) :
    Associated (⟨d, c⟩ : GaussianInt) (star (⟨c, d⟩ : GaussianInt)) := by
  let u : GaussianIntˣ :=
    ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> decide, by ext <;> decide⟩
  refine ⟨u, ?_⟩
  change (⟨d, c⟩ : GaussianInt) * ⟨0, -1⟩ = star ⟨c, d⟩
  ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_mk] <;> ring

private theorem associated_star_of_associated_star {z w : GaussianInt}
    (h : Associated z (star w)) : Associated (star z) w := by
  obtain ⟨u, hu⟩ := h
  let su : GaussianIntˣ :=
    ⟨star (u : GaussianInt), star (↑u⁻¹ : GaussianInt),
      by rw [mul_comm, ← star_mul, Units.mul_inv, star_one],
      by rw [mul_comm, ← star_mul, Units.inv_mul, star_one]⟩
  refine ⟨su, ?_⟩
  change star z * star (u : GaussianInt) = w
  have h1 := congrArg star hu
  rw [star_mul, star_star, mul_comm] at h1
  exact h1

/-! ## Inert prime powers (`p = 2` and `p % 4 = 3`) -/

private theorem inert_three_ap_eq {p : ℕ} (hp : Nat.Prime p) (hi : p = 2 ∨ p % 4 = 3)
    (k : ℕ) : ∀ x z : ℕ, x ^ 2 + z ^ 2 = 2 * (p ^ k) ^ 2 → x = z := by
  induction k with
  | zero =>
    intro x z h
    have h1 : x ^ 2 + z ^ 2 = 2 := by simpa using h
    have hx : x = 0 ∨ x = 1 := by
      by_contra hnx
      have hge : 2 ≤ x := by omega
      have h4 : 2 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hge 2
      change 4 ≤ x ^ 2 at h4
      omega
    have hz : z = 0 ∨ z = 1 := by
      by_contra hnz
      have hge : 2 ≤ z := by omega
      have h4 : 2 ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hge 2
      change 4 ≤ z ^ 2 at h4
      omega
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> omega
  | succ k ih =>
    intro x z h
    have hZ : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (((p ^ (k + 1) : ℕ) : ℤ)) ^ 2 := by
      exact_mod_cast h
    have hdvdC : (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.succ_ne_zero k))
    have hlegs : (p : ℤ) ∣ (x : ℤ) ∧ (p : ℤ) ∣ (z : ℤ) := by
      rcases hi with hp2 | hp3
      · rw [hp2] at hZ hdvdC ⊢
        exact even_center_dvd_legs (x : ℤ) _ (z : ℤ) hZ (by simpa using hdvdC)
      · exact prime_three_mod_four_dvd_three_ap_legs hp hp3 (x : ℤ) _ (z : ℤ) hZ hdvdC
    obtain ⟨x', hx'⟩ : p ∣ x := Int.natCast_dvd_natCast.mp hlegs.1
    obtain ⟨z', hz'⟩ : p ∣ z := Int.natCast_dvd_natCast.mp hlegs.2
    subst hx' hz'
    have hsub : x' ^ 2 + z' ^ 2 = 2 * (p ^ k) ^ 2 := by
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      apply Nat.eq_of_mul_eq_mul_left hp2_pos
      calc
        p ^ 2 * (x' ^ 2 + z' ^ 2) = (p * x') ^ 2 + (p * z') ^ 2 := by ring
        _ = 2 * (p ^ (k + 1)) ^ 2 := h
        _ = p ^ 2 * (2 * (p ^ k) ^ 2) := by rw [pow_succ']; ring
    rw [ih x' z' hsub]

/-! ## Split prime powers (`p % 4 = 1`) in `GaussianInt` -/

private theorem norm_pow_eq (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n :=
  map_pow Zsqrtd.normMonoidHom z n

private theorem prime_of_norm_eq_prime {p : ℕ} (hp : Nat.Prime p) {π : GaussianInt}
    (hn : π.norm = (p : ℤ)) : Prime π := by
  refine _root_.irreducible_iff_prime.mp ⟨?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0)]
    have hp2 := hp.two_le
    omega
  · intro a b hab
    have hnorm : a.norm * b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hn]
    have hmul : a.norm.natAbs * b.norm.natAbs = p := by
      have ha : (a.norm.natAbs : ℤ) = a.norm := GaussianInt.abs_natCast_norm a
      have hb : (b.norm.natAbs : ℤ) = b.norm := GaussianInt.abs_natCast_norm b
      have hcast : ((a.norm.natAbs * b.norm.natAbs : ℕ) : ℤ) = (p : ℤ) := by
        rw [Nat.cast_mul, ha, hb, hnorm]
      exact Nat.cast_inj.mp hcast
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul.symm⟩ with ha1 | hap
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
    · have hb1 : b.norm.natAbs = 1 := by
        rw [hap] at hmul
        have hp0 := hp.pos
        nlinarith
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)

private theorem not_sq_eq_prime {p : ℕ} (hp : Nat.Prime p) (t : ℤ) (ht : t * t = (p : ℤ)) :
    False := by
  have hnat : t.natAbs * t.natAbs = p := by
    have h1 : ((t.natAbs * t.natAbs : ℕ) : ℤ) = t * t := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']
    omega
  have hp2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd t.natAbs ⟨t.natAbs, hnat.symm⟩ with h | h <;> nlinarith

private theorem not_associated_conj_of_norm_prime {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {π : GaussianInt} (hn : π.norm = (p : ℤ)) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hre : (π * (u : GaussianInt)).re = (star π).re := congrArg Zsqrtd.re hu
  have him : (π * (u : GaussianInt)).im = (star π).im := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im] at hre him
  have hnorm : π.re * π.re + π.im * π.im = (p : ℤ) := by
    rw [Zsqrtd.norm_def] at hn
    linarith
  rcases gaussian_unit_coords u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩
  · rw [ux, uy] at hre him
    have him0 : π.im = 0 := by omega
    rw [him0] at hnorm
    exact not_sq_eq_prime hp π.re (by omega)
  · rw [ux, uy] at hre him
    have hre0 : π.re = 0 := by omega
    rw [hre0] at hnorm
    exact not_sq_eq_prime hp π.im (by omega)
  · rw [ux, uy] at hre him
    have heq : π.re = -π.im := by omega
    rw [heq] at hnorm
    have h2p : 2 * (π.im * π.im) = (p : ℤ) := by ring_nf at hnorm ⊢; exact hnorm
    omega
  · rw [ux, uy] at hre him
    have heq : π.re = π.im := by omega
    rw [heq] at hnorm
    have h2p : 2 * (π.im * π.im) = (p : ℤ) := by ring_nf at hnorm ⊢; exact hnorm
    omega

private theorem not_dvd_of_prime_not_associated {α β : GaussianInt}
    (hα : Prime α) (hβ : Prime β) (hna : ¬ Associated α β) : ¬ (α ∣ β) := by
  rintro ⟨c, hc⟩
  rcases hβ.irreducible.isUnit_or_isUnit hc with huα | huc
  · exact hα.not_unit huα
  · obtain ⟨u', rfl⟩ := huc
    exact hna ⟨u', hc.symm⟩

private theorem exists_mul_eq_of_mul_eq_mul_pow {z a q : GaussianInt} (hq : Prime q)
    (hzq : ¬ q ∣ z) (N : ℕ) : ∀ w : GaussianInt, z * w = a * q ^ N → ∃ w', z * w' = a := by
  induction N with
  | zero =>
    intro w h
    rw [pow_zero, mul_one] at h
    exact ⟨w, h⟩
  | succ N ih =>
    intro w h
    have hdvd : q ∣ z * w := ⟨a * q ^ N, by rw [h, pow_succ', mul_left_comm]⟩
    rcases hq.dvd_or_dvd hdvd with hdz | ⟨w₁, rfl⟩
    · exact (hzq hdz).elim
    · have h' : (z * w₁) * q = (a * q ^ N) * q := by
        calc
          (z * w₁) * q = z * (q * w₁) := by rw [mul_assoc, mul_comm w₁ q]
          _ = a * q ^ (N + 1) := h
          _ = (a * q ^ N) * q := by rw [pow_succ, mul_assoc]
      exact ih w₁ (mul_right_cancel₀ hq.ne_zero h')

private theorem associated_of_mul_eq_of_norm_eq {z w' b : GaussianInt}
    (hmul : z * w' = b) (hn : z.norm = b.norm) (hz0 : z.norm ≠ 0) :
    Associated z b := by
  have hnorm : z.norm * w'.norm = z.norm * 1 := by
    rw [← Zsqrtd.norm_mul, hmul, hn, mul_one]
  have hw1 : w'.norm = 1 := mul_left_cancel₀ hz0 hnorm
  have hunit : IsUnit w' := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) w').mp hw1
  obtain ⟨u, rfl⟩ := hunit
  exact ⟨u, hmul⟩

private theorem primitive_rep_associated {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = (p : ℤ)) {m a b : ℕ}
    (hab : a ^ 2 + b ^ 2 = p ^ (2 * m)) (hpa : ¬ p ∣ a) :
    Associated (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) (π ^ (2 * m)) ∨
    Associated (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) (star (π ^ (2 * m))) := by
  let z : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hp_pi : Prime π := prime_of_norm_eq_prime hp hπ
  have hstar_norm : (star π).norm = (p : ℤ) := by rw [Zsqrtd.norm_conj, hπ]
  have hp_star : Prime (star π) := prime_of_norm_eq_prime hp hstar_norm
  have hna : ¬ Associated (star π) π :=
    fun h => not_associated_conj_of_norm_prime hp hp1 hπ h.symm
  have hndvd : ¬ (star π ∣ π) := not_dvd_of_prime_not_associated hp_star hp_pi hna
  have hzp : ¬ (((p : ℤ) : GaussianInt) ∣ z) := by
    rw [Zsqrtd.intCast_dvd]
    rintro ⟨hda, -⟩
    exact hpa (Int.natCast_dvd_natCast.mp hda)
  have hnot_both : ¬ (π ∣ z) ∨ ¬ (star π ∣ z) := by
    by_contra hboth
    push_neg at hboth
    obtain ⟨⟨z₁, hz₁⟩, hd_star⟩ := hboth
    rw [hz₁] at hd_star
    rcases hp_star.dvd_or_dvd hd_star with hsp | ⟨z₂, rfl⟩
    · exact hndvd hsp
    · apply hzp
      refine ⟨z₂, ?_⟩
      rw [hz₁, ← mul_assoc, ← Zsqrtd.norm_eq_mul_conj, hπ]
  have hznorm : z.norm = (p : ℤ) ^ (2 * m) := by
    have hZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) ^ (2 * m) := by exact_mod_cast hab
    rw [Zsqrtd.norm_def]
    change (a : ℤ) * a - -1 * (b : ℤ) * b = (p : ℤ) ^ (2 * m)
    linarith
  have hz0 : z.norm ≠ 0 := by
    rw [hznorm]
    exact pow_ne_zero (2 * m) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hprod : z * star z = π ^ (2 * m) * (star π) ^ (2 * m) := by
    rw [← mul_pow, ← Zsqrtd.norm_eq_mul_conj π, hπ, ← Zsqrtd.norm_eq_mul_conj z, hznorm,
      Int.cast_pow]
  rcases hnot_both with hnpi | hnstar
  · right
    have hprod' : z * star z = (star π) ^ (2 * m) * π ^ (2 * m) := by
      rw [hprod, mul_comm]
    obtain ⟨w', hw'⟩ := exists_mul_eq_of_mul_eq_mul_pow hp_pi hnpi (2 * m) (star z) hprod'
    have hwnorm : z.norm = ((star π) ^ (2 * m)).norm := by
      rw [norm_pow_eq, hstar_norm, hznorm]
    rw [star_pow]
    exact associated_of_mul_eq_of_norm_eq hw' hwnorm hz0
  · left
    obtain ⟨w', hw'⟩ := exists_mul_eq_of_mul_eq_mul_pow hp_star hnstar (2 * m) (star z) hprod
    have hwnorm : z.norm = (π ^ (2 * m)).norm := by
      rw [norm_pow_eq, hπ, hznorm]
    exact associated_of_mul_eq_of_norm_eq hw' hwnorm hz0

/-- **Uniqueness of primitive representations of `p ^ (2 * m)` for `p ≡ 1 (mod 4)`.** -/
theorem prime_mod_four_eq_one_primitive_pythagorean_unique {p m a₁ b₁ a₂ b₂ : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ (2 * m)) (hpa₁ : ¬ p ∣ a₁)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (h₂ : a₂ ^ 2 + b₂ ^ 2 = p ^ (2 * m)) (hpa₂ : ¬ p ∣ a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, y₀, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨(x₀ : ℤ), (y₀ : ℤ)⟩
  have hπ : π.norm = (p : ℤ) := by
    have hZ : (x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hxy
    rw [Zsqrtd.norm_def]
    change (x₀ : ℤ) * x₀ - -1 * (y₀ : ℤ) * y₀ = (p : ℤ)
    linarith
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  have hb₂ : 0 < b₂ := lt_trans ha₂ hab₂
  have ha₁Z : (0 : ℤ) < a₁ := Int.ofNat_pos.mpr ha₁
  have hb₁Z : (0 : ℤ) < b₁ := Int.ofNat_pos.mpr hb₁
  have hab₁Z : (a₁ : ℤ) < b₁ := Int.ofNat_lt.mpr hab₁
  have ha₂Z : (0 : ℤ) < a₂ := Int.ofNat_pos.mpr ha₂
  have hb₂Z : (0 : ℤ) < b₂ := Int.ofNat_pos.mpr hb₂
  have hab₂Z : (a₂ : ℤ) < b₂ := Int.ofNat_lt.mpr hab₂
  have r₁ := primitive_rep_associated hp hp1 hπ h₁ hpa₁
  have r₂ := primitive_rep_associated hp hp1 hπ h₂ hpa₂
  rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂
  · have heq := associated_pos_eq ha₁Z hb₁Z ha₂Z hb₂Z (r₁.trans r₂.symm)
    exact ⟨Nat.cast_inj.mp heq.1, Nat.cast_inj.mp heq.2⟩
  · exfalso
    have hswap : Associated (⟨(b₂ : ℤ), (a₂ : ℤ)⟩ : GaussianInt) (π ^ (2 * m)) :=
      (associated_swap_star (a₂ : ℤ) (b₂ : ℤ)).trans (associated_star_of_associated_star r₂)
    exact not_associated_swap ha₁Z hb₁Z hab₁Z ha₂Z hb₂Z hab₂Z (r₁.trans hswap.symm)
  · exfalso
    have hswap : Associated (⟨(b₁ : ℤ), (a₁ : ℤ)⟩ : GaussianInt) (π ^ (2 * m)) :=
      (associated_swap_star (a₁ : ℤ) (b₁ : ℤ)).trans (associated_star_of_associated_star r₁)
    exact not_associated_swap ha₂Z hb₂Z hab₂Z ha₁Z hb₁Z hab₁Z (r₂.trans hswap.symm)
  · have heq := associated_pos_eq ha₁Z hb₁Z ha₂Z hb₂Z (r₁.trans r₂.symm)
    exact ⟨Nat.cast_inj.mp heq.1, Nat.cast_inj.mp heq.2⟩

/-! ## `p`-adic valuation decomposition of `A ^ 2 + B ^ 2 = (p ^ k) ^ 2` -/

private theorem pythagorean_prime_power_decomp {p k A B : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (hA : 0 < A) (hAB : A < B) (h : A ^ 2 + B ^ 2 = (p ^ k) ^ 2) :
    ∃ v a b : ℕ, v < k ∧ padicValNat p (2 * A * B) = 2 * v ∧
      0 < a ∧ a < b ∧ A = p ^ v * a ∧ B = p ^ v * b ∧
      a ^ 2 + b ^ 2 = p ^ (2 * (k - v)) ∧ ¬ p ∣ a := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv_eq⟩ : ∃ v : ℕ, padicValNat p A = v := ⟨padicValNat p A, rfl⟩
  have hB : 0 < B := lt_trans hA hAB
  have hv_lt : v < k := by
    by_contra hge
    push_neg at hge
    have hdvd : p ^ k ∣ A := (padicValNat_dvd_iff_le hA.ne').mpr (hv_eq ▸ hge)
    have hle : p ^ k ≤ A := Nat.le_of_dvd hA hdvd
    have hltB : p ^ k < B := lt_of_le_of_lt hle hAB
    have hsq : (p ^ k) ^ 2 < B ^ 2 := Nat.pow_lt_pow_left hltB two_ne_zero
    omega
  have hdvdC : ∀ t : ℕ, t ≤ k → p ^ (2 * t) ∣ (p ^ k) ^ 2 := by
    intro t ht
    have hpow : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
    rw [hpow]
    exact pow_dvd_pow p (Nat.mul_le_mul_left 2 ht)
  have hv_le_B : v ≤ padicValNat p B := by
    have hdvdA : p ^ v ∣ A := hv_eq ▸ pow_padicValNat_dvd
    have hdvdA2 : p ^ (2 * v) ∣ A ^ 2 := by
      have : p ^ (2 * v) = (p ^ v) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [this]
      exact pow_dvd_pow_of_dvd hdvdA 2
    have hdvdB2 : p ^ (2 * v) ∣ B ^ 2 :=
      (Nat.dvd_add_right hdvdA2).mp (h ▸ hdvdC v (le_of_lt hv_lt))
    have h2 : 2 * v ≤ padicValNat p (B ^ 2) :=
      (padicValNat_dvd_iff_le (pow_ne_zero 2 hB.ne')).mp hdvdB2
    rw [padicValNat.pow 2 hB.ne'] at h2
    exact Nat.le_of_mul_le_mul_left h2 zero_lt_two
  have hvB_le : padicValNat p B ≤ v := by
    by_contra hgt
    push_neg at hgt
    have hdvdB1 : p ^ (v + 1) ∣ B := (padicValNat_dvd_iff_le hB.ne').mpr hgt
    have hdvdB2 : p ^ (2 * (v + 1)) ∣ B ^ 2 := by
      have : p ^ (2 * (v + 1)) = (p ^ (v + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [this]
      exact pow_dvd_pow_of_dvd hdvdB1 2
    have hdvdA2 : p ^ (2 * (v + 1)) ∣ A ^ 2 :=
      (Nat.dvd_add_left hdvdB2).mp (h ▸ hdvdC (v + 1) hv_lt)
    have h2 : 2 * (v + 1) ≤ padicValNat p (A ^ 2) :=
      (padicValNat_dvd_iff_le (pow_ne_zero 2 hA.ne')).mp hdvdA2
    rw [padicValNat.pow 2 hA.ne', hv_eq] at h2
    exact Nat.not_succ_le_self v (Nat.le_of_mul_le_mul_left h2 zero_lt_two)
  have hvB : padicValNat p B = v := le_antisymm hvB_le hv_le_B
  have hvp2 : padicValNat p 2 = 0 := vp_two_eq_zero hp (by omega)
  have hvp_step : padicValNat p (2 * A * B) = 2 * v := by
    rw [padicValNat.mul (mul_ne_zero two_ne_zero hA.ne') hB.ne',
      padicValNat.mul two_ne_zero hA.ne', hvp2, hv_eq, hvB, zero_add, two_mul]
  have hdvdA : p ^ v ∣ A := hv_eq ▸ pow_padicValNat_dvd
  have hdvdB : p ^ v ∣ B := hvB ▸ pow_padicValNat_dvd
  obtain ⟨a, hAeq⟩ := hdvdA
  obtain ⟨b, hBeq⟩ := hdvdB
  have hpv_pos : 0 < p ^ v := pow_pos hp.pos v
  have ha_pos : 0 < a := by
    rcases eq_or_ne a 0 with rfl | hne
    · rw [mul_zero] at hAeq; exact absurd hAeq hA.ne'
    · exact Nat.pos_of_ne_zero hne
  have hab_lt : a < b := by
    by_contra hba
    push_neg at hba
    have hle : p ^ v * b ≤ p ^ v * a := Nat.mul_le_mul_left (p ^ v) hba
    rw [← hAeq, ← hBeq] at hle
    exact not_lt_of_ge hle hAB
  have hpa : ¬ p ∣ a := by
    rintro ⟨a', rfl⟩
    have hdvd1 : p ^ (v + 1) ∣ A :=
      ⟨a', by rw [hAeq, pow_succ, mul_assoc]⟩
    have hle1 : v + 1 ≤ padicValNat p A := (padicValNat_dvd_iff_le hA.ne').mp hdvd1
    rw [hv_eq] at hle1
    exact Nat.not_succ_le_self v hle1
  have hab_sq : a ^ 2 + b ^ 2 = p ^ (2 * (k - v)) := by
    have hpv2_pos : 0 < (p ^ v) ^ 2 := pow_pos hpv_pos 2
    apply Nat.eq_of_mul_eq_mul_left hpv2_pos
    have hexp : v * 2 + 2 * (k - v) = k * 2 := by omega
    calc
      (p ^ v) ^ 2 * (a ^ 2 + b ^ 2) = (p ^ v * a) ^ 2 + (p ^ v * b) ^ 2 := by ring
      _ = A ^ 2 + B ^ 2 := by rw [← hAeq, ← hBeq]
      _ = (p ^ k) ^ 2 := h
      _ = p ^ (k * 2) := (pow_mul p k 2).symm
      _ = p ^ (v * 2 + 2 * (k - v)) := by rw [hexp]
      _ = p ^ (v * 2) * p ^ (2 * (k - v)) := pow_add p (v * 2) (2 * (k - v))
      _ = (p ^ v) ^ 2 * p ^ (2 * (k - v)) := by rw [pow_mul]
  exact ⟨v, a, b, hv_lt, hvp_step, ha_pos, hab_lt, hAeq, hBeq, hab_sq, hpa⟩

/-- **Valuation injectivity for Pythagorean triangles of hypotenuse `p ^ k` (`p ≡ 1 mod 4`).** -/
theorem prime_mod_four_eq_one_pythagorean_unique_of_vp {p k A₁ B₁ A₂ B₂ : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (hA₁ : 0 < A₁) (hAB₁ : A₁ < B₁) (h₁ : A₁ ^ 2 + B₁ ^ 2 = (p ^ k) ^ 2)
    (hA₂ : 0 < A₂) (hAB₂ : A₂ < B₂) (h₂ : A₂ ^ 2 + B₂ ^ 2 = (p ^ k) ^ 2)
    (hvp : padicValNat p (2 * A₁ * B₁) = padicValNat p (2 * A₂ * B₂)) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  obtain ⟨v₁, a₁, b₁, _, hvp₁, ha₁, hab₁, hA₁eq, hB₁eq, hsq₁, hpa₁⟩ :=
    pythagorean_prime_power_decomp hp hp1 hA₁ hAB₁ h₁
  obtain ⟨v₂, a₂, b₂, _, hvp₂, ha₂, hab₂, hA₂eq, hB₂eq, hsq₂, hpa₂⟩ :=
    pythagorean_prime_power_decomp hp hp1 hA₂ hAB₂ h₂
  have hv_eq : v₁ = v₂ := by omega
  subst hv_eq
  obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_primitive_pythagorean_unique
    hp hp1 ha₁ hab₁ hsq₁ hpa₁ ha₂ hab₂ hsq₂ hpa₂
  exact ⟨hA₁eq.trans hA₂eq.symm, hB₁eq.trans hB₂eq.symm⟩

/-! ## Main Theorem: No magic square of squares has prime-power center -/

private theorem steps_ne_of_normalized {u v : ℤ} (hv : 0 < v) (hvu : v < u) (hu2v : u ≠ 2 * v) :
    (u ≠ v ∧ u ≠ u + v ∧ u ≠ u - v ∧ v ≠ u + v ∧ v ≠ u - v ∧ u + v ≠ u - v) ∧
    (u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩⟩

/-- **Milestone A (`no_magic_square_prime_power_center`).**
No `3×3` magic square of 9 distinct positive squares has center entry `((p ^ k : ℕ) : ℤ) ^ 2`
for any prime `p` and exponent `k : ℕ`. -/
theorem no_magic_square_prime_power_center (p k : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2 := by
  intro hcen
  have hc_pos : 0 < p ^ k := pow_pos hp.pos k
  have hmod : (p = 2 ∨ p % 4 = 3) ∨ p % 4 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inl (Or.inl rfl)
    · omega
  rcases hmod with hinert | hp1
  · obtain ⟨p₁, q₁, _, _, _, _, _, _, ⟨hp₁, hpq₁, hc₁⟩, _⟩ :=
      four_pythagorean_triangles_of_magic S hS (p ^ k) hc_pos hcen
    obtain ⟨_, hlt, h3ap, _, _⟩ := three_ap_squares_of_pythagorean_legs p₁ q₁ (p ^ k) hp₁ hpq₁ hc₁
    have heq := inert_three_ap_eq hp hinert k (q₁ - p₁) (q₁ + p₁) h3ap
    exact absurd heq hlt.ne
  · obtain ⟨C, u, v, hv_pos, hvu_lt, hu2v, hL, hCa11⟩ := exists_normalized_lucas_of_magic S hS
    have hC : C = ((p ^ k : ℕ) : ℤ) ^ 2 := hCa11.trans hcen
    obtain ⟨⟨duv, du_add, du_sub, dv_add, dv_sub, dadd_sub⟩, ⟨hu0, hv0, hadd0, hsub0⟩⟩ :=
      steps_ne_of_normalized hv_pos hvu_lt hu2v
    have P : ∀ x ∈ (lucasSquare C u v).toList, IsPosSquare x := hL.2.2
    have P00 : IsPosSquare (C - u) := P _ (List.Mem.head _)
    have P01 : IsPosSquare (C + u + v) := P _ (List.Mem.tail _ (List.Mem.head _))
    have P02 : IsPosSquare (C - v) := P _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have P10 : IsPosSquare (C + u - v) :=
      P _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have P12 : IsPosSquare (C - u + v) :=
      P _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    have P20 : IsPosSquare (C + v) :=
      P _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
    have P21 : IsPosSquare (C - u - v) :=
      P _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
    have P22 : IsPosSquare (C + u) :=
      P _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
    obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s⟩ :=
      pythagorean_of_pair_lt (p ^ k) hc_pos (C - u) (C + u)
        (by rw [← hC]; ring) P00 P22 (by linarith)
    obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s⟩ :=
      pythagorean_of_pair_lt (p ^ k) hc_pos (C - v) (C + v)
        (by rw [← hC]; ring) P02 P20 (by linarith)
    obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s⟩ :=
      pythagorean_of_pair_lt (p ^ k) hc_pos (C - u - v) (C + u + v)
        (by rw [← hC]; ring) P21 P01 (by linarith)
    obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s⟩ :=
      pythagorean_of_pair_lt (p ^ k) hc_pos (C - u + v) (C + u - v)
        (by rw [← hC]; ring) P12 P10 (by linarith)
    have hu_eq : u = ((2 * p₁ * q₁ : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith [hC, h1s]
    have hv_eq : v = ((2 * p₂ * q₂ : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith [hC, h2s]
    have huv_add : u + v = ((2 * p₃ * q₃ : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith [hC, h3s]
    have huv_sub : u - v = ((2 * p₄ * q₄ : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith [hC, h4s]
    have hvp1 : vp p u = padicValNat p (2 * p₁ * q₁) := by rw [vp, hu_eq]; rfl
    have hvp2 : vp p v = padicValNat p (2 * p₂ * q₂) := by rw [vp, hv_eq]; rfl
    have hvp3 : vp p (u + v) = padicValNat p (2 * p₃ * q₃) := by rw [vp, huv_add]; rfl
    have hvp4 : vp p (u - v) = padicValNat p (2 * p₄ * q₄) := by rw [vp, huv_sub]; rfl
    have hne : ∀ {A₁ B₁ A₂ B₂ : ℕ} {s₁ s₂ : ℤ},
        0 < A₁ → A₁ < B₁ → A₁ ^ 2 + B₁ ^ 2 = (p ^ k) ^ 2 →
        0 < A₂ → A₂ < B₂ → A₂ ^ 2 + B₂ ^ 2 = (p ^ k) ^ 2 →
        s₁ = ((2 * A₁ * B₁ : ℕ) : ℤ) → s₂ = ((2 * A₂ * B₂ : ℕ) : ℤ) →
        s₁ ≠ s₂ → padicValNat p (2 * A₁ * B₁) ≠ padicValNat p (2 * A₂ * B₂) := by
      intro A₁ B₁ A₂ B₂ s₁ s₂ a1 ab1 c1 a2 ab2 c2 hs1 hs2 hsne hvpeq
      obtain ⟨rfl, rfl⟩ :=
        prime_mod_four_eq_one_pythagorean_unique_of_vp hp hp1 a1 ab1 c1 a2 ab2 c2 hvpeq
      exact hsne (hs1.trans hs2.symm)
    have hnd : [vp p u, vp p v, vp p (u + v), vp p (u - v)].Nodup := by
      rw [hvp1, hvp2, hvp3, hvp4]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hne h1p h1q h1c h2p h2q h2c hu_eq hv_eq duv,
              hne h1p h1q h1c h3p h3q h3c hu_eq huv_add du_add,
              hne h1p h1q h1c h4p h4q h4c hu_eq huv_sub du_sub⟩,
             ⟨hne h2p h2q h2c h3p h3q h3c hv_eq huv_add dv_add,
              hne h2p h2q h2c h4p h4q h4c hv_eq huv_sub dv_sub⟩,
             hne h3p h3q h3c h4p h4q h4c huv_add huv_sub dadd_sub⟩
    exact odd_prime_valuation_not_all_distinct hp (by omega) hu0 hv0 hadd0 hsub0 hnd

/-- Integer-power variant: `S.a11 ≠ (p : ℤ) ^ (2 * k)` for every prime `p` and `k : ℕ`. -/
theorem no_magic_square_prime_power_center_int_pow (p k : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (p : ℤ) ^ (2 * k) := by
  intro h
  apply no_magic_square_prime_power_center p k hp S hS
  rw [h, Nat.cast_pow, ← pow_mul, mul_comm]

/-- Special case `k = 1`: no magic square of squares has prime-squared center `(p : ℤ) ^ 2`. -/
theorem no_magic_square_prime_center_of_prime_power (p : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (p : ℤ) ^ 2 := by
  intro h
  apply no_magic_square_prime_power_center p 1 hp S hS
  rw [pow_one]
  exact h

end MagicSquared.Gaussian.PrimePowerImpossibility
