import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.PurePowerCoprime
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SingleSplitPrimeImpossibility
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Impossibility of Semiprime Centers `c = p * q` and Inert-Scaled Semiprime Families (Milestone B)

Combining unique factorization in the Euclidean domain `GaussianInt` (`ℤ[i]`) with the universal
two-factor area obstruction `TwoPrimeAreaIdentities.no_magic_square_of_areas_mem_two_prime` and
Milestone A (`PrimePowerImpossibility` + `SingleSplitPrimeImpossibility`), we prove unconditionally
that **no `3 × 3` magic square of 9 distinct positive squares can have center `(p * q)²` for any
two primes `p, q : ℕ`**, nor `((2 ^ a * m * p * q) : ℤ)²` where every prime divisor of `m` is
`≡ 3 (mod 4)` (more generally, any `c ∣ k * (p * q)` where `k` has no prime divisor `≡ 1 (mod 4)`):

1. For distinct primes `p ≠ q` congruent to `1 (mod 4)`, `p = π₁ * star π₁` and `q = π₂ * star π₂`
   yield four pairwise non-associated Gaussian primes. Every ordered positive Pythagorean pair
   `0 < r < s` with `r² + s² = (p * q)²` arises from `z = ⟨r, s⟩` dividing `(π₁ * star π₁ * π₂ * star π₂)²`,
   forcing `(r * s : ℤ) ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q` where `π₁² = ⟨a₁, b₁⟩` and `π₂² = ⟨a₂, b₂⟩`.
   Applying `no_magic_square_of_areas_mem_two_prime` eliminates all distinct split semiprime centers.
2. For arbitrary primes `p, q`, `no_magic_square_at_most_one_prime_one_mod_four` forces `p * q` to
   have two distinct prime divisors `≡ 1 (mod 4)`, reducing immediately to `p ≠ q` and `p, q ≡ 1 (mod 4)`.
3. Via primitive divisor reduction (`exists_primitive_divisor_of_magic`), any center root `c`
   dividing `k * (p * q)` with `k` free of `1 (mod 4)` primes reduces to a primitive center root
   `R.r11 ∣ p * q`, whose four divisor shapes `{1, p, q, p * q}` are all impossible.
-/

namespace MagicSquared.Gaussian.SemiprimeCenterImpossibility

open GaussianInt RootSquare3x3
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.PurePowerCoprime
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility

/-! ## Gaussian unit and conjugation invariance of `|z.re * z.im|` -/

private theorem abs_neg_eq (x : ℤ) : |-x| = |x| := by
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (-x) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private theorem unit_coords_of_norm_one {u : GaussianInt} (hu : u.norm = 1) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := (gaussian_norm_eq_sq_add_sq u).trans hu
  have hre : -1 ≤ u.re ∧ u.re ≤ 1 :=
    ⟨by nlinarith [sq_nonneg u.im], by nlinarith [sq_nonneg u.im]⟩
  have him : -1 ≤ u.im ∧ u.im ≤ 1 :=
    ⟨by nlinarith [sq_nonneg u.re], by nlinarith [sq_nonneg u.re]⟩
  have hrc : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
  have hic : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
  rcases hrc with hr | hr | hr <;> rcases hic with hi | hi | hi <;>
    (try { exfalso; rw [hr, hi] at hsq; norm_num at hsq })
  · exact Or.inr (Or.inl ⟨hr, hi⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hr, hi⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hr, hi⟩))
  · exact Or.inl ⟨hr, hi⟩

private theorem abs_re_mul_im_mul_unit (w u : GaussianInt) (hu : u.norm = 1) :
    |(w * u).re * (w * u).im| = |w.re * w.im| := by
  rcases unit_coords_of_norm_one hu with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
  · have h : (w * u).re * (w * u).im = w.re * w.im := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, hr, hi]
    rw [h]
  · have h : (w * u).re * (w * u).im = w.re * w.im := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, hr, hi]
    rw [h]
  · have h : (w * u).re * (w * u).im = -(w.re * w.im) := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, hr, hi]; ring
    rw [h, abs_neg_eq]
  · have h : (w * u).re * (w * u).im = -(w.re * w.im) := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, hr, hi]; ring
    rw [h, abs_neg_eq]

private theorem abs_re_mul_im_star (w : GaussianInt) :
    |(star w).re * (star w).im| = |w.re * w.im| := by
  have h : (star w).re * (star w).im = -(w.re * w.im) := by
    simp [Zsqrtd.star_re, Zsqrtd.star_im]
  rw [h, abs_neg_eq]

/-! ## Split-prime squares and `GaussianInt` divisibility -/

private theorem exists_ordered_split_prime {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = (p : ℤ) ∧
      0 < (π ^ 2).re ∧ 0 < (π ^ 2).im ∧
      (π ^ 2).re ^ 2 + (π ^ 2).im ^ 2 = (p : ℤ) ^ 2 := by
  obtain ⟨π₀, hnorm, hre, him⟩ := exists_gaussian_split_prime hp hp1
  have hsum : π₀.re ^ 2 + π₀.im ^ 2 = (p : ℤ) := (gaussian_norm_eq_sq_add_sq π₀).trans hnorm
  have hne : π₀.re ≠ π₀.im := by
    intro heq; rw [heq] at hsum
    have h2 : 2 * π₀.im ^ 2 = (p : ℤ) := by linarith
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let π : GaussianInt := ⟨π₀.im, π₀.re⟩
    have hπnorm : π.norm = (p : ℤ) := by
      rw [← gaussian_norm_eq_sq_add_sq]; dsimp [π]; linarith
    have hsq_re : (π ^ 2).re = π₀.im ^ 2 - π₀.re ^ 2 := by simp [π, sq, Zsqrtd.mul_re]; ring
    have hsq_im : (π ^ 2).im = 2 * π₀.im * π₀.re := by simp [π, sq, Zsqrtd.mul_im]; ring
    refine ⟨π, hπnorm, ?_, ?_, gaussian_pow_re_sq_add_im_sq hπnorm 2⟩
    · rw [hsq_re]; nlinarith
    · rw [hsq_im]; positivity
  · have hsq_re : (π₀ ^ 2).re = π₀.re ^ 2 - π₀.im ^ 2 := by simp [sq, Zsqrtd.mul_re]; ring
    have hsq_im : (π₀ ^ 2).im = 2 * π₀.re * π₀.im := by simp [sq, Zsqrtd.mul_im]; ring
    refine ⟨π₀, hnorm, ?_, ?_, gaussian_pow_re_sq_add_im_sq hnorm 2⟩
    · rw [hsq_re]; nlinarith
    · rw [hsq_im]; positivity

private theorem sq_dvd_of_prime_not_dvd_right {α a b : GaussianInt}
    (hα : Prime α) (hnb : ¬ (α ∣ b)) (hdvd : α ^ 2 ∣ a * b) : α ^ 2 ∣ a := by
  have hd1 : α ∣ a * b := dvd_trans ⟨α, sq α⟩ hdvd
  obtain ⟨a₁, rfl⟩ := (hα.dvd_or_dvd hd1).resolve_right hnb
  obtain ⟨k, hk⟩ := hdvd
  have hk' : α * (a₁ * b) = α * (α * k) := by
    calc α * (a₁ * b) = (α * a₁) * b := by ring
      _ = α ^ 2 * k := hk
      _ = α * (α * k) := by ring
  have hd2 : α ∣ a₁ * b := ⟨k, mul_left_cancel₀ hα.ne_zero hk'⟩
  obtain ⟨a₂, rfl⟩ := (hα.dvd_or_dvd hd2).resolve_right hnb
  exact ⟨a₂, by ring⟩

private theorem split_sq_or_star_sq_dvd {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {π z : GaussianInt} (hπ : π.norm = (p : ℤ))
    (hndvd : ¬ (((p : ℤ) : GaussianInt) ∣ z))
    (hprod : ((p : ℤ) : GaussianInt) ^ 2 ∣ z * star z) :
    π ^ 2 ∣ z ∨ (star π) ^ 2 ∣ z := by
  have hp_pi : Prime π := gaussian_prime_of_norm_prime hp hπ
  have hstar_norm : (star π).norm = (p : ℤ) := (Zsqrtd.norm_conj π).trans hπ
  have hp_star : Prime (star π) := gaussian_prime_of_norm_prime hp hstar_norm
  have hna : ¬ Associated (star π) π :=
    fun h => gaussian_split_prime_not_associated_star hp hp1 hπ h.symm
  have hnot_star_dvd_pi : ¬ (star π ∣ π) := by
    rintro ⟨c, hc⟩
    rcases hp_pi.irreducible.isUnit_or_isUnit hc with hu | huc
    · exact hp_star.not_unit hu
    · obtain ⟨u, rfl⟩ := huc
      exact hna ⟨u, hc.symm⟩
  have hp_eq : ((p : ℤ) : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, hπ]
  have hnot_both : ¬ (π ∣ z) ∨ ¬ (star π ∣ z) := by
    by_contra hboth
    push_neg at hboth
    obtain ⟨⟨z₁, hz₁⟩, hd_star⟩ := hboth
    rw [hz₁] at hd_star
    rcases hp_star.dvd_or_dvd hd_star with hsp | ⟨z₂, rfl⟩
    · exact hnot_star_dvd_pi hsp
    · exact hndvd ⟨z₂, by rw [hz₁, hp_eq]; ring⟩
  have hpi2_dvd : π ^ 2 ∣ z * star z :=
    dvd_trans ⟨(star π) ^ 2, by rw [hp_eq]; ring⟩ hprod
  have hstar2_dvd : (star π) ^ 2 ∣ z * star z :=
    dvd_trans ⟨π ^ 2, by rw [hp_eq]; ring⟩ hprod
  rcases hnot_both with hnpi | hnstar
  · right
    have hnstar_sz : ¬ (star π ∣ star z) := by
      rintro ⟨k, hk⟩
      exact hnpi ⟨star k, by calc z = star (star z) := (star_star z).symm
        _ = star (star π * k) := by rw [hk]
        _ = π * star k := by rw [star_mul, star_star, mul_comm]⟩
    exact sq_dvd_of_prime_not_dvd_right hp_star hnstar_sz hstar2_dvd
  · left
    have hnpi_sz : ¬ (π ∣ star z) := by
      rintro ⟨k, hk⟩
      exact hnstar ⟨star k, by calc z = star (star z) := (star_star z).symm
        _ = star (π * k) := by rw [hk]
        _ = star π * star k := by rw [star_mul, mul_comm]⟩
    exact sq_dvd_of_prime_not_dvd_right hp_pi hnpi_sz hpi2_dvd

private theorem prime_hypotenuse_area_eq {p r' s' : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = (p : ℤ))
    (hre_pos : 0 < (π ^ 2).re) (him_pos : 0 < (π ^ 2).im)
    (hr' : 0 < r') (hrs' : r' < s') (hsq : r' ^ 2 + s' ^ 2 = p ^ 2) :
    ((r' * s' : ℕ) : ℤ) = (π ^ 2).re * (π ^ 2).im := by
  let z' : GaussianInt := ⟨(r' : ℤ), (s' : ℤ)⟩
  have hz'norm : z'.norm = (p : ℤ) ^ 2 := by
    rw [← gaussian_norm_eq_sq_add_sq]; dsimp [z']; exact_mod_cast hsq
  have hndvd : ¬ (((p : ℤ) : GaussianInt) ∣ z') := by
    rw [Zsqrtd.intCast_dvd]
    rintro ⟨hdr, -⟩
    have hpr : p ∣ r' := Int.ofNat_dvd.mp hdr
    have hle : p ≤ r' := Nat.le_of_dvd hr' hpr
    have hlt : p < s' := lt_of_le_of_lt hle hrs'
    have hs2 : p ^ 2 < s' ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  have hprod : ((p : ℤ) : GaussianInt) ^ 2 ∣ z' * star z' := by
    refine ⟨1, ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj, hz'norm]; push_cast; ring
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (Nat.cast_pos.mpr hp.pos) 2
  have habs_rs : |z'.re * z'.im| = ((r' * s' : ℕ) : ℤ) := by
    have hs'_pos : 0 < s' := lt_trans hr' hrs'
    have hpos : (0 : ℤ) < (r' : ℤ) * (s' : ℤ) := by positivity
    dsimp [z']
    rw [abs_of_pos hpos]; push_cast; ring
  have habs_pi : |(π ^ 2).re * (π ^ 2).im| = (π ^ 2).re * (π ^ 2).im :=
    abs_of_pos (mul_pos hre_pos him_pos)
  rcases split_sq_or_star_sq_dvd hp hp1 hπ hndvd hprod with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hunorm : u.norm = 1 := by
      have hn : z'.norm = (π ^ 2 * u).norm := congrArg Zsqrtd.norm hu
      rw [hz'norm, Zsqrtd.norm_mul, gaussian_pow_norm, hπ] at hn
      nlinarith
    calc ((r' * s' : ℕ) : ℤ) = |z'.re * z'.im| := habs_rs.symm
      _ = |(π ^ 2 * u).re * (π ^ 2 * u).im| := by rw [hu]
      _ = |(π ^ 2).re * (π ^ 2).im| := abs_re_mul_im_mul_unit (π ^ 2) u hunorm
      _ = (π ^ 2).re * (π ^ 2).im := habs_pi
  · have hunorm : u.norm = 1 := by
      have hn : z'.norm = ((star π) ^ 2 * u).norm := congrArg Zsqrtd.norm hu
      rw [hz'norm, Zsqrtd.norm_mul, gaussian_pow_norm, Zsqrtd.norm_conj, hπ] at hn
      nlinarith
    have hst : (star π) ^ 2 = star (π ^ 2) := (star_pow π 2).symm
    calc ((r' * s' : ℕ) : ℤ) = |z'.re * z'.im| := habs_rs.symm
      _ = |((star π) ^ 2 * u).re * ((star π) ^ 2 * u).im| := by rw [hu]
      _ = |((star π) ^ 2).re * ((star π) ^ 2).im| := abs_re_mul_im_mul_unit ((star π) ^ 2) u hunorm
      _ = |(star (π ^ 2)).re * (star (π ^ 2)).im| := by rw [hst]
      _ = |(π ^ 2).re * (π ^ 2).im| := abs_re_mul_im_star (π ^ 2)
      _ = (π ^ 2).re * (π ^ 2).im := habs_pi

private theorem eq_mul_unit_of_two_nonassoc_sq_dvd {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    {α₁ α₂ z : GaussianInt} (hα₁ : α₁.norm = (p : ℤ)) (hα₂ : α₂.norm = (q : ℤ))
    (hz : z.norm = ((p * q : ℕ) : ℤ) ^ 2)
    (hd₁ : α₁ ^ 2 ∣ z) (hd₂ : α₂ ^ 2 ∣ z) :
    ∃ u : GaussianInt, u.norm = 1 ∧ z = (α₁ ^ 2 * α₂ ^ 2) * u := by
  have hp_α₁ : Prime α₁ := gaussian_prime_of_norm_prime hp hα₁
  have hp_α₂ : Prime α₂ := gaussian_prime_of_norm_prime hq hα₂
  have hn_dvd : ¬ (α₂ ∣ α₁) := by
    rintro ⟨c, hc⟩
    rcases hp_α₁.irreducible.isUnit_or_isUnit hc with hu | huc
    · exact hp_α₂.not_unit hu
    · have hcn : c.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) c).mpr huc
      have hnorm : α₁.norm = α₂.norm * c.norm := by rw [hc, Zsqrtd.norm_mul]
      rw [hα₁, hα₂, hcn, mul_one] at hnorm
      exact hpq (Nat.cast_inj.mp hnorm)
  have hn_dvd_sq : ¬ (α₂ ∣ α₁ ^ 2) := by
    rw [sq]
    intro hd
    exact (hp_α₂.dvd_or_dvd hd).elim hn_dvd hn_dvd
  obtain ⟨w, rfl⟩ := hd₁
  have hd₂' : α₂ ^ 2 ∣ w * α₁ ^ 2 := by rw [mul_comm]; exact hd₂
  obtain ⟨u, rfl⟩ := sq_dvd_of_prime_not_dvd_right hp_α₂ hn_dvd_sq hd₂'
  refine ⟨u, ?_, by ring⟩
  have hnorm : (α₁ ^ 2 * (α₂ ^ 2 * u)).norm = ((p * q : ℕ) : ℤ) ^ 2 := hz
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, gaussian_pow_norm, gaussian_pow_norm, hα₁, hα₂] at hnorm
  have hpq_pos : (0 : ℤ) < (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by
    have hp0 : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    have hq0 : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq.pos
    positivity
  have hcast : ((p * q : ℕ) : ℤ) ^ 2 = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by push_cast; ring
  rw [hcast] at hnorm
  nlinarith

/-! ## Complete area classification for distinct split semiprimes `p * q` -/

/-- Every ordered positive Pythagorean pair `(r, s)` with hypotenuse `p * q` (`p ≠ q` primes
`≡ 1 (mod 4)`) has area product `(r * s : ℤ)` belonging to `twoPrimeAreas a₁ b₁ p a₂ b₂ q`. -/
theorem semiprime_pythagorean_areas_mem_twoPrimeAreas {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    ∃ a₁ b₁ a₂ b₂ : ℤ,
      0 < a₁ ∧ 0 < b₁ ∧ 0 < a₂ ∧ 0 < b₂ ∧
      a₁ ^ 2 + b₁ ^ 2 = (p : ℤ) ^ 2 ∧ a₂ ^ 2 + b₂ ^ 2 = (q : ℤ) ^ 2 ∧
      ∀ r s : ℕ, 0 < r → r < s → r ^ 2 + s ^ 2 = (p * q) ^ 2 →
        ((r * s : ℕ) : ℤ) ∈ twoPrimeAreas a₁ b₁ (p : ℤ) a₂ b₂ (q : ℤ) := by
  obtain ⟨π₁, hπ₁, ha₁, hb₁, hsq₁⟩ := exists_ordered_split_prime hp hp1
  obtain ⟨π₂, hπ₂, ha₂, hb₂, hsq₂⟩ := exists_ordered_split_prime hq hq1
  set a₁ : ℤ := (π₁ ^ 2).re
  set b₁ : ℤ := (π₁ ^ 2).im
  set a₂ : ℤ := (π₂ ^ 2).re
  set b₂ : ℤ := (π₂ ^ 2).im
  refine ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, hsq₁, hsq₂, ?_⟩
  intro r s hr hrs hsq
  have hs : 0 < s := lt_trans hr hrs
  let z : GaussianInt := ⟨(r : ℤ), (s : ℤ)⟩
  have hznorm : z.norm = ((p * q : ℕ) : ℤ) ^ 2 := by
    rw [← gaussian_norm_eq_sq_add_sq]; dsimp [z]; exact_mod_cast hsq
  by_cases hpdvd : ((p : ℤ) : GaussianInt) ∣ z
  · rw [Zsqrtd.intCast_dvd] at hpdvd
    obtain ⟨r', hr'eq⟩ : p ∣ r := Int.ofNat_dvd.mp hpdvd.1
    obtain ⟨s', hs'eq⟩ : p ∣ s := Int.ofNat_dvd.mp hpdvd.2
    have hr'pos : 0 < r' := by
      rcases eq_or_ne r' 0 with rfl | hne
      · simp at hr'eq; omega
      · exact Nat.pos_of_ne_zero hne
    have hrs' : r' < s' := by
      by_contra hge
      have : p * s' ≤ p * r' := Nat.mul_le_mul_left p (by omega)
      omega
    have hsq' : r' ^ 2 + s' ^ 2 = q ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      calc p ^ 2 * (r' ^ 2 + s' ^ 2) = (p * r') ^ 2 + (p * s') ^ 2 := by ring
        _ = r ^ 2 + s ^ 2 := by rw [← hr'eq, ← hs'eq]
        _ = (p * q) ^ 2 := hsq
        _ = p ^ 2 * q ^ 2 := by ring
    have harea' := prime_hypotenuse_area_eq hq hq1 hπ₂ ha₂ hb₂ hr'pos hrs' hsq'
    have hrs_eq : ((r * s : ℕ) : ℤ) = |P₁ (p : ℤ) a₂ * Q₁ (p : ℤ) b₂| := by
      have hpos1 : 0 < P₁ (p : ℤ) a₂ * Q₁ (p : ℤ) b₂ := by
        rw [area_P₁_Q₁]
        have hp0 : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        positivity
      rw [abs_of_pos hpos1, area_P₁_Q₁, hr'eq, hs'eq]
      have hmul : p * r' * (p * s') = p ^ 2 * (r' * s') := by ring
      rw [hmul, Nat.cast_mul, Nat.cast_pow, harea']; dsimp only [a₂, b₂]; ring
    simp [twoPrimeAreas, hrs_eq]
  · by_cases hqdvd : ((q : ℤ) : GaussianInt) ∣ z
    · rw [Zsqrtd.intCast_dvd] at hqdvd
      obtain ⟨r', hr'eq⟩ : q ∣ r := Int.ofNat_dvd.mp hqdvd.1
      obtain ⟨s', hs'eq⟩ : q ∣ s := Int.ofNat_dvd.mp hqdvd.2
      have hr'pos : 0 < r' := by
        rcases eq_or_ne r' 0 with rfl | hne
        · simp at hr'eq; omega
        · exact Nat.pos_of_ne_zero hne
      have hrs' : r' < s' := by
        by_contra hge
        have : q * s' ≤ q * r' := Nat.mul_le_mul_left q (by omega)
        omega
      have hsq' : r' ^ 2 + s' ^ 2 = p ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2)
        calc q ^ 2 * (r' ^ 2 + s' ^ 2) = (q * r') ^ 2 + (q * s') ^ 2 := by ring
          _ = r ^ 2 + s ^ 2 := by rw [← hr'eq, ← hs'eq]
          _ = (p * q) ^ 2 := hsq
          _ = q ^ 2 * p ^ 2 := by ring
      have harea' := prime_hypotenuse_area_eq hp hp1 hπ₁ ha₁ hb₁ hr'pos hrs' hsq'
      have hrs_eq : ((r * s : ℕ) : ℤ) = |P₂ (q : ℤ) a₁ * Q₂ (q : ℤ) b₁| := by
        have hpos2 : 0 < P₂ (q : ℤ) a₁ * Q₂ (q : ℤ) b₁ := by
          rw [area_P₂_Q₂]
          have hq0 : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq.pos
          positivity
        rw [abs_of_pos hpos2, area_P₂_Q₂, hr'eq, hs'eq]
        have hmul : q * r' * (q * s') = q ^ 2 * (r' * s') := by ring
        rw [hmul, Nat.cast_mul, Nat.cast_pow, harea']; dsimp only [a₁, b₁]; ring
      simp [twoPrimeAreas, hrs_eq]
    · -- Primitive case: neither p nor q divides z in GaussianInt
      have hzz : z * star z = ((p : ℤ) : GaussianInt) ^ 2 * ((q : ℤ) : GaussianInt) ^ 2 := by
        rw [← Zsqrtd.norm_eq_mul_conj, hznorm]; push_cast; ring
      have hprod_p : ((p : ℤ) : GaussianInt) ^ 2 ∣ z * star z := ⟨((q : ℤ) : GaussianInt) ^ 2, hzz⟩
      have hprod_q : ((q : ℤ) : GaussianInt) ^ 2 ∣ z * star z :=
        ⟨((p : ℤ) : GaussianInt) ^ 2, by rw [hzz, mul_comm]⟩
      have habs_rs : ((r * s : ℕ) : ℤ) = |z.re * z.im| := by
        have hpos : (0 : ℤ) < (r : ℤ) * (s : ℤ) := by positivity
        dsimp [z]; rw [abs_of_pos hpos]; push_cast; ring
      have hpi1_mk : π₁ ^ 2 = ⟨a₁, b₁⟩ := by ext <;> rfl
      have hpi2_mk : π₂ ^ 2 = ⟨a₂, b₂⟩ := by ext <;> rfl
      have hst1_mk : (star π₁) ^ 2 = ⟨a₁, -b₁⟩ := by
        rw [← star_pow, hpi1_mk]; rfl
      have hst2_mk : (star π₂) ^ 2 = ⟨a₂, -b₂⟩ := by
        rw [← star_pow, hpi2_mk]; rfl
      have hstar_norm₁ : (star π₁).norm = (p : ℤ) := (Zsqrtd.norm_conj π₁).trans hπ₁
      have hstar_norm₂ : (star π₂).norm = (q : ℤ) := (Zsqrtd.norm_conj π₂).trans hπ₂
      rcases split_sq_or_star_sq_dvd hp hp1 hπ₁ hpdvd hprod_p with hd₁ | hd₁ <;>
      rcases split_sq_or_star_sq_dvd hq hq1 hπ₂ hqdvd hprod_q with hd₂ | hd₂
      · obtain ⟨u, hunorm, hu⟩ :=
          eq_mul_unit_of_two_nonassoc_sq_dvd hp hq hpq hπ₁ hπ₂ hznorm hd₁ hd₂
        have heq : ((r * s : ℕ) : ℤ) = |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂| := by
          rw [habs_rs, hu, abs_re_mul_im_mul_unit _ u hunorm, hpi1_mk, hpi2_mk]
          simp [Zsqrtd.mul_re, Zsqrtd.mul_im, P₃, Q₃]; ring_nf
        simp [twoPrimeAreas, heq]
      · obtain ⟨u, hunorm, hu⟩ :=
          eq_mul_unit_of_two_nonassoc_sq_dvd hp hq hpq hπ₁ hstar_norm₂ hznorm hd₁ hd₂
        have hconj : π₁ ^ 2 * (star π₂) ^ 2 = star ((star π₁) ^ 2 * π₂ ^ 2) := by
          rw [← star_pow, ← star_pow, star_mul, star_star, mul_comm]
        have heq : ((r * s : ℕ) : ℤ) = |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| := by
          rw [habs_rs, hu, abs_re_mul_im_mul_unit _ u hunorm, hconj, abs_re_mul_im_star,
            hst1_mk, hpi2_mk]
          simp [Zsqrtd.mul_re, Zsqrtd.mul_im, P₄, Q₄]; ring_nf
        simp [twoPrimeAreas, heq]
      · obtain ⟨u, hunorm, hu⟩ :=
          eq_mul_unit_of_two_nonassoc_sq_dvd hp hq hpq hstar_norm₁ hπ₂ hznorm hd₁ hd₂
        have heq : ((r * s : ℕ) : ℤ) = |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| := by
          rw [habs_rs, hu, abs_re_mul_im_mul_unit _ u hunorm, hst1_mk, hpi2_mk]
          simp [Zsqrtd.mul_re, Zsqrtd.mul_im, P₄, Q₄]; ring_nf
        simp [twoPrimeAreas, heq]
      · obtain ⟨u, hunorm, hu⟩ :=
          eq_mul_unit_of_two_nonassoc_sq_dvd hp hq hpq hstar_norm₁ hstar_norm₂ hznorm hd₁ hd₂
        have hconj : (star π₁) ^ 2 * (star π₂) ^ 2 = star (π₁ ^ 2 * π₂ ^ 2) := by
          rw [← star_pow, ← star_pow, star_mul, mul_comm]
        have heq : ((r * s : ℕ) : ℤ) = |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂| := by
          rw [habs_rs, hu, abs_re_mul_im_mul_unit _ u hunorm, hconj, abs_re_mul_im_star,
            hpi1_mk, hpi2_mk]
          simp [Zsqrtd.mul_re, Zsqrtd.mul_im, P₃, Q₃]; ring_nf
        simp [twoPrimeAreas, heq]

/-! ## Main Milestone-B Impossibility Theorems -/

/-- No `3 × 3` magic square of distinct positive squares has center `(p * q)²` for distinct primes
`p ≠ q` congruent to `1 (mod 4)`. -/
theorem no_magic_square_distinct_split_semiprime_center {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, hsq₁, hsq₂, hareas⟩ :=
    semiprime_pythagorean_areas_mem_twoPrimeAreas hp hq hpq hp1 hq1
  exact no_magic_square_of_areas_mem_two_prime (mul_pos hp.pos hq.pos) ha₁ hb₁ ha₂ hb₂ hsq₁ hsq₂
    hareas

/-- **Semiprime center impossibility (Milestone B).**
For **any** two primes `p, q : ℕ` (equal or distinct, split, inert, or `2`), no `3 × 3` magic
square of 9 distinct positive squares has center entry `((p * q : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_semiprime_center (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 := by
  intro hcen
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    no_magic_square_at_most_one_prime_one_mod_four S hS (p * q) (mul_pos hp.pos hq.pos) hcen
  have eq_p_or_q : ∀ {r : ℕ}, Nat.Prime r → r ∣ p * q → r = p ∨ r = q := by
    intro r hr hd
    rcases hr.dvd_mul.mp hd with hdp | hdq
    · exact Or.inl ((hp.eq_one_or_self_of_dvd r hdp).resolve_left hr.ne_one)
    · exact Or.inr ((hq.eq_one_or_self_of_dvd r hdq).resolve_left hr.ne_one)
  rcases eq_p_or_q hp₁ hd₁ with h1 | h1 <;> rcases eq_p_or_q hp₂ hd₂ with h2 | h2
  · exact hne (h1.trans h2.symm)
  · have hpq_ne : p ≠ q := by rw [← h1, ← h2]; exact hne
    exact no_magic_square_distinct_split_semiprime_center hp hq hpq_ne (h1 ▸ hm₁) (h2 ▸ hm₂) S hS
      hcen
  · have hpq_ne : p ≠ q := by rw [← h2, ← h1]; exact hne.symm
    exact no_magic_square_distinct_split_semiprime_center hp hq hpq_ne (h2 ▸ hm₂) (h1 ▸ hm₁) S hS
      hcen
  · exact hne (h1.trans h2.symm)

private theorem dvd_mul_primes_cases {d p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : d ∣ p * q) : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd d p) (Nat.gcd_dvd_right d p) with hg1 | hgp
  · have hcop : Nat.Coprime d p := hg1
    have hdq : d ∣ q := hcop.dvd_of_dvd_mul_left hd
    rcases hq.eq_one_or_self_of_dvd d hdq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · have hpd : p ∣ d := hgp ▸ Nat.gcd_dvd_left d p
    obtain ⟨d', rfl⟩ := hpd
    have hd'q : d' ∣ q := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
    rcases hq.eq_one_or_self_of_dvd d' hd'q with rfl | rfl
    · exact Or.inr (Or.inl (mul_one p))
    · exact Or.inr (Or.inr (Or.inr rfl))

private theorem dvd_of_scale_center_sq {g r c : ℕ}
    (h : (g : ℤ) ^ 2 * (r : ℤ) ^ 2 = (c : ℤ) ^ 2) : r ∣ c := by
  have hsq : ((g * r : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by push_cast; linarith
  have hnat : (g * r) ^ 2 = c ^ 2 := by exact_mod_cast hsq
  have heq : g * r = c := by
    rcases lt_trichotomy (g * r) c with hlt | heq | hgt
    · exact absurd hnat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hnat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  exact ⟨g, by rw [← heq, mul_comm]⟩

/-- **Divisor-closed inert-scaled semiprime impossibility (Milestone B).**
If `k : ℕ` has no prime divisor `≡ 1 (mod 4)` and `p, q : ℕ` are primes, then for every `c : ℕ`
dividing `k * (p * q)`, no `3 × 3` magic square of 9 distinct positive squares has center `c²`. -/
theorem no_magic_square_dvd_inert_mul_semiprime_center {c k p q : ℕ}
    (hk : ∀ r : ℕ, Nat.Prime r → r ∣ k → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hdvd : c ∣ k * (p * q))
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    norm_num at hcen; omega
  · obtain ⟨R, hpos, hprim, hmag, g, _hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
    have hrdvd_c : R.r11 ∣ c := dvd_of_scale_center_sq (g := g)
      (by calc (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 = (g : ℤ) ^ 2 * R.toSquare.a11 := rfl
        _ = S.a11 := hscale
        _ = (c : ℤ) ^ 2 := hcen)
    have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
    have hcop : Nat.Coprime R.r11 k :=
      Nat.coprime_of_dvd fun r hr hrR hrk => hk r hr hrk (hmod r hr hrR)
    have hrdvd_pq : R.r11 ∣ p * q := hcop.dvd_of_dvd_mul_left (dvd_trans hrdvd_c hdvd)
    rcases dvd_mul_primes_cases hp hq hrdvd_pq with h1 | hp' | hq' | hpq'
    · apply no_magic_square_prime_power_center 2 0 Nat.prime_two R.toSquare hmag
      change (R.r11 : ℤ) ^ 2 = ((2 ^ 0 : ℕ) : ℤ) ^ 2
      rw [h1]; norm_num
    · apply no_magic_square_prime_power_center p 1 hp R.toSquare hmag
      change (R.r11 : ℤ) ^ 2 = ((p ^ 1 : ℕ) : ℤ) ^ 2
      rw [hp', pow_one]
    · apply no_magic_square_prime_power_center q 1 hq R.toSquare hmag
      change (R.r11 : ℤ) ^ 2 = ((q ^ 1 : ℕ) : ℤ) ^ 2
      rw [hq', pow_one]
    · apply no_magic_square_semiprime_center p q hp hq R.toSquare hmag
      change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2
      rw [hpq']

/-- **Inert-scaled semiprime center impossibility.**
If `k : ℕ` has no prime divisor `≡ 1 (mod 4)` and `p, q : ℕ` are primes, no `3 × 3` magic square
of 9 distinct positive squares has center `((k * p * q : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_inert_mul_semiprime_center {k p q : ℕ}
    (hk : ∀ r : ℕ, Nat.Prime r → r ∣ k → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((k * p * q : ℕ) : ℤ) ^ 2 :=
  no_magic_square_dvd_inert_mul_semiprime_center hk hp hq (by rw [mul_assoc]) S hS

/-- **Infinite `2 ^ a * m * p * q` family impossibility (Milestone B).**
For any `a, m : ℕ` where every prime dividing `m` satisfies `r % 4 = 3` and any primes `p, q : ℕ`,
no `3 × 3` magic square of 9 distinct positive squares has center `((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_two_pow_inert_semiprime_center (a m p q : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
  · intro hcen
    have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    simp at hcen; omega
  · refine no_magic_square_inert_mul_semiprime_center (k := 2 ^ a * m) ?_ hp hq S hS
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hr2 | hrm
    · have hr_eq_2 : r = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
      subst hr_eq_2; decide
    · have hr3 := hm r hr hrm
      omega

end MagicSquared.Gaussian.SemiprimeCenterImpossibility
