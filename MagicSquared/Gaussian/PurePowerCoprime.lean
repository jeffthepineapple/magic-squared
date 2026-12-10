import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring

/-!
# Split Gaussian Primes and Pure-Power Coordinate Coprimality

For a rational prime `p ≡ 1 (mod 4)` and a split Gaussian prime `π : GaussianInt`
with `π.norm = p`, we establish:

* `gaussian_prime_of_norm_prime` : `π` (and `star π`) is prime in `GaussianInt`.
* `gaussian_split_prime_not_dvd_two` : `¬ (π ∣ (2 : GaussianInt))`.
* `gaussian_split_prime_not_associated_star` : `¬ Associated π (star π)`.
* `gaussian_pow_parts_coprime` : for `1 ≤ m`, `p` divides neither `(π ^ m).re` nor `(π ^ m).im`.
* `gaussian_pow_parts_isCoprime` : `(π ^ m).re` and `(π ^ m).im` are coprime integers for all `m`.
-/

namespace MagicSquared.Gaussian.PurePowerCoprime

open GaussianInt

/-- Norm of a Gaussian integer as sum of squares of its coordinates. -/
theorem gaussian_norm_eq_sq_add_sq (z : GaussianInt) :
    z.re ^ 2 + z.im ^ 2 = z.norm := by
  rw [Zsqrtd.norm_def]
  ring

/-- Norm of a natural-number power in `GaussianInt`. -/
theorem gaussian_pow_norm (z : GaussianInt) (m : ℕ) :
    (z ^ m).norm = z.norm ^ m :=
  map_pow Zsqrtd.normMonoidHom z m

/-- Sum-of-squares norm identity for powers of `π` with `π.norm = p`. -/
theorem gaussian_pow_re_sq_add_im_sq {p : ℕ} {π : GaussianInt} (hπ : π.norm = p) (m : ℕ) :
    (π ^ m).re ^ 2 + (π ^ m).im ^ 2 = (p : ℤ) ^ m := by
  rw [gaussian_norm_eq_sq_add_sq, gaussian_pow_norm, hπ]

/-- If `π.norm = p`, then `(p : GaussianInt) = π * star π`. -/
theorem gaussian_natCast_eq_mul_star {p : ℕ} {π : GaussianInt} (hπ : π.norm = p) :
    (p : GaussianInt) = π * star π := by
  have h := Zsqrtd.norm_eq_mul_conj π
  rw [hπ] at h
  exact_mod_cast h

/-- A rational prime cannot equal the square of an integer. -/
private theorem nat_prime_ne_int_mul_self {p : ℕ} (hp : Nat.Prime p) (a : ℤ) :
    a * a ≠ (p : ℤ) := by
  intro h
  have hnat : a.natAbs * a.natAbs = p := by
    have h1 : ((a.natAbs * a.natAbs : ℕ) : ℤ) = a * a := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']
    omega
  rcases hp.eq_one_or_self_of_dvd a.natAbs ⟨a.natAbs, hnat.symm⟩ with h1 | hp'
  · rw [h1] at hnat
    exact hp.ne_one hnat.symm
  · have hp2 := hp.two_le
    nlinarith

/-- Any Gaussian integer whose norm is a rational prime `p` is irreducible in `GaussianInt`. -/
theorem gaussian_irreducible_of_norm_prime {p : ℕ} (hp : Nat.Prime p)
    {π : GaussianInt} (hπ : π.norm = p) : Irreducible π := by
  refine ⟨?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0)]
    have hp2 := hp.two_le
    omega
  · intro a b hab
    have hnorm : a.norm * b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hπ]
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      have ha : (a.norm.natAbs : ℤ) = a.norm := GaussianInt.abs_natCast_norm a
      have hb : (b.norm.natAbs : ℤ) = b.norm := GaussianInt.abs_natCast_norm b
      have hcast : ((a.norm.natAbs * b.norm.natAbs : ℕ) : ℤ) = (p : ℤ) := by
        rw [Nat.cast_mul, ha, hb, hnorm]
      exact Nat.cast_inj.mp hcast
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnat.symm⟩ with ha1 | hap
    · left
      exact Zsqrtd.norm_eq_one_iff.mp ha1
    · right
      have hb1 : b.norm.natAbs = 1 := by
        rw [hap] at hnat
        have hp0 := hp.pos
        nlinarith
      exact Zsqrtd.norm_eq_one_iff.mp hb1

/-- Any Gaussian integer whose norm is a rational prime `p` is prime in `GaussianInt`. -/
theorem gaussian_prime_of_norm_prime {p : ℕ} (hp : Nat.Prime p)
    {π : GaussianInt} (hπ : π.norm = p) : Prime π :=
  _root_.irreducible_iff_prime.mp (gaussian_irreducible_of_norm_prime hp hπ)

/-- If `π.norm = p` for prime `p`, then `star π` is also prime in `GaussianInt`. -/
theorem gaussian_prime_star_of_norm_prime {p : ℕ} (hp : Nat.Prime p)
    {π : GaussianInt} (hπ : π.norm = p) : Prime (star π) :=
  gaussian_prime_of_norm_prime hp ((Zsqrtd.norm_conj π).trans hπ)

/-- Every prime `p ≡ 1 (mod 4)` splits as `π.norm = p` with strictly positive coordinates. -/
theorem exists_gaussian_split_prime {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = p ∧ 0 < π.re ∧ 0 < π.im := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨⟨a, b⟩, ?_, ?_, ?_⟩
  · rw [← gaussian_norm_eq_sq_add_sq]
    dsimp only
    exact_mod_cast hab
  · have ha0 : a ≠ 0 := by
      rintro rfl
      have hbp : (b : ℤ) * (b : ℤ) = (p : ℤ) := by
        have : b ^ 2 = p := by simpa using hab
        exact_mod_cast (by ring_nf; exact this : b * b = p)
      exact nat_prime_ne_int_mul_self hp b hbp
    exact Int.ofNat_pos.mpr (Nat.pos_of_ne_zero ha0)
  · have hb0 : b ≠ 0 := by
      rintro rfl
      have hap : (a : ℤ) * (a : ℤ) = (p : ℤ) := by
        have : a ^ 2 = p := by simpa using hab
        exact_mod_cast (by ring_nf; exact this : a * a = p)
      exact nat_prime_ne_int_mul_self hp a hap
    exact Int.ofNat_pos.mpr (Nat.pos_of_ne_zero hb0)

/-- Coordinate classification of Gaussian units. -/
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

/-- (1) A split Gaussian prime over `p ≡ 1 (mod 4)` never divides `2` in `GaussianInt`. -/
theorem gaussian_split_prime_not_dvd_two {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) : ¬ (π ∣ (2 : GaussianInt)) := by
  rintro ⟨z, hz⟩
  have hnorm : ((2 : GaussianInt).norm) = (π * z).norm := congr_arg Zsqrtd.norm hz
  rw [Zsqrtd.norm_mul, hπ] at hnorm
  have h2 : (2 : GaussianInt).norm = 4 := rfl
  rw [h2] at hnorm
  have hp2 := hp.two_le
  have hp5 : (5 : ℤ) ≤ (p : ℤ) := by omega
  have hz0 : 0 ≤ z.norm := GaussianInt.norm_nonneg z
  rcases eq_or_lt_of_le hz0 with hz_zero | hz_pos
  · rw [← hz_zero] at hnorm
    omega
  · have hz1 : 1 ≤ z.norm := by omega
    have hge : (5 : ℤ) ≤ (p : ℤ) * z.norm := by nlinarith
    omega

/-- (2) A split Gaussian prime over `p ≡ 1 (mod 4)` is not associated to its conjugate `star π`. -/
theorem gaussian_split_prime_not_associated_star {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hre : (π * ↑u).re = (star π).re := congr_arg Zsqrtd.re hu
  have him : (π * ↑u).im = (star π).im := congr_arg Zsqrtd.im hu
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im] at hre him
  have hnorm : π.re * π.re + π.im * π.im = (p : ℤ) := by
    rw [Zsqrtd.norm_def] at hπ
    linarith
  rcases gaussian_unit_coords u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩
  · rw [ux, uy] at hre him
    have him0 : π.im = 0 := by omega
    rw [him0] at hnorm
    exact nat_prime_ne_int_mul_self hp π.re (by omega)
  · rw [ux, uy] at hre him
    have hre0 : π.re = 0 := by omega
    rw [hre0] at hnorm
    exact nat_prime_ne_int_mul_self hp π.im (by omega)
  · rw [ux, uy] at hre him
    have heq : π.re = -π.im := by omega
    rw [heq] at hnorm
    have h2p : 2 * (π.im * π.im) = (p : ℤ) := by ring_nf at hnorm ⊢; omega
    omega
  · rw [ux, uy] at hre him
    have heq : π.re = π.im := by omega
    rw [heq] at hnorm
    have h2p : 2 * (π.im * π.im) = (p : ℤ) := by ring_nf at hnorm ⊢; omega
    omega

/-- If `(p : GaussianInt)` divides `π ^ m`, we reach a contradiction with non-association of `π`
and `star π`. -/
private theorem not_natCast_dvd_pow {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) (m : ℕ) :
    ¬ (((p : ℤ) : GaussianInt) ∣ π ^ m) := by
  intro hdvd
  have hcast : ((p : ℤ) : GaussianInt) = π * star π := by
    simpa using gaussian_natCast_eq_mul_star hπ
  rw [hcast] at hdvd
  have hstar_dvd_pow : star π ∣ π ^ m := dvd_trans (dvd_mul_left (star π) π) hdvd
  have hstar_prime : Prime (star π) := gaussian_prime_star_of_norm_prime hp hπ
  have hstar_dvd_pi : star π ∣ π := hstar_prime.dvd_of_dvd_pow hstar_dvd_pow
  obtain ⟨u, hu⟩ := hstar_dvd_pi
  have hpi_irr : Irreducible π := gaussian_irreducible_of_norm_prime hp hπ
  rcases hpi_irr.isUnit_or_isUnit hu with hstar_unit | hu_unit
  · exact hstar_prime.not_unit hstar_unit
  · obtain ⟨u', rfl⟩ := hu_unit
    have hassoc : Associated (star π) π := ⟨u', hu.symm⟩
    exact gaussian_split_prime_not_associated_star hp hp4 hπ hassoc.symm

/-- (3) For `m ≥ 1`, `p` divides neither the real part nor the imaginary part of `π ^ m`. -/
theorem gaussian_pow_parts_coprime {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ((p : ℤ) ∣ (π ^ m).re) ∧ ¬ ((p : ℤ) ∣ (π ^ m).im) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsum_dvd : (p : ℤ) ∣ (π ^ m).re ^ 2 + (π ^ m).im ^ 2 := by
    rw [gaussian_pow_re_sq_add_im_sq hπ m]
    exact dvd_pow_self (p : ℤ) (by omega : m ≠ 0)
  constructor
  · intro hre
    have hre2 : (p : ℤ) ∣ (π ^ m).re ^ 2 := dvd_pow hre (by decide : 2 ≠ 0)
    have him2 : (p : ℤ) ∣ (π ^ m).im ^ 2 := (dvd_add_right hre2).mp hsum_dvd
    have him : (p : ℤ) ∣ (π ^ m).im := hpZ.dvd_of_dvd_pow him2
    have hboth : ((p : ℤ) : GaussianInt) ∣ π ^ m :=
      (Zsqrtd.intCast_dvd (p : ℤ) (π ^ m)).mpr ⟨hre, him⟩
    exact not_natCast_dvd_pow hp hp4 hπ m hboth
  · intro him
    have him2 : (p : ℤ) ∣ (π ^ m).im ^ 2 := dvd_pow him (by decide : 2 ≠ 0)
    have hre2 : (p : ℤ) ∣ (π ^ m).re ^ 2 := (dvd_add_left him2).mp hsum_dvd
    have hre : (p : ℤ) ∣ (π ^ m).re := hpZ.dvd_of_dvd_pow hre2
    have hboth : ((p : ℤ) : GaussianInt) ∣ π ^ m :=
      (Zsqrtd.intCast_dvd (p : ℤ) (π ^ m)).mpr ⟨hre, him⟩
    exact not_natCast_dvd_pow hp hp4 hπ m hboth

/-- Both coordinates of `π ^ m` (`1 ≤ m`) are nonzero. -/
theorem gaussian_pow_parts_nonzero {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) {m : ℕ} (hm : 1 ≤ m) :
    (π ^ m).re ≠ 0 ∧ (π ^ m).im ≠ 0 := by
  obtain ⟨hre, him⟩ := gaussian_pow_parts_coprime hp hp4 hπ hm
  exact ⟨fun h0 => hre (h0 ▸ dvd_zero _), fun h0 => him (h0 ▸ dvd_zero _)⟩

/-- For every `m : ℕ`, the real and imaginary parts of `π ^ m` are coprime in `ℤ`. -/
theorem gaussian_pow_parts_isCoprime {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) (m : ℕ) :
    IsCoprime (π ^ m).re (π ^ m).im := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, 0, by simp⟩
  · refine Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_of_dvd fun q hq hqre hqim => ?_)
    have hqreZ : (q : ℤ) ∣ (π ^ m).re := Int.ofNat_dvd_left.mpr hqre
    have hqimZ : (q : ℤ) ∣ (π ^ m).im := Int.ofNat_dvd_left.mpr hqim
    have hqsum : (q : ℤ) ∣ (p : ℤ) ^ m := by
      rw [← gaussian_pow_re_sq_add_im_sq hπ m]
      exact dvd_add (dvd_pow hqreZ (by decide)) (dvd_pow hqimZ (by decide))
    have hqpowN : q ∣ p ^ m := by exact_mod_cast hqsum
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpowN
    rcases hp.eq_one_or_self_of_dvd q hqp with rfl | rfl
    · exact hq.ne_one rfl
    · exact (gaussian_pow_parts_coprime hp hp4 hπ hm).1 hqreZ

end MagicSquared.Gaussian.PurePowerCoprime
