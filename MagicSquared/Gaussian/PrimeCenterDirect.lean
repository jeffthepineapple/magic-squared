import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring

/-!
# Direct Gaussian-Integer Impossibility of Prime-Root Center

This module gives a direct, self-contained proof (without `Ultrametric`) that no `3×3` magic square
of distinct positive squares can have center `p²` for a prime `p : ℕ`.

By unique factorization in the Euclidean domain `GaussianInt` (`ℤ[i]`), the equation
`A² + B² = p²` with `0 < A < B` has at most one solution: `p` cannot remain prime in `ℤ[i]`
(otherwise `p ∣ ⟨A, B⟩`, forcing `p ≤ A < p`), so `p = π * star π` for a Gaussian prime `π` of
norm `p`, and every solution `z = ⟨A, B⟩` with `0 < A < B` is a unit multiple of `π²` or
`(star π)²`, which determines `(A, B)` uniquely in the octant `0 < A < B`. Meanwhile,
`four_pythagorean_triangles_of_magic` requires four pairwise distinct Pythagorean pairs with
hypotenuse `p`.
-/

namespace MagicSquared.Gaussian.PrimeCenterDirect

open GaussianInt

private theorem norm_eq_re_sq_add_im_sq (z : GaussianInt) :
    z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private theorem unit_coords_of_norm_one {u : GaussianInt} (hu : u.norm = 1) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  rw [norm_eq_re_sq_add_im_sq] at hu
  have hre : -1 ≤ u.re ∧ u.re ≤ 1 :=
    ⟨by nlinarith [sq_nonneg u.im], by nlinarith [sq_nonneg u.im]⟩
  have him : -1 ≤ u.im ∧ u.im ≤ 1 :=
    ⟨by nlinarith [sq_nonneg u.re], by nlinarith [sq_nonneg u.re]⟩
  have hrc : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
  have hic : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
  rcases hrc with hr | hr | hr <;> rcases hic with hi | hi | hi <;>
    (try { exfalso; rw [hr, hi] at hu; norm_num at hu })
  · exact Or.inr (Or.inl ⟨hr, hi⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hr, hi⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hr, hi⟩))
  · exact Or.inl ⟨hr, hi⟩

private theorem pos_quadrant_eq_of_mul_norm_one {P Q w u₁ u₂ : GaussianInt}
    (hPr : 0 < P.re) (hPi : 0 < P.im) (hQr : 0 < Q.re) (hQi : 0 < Q.im)
    (hu₁ : u₁.norm = 1) (hu₂ : u₂.norm = 1) (hP : P = w * u₁) (hQ : Q = w * u₂) :
    P = Q := by
  have hu₁_mul : u₁ * star u₁ = 1 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hu₁, Int.cast_one]
  set v : GaussianInt := star u₁ * u₂
  have hv_norm : v.norm = 1 := by
    simp only [v, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hu₁, hu₂, mul_one]
  have hQP : Q = P * v := by
    calc
      Q = w * 1 * u₂ := by rw [mul_one, hQ]
      _ = w * (u₁ * star u₁) * u₂ := by rw [hu₁_mul]
      _ = (w * u₁) * (star u₁ * u₂) := by ring
      _ = P * v := by rw [← hP]
  have hre : Q.re = P.re * v.re + (-1) * P.im * v.im := by
    rw [hQP, Zsqrtd.mul_re]
  have him : Q.im = P.re * v.im + P.im * v.re := by
    rw [hQP, Zsqrtd.mul_im]
  rcases unit_coords_of_norm_one hv_norm with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ <;>
    rw [hr, hi] at hre him
  · ext
    · linarith
    · linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

private theorem gaussian_prime_of_irreducible {q : GaussianInt} (hq : Irreducible q)
    (hq0 : q ≠ 0) : Prime q :=
  (Ideal.span_singleton_prime hq0).mp (PrincipalIdealRing.isMaximal_of_irreducible hq).isPrime

private theorem prime_of_norm_eq_prime {p : ℕ} (hp : Nat.Prime p) {q : GaussianInt}
    (hq : q.norm = (p : ℤ)) : Prime q := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [Zsqrtd.norm_zero] at hq
    have hp0 : 0 < p := hp.pos
    omega
  apply gaussian_prime_of_irreducible _ hq0
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 : q.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) q).mpr hu
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · intro a b hab
    have hmul : a.norm.natAbs * b.norm.natAbs = p := by
      have h1 : (a.norm * b.norm).natAbs = p := by
        rw [← Zsqrtd.norm_mul, ← hab, hq]
        exact Int.natAbs_ofNat p
      rwa [Int.natAbs_mul] at h1
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul.symm⟩ with ha1 | hap
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
    · right
      rw [hap] at hmul
      have hb1 : b.norm.natAbs = 1 := by nlinarith [hp.pos]
      exact Zsqrtd.norm_eq_one_iff.mp hb1

private theorem eq_sq_mul_unit_of_dvd {p : ℕ} (hp : Nat.Prime p) {z q : GaussianInt}
    (hz : z.norm = (p : ℤ) ^ 2) (hndvd : ¬ (((p : ℤ) : GaussianInt) ∣ z))
    (hq : q.norm = (p : ℤ)) (hdvd : q ∣ z) :
    ∃ u : GaussianInt, u.norm = 1 ∧ z = q ^ 2 * u := by
  have hqp : Prime q := prime_of_norm_eq_prime hp hq
  obtain ⟨w, rfl⟩ := hdvd
  have hwnorm : w.norm = (p : ℤ) := by
    have h1 : q.norm * w.norm = (p : ℤ) ^ 2 := by rw [← Zsqrtd.norm_mul, hz]
    rw [hq] at h1
    nlinarith [hp.two_le]
  have hwconj : w * star w = q * star q := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj, hwnorm, hq]
  have hqdvd : q ∣ w * star w := ⟨star q, hwconj⟩
  rcases hqp.dvd_or_dvd hqdvd with hqw | hqsw
  · obtain ⟨u, rfl⟩ := hqw
    have hunorm : u.norm = 1 := by
      rw [Zsqrtd.norm_mul, hq] at hwnorm
      nlinarith [hp.two_le]
    exact ⟨u, hunorm, by ring⟩
  · exfalso
    obtain ⟨u, hu⟩ := hqsw
    have hw : w = star q * star u := by
      calc
        w = star (star w) := (star_star w).symm
        _ = star (q * u) := by rw [hu]
        _ = star u * star q := star_mul q u
        _ = star q * star u := mul_comm _ _
    apply hndvd
    refine ⟨star u, ?_⟩
    calc
      q * w = q * (star q * star u) := by rw [hw]
      _ = (q * star q) * star u := by ring
      _ = ((p : ℤ) : GaussianInt) * star u := by rw [← Zsqrtd.norm_eq_mul_conj, hq]

private theorem not_intCast_dvd_of_legs {p A B : ℕ} (_hp : Nat.Prime p)
    (hA : 0 < A) (_hAB : A < B) (hB : 0 < B) (h : A ^ 2 + B ^ 2 = p ^ 2) :
    ¬ (((p : ℤ) : GaussianInt) ∣ ⟨(A : ℤ), (B : ℤ)⟩) := by
  intro hdvd
  rw [Zsqrtd.intCast_dvd] at hdvd
  have hpA : p ∣ A := Int.ofNat_dvd.mp hdvd.1
  have hle : p ≤ A := Nat.le_of_dvd hA hpA
  have hsq : p ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hle 2
  have hB2 : 0 < B ^ 2 := by positivity
  omega

private theorem exists_norm_eq_prime_of_legs {p A B : ℕ} (hp : Nat.Prime p)
    (hA : 0 < A) (hAB : A < B) (h : A ^ 2 + B ^ 2 = p ^ 2) :
    ∃ π : GaussianInt, π.norm = (p : ℤ) := by
  have hB : 0 < B := lt_trans hA hAB
  have hndvd := not_intCast_dvd_of_legs hp hA hAB hB h
  have hnot_irr : ¬ Irreducible (p : GaussianInt) := by
    intro hirr
    have hp0 : (p : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hprime : Prime (p : GaussianInt) := gaussian_prime_of_irreducible hirr hp0
    set z : GaussianInt := ⟨(A : ℤ), (B : ℤ)⟩
    have hznorm : z.norm = (p : ℤ) ^ 2 := by
      rw [norm_eq_re_sq_add_im_sq]
      dsimp [z]
      exact_mod_cast h
    have hzconj : z * star z = (p : GaussianInt) * (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hznorm]
      push_cast
      ring
    have hdvd_mul : (p : GaussianInt) ∣ z * star z := ⟨(p : GaussianInt), hzconj⟩
    rcases hprime.dvd_or_dvd hdvd_mul with hdz | hdsz
    · apply hndvd
      simpa using hdz
    · apply hndvd
      obtain ⟨u, hu⟩ := hdsz
      refine ⟨star u, ?_⟩
      calc
        z = star (star z) := (star_star z).symm
        _ = star ((p : GaussianInt) * u) := by rw [hu]
        _ = star u * star (p : GaussianInt) := star_mul _ _
        _ = ((p : ℤ) : GaussianInt) * star u := by
          have hsp : star (p : GaussianInt) = ((p : ℤ) : GaussianInt) := by
            ext <;> simp
          rw [hsp, mul_comm]
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p hnot_irr
  refine ⟨⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  rw [norm_eq_re_sq_add_im_sq]
  dsimp only
  exact_mod_cast hab

private theorem legs_or_swap_eq_sq_mul_unit {p A B : ℕ} (hp : Nat.Prime p)
    {π : GaussianInt} (hπ : π.norm = (p : ℤ))
    (hA : 0 < A) (hAB : A < B) (h : A ^ 2 + B ^ 2 = p ^ 2) :
    (∃ u : GaussianInt, u.norm = 1 ∧ (⟨(A : ℤ), (B : ℤ)⟩ : GaussianInt) = π ^ 2 * u) ∨
    (∃ u : GaussianInt, u.norm = 1 ∧ (⟨(B : ℤ), (A : ℤ)⟩ : GaussianInt) = π ^ 2 * u) := by
  have hB : 0 < B := lt_trans hA hAB
  set z : GaussianInt := ⟨(A : ℤ), (B : ℤ)⟩
  have hznorm : z.norm = (p : ℤ) ^ 2 := by
    rw [norm_eq_re_sq_add_im_sq]
    dsimp [z]
    exact_mod_cast h
  have hndvd : ¬ (((p : ℤ) : GaussianInt) ∣ z) :=
    not_intCast_dvd_of_legs hp hA hAB hB h
  have hπp : Prime π := prime_of_norm_eq_prime hp hπ
  have hz_eq : z * star z = π * (star π * (π * star π)) := by
    have hp_eq : ((p : ℤ) : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj, hπ]
    calc
      z * star z = (z.norm : GaussianInt) := (Zsqrtd.norm_eq_mul_conj z).symm
      _ = (((p : ℤ) ^ 2 : ℤ) : GaussianInt) := by rw [hznorm]
      _ = ((p : ℤ) : GaussianInt) * ((p : ℤ) : GaussianInt) := by push_cast; ring
      _ = (π * star π) * (π * star π) := by rw [hp_eq]
      _ = π * (star π * (π * star π)) := by ring
  rcases hπp.dvd_or_dvd ⟨star π * (π * star π), hz_eq⟩ with hdvd | hdvd_star
  · exact Or.inl (eq_sq_mul_unit_of_dvd hp hznorm hndvd hπ hdvd)
  · right
    have hsπ_dvd : star π ∣ z := by
      obtain ⟨k, hk⟩ := hdvd_star
      refine ⟨star k, ?_⟩
      calc
        z = star (star z) := (star_star z).symm
        _ = star (π * k) := by rw [hk]
        _ = star k * star π := star_mul π k
        _ = star π * star k := mul_comm _ _
    have hsπ_norm : (star π).norm = (p : ℤ) := by rw [Zsqrtd.norm_conj, hπ]
    obtain ⟨u, hunorm, hu⟩ := eq_sq_mul_unit_of_dvd hp hznorm hndvd hsπ_norm hsπ_dvd
    refine ⟨⟨0, 1⟩ * star u, ?_, ?_⟩
    · have hi : (⟨0, 1⟩ : GaussianInt).norm = 1 := by simp [Zsqrtd.norm_def]
      rw [Zsqrtd.norm_mul, hi, Zsqrtd.norm_conj, hunorm, mul_one]
    · have hswap : (⟨(B : ℤ), (A : ℤ)⟩ : GaussianInt) = ⟨0, 1⟩ * star z := by
        ext <;> simp [z]
      have hstar_sq : star ((star π) ^ 2 * u) = π ^ 2 * star u := by
        calc
          star ((star π) ^ 2 * u) = star u * star ((star π) ^ 2) := star_mul _ _
          _ = star u * (star (star π)) ^ 2 := by simp [sq, star_mul]
          _ = π ^ 2 * star u := by rw [star_star, mul_comm]
      rw [hswap, hu, hstar_sq]
      ring

/-- For a prime `p`, the Pythagorean equation `A² + B² = p²` with `0 < A < B` has at most one
solution in `ℕ × ℕ`. -/
theorem pythagorean_legs_prime_hypotenuse_unique {p A₁ B₁ A₂ B₂ : ℕ} (hp : Nat.Prime p)
    (hA₁ : 0 < A₁) (hAB₁ : A₁ < B₁) (h₁ : A₁ ^ 2 + B₁ ^ 2 = p ^ 2)
    (hA₂ : 0 < A₂) (hAB₂ : A₂ < B₂) (h₂ : A₂ ^ 2 + B₂ ^ 2 = p ^ 2) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  obtain ⟨π, hπ⟩ := exists_norm_eq_prime_of_legs hp hA₁ hAB₁ h₁
  have hB₁ : 0 < B₁ := lt_trans hA₁ hAB₁
  have hB₂ : 0 < B₂ := lt_trans hA₂ hAB₂
  have hA₁z : (0 : ℤ) < (A₁ : ℤ) := by exact_mod_cast hA₁
  have hB₁z : (0 : ℤ) < (B₁ : ℤ) := by exact_mod_cast hB₁
  have hA₂z : (0 : ℤ) < (A₂ : ℤ) := by exact_mod_cast hA₂
  have hB₂z : (0 : ℤ) < (B₂ : ℤ) := by exact_mod_cast hB₂
  rcases legs_or_swap_eq_sq_mul_unit hp hπ hA₁ hAB₁ h₁ with ⟨u₁, hu₁, hP₁⟩ | ⟨u₁, hu₁, hP₁⟩ <;>
    rcases legs_or_swap_eq_sq_mul_unit hp hπ hA₂ hAB₂ h₂ with ⟨u₂, hu₂, hP₂⟩ | ⟨u₂, hu₂, hP₂⟩
  · have heq := pos_quadrant_eq_of_mul_norm_one hA₁z hB₁z hA₂z hB₂z hu₁ hu₂ hP₁ hP₂
    simp only [Zsqrtd.mk.injEq, Nat.cast_inj] at heq
    exact heq
  · have heq := pos_quadrant_eq_of_mul_norm_one hA₁z hB₁z hB₂z hA₂z hu₁ hu₂ hP₁ hP₂
    simp only [Zsqrtd.mk.injEq, Nat.cast_inj] at heq
    omega
  · have heq := pos_quadrant_eq_of_mul_norm_one hB₁z hA₁z hA₂z hB₂z hu₁ hu₂ hP₁ hP₂
    simp only [Zsqrtd.mk.injEq, Nat.cast_inj] at heq
    omega
  · have heq := pos_quadrant_eq_of_mul_norm_one hB₁z hA₁z hB₂z hA₂z hu₁ hu₂ hP₁ hP₂
    simp only [Zsqrtd.mk.injEq, Nat.cast_inj] at heq
    exact ⟨heq.2, heq.1⟩

/-- Direct Gaussian-integer proof (without `Ultrametric`) that no `3×3` magic square of distinct
positive squares can have center `p²` for a prime `p`. -/
theorem no_magic_square_prime_center :
    ∀ p : ℕ, Nat.Prime p → ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (p : ℤ) ^ 2 := by
  intro p hp S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, _, _, _, _,
    ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, -, -, ⟨hne12, -⟩, -⟩ :=
    four_pythagorean_triangles_of_magic S hS p hp.pos hcen
  obtain ⟨rfl, rfl⟩ := pythagorean_legs_prime_hypotenuse_unique hp h1p h1q h1c h2p h2q h2c
  exact hne12 rfl

end MagicSquared.Gaussian.PrimeCenterDirect
