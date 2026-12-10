import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Ultrametric
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Descent.CoprimeStepGCD
import MagicSquared.Gaussian.PrimePowerImpossibility
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# General Two-Prime Center Structure (`c = p ^ a * q ^ b`)

For any two distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) and positive exponents
`1 ≤ a`, `1 ≤ b`, let `c = p ^ a * q ^ b`:

1. **Gaussian Factorization & Exact Count of Completely Primitive Triangles**:
   - An ordered Pythagorean pair `0 < A < B` with `A ^ 2 + B ^ 2 = c ^ 2` satisfies
     `Nat.Coprime A B` iff `¬ p ∣ A ∧ ¬ q ∣ A` (iff `¬ p ∣ Nat.gcd A B ∧ ¬ q ∣ Nat.gcd A B`).
   - In `GaussianInt`, every such pair factors up to a unit as
     `(π_p ^ (2 * a) ∨ (star π_p) ^ (2 * a)) * (π_q ^ (2 * b) ∨ (star π_q) ^ (2 * b))`.
   - Combined with `PrimePowerImpossibility.prime_mod_four_eq_one_primitive_pythagorean_unique`,
     there are **exact 2** (hence **at most 2**) completely primitive ordered pairs `(A, B)` with
     `0 < A < B` and `A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2`.
2. **Rigid Partition of the 4 Magic Triangles on Primitive `R` (`R.r11 = p ^ a * q ^ b`)**:
   - By `CoprimeStepGCD` and `Ultrametric.odd_prime_valuation_three_min`, at most `1` of the `4`
     magic triangles has `p ∣ Nat.gcd pᵢ qᵢ` and at most `1` has `q ∣ Nat.gcd pᵢ qᵢ`.
   - Hence at least `2` — and by (1) **exact 2** — of the `4` magic triangles are completely
     primitive (`Nat.Coprime pᵢ qᵢ`), forcing **both** completely primitive triangles of `c` to
     appear among the `4` magic triangles, alongside **exact 1** pure `p`-multiple
     (`p ∣ gcd ∧ ¬ q ∣ gcd`), **exact 1** pure `q`-multiple (`q ∣ gcd ∧ ¬ p ∣ gcd`), and **zero**
     joint `p * q`-multiples!
-/

namespace MagicSquared.Gaussian.TwoPrimeGeneralStructure

open MagicSquared.Ultrametric
open MagicSquared.Descent.CoprimeStepGCD
open MagicSquared.Gaussian.PrimePowerImpossibility
open RootSquare3x3

/-! ## Section 1: Divisibility and Coprimality on `A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2` -/

/-- If a prime `r ∣ c` divides one leg of `A ^ 2 + B ^ 2 = c ^ 2`, it divides `Nat.gcd A B`. -/
theorem prime_dvd_left_iff_dvd_gcd {r c A B : ℕ} (hr : Nat.Prime r) (hrc : r ∣ c)
    (hpy : A ^ 2 + B ^ 2 = c ^ 2) : r ∣ A ↔ r ∣ Nat.gcd A B := by
  refine ⟨fun hrA => Nat.dvd_gcd hrA ?_, fun hg => hg.trans (Nat.gcd_dvd_left A B)⟩
  have hsum : r ^ 2 ∣ A ^ 2 + B ^ 2 := hpy ▸ pow_dvd_pow_of_dvd hrc 2
  have hrB2 : r ^ 2 ∣ B ^ 2 := (Nat.dvd_add_right (pow_dvd_pow_of_dvd hrA 2)).mp hsum
  exact hr.dvd_of_dvd_pow ((dvd_pow_self r (by decide : 2 ≠ 0)).trans hrB2)

/-- For an odd prime `r ∣ c` and `2 * A * B = |d|`, `(r : ℤ) ∣ d` iff `r ∣ Nat.gcd A B`. -/
theorem odd_prime_dvd_step_iff_dvd_gcd {r c A B : ℕ} (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (hrc : r ∣ c) (hpy : A ^ 2 + B ^ 2 = c ^ 2) {d : ℤ} (hd : 2 * (A : ℤ) * (B : ℤ) = |d|) :
    (r : ℤ) ∣ d ↔ r ∣ Nat.gcd A B := by
  have hr_not_2 : ¬ r ∣ 2 := fun h2 =>
    (Nat.prime_two.eq_one_or_self_of_dvd r h2).elim hr.ne_one hr2
  constructor
  · intro hrd
    have habs : (r : ℤ) ∣ |d| := by
      rcases abs_choice d with e | e <;> rw [e]
      · exact hrd
      · exact dvd_neg.mpr hrd
    rw [← hd] at habs
    have hnat : r ∣ 2 * (A * B) := Int.ofNat_dvd.mp (by push_cast; ring_nf at habs ⊢; exact habs)
    rcases hr.dvd_mul.mp ((hr.dvd_mul.mp hnat).resolve_left hr_not_2) with hrA | hrB
    · exact (prime_dvd_left_iff_dvd_gcd hr hrc hpy).mp hrA
    · rw [Nat.gcd_comm]
      exact (prime_dvd_left_iff_dvd_gcd hr hrc (by linarith : B ^ 2 + A ^ 2 = c ^ 2)).mp hrB
  · intro hg
    have hrA : (r : ℤ) ∣ (A : ℤ) := Int.natCast_dvd_natCast.mpr (hg.trans (Nat.gcd_dvd_left A B))
    have habs : (r : ℤ) ∣ |d| := hd ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrA 2) (B : ℤ)
    rcases abs_choice d with e | e <;> rw [e] at habs
    · exact habs
    · exact dvd_neg.mp habs

/-- On `A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2` (`1 ≤ a`, `1 ≤ b`), `Nat.Coprime A B` iff
`¬ p ∣ Nat.gcd A B ∧ ¬ q ∣ Nat.gcd A B`, and iff `¬ p ∣ A ∧ ¬ q ∣ A`. -/
theorem two_prime_power_coprime_iff {p q a b A B : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpy : A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2) :
    (Nat.Coprime A B ↔ ¬ p ∣ Nat.gcd A B ∧ ¬ q ∣ Nat.gcd A B) ∧
    (Nat.Coprime A B ↔ ¬ p ∣ A ∧ ¬ q ∣ A) := by
  have hpc : p ∣ p ^ a * q ^ b := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqc : q ∣ p ^ a * q ^ b := dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hiff_gcd : Nat.Coprime A B ↔ ¬ p ∣ Nat.gcd A B ∧ ¬ q ∣ Nat.gcd A B := by
    constructor
    · intro hcop
      rw [hcop]
      exact ⟨hp.not_dvd_one, hq.not_dvd_one⟩
    · rintro ⟨hnp, hnq⟩
      rw [Nat.Coprime, Nat.eq_one_iff_not_exists_prime_dvd]
      intro r hr hrd
      have hrsum : r ∣ (p ^ a * q ^ b) ^ 2 := by
        rw [← hpy]
        exact dvd_add ((hrd.trans (Nat.gcd_dvd_left A B)).trans (dvd_pow_self A (by decide)))
          ((hrd.trans (Nat.gcd_dvd_right A B)).trans (dvd_pow_self B (by decide)))
      rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow hrsum) with hrp | hrq
      · have req : r = p := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrp)).resolve_left hr.ne_one
        exact hnp (req ▸ hrd)
      · have req : r = q := (hq.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrq)).resolve_left hr.ne_one
        exact hnq (req ▸ hrd)
  refine ⟨hiff_gcd, ?_⟩
  rw [hiff_gcd, prime_dvd_left_iff_dvd_gcd hp hpc hpy, prime_dvd_left_iff_dvd_gcd hq hqc hpy]

/-! ## Section 2: `GaussianInt` Factorization and Exact Count of Completely Primitive Pairs -/

private theorem gaussian_unit_coords {u : GaussianInt} (hu : IsUnit u) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have hn1 : u.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
  rw [GaussianInt.natAbs_norm_eq] at hn1
  have hcases : (u.re.natAbs = 1 ∧ u.im.natAbs = 0) ∨ (u.re.natAbs = 0 ∧ u.im.natAbs = 1) := by
    rcases hx : u.re.natAbs with _ | _ | x <;> rcases hy : u.im.natAbs with _ | _ | y
    · exfalso; rw [hx, hy] at hn1; omega
    · exact Or.inr ⟨rfl, rfl⟩
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; rw [hx, hy] at hn1; omega
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
    · exfalso; rw [hx, hy] at hn1; nlinarith
  rcases hcases with ⟨hre, him⟩ | ⟨hre, him⟩ <;> omega

private theorem norm_pow_eq (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n :=
  map_pow Zsqrtd.normMonoidHom z n

private theorem norm_eq_re_sq_add_im_sq (z : GaussianInt) : z.re ^ 2 + z.im ^ 2 = z.norm := by
  rw [Zsqrtd.norm_def]; ring

private theorem prime_of_norm_eq_prime {p : ℕ} (hp : Nat.Prime p) {π : GaussianInt}
    (hn : π.norm = (p : ℤ)) : Prime π := by
  refine _root_.irreducible_iff_prime.mp ⟨?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0)]
    have := hp.two_le; omega
  · intro x y hxy
    have hmul : x.norm.natAbs * y.norm.natAbs = p := by
      have hcast : ((x.norm.natAbs * y.norm.natAbs : ℕ) : ℤ) = (p : ℤ) := by
        rw [Nat.cast_mul, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
          ← Zsqrtd.norm_mul, ← hxy, hn]
      exact Nat.cast_inj.mp hcast
    rcases hp.eq_one_or_self_of_dvd x.norm.natAbs ⟨y.norm.natAbs, hmul.symm⟩ with hx1 | hxp
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hx1)
    · have hy1 : y.norm.natAbs = 1 := by rw [hxp] at hmul; have := hp.pos; nlinarith
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hy1)

private theorem not_sq_eq_prime {p : ℕ} (hp : Nat.Prime p) (t : ℤ) (ht : t * t = (p : ℤ)) :
    False := by
  have hnat : t.natAbs * t.natAbs = p := by
    have h1 : ((t.natAbs * t.natAbs : ℕ) : ℤ) = t * t := by rw [Nat.cast_mul, Int.natAbs_mul_self']
    omega
  have := hp.two_le
  rcases hp.eq_one_or_self_of_dvd t.natAbs ⟨t.natAbs, hnat.symm⟩ with h | h <;> nlinarith

private theorem not_associated_conj_of_norm_prime {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {π : GaussianInt} (hn : π.norm = (p : ℤ)) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hre : (π * (u : GaussianInt)).re = (star π).re := congrArg Zsqrtd.re hu
  have him : (π * (u : GaussianInt)).im = (star π).im := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im] at hre him
  have hnorm : π.re * π.re + π.im * π.im = (p : ℤ) := by rw [Zsqrtd.norm_def] at hn; linarith
  rcases gaussian_unit_coords u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩
  · rw [ux, uy] at hre him; have h0 : π.im = 0 := by omega
    rw [h0] at hnorm; exact not_sq_eq_prime hp π.re (by omega)
  · rw [ux, uy] at hre him; have h0 : π.re = 0 := by omega
    rw [h0] at hnorm; exact not_sq_eq_prime hp π.im (by omega)
  · rw [ux, uy] at hre him; have heq : π.re = -π.im := by omega
    rw [heq] at hnorm; have : 2 * (π.im * π.im) = (p : ℤ) := by ring_nf at hnorm ⊢; exact hnorm
    omega
  · rw [ux, uy] at hre him; have heq : π.re = π.im := by omega
    rw [heq] at hnorm; have : 2 * (π.im * π.im) = (p : ℤ) := by ring_nf at hnorm ⊢; exact hnorm
    omega

private theorem not_dvd_of_prime_not_associated {α β : GaussianInt}
    (hα : Prime α) (hβ : Prime β) (hna : ¬ Associated α β) : ¬ (α ∣ β) := by
  rintro ⟨c, hc⟩
  rcases hβ.irreducible.isUnit_or_isUnit hc with huα | ⟨u, rfl⟩
  · exact hα.not_unit huα
  · exact hna ⟨u, hc.symm⟩

private theorem pow_dvd_of_prime_not_dvd_right {α y : GaussianInt}
    (hα : Prime α) (hny : ¬ (α ∣ y)) :
    ∀ (n : ℕ) {x : GaussianInt}, α ^ n ∣ x * y → α ^ n ∣ x
  | 0, _, _ => one_dvd _
  | n + 1, x, hdvd => by
    have hd1 : α ∣ x * y := dvd_trans ⟨α ^ n, by rw [pow_succ']⟩ hdvd
    obtain ⟨x₁, rfl⟩ := (hα.dvd_or_dvd hd1).resolve_right hny
    obtain ⟨k, hk⟩ := hdvd
    have hk' : α * (x₁ * y) = α * (α ^ n * k) := by
      calc α * (x₁ * y) = (α * x₁) * y := by ring
        _ = α ^ (n + 1) * k := hk
        _ = α * (α ^ n * k) := by rw [pow_succ']; ring
    obtain ⟨x₂, rfl⟩ := pow_dvd_of_prime_not_dvd_right hα hny n ⟨k, mul_left_cancel₀ hα.ne_zero hk'⟩
    exact ⟨x₂, by rw [pow_succ']; ring⟩

private theorem split_pow_or_star_pow_dvd {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {π z : GaussianInt} (hπ : π.norm = (p : ℤ)) (n : ℕ)
    (hndvd : ¬ (((p : ℤ) : GaussianInt) ∣ z))
    (hprod : ((p : ℤ) : GaussianInt) ^ n ∣ z * star z) :
    π ^ n ∣ z ∨ (star π) ^ n ∣ z := by
  have hp_pi : Prime π := prime_of_norm_eq_prime hp hπ
  have hp_star : Prime (star π) := prime_of_norm_eq_prime hp ((Zsqrtd.norm_conj π).trans hπ)
  have hnot_sp : ¬ (star π ∣ π) := not_dvd_of_prime_not_associated hp_star hp_pi
    (fun h => not_associated_conj_of_norm_prime hp hp1 hπ h.symm)
  have hp_eq : ((p : ℤ) : GaussianInt) = π * star π := by rw [← Zsqrtd.norm_eq_mul_conj, hπ]
  have hnot_both : ¬ (π ∣ z) ∨ ¬ (star π ∣ z) := by
    by_contra hboth; push_neg at hboth
    obtain ⟨⟨z₁, hz₁⟩, hd_star⟩ := hboth
    rw [hz₁] at hd_star
    rcases hp_star.dvd_or_dvd hd_star with hsp | ⟨z₂, rfl⟩
    · exact hnot_sp hsp
    · exact hndvd ⟨z₂, by rw [hz₁, hp_eq]; ring⟩
  rcases hnot_both with hnpi | hnstar
  · right
    have hn_sz : ¬ (star π ∣ star z) := by
      rintro ⟨k, hk⟩
      exact hnpi ⟨star k, by calc z = star (star z) := (star_star z).symm
        _ = star (star π * k) := by rw [hk]
        _ = π * star k := by rw [star_mul, star_star, mul_comm]⟩
    exact pow_dvd_of_prime_not_dvd_right hp_star hn_sz n
      (dvd_trans ⟨π ^ n, by rw [hp_eq, mul_pow, mul_comm]⟩ hprod)
  · left
    have hn_sz : ¬ (π ∣ star z) := by
      rintro ⟨k, hk⟩
      exact hnstar ⟨star k, by calc z = star (star z) := (star_star z).symm
        _ = star (π * k) := by rw [hk]
        _ = star π * star k := by rw [star_mul, mul_comm]⟩
    exact pow_dvd_of_prime_not_dvd_right hp_pi hn_sz n
      (dvd_trans ⟨(star π) ^ n, by rw [hp_eq, mul_pow]⟩ hprod)

private theorem not_dvd_of_diff_prime_norms {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) {α β : GaussianInt} (hα : α.norm = (p : ℤ)) (hβ : β.norm = (q : ℤ)) :
    ¬ (β ∣ α) := by
  have hp_α := prime_of_norm_eq_prime hp hα
  have hp_β := prime_of_norm_eq_prime hq hβ
  rintro ⟨c, hc⟩
  rcases hp_α.irreducible.isUnit_or_isUnit hc with hu | huc
  · exact hp_β.not_unit hu
  · have hcn : c.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) c).mpr huc
    have hnorm : α.norm = β.norm * c.norm := by rw [hc, Zsqrtd.norm_mul]
    rw [hα, hβ, hcn, mul_one] at hnorm
    exact hpq (Nat.cast_inj.mp hnorm)

private theorem associated_mul_of_two_pow_dvd {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    {α β z : GaussianInt} (hα : α.norm = (p : ℤ)) (hβ : β.norm = (q : ℤ))
    (hz : z.norm = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2)
    (hdα : α ^ (2 * a) ∣ z) (hdβ : β ^ (2 * b) ∣ z) :
    Associated z (α ^ (2 * a) * β ^ (2 * b)) := by
  have hp_β := prime_of_norm_eq_prime hq hβ
  have hn_pow : ¬ (β ∣ α ^ (2 * a)) :=
    fun hd => not_dvd_of_diff_prime_norms hp hq hpq hα hβ (hp_β.dvd_of_dvd_pow hd)
  obtain ⟨w, rfl⟩ := hdα
  have hdβ' : β ^ (2 * b) ∣ w * α ^ (2 * a) := by rw [mul_comm w]; exact hdβ
  obtain ⟨u, rfl⟩ := pow_dvd_of_prime_not_dvd_right hp_β hn_pow (2 * b) hdβ'
  have heq : α ^ (2 * a) * (β ^ (2 * b) * u) = (α ^ (2 * a) * β ^ (2 * b)) * u := by ring
  have hprod_norm : (α ^ (2 * a) * β ^ (2 * b)).norm = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2 := by
    rw [Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, hα, hβ]
    push_cast; ring
  have hpos : (0 : ℤ) < ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))) 2
  have hunorm : u.norm = 1 := by
    rw [heq, Zsqrtd.norm_mul, hprod_norm] at hz
    nlinarith
  obtain ⟨u', rfl⟩ := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mp hunorm
  exact Associated.symm ⟨u', heq.symm⟩

/-- **Gaussian Factorization of Completely Primitive Pairs (`c = p ^ a * q ^ b`)**.
Every pair `(A, B)` with `A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2`, `¬ p ∣ A`, and `¬ q ∣ A` gives
`⟨A, B⟩` associated in `GaussianInt` to `(π_p ^ (2 * a) ∨ (star π_p) ^ (2 * a)) *
(π_q ^ (2 * b) ∨ (star π_q) ^ (2 * b))`. -/
theorem two_prime_power_gaussian_factorization {p q a b A B : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1)
    {π_p π_q : GaussianInt} (hπ_p : π_p.norm = (p : ℤ)) (hπ_q : π_q.norm = (q : ℤ))
    (hpy : A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2) (hnp : ¬ p ∣ A) (hnq : ¬ q ∣ A) :
    Associated (⟨(A : ℤ), (B : ℤ)⟩ : GaussianInt) (π_p ^ (2 * a) * π_q ^ (2 * b)) ∨
    Associated (⟨(A : ℤ), (B : ℤ)⟩ : GaussianInt) ((star π_p) ^ (2 * a) * (star π_q) ^ (2 * b)) ∨
    Associated (⟨(A : ℤ), (B : ℤ)⟩ : GaussianInt) (π_p ^ (2 * a) * (star π_q) ^ (2 * b)) ∨
    Associated (⟨(A : ℤ), (B : ℤ)⟩ : GaussianInt) ((star π_p) ^ (2 * a) * π_q ^ (2 * b)) := by
  let z : GaussianInt := ⟨(A : ℤ), (B : ℤ)⟩
  have hznorm : z.norm = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2 := by
    rw [← norm_eq_re_sq_add_im_sq]; dsimp [z]; exact_mod_cast hpy
  have hnd_p : ¬ (((p : ℤ) : GaussianInt) ∣ z) := by
    rw [Zsqrtd.intCast_dvd]; rintro ⟨hA, -⟩; exact hnp (Int.ofNat_dvd.mp hA)
  have hnd_q : ¬ (((q : ℤ) : GaussianInt) ∣ z) := by
    rw [Zsqrtd.intCast_dvd]; rintro ⟨hA, -⟩; exact hnq (Int.ofNat_dvd.mp hA)
  have hzz : z * star z = ((p : ℤ) : GaussianInt) ^ (2 * a) * ((q : ℤ) : GaussianInt) ^ (2 * b) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hznorm]; push_cast; ring
  have hsp : (star π_p).norm = (p : ℤ) := (Zsqrtd.norm_conj π_p).trans hπ_p
  have hsq : (star π_q).norm = (q : ℤ) := (Zsqrtd.norm_conj π_q).trans hπ_q
  rcases split_pow_or_star_pow_dvd hp hp1 hπ_p (2 * a) hnd_p ⟨_, hzz⟩ with hdp | hdp <;>
  rcases split_pow_or_star_pow_dvd hq hq1 hπ_q (2 * b) hnd_q ⟨_, by rw [hzz, mul_comm]⟩ with hdq | hdq
  · exact Or.inl (associated_mul_of_two_pow_dvd hp hq hpq hπ_p hπ_q hznorm hdp hdq)
  · exact Or.inr (Or.inr (Or.inl (associated_mul_of_two_pow_dvd hp hq hpq hπ_p hsq hznorm hdp hdq)))
  · exact Or.inr (Or.inr (Or.inr (associated_mul_of_two_pow_dvd hp hq hpq hsp hπ_q hznorm hdp hdq)))
  · exact Or.inr (Or.inl (associated_mul_of_two_pow_dvd hp hq hpq hsp hsq hznorm hdp hdq))

/-- Canonical ordered unsigned coordinate pair `(min |re| |im|, max |re| |im|)` of `w ∈ ℤ[i]`. -/
def orderedPair (w : GaussianInt) : ℕ × ℕ :=
  (min w.re.natAbs w.im.natAbs, max w.re.natAbs w.im.natAbs)

private theorem orderedPair_star (w : GaussianInt) : orderedPair (star w) = orderedPair w := by
  simp [orderedPair, Zsqrtd.star_re, Zsqrtd.star_im]

private theorem orderedPair_associated {z w : GaussianInt} (h : Associated z w) :
    orderedPair z = orderedPair w := by
  obtain ⟨u, rfl⟩ := h
  rcases gaussian_unit_coords u.isUnit with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩
  · simp [orderedPair, Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy]
  · simp [orderedPair, Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy]
  · simp [orderedPair, Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy, min_comm, max_comm]
  · simp [orderedPair, Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy, min_comm, max_comm]

private theorem orderedPair_of_lt {A B : ℕ} (hAB : A < B) :
    orderedPair ⟨(A : ℤ), (B : ℤ)⟩ = (A, B) := by
  simp [orderedPair, Nat.min_eq_left hAB.le, Nat.max_eq_right hAB.le]

private theorem associated_or_star_of_orderedPair (w : GaussianInt) :
    Associated (⟨((orderedPair w).1 : ℤ), ((orderedPair w).2 : ℤ)⟩ : GaussianInt) w ∨
    Associated (⟨((orderedPair w).1 : ℤ), ((orderedPair w).2 : ℤ)⟩ : GaussianInt) (star w) := by
  let u1 : GaussianIntˣ := ⟨⟨1, 0⟩, ⟨1, 0⟩, by ext <;> decide, by ext <;> decide⟩
  let un1 : GaussianIntˣ := ⟨⟨-1, 0⟩, ⟨-1, 0⟩, by ext <;> decide, by ext <;> decide⟩
  let ui : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩
  let uni : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> decide, by ext <;> decide⟩
  have hp1 : (orderedPair w).1 = min w.re.natAbs w.im.natAbs := rfl
  have hp2 : (orderedPair w).2 = max w.re.natAbs w.im.natAbs := rfl
  rw [hp1, hp2]
  rcases le_total w.re.natAbs w.im.natAbs with hle | hle
  · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
    rcases Int.natAbs_eq w.re with hre | hre <;> rcases Int.natAbs_eq w.im with him | him
    · refine Or.inl ⟨u1, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨1, 0⟩ = w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] <;> omega
    · refine Or.inr ⟨u1, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨1, 0⟩ = star w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im] <;> omega
    · refine Or.inr ⟨un1, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨-1, 0⟩ = star w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im] <;> omega
    · refine Or.inl ⟨un1, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨-1, 0⟩ = w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] <;> omega
  · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]
    rcases Int.natAbs_eq w.re with hre | hre <;> rcases Int.natAbs_eq w.im with him | him
    · refine Or.inr ⟨uni, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨0, -1⟩ = star w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im] <;> omega
    · refine Or.inl ⟨uni, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨0, -1⟩ = w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] <;> omega
    · refine Or.inl ⟨ui, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨0, 1⟩ = w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im] <;> omega
    · refine Or.inr ⟨ui, ?_⟩
      change (⟨_, _⟩ : GaussianInt) * ⟨0, 1⟩ = star w
      ext <;> simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im] <;> omega

private theorem associated_star_compat {z w : GaussianInt} (h : Associated z w) :
    Associated (star z) (star w) := by
  obtain ⟨u, rfl⟩ := h
  let su : GaussianIntˣ := ⟨star (u : GaussianInt), star (↑u⁻¹ : GaussianInt),
    by rw [← star_mul, Units.inv_mul, star_one], by rw [← star_mul, Units.mul_inv, star_one]⟩
  refine ⟨su, ?_⟩
  change star z * star (u : GaussianInt) = star (z * (u : GaussianInt))
  rw [star_mul, mul_comm]

private theorem orderedPair_norm_sq_props {c : ℕ} {w : GaussianInt}
    (hwnorm : w.norm = (c : ℤ) ^ 2) :
    (orderedPair w).1 ^ 2 + (orderedPair w).2 ^ 2 = c ^ 2 ∧
    ∀ {r : ℕ} {γ : GaussianInt}, Nat.Prime r → r ∣ c → γ.norm = (r : ℤ) →
      ¬ (star γ ∣ w) → ¬ r ∣ (orderedPair w).1 := by
  have hw_sq : w.re.natAbs ^ 2 + w.im.natAbs ^ 2 = c ^ 2 := by
    have hZ : ((w.re.natAbs ^ 2 + w.im.natAbs ^ 2 : ℕ) : ℤ) = (c : ℤ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq,
        norm_eq_re_sq_add_im_sq, hwnorm]
    exact Nat.cast_inj.mp hZ
  refine ⟨?_, ?_⟩
  · dsimp [orderedPair]
    rcases le_total w.re.natAbs w.im.natAbs with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hw_sq
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; linarith
  · intro r γ hr hrc hγ hnd hrP
    have hr_both : r ∣ w.re.natAbs ∧ r ∣ w.im.natAbs := by
      rcases le_total w.re.natAbs w.im.natAbs with hle | hle
      · have hre : r ∣ w.re.natAbs := by dsimp [orderedPair] at hrP; rwa [Nat.min_eq_left hle] at hrP
        have hg := (prime_dvd_left_iff_dvd_gcd hr hrc hw_sq).mp hre
        exact ⟨hre, hg.trans (Nat.gcd_dvd_right _ _)⟩
      · have him : r ∣ w.im.natAbs := by dsimp [orderedPair] at hrP; rwa [Nat.min_eq_right hle] at hrP
        have hw_sq' : w.im.natAbs ^ 2 + w.re.natAbs ^ 2 = c ^ 2 := by linarith
        have hg := (prime_dvd_left_iff_dvd_gcd hr hrc hw_sq').mp him
        exact ⟨hg.trans (Nat.gcd_dvd_right _ _), him⟩
    have hrZ : ((r : ℤ) : GaussianInt) ∣ w :=
      (Zsqrtd.intCast_dvd (r : ℤ) w).mpr
        ⟨Int.ofNat_dvd_left.mpr hr_both.1, Int.ofNat_dvd_left.mpr hr_both.2⟩
    have hγeq : ((r : ℤ) : GaussianInt) = γ * star γ := by rw [← Zsqrtd.norm_eq_mul_conj, hγ]
    exact hnd ((dvd_mul_left (star γ) γ).trans (hγeq ▸ hrZ))

private theorem orderedPair_two_prime_props {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {α β : GaussianInt} (hα : α.norm = (p : ℤ)) (hβ : β.norm = (q : ℤ)) :
    let P := orderedPair (α ^ (2 * a) * β ^ (2 * b))
    0 < P.1 ∧ P.1 < P.2 ∧ P.1 ^ 2 + P.2 ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime P.1 P.2 := by
  intro P
  have hwnorm : (α ^ (2 * a) * β ^ (2 * b)).norm = ((p ^ a * q ^ b : ℕ) : ℤ) ^ 2 := by
    rw [Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, hα, hβ]; push_cast; ring
  obtain ⟨hpy, hnot_dvd⟩ := orderedPair_norm_sq_props hwnorm
  have hp_sα := prime_of_norm_eq_prime hp ((Zsqrtd.norm_conj α).trans hα)
  have hq_sβ := prime_of_norm_eq_prime hq ((Zsqrtd.norm_conj β).trans hβ)
  have hnp : ¬ p ∣ P.1 := hnot_dvd hp (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) hα
    (fun hd => (hp_sα.dvd_or_dvd hd).elim
      (fun h1 => not_dvd_of_prime_not_associated hp_sα (prime_of_norm_eq_prime hp hα)
        (fun ha' => not_associated_conj_of_norm_prime hp hp1 hα ha'.symm) (hp_sα.dvd_of_dvd_pow h1))
      (fun h2 => not_dvd_of_diff_prime_norms hq hp hpq.symm hβ ((Zsqrtd.norm_conj α).trans hα)
        (hp_sα.dvd_of_dvd_pow h2)))
  have hnq : ¬ q ∣ P.1 := hnot_dvd hq (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) hβ
    (fun hd => (hq_sβ.dvd_or_dvd hd).elim
      (fun h1 => not_dvd_of_diff_prime_norms hp hq hpq hα ((Zsqrtd.norm_conj β).trans hβ)
        (hq_sβ.dvd_of_dvd_pow h1))
      (fun h2 => not_dvd_of_prime_not_associated hq_sβ (prime_of_norm_eq_prime hq hβ)
        (fun ha' => not_associated_conj_of_norm_prime hq hq1 hβ ha'.symm) (hq_sβ.dvd_of_dvd_pow h2)))
  have hP1_pos : 0 < P.1 := Nat.pos_of_ne_zero (fun h0 => hnp (h0 ▸ dvd_zero p))
  have hne : P.1 ≠ P.2 := by
    intro heq; rw [heq] at hpy
    have h2sq : 2 ∣ (p ^ a * q ^ b) ^ 2 := ⟨P.2 ^ 2, by linarith⟩
    have h2 : 2 ∣ p ^ a * q ^ b := Nat.prime_two.dvd_of_dvd_pow h2sq
    rcases Nat.prime_two.dvd_mul.mp h2 with h2p | h2q
    · have := (hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2p)).resolve_left (by decide)
      omega
    · have := (hq.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2q)).resolve_left (by decide)
      omega
  have hle : P.1 ≤ P.2 := (min_le_left _ _).trans (le_max_left _ _)
  exact ⟨hP1_pos, lt_of_le_of_ne hle hne, hpy,
    (two_prime_power_coprime_iff hp hq ha hb hpy).2.mpr ⟨hnp, hnq⟩⟩

/-- **Existence and Uniqueness of the Unique Prime-Power Primitive Pair (`c = p ^ m`)**,
via `PrimePowerImpossibility.prime_mod_four_eq_one_primitive_pythagorean_unique`. -/
theorem existsUnique_prime_power_primitive_pair {p m : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1) (hm : 1 ≤ m) :
    ∃! P : ℕ × ℕ, 0 < P.1 ∧ P.1 < P.2 ∧ P.1 ^ 2 + P.2 ^ 2 = (p ^ m) ^ 2 ∧ ¬ p ∣ P.1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, y₀, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨(x₀ : ℤ), (y₀ : ℤ)⟩
  have hπ : π.norm = (p : ℤ) := by rw [← norm_eq_re_sq_add_im_sq]; dsimp [π]; exact_mod_cast hxy
  let P := orderedPair (π ^ (2 * m))
  have hp_sπ := prime_of_norm_eq_prime hp ((Zsqrtd.norm_conj π).trans hπ)
  have hnorm : (π ^ (2 * m)).norm = ((p ^ m : ℕ) : ℤ) ^ 2 := by
    rw [norm_pow_eq, hπ]; push_cast; ring
  obtain ⟨hpy, hnot_dvd⟩ := orderedPair_norm_sq_props hnorm
  have hnp : ¬ p ∣ P.1 := hnot_dvd hp (dvd_pow_self p (by omega)) hπ (fun hd =>
    not_dvd_of_prime_not_associated hp_sπ (prime_of_norm_eq_prime hp hπ)
      (fun ha => not_associated_conj_of_norm_prime hp hp1 hπ ha.symm) (hp_sπ.dvd_of_dvd_pow hd))
  have hpos : 0 < P.1 := Nat.pos_of_ne_zero (fun h0 => hnp (h0 ▸ dvd_zero p))
  have hne : P.1 ≠ P.2 := by
    intro heq; rw [heq] at hpy
    have h2sq : 2 ∣ (p ^ m) ^ 2 := ⟨P.2 ^ 2, by linarith⟩
    have h2 : 2 ∣ p ^ m := Nat.prime_two.dvd_of_dvd_pow h2sq
    have := (hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left (by decide)
    omega
  refine ⟨P, ⟨hpos, lt_of_le_of_ne ((min_le_left _ _).trans (le_max_left _ _)) hne, hpy, hnp⟩, ?_⟩
  rintro ⟨A, B⟩ ⟨hA, hAB, hAB_py, hnpA⟩
  have hpow : p ^ (2 * m) = (p ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  obtain ⟨e1, e2⟩ := prime_mod_four_eq_one_primitive_pythagorean_unique hp hp1
    hA hAB (hpow ▸ hAB_py) hnpA
    hpos (lt_of_le_of_ne ((min_le_left _ _).trans (le_max_left _ _)) hne) (hpow ▸ hpy) hnp
  exact Prod.ext e1 e2

/-- **Exact Two Completely Primitive Pairs Theorem (`c = p ^ a * q ^ b`)**.
For any distinct primes `p ≠ q` with `p % 4 = 1`, `q % 4 = 1` and `1 ≤ a`, `1 ≤ b`, there exist
**exact two** distinct ordered completely primitive pairs `(X₁, Y₁) ≠ (X₂, Y₂)` with
`0 < Xᵢ < Yᵢ`, `Xᵢ ^ 2 + Yᵢ ^ 2 = (p ^ a * q ^ b) ^ 2`, and `Nat.Coprime Xᵢ Yᵢ`, and **every**
completely primitive ordered pair `(A, B)` equals `(X₁, Y₁)` or `(X₂, Y₂)`. -/
theorem exists_two_completely_primitive_pairs {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ X₁ Y₁ X₂ Y₂ : ℕ,
      (0 < X₁ ∧ X₁ < Y₁ ∧ X₁ ^ 2 + Y₁ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₁ Y₁) ∧
      (0 < X₂ ∧ X₂ < Y₂ ∧ X₂ ^ 2 + Y₂ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₂ Y₂) ∧
      (X₁, Y₁) ≠ (X₂, Y₂) ∧
      (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 →
        (Nat.Coprime A B ↔ (A, B) = (X₁, Y₁) ∨ (A, B) = (X₂, Y₂))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨xp, yp, hxyp⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨xq, yq, hxyq⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  let π_p : GaussianInt := ⟨(xp : ℤ), (yp : ℤ)⟩
  let π_q : GaussianInt := ⟨(xq : ℤ), (yq : ℤ)⟩
  have hπ_p : π_p.norm = (p : ℤ) := by rw [← norm_eq_re_sq_add_im_sq]; dsimp [π_p]; exact_mod_cast hxyp
  have hπ_q : π_q.norm = (q : ℤ) := by rw [← norm_eq_re_sq_add_im_sq]; dsimp [π_q]; exact_mod_cast hxyq
  let w₁ := π_p ^ (2 * a) * π_q ^ (2 * b)
  let w₂ := π_p ^ (2 * a) * (star π_q) ^ (2 * b)
  have hP₁ := orderedPair_two_prime_props hp hq hpq hp1 hq1 ha hb hπ_p hπ_q
  have hP₂ := orderedPair_two_prime_props hp hq hpq hp1 hq1 ha hb hπ_p ((Zsqrtd.norm_conj π_q).trans hπ_q)
  refine ⟨(orderedPair w₁).1, (orderedPair w₁).2, (orderedPair w₂).1, (orderedPair w₂).2,
    hP₁, hP₂, ?_, ?_⟩
  · intro heq
    obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
    have ha₁ := associated_or_star_of_orderedPair w₁
    have ha₂ := associated_or_star_of_orderedPair w₂
    rw [heq1, heq2] at ha₁
    have hor : Associated w₁ w₂ ∨ Associated w₁ (star w₂) := by
      rcases ha₁ with h1 | h1 <;> rcases ha₂ with h2 | h2
      · exact Or.inl (h1.symm.trans h2)
      · exact Or.inr (h1.symm.trans h2)
      · have hs := associated_star_compat (h1.symm.trans h2)
        rw [star_star] at hs; exact Or.inr hs
      · have hs := associated_star_compat (h1.symm.trans h2)
        rw [star_star, star_star] at hs; exact Or.inl hs
    have hp_p := prime_of_norm_eq_prime hp hπ_p
    have hp_q := prime_of_norm_eq_prime hq hπ_q
    rcases hor with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hcan : π_q ^ (2 * b) * (u : GaussianInt) = (star π_q) ^ (2 * b) :=
        mul_left_cancel₀ (pow_ne_zero (2 * a) hp_p.ne_zero)
          (by dsimp [w₁, w₂] at hu; rw [← mul_assoc]; exact hu)
      have hdvd : π_q ∣ (star π_q) ^ (2 * b) :=
        (dvd_pow_self π_q (by omega : 2 * b ≠ 0)).trans ⟨u, hcan.symm⟩
      exact not_dvd_of_prime_not_associated hp_q (prime_of_norm_eq_prime hq ((Zsqrtd.norm_conj π_q).trans hπ_q))
        (not_associated_conj_of_norm_prime hq hq1 hπ_q) (hp_q.dvd_of_dvd_pow hdvd)
    · have hsw2 : star w₂ = (star π_p) ^ (2 * a) * π_q ^ (2 * b) := by
        dsimp [w₂]; rw [star_mul, ← star_pow, ← star_pow, star_star, mul_comm]
      rw [hsw2] at hu
      have hcan : π_p ^ (2 * a) * (u : GaussianInt) = (star π_p) ^ (2 * a) :=
        mul_right_cancel₀ (pow_ne_zero (2 * b) hp_q.ne_zero)
          (calc π_p ^ (2 * a) * (u : GaussianInt) * π_q ^ (2 * b)
              = (π_p ^ (2 * a) * π_q ^ (2 * b)) * (u : GaussianInt) := by ring
            _ = (star π_p) ^ (2 * a) * π_q ^ (2 * b) := hu)
      have hdvd : π_p ∣ (star π_p) ^ (2 * a) :=
        (dvd_pow_self π_p (by omega : 2 * a ≠ 0)).trans ⟨u, hcan.symm⟩
      exact not_dvd_of_prime_not_associated hp_p (prime_of_norm_eq_prime hp ((Zsqrtd.norm_conj π_p).trans hπ_p))
        (not_associated_conj_of_norm_prime hp hp1 hπ_p) (hp_p.dvd_of_dvd_pow hdvd)
  · intro A B _hA hAB hpy
    constructor
    · intro hcop
      obtain ⟨hnp, hnq⟩ := (two_prime_power_coprime_iff hp hq ha hb hpy).2.mp hcop
      have hpair : (A, B) = orderedPair ⟨(A : ℤ), (B : ℤ)⟩ := (orderedPair_of_lt hAB).symm
      rcases two_prime_power_gaussian_factorization hp hq hpq hp1 hq1 hπ_p hπ_q hpy hnp hnq with
        h | h | h | h
      · exact Or.inl (hpair.trans (orderedPair_associated h))
      · have hsw1 : (star π_p) ^ (2 * a) * (star π_q) ^ (2 * b) = star w₁ := by
          dsimp [w₁]; rw [star_mul, ← star_pow, ← star_pow, mul_comm]
        exact Or.inl (hpair.trans ((orderedPair_associated (hsw1 ▸ h)).trans (orderedPair_star w₁)))
      · exact Or.inr (hpair.trans (orderedPair_associated h))
      · have hsw2 : (star π_p) ^ (2 * a) * π_q ^ (2 * b) = star w₂ := by
          dsimp [w₂]; rw [star_mul, ← star_pow, ← star_pow, star_star, mul_comm]
        exact Or.inr (hpair.trans ((orderedPair_associated (hsw2 ▸ h)).trans (orderedPair_star w₂)))
    · rintro (heq | heq)
      · rw [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; exact hP₁.2.2.2
      · rw [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; exact hP₂.2.2.2

/-- **At Most Two Completely Primitive Pairs (`completely_primitive_at_most_two`)**:
Among any three ordered completely primitive Pythagorean pairs `(A₁, B₁), (A₂, B₂), (A₃, B₃)` with
hypotenuse `p ^ a * q ^ b` (`p ≠ q` split primes, `1 ≤ a`, `1 ≤ b`), at least two coincide. -/
theorem completely_primitive_at_most_two {p q a b A₁ B₁ A₂ B₂ A₃ B₃ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA₁ : 0 < A₁) (hAB₁ : A₁ < B₁) (hpy₁ : A₁ ^ 2 + B₁ ^ 2 = (p ^ a * q ^ b) ^ 2)
    (hcop₁ : Nat.Coprime A₁ B₁)
    (hA₂ : 0 < A₂) (hAB₂ : A₂ < B₂) (hpy₂ : A₂ ^ 2 + B₂ ^ 2 = (p ^ a * q ^ b) ^ 2)
    (hcop₂ : Nat.Coprime A₂ B₂)
    (hA₃ : 0 < A₃) (hAB₃ : A₃ < B₃) (hpy₃ : A₃ ^ 2 + B₃ ^ 2 = (p ^ a * q ^ b) ^ 2)
    (hcop₃ : Nat.Coprime A₃ B₃) :
    (A₁, B₁) = (A₂, B₂) ∨ (A₁, B₁) = (A₃, B₃) ∨ (A₂, B₂) = (A₃, B₃) := by
  obtain ⟨X₁, Y₁, X₂, Y₂, -, -, -, hiff⟩ :=
    exists_two_completely_primitive_pairs hp hq hpq hp1 hq1 ha hb
  rcases (hiff A₁ B₁ hA₁ hAB₁ hpy₁).mp hcop₁ with e1 | e1 <;>
  rcases (hiff A₂ B₂ hA₂ hAB₂ hpy₂).mp hcop₂ with e2 | e2 <;>
  rcases (hiff A₃ B₃ hA₃ hAB₃ hpy₃).mp hcop₃ with e3 | e3
  · exact Or.inl (e1.trans e2.symm)
  · exact Or.inl (e1.trans e2.symm)
  · exact Or.inr (Or.inl (e1.trans e3.symm))
  · exact Or.inr (Or.inr (e2.trans e3.symm))
  · exact Or.inr (Or.inr (e2.trans e3.symm))
  · exact Or.inr (Or.inl (e1.trans e3.symm))
  · exact Or.inl (e1.trans e2.symm)
  · exact Or.inl (e1.trans e2.symm)

/-! ## Section 3: Exact Partition of the 4 Magic Triangles on Primitive `R` (`R.r11 = p ^ a * q ^ b`) -/

private theorem countP_le_one_of_nodup_eq {α : Type*} {L : List α} (hnd : L.Nodup)
    (f : α → Bool) (y : α) (hy : ∀ x ∈ L, f x = true → x = y) : L.countP f ≤ 1 := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨hnot_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    by_cases hfa : f a = true
    · have ha : a = y := hy a (List.Mem.head _) hfa
      have h0 : tl.countP f = 0 := List.countP_eq_zero.mpr (fun x hx hfx =>
        hnot_mem ((hy x (List.Mem.tail _ hx) hfx).trans ha.symm ▸ hx))
      simp [hfa, h0]
    · simp only [hfa, Bool.false_eq_true, ite_false, add_zero]
      exact ih hnd_tl (fun x hx => hy x (List.Mem.tail _ hx))

private theorem countP_le_add_of_or {α : Type*} (f g₁ g₂ : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, f x = true → g₁ x = true ∨ g₂ x = true) →
      L.countP f ≤ L.countP g₁ + L.countP g₂
  | [], _ => by simp
  | a :: tl, h => by
    have htl := countP_le_add_of_or f g₁ g₂ tl (fun x hx => h x (List.Mem.tail _ hx))
    simp only [List.countP_cons]
    by_cases hfa : f a = true
    · rcases h a (List.Mem.head _) hfa with h1 | h2
      · simp only [hfa, h1, ite_true]; omega
      · simp only [hfa, h2, ite_true]; omega
    · simp only [hfa, Bool.false_eq_true, ite_false]; omega

private theorem countP_le_two_of_nodup_two {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (f : α → Bool) (y₁ y₂ : α) (hy : ∀ x ∈ L, f x = true → x = y₁ ∨ x = y₂) :
    L.countP f ≤ 2 := by
  have h1 := countP_le_one_of_nodup_eq hnd (fun x => f x && decide (x = y₁)) y₁
    (fun x _ hx => of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2)
  have h2 := countP_le_one_of_nodup_eq hnd (fun x => f x && decide (x = y₂)) y₂
    (fun x _ hx => of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2)
  have hle := countP_le_add_of_or f (fun x => f x && decide (x = y₁))
    (fun x => f x && decide (x = y₂)) L (fun x hx hfx => by
      rcases hy x hx hfx with rfl | rfl
      · exact Or.inl (by simp [hfx])
      · exact Or.inr (by simp [hfx]))
  omega

private theorem existsUnique_mem_of_nodup_countP_eq_one {α : Type*} {L : List α} (hnd : L.Nodup)
    {P : α → Prop} [DecidablePred P] (hc : L.countP (fun x => decide (P x)) = 1) :
    ∃! x, x ∈ L ∧ P x := by
  induction L with
  | nil => simp at hc
  | cons a tl ih =>
    obtain ⟨hnot_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons, decide_eq_true_eq] at hc
    by_cases hPa : P a
    · simp only [hPa, ite_true] at hc
      have h0 : tl.countP (fun x => decide (P x)) = 0 := by omega
      have hnone : ∀ x ∈ tl, ¬ P x := by
        intro x hx hPx
        exact absurd (decide_eq_true hPx) (List.countP_eq_zero.mp h0 x hx)
      refine ⟨a, ⟨List.Mem.head _, hPa⟩, ?_⟩
      rintro y ⟨hy, hPy⟩
      rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exact (hnone y hytl hPy).elim
    · simp only [hPa, ite_false, add_zero] at hc
      obtain ⟨x, ⟨hxtl, hPx⟩, huniq⟩ := ih hnd_tl hc
      refine ⟨x, ⟨List.Mem.tail _ hxtl, hPx⟩, ?_⟩
      rintro y ⟨hy, hPy⟩
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact (hPa hPy).elim
      · exact huniq y ⟨hytl, hPy⟩

/-- On any primitive `R` (`R.toSquare = lucasSquare C u v`) and prime `r ∣ R.r11`,
`min (vp r u) (vp r v) = 0` and at least `3` of `[vp r u, vp r v, vp r (u + v), vp r (u - v)]`
equal `0`. -/
theorem primitive_lucas_prime_vp_three_zero {r : ℕ} (hr : Nat.Prime r)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) {C u v : ℤ}
    (hluc : R.toSquare = lucasSquare C u v) (hrc : r ∣ R.r11) :
    min (vp r u) (vp r v) = 0 ∧ [vp r u, vp r v, vp r (u + v), vp r (u - v)].count 0 ≥ 3 := by
  have hr1 : r % 4 = 1 := (primitive_center_primes_one_mod_four R hpos hprim hmag).1 r hr hrc
  have hr2 : r ≠ 2 := by omega
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v (hluc ▸ hmag.2.1)
  have hnot_both := not_prime_dvd_r11_and_steps hr R hprim hluc hrc
  have hm0 : min (vp r u) (vp r v) = 0 := by
    have hdu : (r : ℤ) ∣ u ↔ 1 ≤ vp r u := by simpa using pow_dvd_iff_le_vp hr hu 1
    have hdv : (r : ℤ) ∣ v ↔ 1 ≤ vp r v := by simpa using pow_dvd_iff_le_vp hr hv 1
    rw [hdu, hdv] at hnot_both
    omega
  have h3 := (odd_prime_valuation_three_min hr hr2 hu hv hadd hsub).1
  exact ⟨hm0, hm0 ▸ h3⟩

/-- At most `1` of the `4` Lucas-step triangles on primitive `R` has `r ∣ Nat.gcd pᵢ qᵢ`
for any prime `r ∣ R.r11`. -/
theorem primitive_lucas_triangles_dvd_gcd_le_one {r : ℕ} (hr : Nat.Prime r)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) {C u v : ℤ}
    (hluc : R.toSquare = lucasSquare C u v) (hrc : r ∣ R.r11)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    (h1c : p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2) (h2c : p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2)
    (h3c : p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2) (h4c : p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2)
    (h1s : 2 * (p₁ : ℤ) * q₁ = |u|) (h2s : 2 * (p₂ : ℤ) * q₂ = |v|)
    (h3s : 2 * (p₃ : ℤ) * q₃ = |u + v|) (h4s : 2 * (p₄ : ℤ) * q₄ = |u - v|) :
    [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)].countP
      (fun x => decide (r ∣ Nat.gcd x.1 x.2)) ≤ 1 := by
  have hr1 : r % 4 = 1 := (primitive_center_primes_one_mod_four R hpos hprim hmag).1 r hr hrc
  have hr2 : r ≠ 2 := by omega
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v (hluc ▸ hmag.2.1)
  have hcnt := (primitive_lucas_prime_vp_three_zero hr R hpos hprim hmag hluc hrc).2
  have eq_iff : ∀ {A B : ℕ} {d : ℤ}, d ≠ 0 → A ^ 2 + B ^ 2 = R.r11 ^ 2 →
      2 * (A : ℤ) * B = |d| → (r ∣ Nat.gcd A B ↔ vp r d ≠ 0) := by
    intro A B d hd hpy hs
    rw [← odd_prime_dvd_step_iff_dvd_gcd hr hr2 hrc hpy hs]
    have hvp : (r : ℤ) ∣ d ↔ 1 ≤ vp r d := by simpa using pow_dvd_iff_le_vp hr hd 1
    rw [hvp]; omega
  have e1 := eq_iff hu h1c h1s
  have e2 := eq_iff hv h2c h2s
  have e3 := eq_iff hadd h3c h3s
  have e4 := eq_iff hsub h4c h4s
  simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcnt
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, e1, e2, e3, e4]
  split_ifs at hcnt ⊢ <;> omega

private theorem bool_partition_four (p q : Bool) :
    (if (!p && !q) = true then 1 else 0) +
    (if (p && !q) = true then 1 else 0) +
    (if (!p && q) = true then 1 else 0) +
    (if (p && q) = true then 1 else 0) = 1 ∧
    (if p = true then 1 else 0) =
      (if (p && !q) = true then 1 else 0) + (if (p && q) = true then 1 else 0) ∧
    (if q = true then 1 else 0) =
      (if (!p && q) = true then 1 else 0) + (if (p && q) = true then 1 else 0) := by
  cases p <;> cases q <;> decide

/-- **General Two-Prime Lucas-Triangle Structure Theorem (`c = p ^ a * q ^ b`)**:
In any primitive `R : RootSquare3x3` with `R.r11 = p ^ a * q ^ b` (`p ≠ q` primes, `1 ≤ a`, `1 ≤ b`),
`R.toSquare = lucasSquare C u v`, and Lucas-step triangles `T = [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]`:
- `T.Nodup`, at most `1` has `p ∣ gcd`, and at most `1` has `q ∣ gcd`;
- **Exact `2`** triangles in `T` are completely primitive (`Nat.Coprime x.1 x.2`), and **both**
  completely primitive ordered pairs of `(p ^ a * q ^ b) ^ 2` lie in `T`;
- **Exact `1`** triangle in `T` is a pure `p`-multiple (`p ∣ gcd ∧ ¬ q ∣ gcd`);
- **Exact `1`** triangle in `T` is a pure `q`-multiple (`q ∣ gcd ∧ ¬ p ∣ gcd`);
- **Zero** triangles in `T` have `p ∣ gcd ∧ q ∣ gcd`. -/
theorem primitive_two_prime_power_lucas_triangles {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    (h1p : 0 < p₁) (h1q : p₁ < q₁) (h1c : p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2)
    (h2p : 0 < p₂) (h2q : p₂ < q₂) (h2c : p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2)
    (h3p : 0 < p₃) (h3q : p₃ < q₃) (h3c : p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2)
    (h4p : 0 < p₄) (h4q : p₄ < q₄) (h4c : p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2)
    (h1s : 2 * (p₁ : ℤ) * q₁ = |u|) (h2s : 2 * (p₂ : ℤ) * q₂ = |v|)
    (h3s : 2 * (p₃ : ℤ) * q₃ = |u + v|) (h4s : 2 * (p₄ : ℤ) * q₄ = |u - v|) :
    let T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
    T.Nodup ∧
    T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
    (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
      (A, B) ∈ T) ∧
    T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
    (∃! x, x ∈ T ∧ p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) ∧
    T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
    (∃! x, x ∈ T ∧ q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) ∧
    (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2)) := by
  intro T
  have hpc : p ∣ R.r11 := hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqc : q ∣ R.r11 := hcen ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hp1 : p % 4 = 1 := hmod p hp hpc
  have hq1 : q % 4 = 1 := hmod q hq hqc
  obtain ⟨hnd_steps, _⟩ := lucas_four_steps_distinct C u v (hluc ▸ hmag.2.1)
  have hT_nd : T.Nodup := by
    have step_eq : ∀ {A B : ℕ} {d : ℤ}, 2 * (A : ℤ) * B = |d| → 2 * A * B = d.natAbs := by
      intro A B d hs
      have hZ : ((2 * A * B : ℕ) : ℤ) = ((d.natAbs : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, ← hs]; push_cast; ring
      exact Nat.cast_inj.mp hZ
    have s1 := step_eq h1s; have s2 := step_eq h2s; have s3 := step_eq h3s; have s4 := step_eq h4s
    simp only [T, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true] at hnd_steps ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    (intro h; rw [Prod.mk.injEq] at h; obtain ⟨eA, eB⟩ := h; simp_all)
  have hle_p := primitive_lucas_triangles_dvd_gcd_le_one hp R hpos hprim hmag hluc hpc
    h1c h2c h3c h4c h1s h2s h3s h4s
  have hle_q := primitive_lucas_triangles_dvd_gcd_le_one hq R hpos hprim hmag hluc hqc
    h1c h2c h3c h4c h1s h2s h3s h4s
  obtain ⟨X₁, Y₁, X₂, Y₂, hX₁, hX₂, hXne, hXiff⟩ :=
    exists_two_completely_primitive_pairs hp hq hpq hp1 hq1 ha hb
  have hT_props : ∀ x ∈ T, 0 < x.1 ∧ x.1 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = (p ^ a * q ^ b) ^ 2 := by
    rintro x hx; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨h1p, h1q, hcen ▸ h1c⟩
    · exact ⟨h2p, h2q, hcen ▸ h2c⟩
    · exact ⟨h3p, h3q, hcen ▸ h3c⟩
    · exact ⟨h4p, h4q, hcen ▸ h4c⟩
  have hcop_le_2 : T.countP (fun x => decide (Nat.Coprime x.1 x.2)) ≤ 2 :=
    countP_le_two_of_nodup_two hT_nd _ (X₁, Y₁) (X₂, Y₂) (fun x hx hcx => by
      obtain ⟨hx1, hx2, hxc⟩ := hT_props x hx
      exact (hXiff x.1 x.2 hx1 hx2 hxc).mp (of_decide_eq_true hcx))
  have hcop_eq_b : ∀ x ∈ T, decide (Nat.Coprime x.1 x.2) =
      (!decide (p ∣ Nat.gcd x.1 x.2) && !decide (q ∣ Nat.gcd x.1 x.2)) := by
    intro x hx
    obtain ⟨_, _, hxc⟩ := hT_props x hx
    rw [Bool.eq_iff_iff]
    simp [(two_prime_power_coprime_iff hp hq ha hb hxc).1]
  have bp1 := bool_partition_four (decide (p ∣ Nat.gcd p₁ q₁)) (decide (q ∣ Nat.gcd p₁ q₁))
  have bp2 := bool_partition_four (decide (p ∣ Nat.gcd p₂ q₂)) (decide (q ∣ Nat.gcd p₂ q₂))
  have bp3 := bool_partition_four (decide (p ∣ Nat.gcd p₃ q₃)) (decide (q ∣ Nat.gcd p₃ q₃))
  have bp4 := bool_partition_four (decide (p ∣ Nat.gcd p₄ q₄)) (decide (q ∣ Nat.gcd p₄ q₄))
  have c1 := hcop_eq_b (p₁, q₁) (by simp [T])
  have c2 := hcop_eq_b (p₂, q₂) (by simp [T])
  have c3 := hcop_eq_b (p₃, q₃) (by simp [T])
  have c4 := hcop_eq_b (p₄, q₄) (by simp [T])
  have hcounts :
      T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
      T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
      T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
      T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2)) = 0 := by
    have rw_pq : ∀ x : ℕ × ℕ,
        decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) =
          (decide (p ∣ Nat.gcd x.1 x.2) && !decide (q ∣ Nat.gcd x.1 x.2)) ∧
        decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) =
          (!decide (p ∣ Nat.gcd x.1 x.2) && decide (q ∣ Nat.gcd x.1 x.2)) ∧
        decide (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2) =
          (decide (p ∣ Nat.gcd x.1 x.2) && decide (q ∣ Nat.gcd x.1 x.2)) :=
      fun x => ⟨by rw [Bool.eq_iff_iff]; simp, by rw [Bool.eq_iff_iff]; simp [and_comm],
        by rw [Bool.eq_iff_iff]; simp⟩
    simp only [T, List.countP_cons, List.countP_nil, c1, c2, c3, c4,
      (rw_pq _).1, (rw_pq _).2.1, (rw_pq _).2.2] at hle_p hle_q hcop_le_2 ⊢
    omega
  obtain ⟨hc_cop, hc_p, hc_q, hc_pq⟩ := hcounts
  have hmem_both : ∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 →
      Nat.Coprime A B → (A, B) ∈ T := by
    intro A B hA hAB hpy hcop
    by_contra hnot_mem
    have hother : ∀ x ∈ T, decide (Nat.Coprime x.1 x.2) = true →
        x = if (A, B) = (X₁, Y₁) then (X₂, Y₂) else (X₁, Y₁) := by
      intro x hx hcx
      obtain ⟨hx1, hx2, hxc⟩ := hT_props x hx
      have hx_or := (hXiff x.1 x.2 hx1 hx2 hxc).mp (of_decide_eq_true hcx)
      rcases (hXiff A B hA hAB hpy).mp hcop with hAB1 | hAB2
      · rw [if_pos hAB1]
        exact hx_or.resolve_left (fun hx_eq => hnot_mem (hAB1.trans hx_eq.symm ▸ hx))
      · rw [if_neg (fun h1 => hXne (h1.symm.trans hAB2))]
        exact hx_or.resolve_right (fun hx_eq => hnot_mem (hAB2.trans hx_eq.symm ▸ hx))
    have hle1 := countP_le_one_of_nodup_eq hT_nd _ _ hother
    omega
  have hno_pq : ∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2) := by
    intro x hx hpq_x
    exact absurd (decide_eq_true hpq_x) (List.countP_eq_zero.mp hc_pq x hx)
  exact ⟨hT_nd, hc_cop, hmem_both, hc_p,
    existsUnique_mem_of_nodup_countP_eq_one hT_nd hc_p, hc_q,
    existsUnique_mem_of_nodup_countP_eq_one hT_nd hc_q, hno_pq⟩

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

/-- **Master Theorem (`primitive_two_prime_power_magic_triangles`)**:
In ANY primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`)
with center root `R.r11 = p ^ a * q ^ b` (`p ≠ q` primes, `1 ≤ a`, `1 ≤ b`), the `4` magic
Pythagorean triangles `(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)` satisfy:
1. `0 < pᵢ < qᵢ`, `pᵢ ^ 2 + qᵢ ^ 2 = (p ^ a * q ^ b) ^ 2`, pairwise distinct `2 * pᵢ * qᵢ`,
   `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁`;
2. **Both** completely primitive ordered triangles of `p ^ a * q ^ b` appear in
   `T = [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]` (`countP Nat.Coprime = 2`);
3. **Exact 1** pure `p`-multiple (`p ∣ gcd ∧ ¬ q ∣ gcd`) and **exact 1** pure `q`-multiple
   (`q ∣ gcd ∧ ¬ p ∣ gcd`) appear in `T`, with **zero** joint `p * q`-multiples! -/
theorem primitive_two_prime_power_magic_triangles {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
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
      T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
      (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
        (A, B) ∈ T) ∧
      T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
      (∃! x, x ∈ T ∧ p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) ∧
      T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
      (∃! x, x ∈ T ∧ q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) ∧
      (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2)) := by
  have hmag' := hmag
  obtain ⟨⟨M, hM⟩, hdist, hsqpos⟩ := hmag'
  set C := R.toSquare.a11
  set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have hC : C = (R.r11 : ℤ) ^ 2 := rfl
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  obtain ⟨hnd_s, hu0, hv0, hadd0, hsub0⟩ :=
    lucas_four_steps_distinct C u v (hluc ▸ hdist)
  have hLpos : ∀ x ∈ (lucasSquare C u v).toList, IsPosSquare x := hluc ▸ hsqpos
  have mk_tri : ∀ (x y d : ℤ), x ∈ (lucasSquare C u v).toList →
      y ∈ (lucasSquare C u v).toList → x + y = 2 * (R.r11 : ℤ) ^ 2 → x - (R.r11 : ℤ) ^ 2 = -d →
      d ≠ 0 → ∃ A B : ℕ, 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = R.r11 ^ 2 ∧ 2 * (A : ℤ) * B = |d| := by
    intro x y d hx hy hsum hxd hd0
    obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair R.r11 hc_pos x y hsum
      (hLpos x hx) (hLpos y hy) (by omega)
    exact ⟨A, B, hA, hAB, hpy, by rw [hs, hxd, abs_neg]⟩
  obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s⟩ := mk_tri (C - u) (C + u) u
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hu0
  obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s⟩ := mk_tri (C - v) (C + v) v
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hv0
  obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s⟩ := mk_tri (C - u - v) (C + u + v) (u + v)
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hadd0
  obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s⟩ := mk_tri (C - u + v) (C + u - v) (u - v)
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hsub0
  have hmain := primitive_two_prime_power_lucas_triangles hp hq hpq ha hb R hpos hprim hmag hcen
    hluc h1p h1q h1c h2p h2q h2c h3p h3q h3c h4p h4q h4c h1s h2s h3s h4s
  have step_nat : ∀ {A B : ℕ} {d : ℤ}, 2 * (A : ℤ) * B = |d| → 2 * A * B = d.natAbs := by
    intro A B d hs
    have hZ : ((2 * A * B : ℕ) : ℤ) = ((d.natAbs : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, ← hs]; push_cast; ring
    exact Nat.cast_inj.mp hZ
  have s1 := step_nat h1s; have s2 := step_nat h2s; have s3 := step_nat h3s; have s4 := step_nat h4s
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnd_s
  rw [← s1, ← s2, ← s3, ← s4] at hnd_s
  obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hnd_s
  rcases abs_combo u v with ⟨hsum, hdiff⟩ | ⟨hsum, hdiff⟩
  · have k3 : p₃ * q₃ = p₁ * q₁ + p₂ * q₂ := by
      have : ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have k4 : p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁ := by
      rcases hdiff with hd | hd
      · have : p₄ * q₄ + p₂ * q₂ = p₁ * q₁ := by
          have : ((p₄ * q₄ + p₂ * q₂ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · have : p₄ * q₄ + p₁ * q₁ = p₂ * q₂ := by
          have : ((p₄ * q₄ + p₁ * q₁ : ℕ) : ℤ) = ((p₂ * q₂ : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this
        omega
    exact ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      ⟨h1p, h1q, hcen ▸ h1c⟩, ⟨h2p, h2q, hcen ▸ h2c⟩,
      ⟨h3p, h3q, hcen ▸ h3c⟩, ⟨h4p, h4q, hcen ▸ h4c⟩,
      ⟨n12, n13, n14, n23, n24, n34⟩, k3, k4, hmain⟩
  · have k3 : p₄ * q₄ = p₁ * q₁ + p₂ * q₂ := by
      have : ((p₄ * q₄ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have k4 : p₃ * q₃ = p₁ * q₁ - p₂ * q₂ ∨ p₃ * q₃ = p₂ * q₂ - p₁ * q₁ := by
      rcases hdiff with hd | hd
      · have : p₃ * q₃ + p₂ * q₂ = p₁ * q₁ := by
          have : ((p₃ * q₃ + p₂ * q₂ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · have : p₃ * q₃ + p₁ * q₁ = p₂ * q₂ := by
          have : ((p₃ * q₃ + p₁ * q₁ : ℕ) : ℤ) = ((p₂ * q₂ : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this
        omega
    obtain ⟨hnd_T, hc_cop, hmem_both, hc_p, _, hc_q, _, hno_pq⟩ := hmain
    have hperm : [(p₁, q₁), (p₂, q₂), (p₄, q₄), (p₃, q₃)].Perm
        [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)] :=
      List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))
    have hnd' : [(p₁, q₁), (p₂, q₂), (p₄, q₄), (p₃, q₃)].Nodup := hperm.nodup_iff.mpr hnd_T
    have hc_cop' : [(p₁, q₁), (p₂, q₂), (p₄, q₄), (p₃, q₃)].countP
        (fun x => decide (Nat.Coprime x.1 x.2)) = 2 := by
      simpa using (hperm.countP_eq _).trans hc_cop
    have hc_p' : [(p₁, q₁), (p₂, q₂), (p₄, q₄), (p₃, q₃)].countP
        (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 := by
      simpa using (hperm.countP_eq _).trans hc_p
    have hc_q' : [(p₁, q₁), (p₂, q₂), (p₄, q₄), (p₃, q₃)].countP
        (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 := by
      simpa using (hperm.countP_eq _).trans hc_q
    refine ⟨p₁, q₁, p₂, q₂, p₄, q₄, p₃, q₃,
      ⟨h1p, h1q, hcen ▸ h1c⟩, ⟨h2p, h2q, hcen ▸ h2c⟩,
      ⟨h4p, h4q, hcen ▸ h4c⟩, ⟨h3p, h3q, hcen ▸ h3c⟩,
      ⟨n12, n14, n13, n24, n23, fun h => n34 h.symm⟩, k3, k4, hnd', hc_cop',
      fun A B hA hAB hpy hcop => hperm.mem_iff.mpr (hmem_both A B hA hAB hpy hcop),
      hc_p', existsUnique_mem_of_nodup_countP_eq_one hnd' hc_p',
      hc_q', existsUnique_mem_of_nodup_countP_eq_one hnd' hc_q',
      fun x hx => hno_pq x (hperm.mem_iff.mp hx)⟩

end MagicSquared.Gaussian.TwoPrimeGeneralStructure
