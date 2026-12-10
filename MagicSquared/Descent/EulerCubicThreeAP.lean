import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Euler's 1770 Cubic Three-Term Arithmetic Progression Theorem (`x³ + z³ = 2 y³`)

This module gives a self-contained, elementary infinite-descent proof over the Eisenstein integers
`ℤ[ω]` (`ω² + ω + 1 = 0`, norm `a² - a b + b²`, proved Euclidean via centered integer division
without `NumberField`, `CyclotomicField`, `ℝ`, or `ℂ` imports) of Euler's 1770 theorem
(`Elements of Algebra`, Part II, Ch. XV):

* `parameterization_sq_add_three_sq_eq_cube`: for coprime `M, N : ℤ` of opposite parity with
  `3 ∣ N` and `¬ 3 ∣ M`, `M² + 3 N² = D³` implies `M = r (r - 3 s) (r + 3 s)` and
  `N = 3 s (r - s) (r + s)` for coprime `r, s : ℤ` of opposite parity.
* `euler_no_nontrivial_three_ap_cubes`: for `x, y, z : ℤ` with `y ≠ 0` and `x ≠ z`,
  `x³ + z³ ≠ 2 y³`.
* `euler_cubic_three_ap_eq`: if `c ≠ 0` and `x³ + z³ = 2 c³`, then `x = z` (and `x = c`).
* `three_ap_cubes_iff` & `three_ap_pos_cubes_iff`: complete classification of `x³ + z³ = 2 y³`
  over `ℤ` (`(x = y ∧ z = y) ∨ (y = 0 ∧ x = -z)`) and in positive integers (`x = y ∧ z = y`).
-/

namespace MagicSquared.Descent.EulerCubicThreeAP

/-- Eisenstein integers `re + im * ω` where `ω² + ω + 1 = 0`. -/
@[ext]
private structure Eisenstein where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Eisenstein

private instance : Zero Eisenstein := ⟨⟨0, 0⟩⟩
private instance : One Eisenstein := ⟨⟨1, 0⟩⟩
private instance : Add Eisenstein := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg Eisenstein := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub Eisenstein := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul Eisenstein := ⟨fun x y =>
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] private lemma zero_re : (0 : Eisenstein).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Eisenstein).im = 0 := rfl
@[simp] private lemma one_re : (1 : Eisenstein).re = 1 := rfl
@[simp] private lemma one_im : (1 : Eisenstein).im = 0 := rfl
@[simp] private lemma add_re (x y : Eisenstein) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : Eisenstein) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : Eisenstein) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : Eisenstein) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : Eisenstein) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : Eisenstein) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : Eisenstein) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma mul_im (x y : Eisenstein) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance : CommRing Eisenstein where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> rfl

private def conj (x : Eisenstein) : Eisenstein := ⟨x.re - x.im, -x.im⟩
private def norm (x : Eisenstein) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

private lemma mul_conj (x : Eisenstein) : x * conj x = ⟨norm x, 0⟩ := by
  ext <;> simp [conj, norm] <;> ring

private lemma norm_mul (x y : Eisenstein) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]; ring

private lemma four_mul_norm (x : Eisenstein) : 4 * norm x = (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 := by
  simp only [norm]; ring

private lemma norm_nonneg (x : Eisenstein) : 0 ≤ norm x := by
  have h := four_mul_norm x
  nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

private lemma norm_eq_zero_iff {x : Eisenstein} : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm x
    rw [h] at h4
    have h1 : (2 * x.re - x.im) ^ 2 = 0 :=
      by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have h2 : x.im ^ 2 = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have him : x.im = 0 := sq_eq_zero_iff.mp h2
    have hre : 2 * x.re - x.im = 0 := sq_eq_zero_iff.mp h1
    ext <;> (simp; try omega)
  · rintro rfl; rfl

private lemma norm_pos_iff {x : Eisenstein} : 0 < norm x ↔ x ≠ 0 := by
  constructor
  · rintro h rfl; simp [norm] at h
  · intro h
    have hle := norm_nonneg x
    have hne : norm x ≠ 0 := mt norm_eq_zero_iff.mp h
    omega

private instance : NoZeroDivisors Eisenstein where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : norm a * norm b = 0 := by rw [← norm_mul, hab]; rfl
    rcases mul_eq_zero.mp hn with ha | hb
    · left; exact norm_eq_zero_iff.mp ha
    · right; exact norm_eq_zero_iff.mp hb

private def ediv (x y : Eisenstein) : Eisenstein :=
  if y = 0 then 0 else
    let n := norm y
    let z := x * conj y
    ⟨(2 * z.re + n) / (2 * n), (2 * z.im + n) / (2 * n)⟩

private def emod (x y : Eisenstein) : Eisenstein := x - y * ediv x y

private lemma centered_rem_bounds (c n : ℤ) (hn : 0 < n) :
    -n ≤ 2 * (c - n * ((2 * c + n) / (2 * n))) ∧
    2 * (c - n * ((2 * c + n) / (2 * n))) ≤ n := by
  set q := (2 * c + n) / (2 * n)
  set rem := (2 * c + n) % (2 * n)
  have h2n : 0 < 2 * n := by omega
  have hdiv : 2 * n * q + rem = 2 * c + n := Int.ediv_add_emod (2 * c + n) (2 * n)
  have hmul : 2 * (n * q) = 2 * n * q := by ring
  have h0 : 0 ≤ rem := Int.emod_nonneg (2 * c + n) (by omega : 2 * n ≠ 0)
  have hlt : rem < 2 * n := Int.emod_lt_of_pos (2 * c + n) h2n
  omega

private lemma norm_emod_lt (x : Eisenstein) {y : Eisenstein} (hy : y ≠ 0) :
    (emod x y).norm.natAbs < y.norm.natAbs := by
  have hn : 0 < norm y := norm_pos_iff.mpr hy
  set n := norm y
  set z := x * conj y
  set q : Eisenstein := ⟨(2 * z.re + n) / (2 * n), (2 * z.im + n) / (2 * n)⟩
  have hediv : ediv x y = q := if_neg hy
  have hrem_conj : emod x y * conj y = z - ⟨n, 0⟩ * q := by
    simp only [emod, hediv, sub_mul]
    rw [mul_right_comm y q (conj y), mul_conj]
  set r : Eisenstein := emod x y * conj y
  have hr_re : r.re = z.re - n * q.re := by simp [r, hrem_conj]
  have hr_im : r.im = z.im - n * q.im := by simp [r, hrem_conj]
  obtain ⟨hre1, hre2⟩ := centered_rem_bounds z.re n hn
  obtain ⟨him1, him2⟩ := centered_rem_bounds z.im n hn
  set u := 2 * r.re
  set v := 2 * r.im
  have hu1 : -n ≤ u := by simpa [u, hr_re, q] using hre1
  have hu2 : u ≤ n := by simpa [u, hr_re, q] using hre2
  have hv1 : -n ≤ v := by simpa [v, hr_im, q] using him1
  have hv2 : v ≤ n := by simpa [v, hr_im, q] using him2
  have huv : -(u * v) ≤ n ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ n + u) (by linarith : 0 ≤ n + v),
      mul_nonneg (by linarith : 0 ≤ n - u) (by linarith : 0 ≤ n - v)]
  have h4r : 4 * norm r < 4 * n ^ 2 := by
    have hid : 4 * norm r = u ^ 2 - u * v + v ^ 2 := by simp only [norm, u, v]; ring
    nlinarith
  have hnorm_r : norm r = norm (emod x y) * n := by
    rw [norm_mul, show norm (conj y) = n by simp [conj, norm, n]; ring]
  have hlt : norm (emod x y) < n := by nlinarith
  have h0e := norm_nonneg (emod x y)
  have he_abs : ((emod x y).norm.natAbs : ℤ) = norm (emod x y) := Int.natAbs_of_nonneg h0e
  have hy_abs : (y.norm.natAbs : ℤ) = n := Int.natAbs_of_nonneg (le_of_lt hn)
  exact Int.ofNat_lt.mp (by omega)

private instance : Nontrivial Eisenstein := ⟨⟨0, 1, by decide⟩⟩

private instance : EuclideanDomain Eisenstein where
  quotient := ediv
  remainder := emod
  quotient_zero a := if_pos rfl
  quotient_mul_add_remainder_eq a b := by simp [emod]
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := (measure (fun a : Eisenstein => a.norm.natAbs)).wf
  remainder_lt a b hb := norm_emod_lt a hb
  mul_left_not_lt a b hb := by
    simp only [not_lt]
    have hnb : 0 < norm b := norm_pos_iff.mpr hb
    have hb_abs : (b.norm.natAbs : ℤ) = norm b := Int.natAbs_of_nonneg (le_of_lt hnb)
    have hpos : 0 < b.norm.natAbs := Int.ofNat_lt.mp (by omega)
    rw [norm_mul, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ hpos

private noncomputable instance : GCDMonoid Eisenstein :=
  gcdMonoidOfGCD EuclideanDomain.gcd EuclideanDomain.gcd_dvd_left
    EuclideanDomain.gcd_dvd_right (fun {_ _ _} h1 h2 => EuclideanDomain.dvd_gcd h1 h2)

private lemma unit_coords {u : Eisenstein} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  obtain ⟨v, rfl⟩ := hu
  have hmul : norm (v : Eisenstein) * norm (↑v⁻¹ : Eisenstein) = 1 := by
    rw [← norm_mul, Units.mul_inv]; rfl
  have hn1 : norm (v : Eisenstein) = 1 :=
    Int.eq_one_of_mul_eq_one_right (norm_nonneg _) hmul
  have h4 := four_mul_norm (v : Eisenstein)
  rw [hn1] at h4
  set a := (v : Eisenstein).re
  set b := (v : Eisenstein).im
  have hb_cases : b = 0 ∨ b = 1 ∨ b = -1 := by
    have : -1 ≤ b ∧ b ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (2 * a - b)], by nlinarith [sq_nonneg (2 * a - b)]⟩
    omega
  rcases hb_cases with hb0 | hb1 | hbn1
  · have : (a - 1) * (a + 1) = 0 := by rw [hb0] at h4; nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; ext <;> (simp [a, b, hb0]; try omega)
    · right; left; ext <;> (simp [a, b, hb0]; try omega)
  · have : a * (a - 1) = 0 := by rw [hb1] at h4; nlinarith
    rcases mul_eq_zero.mp this with h | h
    · right; right; left; ext <;> (simp [a, b, hb1]; try omega)
    · right; right; right; right; left; ext <;> (simp [a, b, hb1]; try omega)
  · have : a * (a + 1) = 0 := by rw [hbn1] at h4; nlinarith
    rcases mul_eq_zero.mp this with h | h
    · right; right; right; left; ext <;> (simp [a, b, hbn1]; try omega)
    · right; right; right; right; right; ext <;> (simp [a, b, hbn1]; try omega)

end Eisenstein

private lemma int_sq_mod_two (m : ℤ) : (m ^ 2) % 2 = m % 2 := by
  have hm : m = 2 * (m / 2) + m % 2 := (Int.ediv_add_emod m 2).symm
  rcases Int.emod_two_eq_zero_or_one m with h | h <;> {
    have : m ^ 2 = 4 * (m / 2) ^ 2 + 4 * (m / 2) * (m % 2) + (m % 2) ^ 2 := by
      conv_lhs => rw [hm]
      ring
    rw [this, h]; omega
  }

private lemma int_three_not_dvd_pow {m : ℤ} (h : ¬ 3 ∣ m) (n : ℕ) : ¬ 3 ∣ m ^ n := by
  have hp : Nat.Prime 3 := by decide
  intro hd
  have habs : 3 ∣ m.natAbs ^ n := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
  exact h (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow habs))

/-- Parameterization of `M² + 3 N² = D³` over `ℤ` for coprime `M, N` of opposite parity
with `3 ∣ N` and `¬ 3 ∣ M`. -/
theorem parameterization_sq_add_three_sq_eq_cube
    {M N D : ℤ} (hcop : IsCoprime M N) (hodd : (M + N) % 2 ≠ 0)
    (h3N : 3 ∣ N) (h3M : ¬ 3 ∣ M) (heq : M ^ 2 + 3 * N ^ 2 = D ^ 3) :
    ∃ r s : ℤ, M = r * (r - 3 * s) * (r + 3 * s) ∧ N = 3 * s * (r - s) * (r + s) ∧
      IsCoprime r s ∧ (r + s) % 2 ≠ 0 := by
  set x : Eisenstein := ⟨M + N, 2 * N⟩
  set y : Eisenstein := Eisenstein.conj x
  have hxy : x * y = (⟨D, 0⟩ : Eisenstein) ^ 3 := by
    rw [Eisenstein.mul_conj]
    have hnorm : Eisenstein.norm x = D ^ 3 := by
      simp only [Eisenstein.norm, x]; linear_combination heq
    rw [hnorm]; ext <;> simp [pow_succ, pow_zero, mul_assoc]
  have hK_odd : (D ^ 3) % 2 = 1 := by
    have hM2 := int_sq_mod_two M
    have hN2 := int_sq_mod_two N
    have : (M ^ 2 + 3 * N ^ 2) % 2 = 1 := by omega
    rwa [heq] at this
  have hK_not3 : ¬ (3 : ℤ) ∣ D ^ 3 := by
    rintro ⟨k, hk⟩
    apply int_three_not_dvd_pow h3M 2
    rcases h3N with ⟨n0, rfl⟩
    exact ⟨k - 9 * n0 ^ 2, by linarith⟩
  have hcopK6 : IsCoprime (D ^ 3) 6 := by
    set K := D ^ 3
    have h0 : 0 ≤ K % 6 := Int.emod_nonneg K (by decide)
    have hlt : K % 6 < 6 := Int.emod_lt_of_pos K (by decide)
    have hdiv : K = 6 * (K / 6) + K % 6 := (Int.ediv_add_emod K 6).symm
    have hnot3 : K % 3 ≠ 0 := fun h3 => hK_not3 (Int.dvd_of_emod_eq_zero h3)
    have hK6 : K % 6 = 1 ∨ K % 6 = 5 := by omega
    rcases hK6 with h1 | h5
    · exact ⟨1, -(K / 6), by omega⟩
    · exact ⟨-1, K / 6 + 1, by omega⟩
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨a, b, hab⟩ := hcopK6
  have hunit_gcd : IsUnit (GCDMonoid.gcd x y) := by
    set A : Eisenstein := ⟨a, 0⟩ * y + ⟨b, 0⟩ * (⟨3 * u, 0⟩ - ⟨v, 0⟩ * ⟨1, 2⟩)
    set B : Eisenstein := ⟨b, 0⟩ * (⟨3 * u, 0⟩ + ⟨v, 0⟩ * ⟨1, 2⟩)
    have hAB : A * x + B * y = 1 := by
      ext
      · simp only [A, B, Eisenstein.add_re, Eisenstein.sub_re, Eisenstein.mul_re,
          Eisenstein.mul_im, Eisenstein.add_im, Eisenstein.sub_im, Eisenstein.one_re, x, y,
          Eisenstein.conj]
        linear_combination a * heq + 6 * b * huv + hab
      · simp only [A, B, Eisenstein.add_re, Eisenstein.sub_re, Eisenstein.mul_re,
          Eisenstein.mul_im, Eisenstein.add_im, Eisenstein.sub_im, Eisenstein.one_im, x, y,
          Eisenstein.conj]
        ring
    have hd1 : GCDMonoid.gcd x y ∣ x := GCDMonoid.gcd_dvd_left x y
    have hd2 : GCDMonoid.gcd x y ∣ y := GCDMonoid.gcd_dvd_right x y
    exact isUnit_of_dvd_one (hAB ▸ dvd_add (hd1.mul_left A) (hd2.mul_left B))
  obtain ⟨α₀, u₀, hu₀⟩ := exists_associated_pow_of_mul_eq_pow hunit_gcd hxy
  have hx_im3 : 3 ∣ x.im := by rcases h3N with ⟨n0, rfl⟩; exact ⟨2 * n0, by simp [x]; ring⟩
  have hcube_im : (α₀ ^ 3).im = 3 * α₀.re * α₀.im * (α₀.re - α₀.im) := by
    simp only [pow_succ, pow_zero, one_mul, Eisenstein.mul_re, Eisenstein.mul_im]; ring
  have hnot3_cre : ¬ 3 ∣ (α₀ ^ 3).re := by
    rintro ⟨t, ht⟩
    apply hK_not3
    have hn : Eisenstein.norm (α₀ ^ 3) = D ^ 3 := by
      have hnm := congr_arg Eisenstein.norm hu₀
      rw [Eisenstein.norm_mul] at hnm
      have hu1 : Eisenstein.norm (u₀ : Eisenstein) = 1 :=
        Int.eq_one_of_mul_eq_one_right (Eisenstein.norm_nonneg _)
          (by rw [← Eisenstein.norm_mul, Units.mul_inv]; rfl)
      have hxnorm : Eisenstein.norm x = D ^ 3 := by
        simp only [Eisenstein.norm, x]; linear_combination heq
      rw [hu1, mul_one, hxnorm] at hnm
      exact hnm
    rw [← hn]
    simp only [Eisenstein.norm, ht, hcube_im]
    exact ⟨3 * t ^ 2 - 3 * t * (α₀.re * α₀.im * (α₀.re - α₀.im)) +
      3 * (α₀.re * α₀.im * (α₀.re - α₀.im)) ^ 2, by ring⟩
  have hα1 : ∃ α₁ : Eisenstein, α₁ ^ 3 = x := by
    rcases Eisenstein.unit_coords u₀.isUnit with hu | hu | hu | hu | hu | hu
    · refine ⟨α₀, ?_⟩
      rw [hu] at hu₀; simpa [show (⟨1, 0⟩ : Eisenstein) = 1 from rfl] using hu₀
    · refine ⟨-α₀, ?_⟩
      rw [hu] at hu₀
      ext <;> {
        have hre := congr_arg Eisenstein.re hu₀
        have him := congr_arg Eisenstein.im hu₀
        simp only [pow_succ, pow_zero, one_mul, Eisenstein.mul_re, Eisenstein.mul_im,
          Eisenstein.neg_re, Eisenstein.neg_im] at hre him ⊢
        linarith
      }
    · exfalso; apply hnot3_cre
      have him := congr_arg Eisenstein.im hu₀; rw [hu] at him
      simp only [Eisenstein.mul_im, hcube_im] at him
      rcases hx_im3 with ⟨k, hk⟩
      exact ⟨k + α₀.re * α₀.im * (α₀.re - α₀.im), by linarith⟩
    · exfalso; apply hnot3_cre
      have him := congr_arg Eisenstein.im hu₀; rw [hu] at him
      simp only [Eisenstein.mul_im, hcube_im] at him
      rcases hx_im3 with ⟨k, hk⟩
      exact ⟨-k + α₀.re * α₀.im * (α₀.re - α₀.im), by linarith⟩
    · exfalso; apply hnot3_cre
      have him := congr_arg Eisenstein.im hu₀; rw [hu] at him
      simp only [Eisenstein.mul_im, hcube_im] at him
      rcases hx_im3 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · exfalso; apply hnot3_cre
      have him := congr_arg Eisenstein.im hu₀; rw [hu] at him
      simp only [Eisenstein.mul_im, hcube_im] at him
      rcases hx_im3 with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
  obtain ⟨α₁, hα₁⟩ := hα1
  have hα2 : ∃ α : Eisenstein, α ^ 3 = x ∧ 2 ∣ α.im := by
    rcases Int.emod_two_eq_zero_or_one α₁.im with him0 | him1
    · exact ⟨α₁, hα₁, Int.dvd_of_emod_eq_zero him0⟩
    · rcases Int.emod_two_eq_zero_or_one α₁.re with hre0 | hre1
      · refine ⟨⟨-1, -1⟩ * α₁, ?_, ?_⟩
        · rw [mul_pow, show (⟨-1, -1⟩ : Eisenstein) ^ 3 = 1 by decide, one_mul, hα₁]
        · simp only [Eisenstein.mul_im]
          obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hre0
          exact ⟨-t, by omega⟩
      · refine ⟨⟨0, 1⟩ * α₁, ?_, ?_⟩
        · rw [mul_pow, show (⟨0, 1⟩ : Eisenstein) ^ 3 = 1 by decide, one_mul, hα₁]
        · simp only [Eisenstein.mul_im]
          exact ⟨(α₁.re - α₁.im) / 2, by omega⟩
  obtain ⟨α, hα, s, hs⟩ := hα2
  set r : ℤ := α.re - s
  have hα_eq : α = ⟨r + s, 2 * s⟩ := by ext <;> (simp [r, hs]; try omega)
  rw [hα_eq] at hα
  have hre_eq := congr_arg Eisenstein.re hα
  have him_eq := congr_arg Eisenstein.im hα
  simp only [pow_succ, pow_zero, one_mul, Eisenstein.mul_re, Eisenstein.mul_im, x] at hre_eq him_eq
  have hN_eq : N = 3 * s * (r - s) * (r + s) := by linarith
  have hM_eq : M = r * (r - 3 * s) * (r + 3 * s) := by linarith
  have hrs_odd : (r + s) % 2 ≠ 0 := by
    intro heven
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero heven
    have hr_sub : r = 2 * t - s := by omega
    have hMN2 : 2 ∣ M + N := by
      refine ⟨(2 * t - s) * (t - 2 * s) * (2 * t + 2 * s) + 6 * s * (t - s) * t, ?_⟩
      rw [hM_eq, hN_eq, hr_sub]; ring
    exact hodd (Int.emod_eq_zero_of_dvd hMN2)
  have hrs_cop : IsCoprime r s :=
    ⟨u * (r - 3 * s) * (r + 3 * s), 3 * v * (r - s) * (r + s), by
      calc u * (r - 3 * s) * (r + 3 * s) * r + 3 * v * (r - s) * (r + s) * s
          = u * (r * (r - 3 * s) * (r + 3 * s)) + v * (3 * s * (r - s) * (r + s)) := by ring
        _ = u * M + v * N := by rw [← hM_eq, ← hN_eq]
        _ = 1 := huv⟩
  exact ⟨r, s, hM_eq, hN_eq, hrs_cop, hrs_odd⟩

/-- Injectivity of `a ↦ a³` on `ℤ`. -/
theorem int_cube_inj {a b : ℤ} (h : a ^ 3 = b ^ 3) : a = b := by
  by_contra hne
  have hfac : (a - b) * ((2 * a + b) ^ 2 + 3 * b ^ 2) = 0 := by linear_combination 4 * h
  rcases mul_eq_zero.mp hfac with hab | hsq
  · exact hne (sub_eq_zero.mp hab)
  · have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b])
    have ha : 2 * a + b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b])
    exact hne (by omega)

private lemma int_coprime_mul_eq_cube {a b c : ℤ} (hab : IsCoprime a b) (h : a * b = c ^ 3) :
    (∃ d₁ : ℤ, a = d₁ ^ 3) ∧ (∃ d₂ : ℤ, b = d₂ ^ 3) := by
  have helper : ∀ {x y z : ℤ}, IsCoprime x y → x * y = z ^ 3 → ∃ d : ℤ, x = d ^ 3 := by
    intro x y z hxy hxyz
    obtain ⟨u, v, huv⟩ := hxy
    have hgcd : IsUnit (GCDMonoid.gcd x y) :=
      isUnit_of_dvd_one (huv ▸ dvd_add ((GCDMonoid.gcd_dvd_left x y).mul_left u)
        ((GCDMonoid.gcd_dvd_right x y).mul_left v))
    obtain ⟨d, u₀, hu₀⟩ := exists_associated_pow_of_mul_eq_pow hgcd hxyz
    rcases Int.units_eq_one_or u₀ with rfl | rfl
    · exact ⟨d, by simpa using hu₀.symm⟩
    · exact ⟨-d, by
        have := hu₀.symm
        simp only [Units.val_neg, Units.val_one] at this
        linear_combination this⟩
  exact ⟨helper hab h, helper hab.symm (mul_comm a b ▸ h)⟩

private lemma int_coprime_three_factors_eq_cube {a b c d : ℤ}
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h : a * b * c = d ^ 3) :
    (∃ x : ℤ, a = x ^ 3) ∧ (∃ y : ℤ, b = y ^ 3) ∧ (∃ z : ℤ, c = z ^ 3) := by
  have ha_bc : IsCoprime a (b * c) := hab.mul_right hac
  have h_assoc : a * (b * c) = d ^ 3 := by rw [← mul_assoc]; exact h
  obtain ⟨⟨x, hx⟩, ⟨w, hw⟩⟩ := int_coprime_mul_eq_cube ha_bc h_assoc
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := int_coprime_mul_eq_cube hbc hw
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩

private lemma isCoprime_of_not_three_dvd {a : ℤ} (h : ¬ 3 ∣ a) : IsCoprime a 3 := by
  have ha : a = 3 * (a / 3) + a % 3 := (Int.ediv_add_emod a 3).symm
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have hlt : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have hne : a % 3 ≠ 0 := fun h3 => h (Int.dvd_of_emod_eq_zero h3)
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · exact ⟨1, -(a / 3), by omega⟩
  · exact ⟨-1, a / 3 + 1, by omega⟩

private lemma isCoprime_of_odd_int {a : ℤ} (h : a % 2 ≠ 0) : IsCoprime a 2 := by
  have ha : a = 2 * (a / 2) + a % 2 := (Int.ediv_add_emod a 2).symm
  rcases Int.emod_two_eq_zero_or_one a with h0 | h1
  · exact absurd h0 h
  · exact ⟨1, -(a / 2), by omega⟩

private lemma zmod9_three_dvd_B_aux (a b y : ZMod 9) :
    a * (a ^ 2 + 3 * b ^ 2) = y ^ 3 → a = 0 ∨ a = 3 ∨ a = 6 ∨ b = 0 ∨ b = 3 ∨ b = 6 := by
  revert a b y; decide

private lemma three_dvd_B_of_eq_cube {A B y : ℤ} (h3A : ¬ 3 ∣ A)
    (heq : A * (A ^ 2 + 3 * B ^ 2) = y ^ 3) : 3 ∣ B := by
  have hz : (A : ZMod 9) * ((A : ZMod 9) ^ 2 + 3 * (B : ZMod 9) ^ 2) = (y : ZMod 9) ^ 3 := by
    have h := congr_arg (Int.cast : ℤ → ZMod 9) heq
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using h
  have h3_not_A : (A : ZMod 9) ≠ 0 ∧ (A : ZMod 9) ≠ 3 ∧ (A : ZMod 9) ≠ 6 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      exact h3A (dvd_trans ⟨3, rfl⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd A 9).mp h0))
    · intro h3
      have h0 : ((A - 3 : ℤ) : ZMod 9) = 0 := by push_cast; rw [h3]; ring
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (A - 3) 9).mp h0 with ⟨q, hq⟩
      exact h3A ⟨3 * q + 1, by omega⟩
    · intro h6
      have h0 : ((A - 6 : ℤ) : ZMod 9) = 0 := by push_cast; rw [h6]; ring
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (A - 6) 9).mp h0 with ⟨q, hq⟩
      exact h3A ⟨3 * q + 2, by omega⟩
  rcases zmod9_three_dvd_B_aux A B y hz with h | h | h | h | h | h
  · exact absurd h h3_not_A.1
  · exact absurd h h3_not_A.2.1
  · exact absurd h h3_not_A.2.2
  · exact dvd_trans ⟨3, rfl⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd B 9).mp h)
  · have h0 : ((B - 3 : ℤ) : ZMod 9) = 0 := by push_cast; rw [h]; ring
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (B - 3) 9).mp h0 with ⟨q, hq⟩
    exact ⟨3 * q + 1, by omega⟩
  · have h0 : ((B - 6 : ℤ) : ZMod 9) = 0 := by push_cast; rw [h]; ring
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (B - 6) 9).mp h0 with ⟨q, hq⟩
    exact ⟨3 * q + 2, by omega⟩

private lemma natAbs_lt_of_cube_lt_bound {y₁ y D M₀ : ℤ}
    (hM0 : M₀ ≠ 0) (hy3 : M₀ * D ^ 3 = y ^ 3)
    (hy1_lt : (y₁ ^ 3).natAbs < D.natAbs) :
    y₁.natAbs < y.natAbs := by
  have hy1_le : y₁.natAbs ≤ (y₁ ^ 3).natAbs := by
    rw [Int.natAbs_pow]
    set t := y₁.natAbs
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · omega
    · calc t ≤ t * t := Nat.le_mul_of_pos_right t hpos
        _ ≤ t * t * t := Nat.le_mul_of_pos_right (t * t) hpos
        _ = t ^ 3 := by ring
  have hD_le_y : D.natAbs ≤ y.natAbs := by
    have h1 : 1 ≤ M₀.natAbs := Int.natAbs_pos.mpr hM0
    have heq_abs : M₀.natAbs * D.natAbs ^ 3 = y.natAbs ^ 3 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_mul, hy3, Int.natAbs_pow]
    have hcube : D.natAbs ^ 3 ≤ y.natAbs ^ 3 := by
      rw [← heq_abs]
      exact Nat.le_mul_of_pos_left _ h1
    by_contra hgt
    exact not_lt_of_ge hcube (Nat.pow_lt_pow_left (not_le.mp hgt) (by decide))
  exact lt_of_le_of_lt hy1_le (lt_of_lt_of_le hy1_lt hD_le_y)

private def CubicAP3 (x y z : ℤ) : Prop :=
  y ≠ 0 ∧ x ≠ z ∧ x ^ 3 + z ^ 3 = 2 * y ^ 3

private lemma not_cubicAP3_case_div3 {A B y₀ : ℤ}
    (hmin : ∀ a b c : ℤ, CubicAP3 a b c → y₀.natAbs ≤ b.natAbs)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hcop_AB : IsCoprime A B) (hodd_AB : (A + B) % 2 ≠ 0)
    (hAB_eq : A * (A ^ 2 + 3 * B ^ 2) = y₀ ^ 3) (h3A : 3 ∣ A) : False := by
  have h3B : ¬ 3 ∣ B := by
    rintro ⟨kb, rfl⟩; rcases h3A with ⟨ka, rfl⟩
    obtain ⟨ua, ub, huab⟩ := hcop_AB
    have h31 : (3 : ℤ) ∣ 1 := ⟨ua * ka + ub * kb, by rw [← huab]; ring⟩
    norm_num at h31
  obtain ⟨A₀, rfl⟩ := h3A
  have h3y3 : 3 ∣ y₀ ^ 3 := ⟨A₀ * (9 * A₀ ^ 2 + 3 * B ^ 2), by linear_combination -hAB_eq⟩
  have h3y : 3 ∣ y₀ := by by_contra hny; exact int_three_not_dvd_pow hny 3 h3y3
  obtain ⟨y₁₀, rfl⟩ := h3y
  have hA0_eq : A₀ * (B ^ 2 + 3 * A₀ ^ 2) = 3 * y₁₀ ^ 3 := by
    apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
    linear_combination hAB_eq
  have h3A0 : 3 ∣ A₀ := by
    by_contra hnA0
    have hcop3B2 : IsCoprime 3 (B ^ 2 + 3 * A₀ ^ 2) := by
      have hc3B : IsCoprime 3 B := (isCoprime_of_not_three_dvd h3B).symm
      obtain ⟨u1, v1, huv1⟩ := hc3B.mul_right hc3B
      exact ⟨u1 - v1 * A₀ ^ 2, v1, by linear_combination huv1⟩
    obtain ⟨u1, v1, huv1⟩ := hcop3B2
    exact hnA0 ⟨u1 * A₀ + v1 * y₁₀ ^ 3, by linear_combination -A₀ * huv1 + v1 * hA0_eq⟩
  obtain ⟨A₁, rfl⟩ := h3A0
  have hA1_eq : A₁ * (B ^ 2 + 3 * (3 * A₁) ^ 2) = y₁₀ ^ 3 := by
    apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
    linear_combination hA0_eq
  have hcop_A1_B : IsCoprime A₁ B := by
    obtain ⟨ua, ub, huab⟩ := hcop_AB
    exact ⟨9 * ua, ub, by linear_combination huab⟩
  have hcop_fac : IsCoprime A₁ (B ^ 2 + 3 * (3 * A₁) ^ 2) := by
    obtain ⟨u1, v1, huv1⟩ := hcop_A1_B.mul_right hcop_A1_B
    exact ⟨u1 - 27 * v1 * A₁, v1, by linear_combination huv1⟩
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := int_coprime_mul_eq_cube hcop_fac hA1_eq
  have hcop_B_3A1 : IsCoprime B (3 * A₁) :=
    mul_comm A₁ 3 ▸ hcop_A1_B.symm.mul_right (isCoprime_of_not_three_dvd h3B)
  have hodd_B_3A1 : (B + 3 * A₁) % 2 ≠ 0 := by omega
  obtain ⟨r, s, hB_rep, h3A1_rep, hrs_cop, hrs_odd⟩ :=
    parameterization_sq_add_three_sq_eq_cube hcop_B_3A1 hodd_B_3A1 ⟨A₁, rfl⟩ h3B hD
  have hA1_rep : s * (s - r) * (r + s) = (-C) ^ 3 := by
    apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
    linear_combination h3A1_rep - 3 * hC
  have hr0 : r ≠ 0 := fun hr => hB0 (by rw [hB_rep, hr]; ring)
  have hs0 : s ≠ 0 := fun hs => hA0 (by simp [hs] at h3A1_rep; omega)
  obtain ⟨ur, us, hurs⟩ := hrs_cop
  have hc_s_sr : IsCoprime s (s - r) := ⟨ur + us, -ur, by linear_combination hurs⟩
  have hc_s_rs : IsCoprime s (r + s) := ⟨us - ur, ur, by linear_combination hurs⟩
  have hc_sr_rs : IsCoprime (s - r) (r + s) := by
    obtain ⟨u2, v2, huv2⟩ := isCoprime_of_odd_int (by omega : (s - r) % 2 ≠ 0)
    exact ⟨u2 + v2 * (us - ur), v2 * (us + ur), by linear_combination huv2 + 2 * v2 * hurs⟩
  obtain ⟨⟨y₁, hy₁⟩, ⟨z₁, hz₁⟩, ⟨x₁, hx₁⟩⟩ :=
    int_coprime_three_factors_eq_cube hc_s_sr hc_s_rs hc_sr_rs hA1_rep
  have hap₁ : CubicAP3 x₁ y₁ z₁ := by
    refine ⟨fun h => hs0 (by rw [hy₁, h]; rfl),
            fun h => hr0 (by
              have hcube : r + s = s - r := by rw [hx₁, hz₁, h]
              omega), ?_⟩
    linear_combination -hx₁ - hz₁ + 2 * hy₁
  have hD_eq : D = r ^ 2 + 3 * s ^ 2 := by
    apply int_cube_inj
    rw [← hD, hB_rep, h3A1_rep]; ring
  have hy1_lt_D : (y₁ ^ 3).natAbs < D.natAbs := by
    have : (y₁ ^ 3).natAbs < (r ^ 2 + 3 * s ^ 2).natAbs := by
      rw [← hy₁]
      have hr2 : 1 ≤ r ^ 2 := by have := sq_pos_of_ne_zero hr0; omega
      have hs_abs : (s.natAbs : ℤ) ≤ 3 * s ^ 2 := by
        have habs : (s.natAbs : ℤ) = s ∨ (s.natAbs : ℤ) = -s := by omega
        rcases habs with habs | habs <;> nlinarith
      have hD_abs : ((r ^ 2 + 3 * s ^ 2).natAbs : ℤ) = r ^ 2 + 3 * s ^ 2 :=
        Int.natAbs_of_nonneg (by nlinarith)
      exact Int.ofNat_lt.mp (by omega)
    rwa [hD_eq]
  have hlt_y : y₁.natAbs < (3 * y₁₀).natAbs :=
    natAbs_lt_of_cube_lt_bound (by omega : 27 * A₁ ≠ 0)
      (by rw [← hD]; linear_combination 27 * hA1_eq) hy1_lt_D
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt_y (hmin x₁ y₁ z₁ hap₁))

private lemma not_cubicAP3_case_ndiv3 {A B y₀ : ℤ}
    (hmin : ∀ a b c : ℤ, CubicAP3 a b c → y₀.natAbs ≤ b.natAbs)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hcop_AB : IsCoprime A B) (hodd_AB : (A + B) % 2 ≠ 0)
    (hAB_eq : A * (A ^ 2 + 3 * B ^ 2) = y₀ ^ 3) (h3A : ¬ 3 ∣ A) : False := by
  have h3B : 3 ∣ B := three_dvd_B_of_eq_cube h3A hAB_eq
  have hcop_fac : IsCoprime A (A ^ 2 + 3 * B ^ 2) := by
    have hB2 : IsCoprime A (B ^ 2) := by simpa [sq] using hcop_AB.mul_right hcop_AB
    have hcA3 : IsCoprime A (3 * B ^ 2) :=
      (isCoprime_of_not_three_dvd h3A).mul_right hB2
    obtain ⟨u1, v1, huv1⟩ := hcA3
    exact ⟨u1 - v1 * A, v1, by linear_combination huv1⟩
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := int_coprime_mul_eq_cube hcop_fac hAB_eq
  obtain ⟨r, s, hA_rep, hB_rep, hrs_cop, hrs_odd⟩ :=
    parameterization_sq_add_three_sq_eq_cube hcop_AB hodd_AB h3B h3A hD
  have hA_cube : r * (r - 3 * s) * (r + 3 * s) = C ^ 3 := hA_rep.symm.trans hC
  have hr0 : r ≠ 0 := fun hr => hA0 (by rw [hA_rep, hr]; ring)
  have hs0 : s ≠ 0 := fun hs => hB0 (by rw [hB_rep, hs]; ring)
  have h3r : ¬ 3 ∣ r :=
    fun ⟨kr, hkr⟩ => h3A ⟨kr * (r - 3 * s) * (r + 3 * s), by rw [hA_rep, hkr]; ring⟩
  have hcop_r_3s : IsCoprime r (3 * s) :=
    (isCoprime_of_not_three_dvd h3r).mul_right hrs_cop
  obtain ⟨ur, us, hurs⟩ := hcop_r_3s
  have hc_r_sub : IsCoprime r (r - 3 * s) := ⟨ur + us, -us, by linear_combination hurs⟩
  have hc_r_add : IsCoprime r (r + 3 * s) := ⟨ur - us, us, by linear_combination hurs⟩
  have hc_sub_add : IsCoprime (r - 3 * s) (r + 3 * s) := by
    obtain ⟨u2, v2, huv2⟩ := isCoprime_of_odd_int (by omega : (r - 3 * s) % 2 ≠ 0)
    exact ⟨u2 + v2 * (ur - us), v2 * (ur + us), by linear_combination huv2 + 2 * v2 * hurs⟩
  obtain ⟨⟨y₁, hy₁⟩, ⟨z₁, hz₁⟩, ⟨x₁, hx₁⟩⟩ :=
    int_coprime_three_factors_eq_cube hc_r_sub hc_r_add hc_sub_add hA_cube
  have hap₁ : CubicAP3 x₁ y₁ z₁ := by
    refine ⟨fun h => hr0 (by rw [hy₁, h]; rfl),
            fun h => hs0 (by
              have hcube : r + 3 * s = r - 3 * s := by rw [hx₁, hz₁, h]
              omega), ?_⟩
    linear_combination -hx₁ - hz₁ + 2 * hy₁
  have hD_eq : D = r ^ 2 + 3 * s ^ 2 := by
    apply int_cube_inj
    rw [← hD, hA_rep, hB_rep]; ring
  have hy1_lt_D : (y₁ ^ 3).natAbs < D.natAbs := by
    have : (y₁ ^ 3).natAbs < (r ^ 2 + 3 * s ^ 2).natAbs := by
      rw [← hy₁]
      have hs2 : 1 ≤ s ^ 2 := by have := sq_pos_of_ne_zero hs0; omega
      have hr_abs : (r.natAbs : ℤ) ≤ r ^ 2 + 1 := by
        have habs : (r.natAbs : ℤ) = r ∨ (r.natAbs : ℤ) = -r := by omega
        rcases habs with habs | habs <;> nlinarith
      have hD_abs : ((r ^ 2 + 3 * s ^ 2).natAbs : ℤ) = r ^ 2 + 3 * s ^ 2 :=
        Int.natAbs_of_nonneg (by nlinarith)
      exact Int.ofNat_lt.mp (by omega)
    rwa [hD_eq]
  have hlt_y : y₁.natAbs < y₀.natAbs :=
    natAbs_lt_of_cube_lt_bound hA0 (by rw [← hD]; exact hAB_eq) hy1_lt_D
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt_y (hmin x₁ y₁ z₁ hap₁))

private lemma not_cubicAP3_of_coprime {x₀ y₀ z₀ : ℤ}
    (hsol : CubicAP3 x₀ y₀ z₀)
    (hmin : ∀ a b c : ℤ, CubicAP3 a b c → y₀.natAbs ≤ b.natAbs)
    (hcop_xz : IsCoprime x₀ z₀) : False := by
  rcases hsol with ⟨hy₀, hxz₀, hap₀⟩
  have hx_odd : x₀ % 2 = 1 ∧ z₀ % 2 = 1 := by
    have hsum_even : (x₀ : ZMod 2) ^ 3 + (z₀ : ZMod 2) ^ 3 = 0 := by
      have h := congr_arg (Int.cast : ℤ → ZMod 2) hap₀
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
      rwa [show (2 : ZMod 2) = 0 from rfl, zero_mul] at h
    have hcube2 : ∀ t : ZMod 2, t ^ 3 = t := by intro t; revert t; decide
    rw [hcube2, hcube2] at hsum_even
    rcases Int.emod_two_eq_zero_or_one x₀ with hx0 | hx1
    · have hz0 : z₀ % 2 = 0 := by
        have hxZ : (x₀ : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd x₀ 2).mpr (Int.dvd_of_emod_eq_zero hx0)
        rw [hxZ, zero_add] at hsum_even
        exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z₀ 2).mp hsum_even)
      obtain ⟨kx, hkx⟩ := Int.dvd_of_emod_eq_zero hx0
      obtain ⟨kz, hkz⟩ := Int.dvd_of_emod_eq_zero hz0
      obtain ⟨ux, uz, huxz⟩ := hcop_xz
      have h21 : (2 : ℤ) ∣ 1 := ⟨ux * kx + uz * kz, by rw [← huxz, hkx, hkz]; ring⟩
      exfalso; norm_num at h21
    · refine ⟨hx1, ?_⟩
      rcases Int.emod_two_eq_zero_or_one z₀ with hz0 | hz1
      · exfalso
        have hzZ : (z₀ : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd z₀ 2).mpr (Int.dvd_of_emod_eq_zero hz0)
        rw [hzZ, add_zero] at hsum_even
        have hx2 := Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x₀ 2).mp hsum_even)
        omega
      · exact hz1
  generalize hA_def : (x₀ + z₀) / 2 = A
  generalize hB_def : (x₀ - z₀) / 2 = B
  have hxA : x₀ = A + B := by omega
  have hzA : z₀ = A - B := by omega
  have hB0 : B ≠ 0 := by omega
  have hAB_eq : A * (A ^ 2 + 3 * B ^ 2) = y₀ ^ 3 := by
    have h2 : 2 * (A * (A ^ 2 + 3 * B ^ 2)) = 2 * y₀ ^ 3 := by
      calc 2 * (A * (A ^ 2 + 3 * B ^ 2)) = (A + B) ^ 3 + (A - B) ^ 3 := by ring
        _ = x₀ ^ 3 + z₀ ^ 3 := by rw [← hxA, ← hzA]
        _ = 2 * y₀ ^ 3 := hap₀
    linarith
  have hA0 : A ≠ 0 := by
    rintro rfl; simp at hAB_eq; exact hy₀ (pow_eq_zero hAB_eq.symm)
  obtain ⟨ux, uz, huxz⟩ := hcop_xz
  have hcop_AB : IsCoprime A B :=
    ⟨ux + uz, ux - uz, by linear_combination huxz - (ux * hxA + uz * hzA)⟩
  have hodd_AB : (A + B) % 2 ≠ 0 := by rw [← hxA]; omega
  by_cases h3A : 3 ∣ A
  · exact not_cubicAP3_case_div3 hmin hA0 hB0 hcop_AB hodd_AB hAB_eq h3A
  · exact not_cubicAP3_case_ndiv3 hmin hA0 hB0 hcop_AB hodd_AB hAB_eq h3A

/-- **Euler's Cubic 3-AP Theorem (1770)**: no three integers `x, y, z` with `y ≠ 0` and `x ≠ z`
satisfy `x ^ 3 + z ^ 3 = 2 * y ^ 3`. -/
theorem euler_no_nontrivial_three_ap_cubes (x y z : ℤ) (hy : y ≠ 0) (hxz : x ≠ z) :
    x ^ 3 + z ^ 3 ≠ 2 * y ^ 3 := by
  intro hap
  classical
  let S : Set ℕ := { n | ∃ t : ℤ × ℤ × ℤ, CubicAP3 t.1 t.2.1 t.2.2 ∧ n = t.2.1.natAbs }
  have hS : S.Nonempty := ⟨y.natAbs, ⟨(x, y, z), ⟨hy, hxz, hap⟩, rfl⟩⟩
  obtain ⟨t₀, hsol₀, hmin_eq⟩ := Nat.find_spec hS
  rcases t₀ with ⟨x₀, y₀, z₀⟩
  dsimp only at hsol₀ hmin_eq
  have hmin : ∀ a b c : ℤ, CubicAP3 a b c → y₀.natAbs ≤ b.natAbs := by
    intro a b c habc
    rw [← hmin_eq]
    exact Nat.find_min' hS ⟨(a, b, c), habc, rfl⟩
  rcases hsol₀ with ⟨hy₀, hxz₀, hap₀⟩
  have hgcd1 : Int.gcd x₀ z₀ = 1 := by
    by_contra hne1
    have hne0 : Int.gcd x₀ z₀ ≠ 0 := by
      intro h0
      have hx0 : x₀ = 0 := (Int.gcd_eq_zero_iff.mp h0).1
      have hz0 : z₀ = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      exact hxz₀ (hx0.trans hz0.symm)
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpx : (p : ℤ) ∣ x₀ := dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (@Int.gcd_dvd_left x₀ z₀)
    have hpz : (p : ℤ) ∣ z₀ := dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (@Int.gcd_dvd_right x₀ z₀)
    obtain ⟨x₁, rfl⟩ := hpx
    obtain ⟨z₁, rfl⟩ := hpz
    have hpy : (p : ℤ) ∣ y₀ := by
      have hp_nat : p ∣ 2 * y₀.natAbs ^ 3 := by
        have hdivZ : (p : ℤ) ^ 3 ∣ 2 * y₀ ^ 3 := ⟨x₁ ^ 3 + z₁ ^ 3, by linear_combination -hap₀⟩
        have hdiv1 : (p : ℤ) ∣ 2 * y₀ ^ 3 := dvd_trans ⟨(p : ℤ) ^ 2, by ring⟩ hdivZ
        have habs := Int.natAbs_dvd_natAbs.mpr hdiv1
        simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
      rcases hp.dvd_mul.mp hp_nat with hp2 | hpy3
      · have hp_eq2 : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hp2) hp.two_le
        subst hp_eq2
        have hdiv2 : (2 : ℤ) ∣ y₀ ^ 3 := by
          refine ⟨2 * (x₁ ^ 3 + z₁ ^ 3), ?_⟩
          have hexp8 : ((2 : ℕ) : ℤ) * x₁ = 2 * x₁ ∧ ((2 : ℕ) : ℤ) * z₁ = 2 * z₁ := ⟨rfl, rfl⟩
          rw [hexp8.1, hexp8.2] at hap₀
          linarith [show (2 * x₁) ^ 3 + (2 * z₁) ^ 3 = 8 * (x₁ ^ 3 + z₁ ^ 3) by ring]
        have habs2 : 2 ∣ y₀.natAbs ^ 3 :=
          by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdiv2
        exact Int.natCast_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow habs2)
      · exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hpy3)
    obtain ⟨y₁, rfl⟩ := hpy
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hap₁ : CubicAP3 x₁ y₁ z₁ := by
      refine ⟨fun h => hy₀ (by simp [h]), fun h => hxz₀ (by simp [h]), ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 3 hp0)
      linear_combination hap₀
    have hle := hmin x₁ y₁ z₁ hap₁
    rw [Int.natAbs_mul, Int.natAbs_ofNat] at hle
    have hpos1 : 0 < y₁.natAbs := Int.natAbs_pos.mpr hap₁.1
    have hgt : y₁.natAbs < p * y₁.natAbs := lt_mul_of_one_lt_left hpos1 hp.one_lt
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hgt hle)
  have hcop_xz : IsCoprime x₀ z₀ :=
    ⟨Int.gcdA x₀ z₀, Int.gcdB x₀ z₀, by
      have hbez := Int.gcd_eq_gcd_ab x₀ z₀
      rw [hgcd1] at hbez
      linear_combination -hbez⟩
  exact not_cubicAP3_of_coprime ⟨hy₀, hxz₀, hap₀⟩ hmin hcop_xz

/-- Equality form of Euler's cubic 3-AP theorem (`c ≠ 0`): `x³ + z³ = 2 c³ → x = z`. -/
theorem euler_cubic_three_ap_eq {x z c : ℤ} (hc : c ≠ 0) (hap : x ^ 3 + z ^ 3 = 2 * c ^ 3) :
    x = z := by
  by_contra hne
  exact euler_no_nontrivial_three_ap_cubes x c z hc hne hap

/-- Complete classification of integer solutions to `x³ + z³ = 2 y³`. -/
theorem three_ap_cubes_iff (x y z : ℤ) :
    x ^ 3 + z ^ 3 = 2 * y ^ 3 ↔ (x = y ∧ z = y) ∨ (y = 0 ∧ x = -z) := by
  constructor
  · intro hap
    by_cases hy : y = 0
    · right
      refine ⟨hy, ?_⟩
      have hxz3 : x ^ 3 = (-z) ^ 3 := by rw [hy] at hap; linear_combination hap
      exact int_cube_inj hxz3
    · left
      have hxz : x = z := euler_cubic_three_ap_eq hy hap
      subst hxz
      have hxy : x = y := int_cube_inj (by linarith)
      exact ⟨hxy, hxy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- Among positive integers `0 < x, y, z`, `x³ + z³ = 2 y³` holds iff `x = y = z`. -/
theorem three_ap_pos_cubes_iff {x y z : ℤ} (_hx : 0 < x) (hy : 0 < y) (_hz : 0 < z) :
    x ^ 3 + z ^ 3 = 2 * y ^ 3 ↔ x = y ∧ z = y := by
  rw [three_ap_cubes_iff]
  constructor
  · rintro (h | ⟨hy0, _⟩)
    · exact h
    · omega
  · intro h; exact Or.inl h

end MagicSquared.Descent.EulerCubicThreeAP

export MagicSquared.Descent.EulerCubicThreeAP
  (euler_no_nontrivial_three_ap_cubes euler_cubic_three_ap_eq
   three_ap_cubes_iff three_ap_pos_cubes_iff)
