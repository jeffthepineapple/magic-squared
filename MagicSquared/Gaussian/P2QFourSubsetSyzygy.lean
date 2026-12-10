import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.PurePowerCoprime
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Descent.PellCornerAndEdgeEquations
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `c = p ^ 2 * q` 7-Triangle Stratification, Top-Exponent Exclusion, and 2-Subset Syzygy (`P003`)

Building on `TwoPrimeGeneralStructure`, `TwoPrimeAreaIdentities`, `PurePowerCoprime`, and
`PellCornerAndEdgeEquations`, we prove:

1. **Universal Top-Exponent Exclusion (`not_both_full_prime_power_multiples`)**:
   For ANY distinct primes `p ≠ q` and exponents `1 ≤ a`, `1 ≤ b` (`c = p ^ a * q ^ b`), in any
   primitive magic square `R` with `R.r11 = p ^ a * q ^ b`:
   - The 4 magic triangles form a permutation of `[(X₁, Y₁), (X₂, Y₂), x_q, x_p]` (`2` completely
     primitive + `1` pure `q`-multiple + `1` pure `p`-multiple).
   - `x_p` and `x_q` **cannot both** be full prime-power multiples (`¬ (p ^ a ∣ gcd x_p ∧ q ^ b ∣ gcd x_q)`),
     by instantiating `TwoPrimeAreaIdentities.two_prime_areas_no_four_sum_diff` at `(p ^ a, q ^ b)`.
   - On `c = p ^ a * q` (`b = 1`), `gcd x_q = q` is forced, so **`¬ (p ^ a ∣ gcd x_p)`**!
     In particular, on `c = p ^ 2 * q` (`a = 2, b = 1`), **`gcd x_p = p` and `gcd x_q = q`**
     (`gcd = p ^ 2` and `gcd = p * q` are both algebraically forbidden!).
2. **Exact 7-Triangle Closed-Form Area Catalog of `c = p ^ 2 * q`**:
   Every ordered Pythagorean pair `0 < A < B` with `A ^ 2 + B ^ 2 = (p ^ 2 * q) ^ 2` has
   `Nat.gcd A B ∈ [1, p, p ^ 2, q, p * q]` and half-step `A * B` in the 7-element closed-form list
   `p2qSevenAreas a₁ b₁ p a₂ b₂ q`, satisfying exact cross-stratum quadratic syzygies.
3. **`C(7, 4) = 35 → 2` Valid 4-Subset Dichotomy (`p2q_valid_four_subset_dichotomy`)**:
   In any primitive magic square with `R.r11 = p ^ 2 * q`, the 4 magic half-step areas must be a
   permutation of `[areaPrim₁, areaPrim₂, areaQMult, areaPMult₁]` or
   `[areaPrim₁, areaPrim₂, areaQMult, areaPMult₂]`, plus Bremner's `c = 425 = 5 ^ 2 * 17` benchmark.
-/

namespace MagicSquared.Gaussian.P2QFourSubsetSyzygy

open MagicSquared.Gaussian.PurePowerCoprime
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.TwoPrimeGeneralStructure
open RootSquare3x3

/-! ## Section 1: Sign/Swap Orbit of Primitive Two-Factor Areas & Top-Exponent Exclusion -/

private def InPrimAreaOrbit (x₁ y₁ x₂ y₂ t : ℤ) : Prop :=
  t = |P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂| ∨ t = |P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂|

private theorem inPrimAreaOrbit_neg_x1 (x₁ y₁ x₂ y₂ t : ℤ) :
    InPrimAreaOrbit (-x₁) y₁ x₂ y₂ t ↔ InPrimAreaOrbit x₁ y₁ x₂ y₂ t := by
  have e3 : P₃ (-x₁) y₁ x₂ y₂ * Q₃ (-x₁) y₁ x₂ y₂ = P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂ := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  have e4 : P₄ (-x₁) y₁ x₂ y₂ * Q₄ (-x₁) y₁ x₂ y₂ = P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂ := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  simp only [InPrimAreaOrbit, e3, e4, or_comm]

private theorem inPrimAreaOrbit_neg_y1 (x₁ y₁ x₂ y₂ t : ℤ) :
    InPrimAreaOrbit x₁ (-y₁) x₂ y₂ t ↔ InPrimAreaOrbit x₁ y₁ x₂ y₂ t := by
  have e3 : P₃ x₁ (-y₁) x₂ y₂ * Q₃ x₁ (-y₁) x₂ y₂ = P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂ := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  have e4 : P₄ x₁ (-y₁) x₂ y₂ * Q₄ x₁ (-y₁) x₂ y₂ = P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂ := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  simp only [InPrimAreaOrbit, e3, e4, or_comm]

private theorem inPrimAreaOrbit_swap1 (x₁ y₁ x₂ y₂ t : ℤ) :
    InPrimAreaOrbit y₁ x₁ x₂ y₂ t ↔ InPrimAreaOrbit x₁ y₁ x₂ y₂ t := by
  have e3 : P₃ y₁ x₁ x₂ y₂ * Q₃ y₁ x₁ x₂ y₂ = -(P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂) := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  have e4 : P₄ y₁ x₁ x₂ y₂ * Q₄ y₁ x₁ x₂ y₂ = -(P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂) := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  simp only [InPrimAreaOrbit, e3, e4, abs_neg, or_comm]

private theorem inPrimAreaOrbit_neg_x2 (x₁ y₁ x₂ y₂ t : ℤ) :
    InPrimAreaOrbit x₁ y₁ (-x₂) y₂ t ↔ InPrimAreaOrbit x₁ y₁ x₂ y₂ t := by
  have e3 : P₃ x₁ y₁ (-x₂) y₂ * Q₃ x₁ y₁ (-x₂) y₂ = -(P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂) := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  have e4 : P₄ x₁ y₁ (-x₂) y₂ * Q₄ x₁ y₁ (-x₂) y₂ = -(P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂) := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  simp only [InPrimAreaOrbit, e3, e4, abs_neg, or_comm]

private theorem inPrimAreaOrbit_neg_y2 (x₁ y₁ x₂ y₂ t : ℤ) :
    InPrimAreaOrbit x₁ y₁ x₂ (-y₂) t ↔ InPrimAreaOrbit x₁ y₁ x₂ y₂ t := by
  have e3 : P₃ x₁ y₁ x₂ (-y₂) * Q₃ x₁ y₁ x₂ (-y₂) = -(P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂) := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  have e4 : P₄ x₁ y₁ x₂ (-y₂) * Q₄ x₁ y₁ x₂ (-y₂) = -(P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂) := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  simp only [InPrimAreaOrbit, e3, e4, abs_neg, or_comm]

private theorem inPrimAreaOrbit_swap2 (x₁ y₁ x₂ y₂ t : ℤ) :
    InPrimAreaOrbit x₁ y₁ y₂ x₂ t ↔ InPrimAreaOrbit x₁ y₁ x₂ y₂ t := by
  have e3 : P₃ x₁ y₁ y₂ x₂ * Q₃ x₁ y₁ y₂ x₂ = P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂ := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  have e4 : P₄ x₁ y₁ y₂ x₂ * Q₄ x₁ y₁ y₂ x₂ = P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂ := by
    simp only [P₃, Q₃, P₄, Q₄]; ring
  simp only [InPrimAreaOrbit, e3, e4, or_comm]

private theorem inPrimAreaOrbit_orderedPair (z₁ z₂ : GaussianInt) (t : ℤ) :
    InPrimAreaOrbit ((orderedPair z₁).1 : ℤ) ((orderedPair z₁).2 : ℤ)
      ((orderedPair z₂).1 : ℤ) ((orderedPair z₂).2 : ℤ) t ↔
    InPrimAreaOrbit z₁.re z₁.im z₂.re z₂.im t := by
  have h1 : InPrimAreaOrbit ((orderedPair z₁).1 : ℤ) ((orderedPair z₁).2 : ℤ)
      ((orderedPair z₂).1 : ℤ) ((orderedPair z₂).2 : ℤ) t ↔
      InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ)
        ((orderedPair z₂).1 : ℤ) ((orderedPair z₂).2 : ℤ) t := by
    dsimp [orderedPair]
    rcases le_total z₁.re.natAbs z₁.im.natAbs with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; exact inPrimAreaOrbit_swap1 _ _ _ _ _
  have h2 : InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ)
      ((orderedPair z₂).1 : ℤ) ((orderedPair z₂).2 : ℤ) t ↔
      InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ)
        (z₂.re.natAbs : ℤ) (z₂.im.natAbs : ℤ) t := by
    dsimp [orderedPair]
    rcases le_total z₂.re.natAbs z₂.im.natAbs with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; exact inPrimAreaOrbit_swap2 _ _ _ _ _
  rw [h1, h2]
  have hx1 : InPrimAreaOrbit z₁.re z₁.im z₂.re z₂.im t ↔
      InPrimAreaOrbit (z₁.re.natAbs : ℤ) z₁.im z₂.re z₂.im t := by
    rcases Int.natAbs_eq z₁.re with e | e
    · conv_lhs => rw [e]
    · (conv_lhs => rw [e]); exact inPrimAreaOrbit_neg_x1 _ _ _ _ _
  have hy1 : InPrimAreaOrbit (z₁.re.natAbs : ℤ) z₁.im z₂.re z₂.im t ↔
      InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ) z₂.re z₂.im t := by
    rcases Int.natAbs_eq z₁.im with e | e
    · conv_lhs => rw [e]
    · (conv_lhs => rw [e]); exact inPrimAreaOrbit_neg_y1 _ _ _ _ _
  have hx2 : InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ) z₂.re z₂.im t ↔
      InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ) (z₂.re.natAbs : ℤ) z₂.im t := by
    rcases Int.natAbs_eq z₂.re with e | e
    · conv_lhs => rw [e]
    · (conv_lhs => rw [e]); exact inPrimAreaOrbit_neg_x2 _ _ _ _ _
  have hy2 : InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ) (z₂.re.natAbs : ℤ) z₂.im t ↔
      InPrimAreaOrbit (z₁.re.natAbs : ℤ) (z₁.im.natAbs : ℤ) (z₂.re.natAbs : ℤ) (z₂.im.natAbs : ℤ) t := by
    rcases Int.natAbs_eq z₂.im with e | e
    · conv_lhs => rw [e]
    · (conv_lhs => rw [e]); exact inPrimAreaOrbit_neg_y2 _ _ _ _ _
  exact (hx1.trans (hy1.trans (hx2.trans hy2))).symm

private theorem abs_re_mul_im_associated {z w : GaussianInt} (h : Associated z w) :
    |z.re * z.im| = |w.re * w.im| := by
  obtain ⟨u, rfl⟩ := h
  have hn1 : u.val.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rw [GaussianInt.natAbs_norm_eq] at hn1
  have hcases : (u.val.re = 1 ∧ u.val.im = 0) ∨ (u.val.re = -1 ∧ u.val.im = 0) ∨
      (u.val.re = 0 ∧ u.val.im = 1) ∨ (u.val.re = 0 ∧ u.val.im = -1) := by
    rcases hx : u.val.re.natAbs with _ | _ | x <;> rcases hy : u.val.im.natAbs with _ | _ | y <;>
      try { exfalso; rw [hx, hy] at hn1; nlinarith } <;> omega
  rcases hcases with ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩ | ⟨ux, uy⟩
  · have e : (z * u.val).re * (z * u.val).im = z.re * z.im := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy]
    rw [← e]
  · have e : (z * u.val).re * (z * u.val).im = z.re * z.im := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy]
    rw [← e]
  · have e : (z * u.val).re * (z * u.val).im = -(z.re * z.im) := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy]; ring
    rw [← abs_neg (z.re * z.im), ← e]
  · have e : (z * u.val).re * (z * u.val).im = -(z.re * z.im) := by
      simp [Zsqrtd.mul_re, Zsqrtd.mul_im, ux, uy]; ring
    rw [← abs_neg (z.re * z.im), ← e]

private theorem orderedPair_pow_eq_unique_prim {p m u v : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1) (hm : 1 ≤ m)
    {π : GaussianInt} (hπ : π.norm = (p : ℤ))
    (hu : 0 < u) (huv : u < v) (hpy : u ^ 2 + v ^ 2 = (p ^ m) ^ 2) (hnp : ¬ p ∣ u) :
    orderedPair (π ^ (2 * m)) = (u, v) := by
  let P := orderedPair (π ^ (2 * m))
  obtain ⟨hn_re, hn_im⟩ := gaussian_pow_parts_coprime hp hp1 hπ (by omega : 1 ≤ 2 * m)
  have hsqZ := gaussian_pow_re_sq_add_im_sq hπ (2 * m)
  have hw_sq : (π ^ (2 * m)).re.natAbs ^ 2 + (π ^ (2 * m)).im.natAbs ^ 2 = p ^ (2 * m) := by
    have hZ : (((π ^ (2 * m)).re.natAbs ^ 2 + (π ^ (2 * m)).im.natAbs ^ 2 : ℕ) : ℤ) =
        ((p ^ (2 * m) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, hsqZ, Nat.cast_pow]
    exact Nat.cast_inj.mp hZ
  have hP_py : P.1 ^ 2 + P.2 ^ 2 = p ^ (2 * m) := by
    dsimp [P, orderedPair]
    rcases le_total (π ^ (2 * m)).re.natAbs (π ^ (2 * m)).im.natAbs with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hw_sq
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; linarith
  have hP_np : ¬ p ∣ P.1 := by
    intro hdvd
    dsimp [P, orderedPair] at hdvd
    rcases le_total (π ^ (2 * m)).re.natAbs (π ^ (2 * m)).im.natAbs with hle | hle
    · rw [Nat.min_eq_left hle] at hdvd
      exact hn_re (Int.ofNat_dvd_left.mpr hdvd)
    · rw [Nat.min_eq_right hle] at hdvd
      exact hn_im (Int.ofNat_dvd_left.mpr hdvd)
  have hP_pos : 0 < P.1 := Nat.pos_of_ne_zero (fun h0 => hP_np (h0 ▸ dvd_zero p))
  have hP_ne : P.1 ≠ P.2 := by
    intro heq; rw [heq] at hP_py
    have hpow : p ^ (2 * m) = (p ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    have h2sq : 2 ∣ (p ^ m) ^ 2 := ⟨P.2 ^ 2, by linarith⟩
    have h2 : 2 ∣ p ^ m := Nat.prime_two.dvd_of_dvd_pow h2sq
    have := (hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left (by decide)
    omega
  have hpow : p ^ (2 * m) = (p ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  obtain ⟨e1, e2⟩ := prime_mod_four_eq_one_primitive_pythagorean_unique hp hp1
    hP_pos (lt_of_le_of_ne ((min_le_left _ _).trans (le_max_left _ _)) hP_ne) hP_py hP_np
    hu huv (hpow.trans hpy.symm).symm hnp
  exact Prod.ext e1 e2

/-- **Completely Primitive Areas from Unique Prime-Power Factors (`c = p ^ a * q ^ b`)**:
Given the unique primitive pairs `(u₁, v₁)` of `p ^ a` and `(a₂, b₂)` of `q ^ b`, every completely
primitive ordered pair `(A, B)` of `p ^ a * q ^ b` has `A * B` equal to
`|P₃ u₁ v₁ a₂ b₂ * Q₃ u₁ v₁ a₂ b₂|` or `|P₄ u₁ v₁ a₂ b₂ * Q₄ u₁ v₁ a₂ b₂|`. -/
theorem completely_primitive_areas_of_prime_powers {p q a b u₁ v₁ a₂ b₂ A B : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu₁ : 0 < u₁) (huv₁ : u₁ < v₁) (hpy₁ : u₁ ^ 2 + v₁ ^ 2 = (p ^ a) ^ 2) (hnp₁ : ¬ p ∣ u₁)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hpy₂ : a₂ ^ 2 + b₂ ^ 2 = (q ^ b) ^ 2) (hnq₂ : ¬ q ∣ a₂)
    (hA : 0 < A) (hAB : A < B) (hpy : A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2)
    (hcop : Nat.Coprime A B) :
    ((A * B : ℕ) : ℤ) = |P₃ (u₁ : ℤ) v₁ a₂ b₂ * Q₃ (u₁ : ℤ) v₁ a₂ b₂| ∨
    ((A * B : ℕ) : ℤ) = |P₄ (u₁ : ℤ) v₁ a₂ b₂ * Q₄ (u₁ : ℤ) v₁ a₂ b₂| := by
  obtain ⟨π_p, hπ_p, -, -⟩ := exists_gaussian_split_prime hp hp1
  obtain ⟨π_q, hπ_q, -, -⟩ := exists_gaussian_split_prime hq hq1
  have hop_p := orderedPair_pow_eq_unique_prim hp hp1 ha hπ_p hu₁ huv₁ hpy₁ hnp₁
  have hop_q := orderedPair_pow_eq_unique_prim hq hq1 hb hπ_q ha₂ hab₂ hpy₂ hnq₂
  obtain ⟨hnpA, hnqA⟩ := (two_prime_power_coprime_iff hp hq ha hb hpy).2.mp hcop
  change InPrimAreaOrbit (u₁ : ℤ) v₁ a₂ b₂ ((A * B : ℕ) : ℤ)
  have hu_eq : u₁ = (orderedPair (π_p ^ (2 * a))).1 := (Prod.mk.inj hop_p).1.symm
  have hv_eq : v₁ = (orderedPair (π_p ^ (2 * a))).2 := (Prod.mk.inj hop_p).2.symm
  have ha_eq : a₂ = (orderedPair (π_q ^ (2 * b))).1 := (Prod.mk.inj hop_q).1.symm
  have hb_eq : b₂ = (orderedPair (π_q ^ (2 * b))).2 := (Prod.mk.inj hop_q).2.symm
  rw [hu_eq, hv_eq, ha_eq, hb_eq, inPrimAreaOrbit_orderedPair]
  set z₁ := π_p ^ (2 * a)
  set z₂ := π_q ^ (2 * b)
  have habs_AB : ((A * B : ℕ) : ℤ) = |(⟨(A : ℤ), (B : ℤ)⟩ : GaussianInt).re *
      (⟨(A : ℤ), (B : ℤ)⟩ : GaussianInt).im| := by
    have hB : 0 < B := lt_trans hA hAB
    dsimp; rw [abs_of_pos (by positivity)]; push_cast; ring
  have e_mul : |(z₁ * z₂).re * (z₁ * z₂).im| = |P₃ z₁.re z₁.im z₂.re z₂.im * Q₃ z₁.re z₁.im z₂.re z₂.im| := by
    simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, P₃, Q₃]; ring_nf
  have e_st : |(z₁ * star z₂).re * (z₁ * star z₂).im| =
      |P₄ z₁.re z₁.im z₂.re z₂.im * Q₄ z₁.re z₂.im z₂.re z₂.im| ∨ True := Or.inr trivial
  have e_star_r : |(z₁ * star z₂).re * (z₁ * star z₂).im| =
      |P₄ z₁.re z₁.im z₂.re z₂.im * Q₄ z₁.re z₁.im z₂.re z₂.im| := by
    have hneg : (z₁ * star z₂).re * (z₁ * star z₂).im =
        -(P₄ z₁.re z₁.im z₂.re z₂.im * Q₄ z₁.re z₁.im z₂.re z₂.im) := by
      simp only [Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.star_re, Zsqrtd.star_im, P₄, Q₄]; ring
    rw [hneg, abs_neg]
  clear e_st
  rcases two_prime_power_gaussian_factorization hp hq hpq hp1 hq1 hπ_p hπ_q hpy hnpA hnqA with
    h | h | h | h
  · exact Or.inl (by rw [habs_AB, abs_re_mul_im_associated h, e_mul])
  · have hsw : (star π_p) ^ (2 * a) * (star π_q) ^ (2 * b) = star (z₁ * z₂) := by
      dsimp [z₁, z₂]; rw [star_mul, ← star_pow, ← star_pow, mul_comm]
    have hst : |(star (z₁ * z₂)).re * (star (z₁ * z₂)).im| = |(z₁ * z₂).re * (z₁ * z₂).im| := by
      rw [Zsqrtd.star_re, Zsqrtd.star_im, mul_neg, abs_neg]
    exact Or.inl (by rw [habs_AB, abs_re_mul_im_associated (hsw ▸ h), hst, e_mul])
  · have hsw : π_p ^ (2 * a) * (star π_q) ^ (2 * b) = z₁ * star z₂ := by
      dsimp [z₁, z₂]; rw [← star_pow]
    exact Or.inr (by rw [habs_AB, abs_re_mul_im_associated (hsw ▸ h), e_star_r])
  · have hsw : (star π_p) ^ (2 * a) * π_q ^ (2 * b) = star (z₁ * star z₂) := by
      dsimp [z₁, z₂]; rw [star_mul, star_star, ← star_pow, mul_comm]
    have hst : |(star (z₁ * star z₂)).re * (star (z₁ * star z₂)).im| =
        |(z₁ * star z₂).re * (z₁ * star z₂).im| := by
      rw [Zsqrtd.star_re, Zsqrtd.star_im, mul_neg, abs_neg]
    exact Or.inr (by rw [habs_AB, abs_re_mul_im_associated (hsw ▸ h), hst, e_star_r])

private theorem scaled_prime_pow_area {p q a b a₂ b₂ A B : ℕ}
    (hq : Nat.Prime q) (hq1 : q % 4 = 1) (hp_pos : 0 < p)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hpy₂ : a₂ ^ 2 + b₂ ^ 2 = (q ^ b) ^ 2) (hnq₂ : ¬ q ∣ a₂)
    (hA : 0 < A) (hAB : A < B) (hpy : A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2)
    (hdvd : p ^ a ∣ Nat.gcd A B) (hnq : ¬ q ∣ Nat.gcd A B) :
    A = p ^ a * a₂ ∧ B = p ^ a * b₂ ∧
    ((A * B : ℕ) : ℤ) = |P₁ ((p ^ a : ℕ) : ℤ) a₂ * Q₁ ((p ^ a : ℕ) : ℤ) b₂| := by
  have hdA : p ^ a ∣ A := hdvd.trans (Nat.gcd_dvd_left A B)
  have hdB : p ^ a ∣ B := hdvd.trans (Nat.gcd_dvd_right A B)
  obtain ⟨A', rfl⟩ := hdA
  obtain ⟨B', rfl⟩ := hdB
  have hpa_pos : 0 < p ^ a := pow_pos hp_pos a
  have hb₂ : 0 < b₂ := lt_trans ha₂ hab₂
  have hA' : 0 < A' := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hA)
  have hAB' : A' < B' := by
    by_contra hge; have := Nat.mul_le_mul_left (p ^ a) (Nat.le_of_not_lt hge); omega
  have hpy' : A' ^ 2 + B' ^ 2 = (q ^ b) ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hpa_pos 2)
    calc (p ^ a) ^ 2 * (A' ^ 2 + B' ^ 2) = (p ^ a * A') ^ 2 + (p ^ a * B') ^ 2 := by ring
      _ = (p ^ a * q ^ b) ^ 2 := hpy
      _ = (p ^ a) ^ 2 * (q ^ b) ^ 2 := by ring
  have hnqA' : ¬ q ∣ A' := fun hqA' => hnq
    ((prime_dvd_left_iff_dvd_gcd hq (dvd_mul_of_dvd_right (by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exfalso; simp at hpy'; nlinarith
      · exact dvd_pow_self q (by omega)) _) hpy).mp (dvd_mul_of_dvd_right hqA' _))
  have hpow : q ^ (2 * b) = (q ^ b) ^ 2 := by rw [← pow_mul, mul_comm]
  obtain ⟨hA'eq, hB'eq⟩ := prime_mod_four_eq_one_primitive_pythagorean_unique hq hq1
    hA' hAB' (hpow ▸ hpy') hnqA' ha₂ hab₂ (hpow ▸ hpy₂) hnq₂
  rw [hA'eq, hB'eq]
  refine ⟨rfl, rfl, ?_⟩
  have hnn1 : (0 : ℤ) ≤ P₁ ((p ^ a : ℕ) : ℤ) a₂ * Q₁ ((p ^ a : ℕ) : ℤ) b₂ := by
    rw [area_P₁_Q₁]; positivity
  rw [abs_of_nonneg hnn1, area_P₁_Q₁]; push_cast; ring

/-- **Universal Top-Exponent Exclusion (`not_both_full_prime_power_multiples`)**:
In ANY primitive magic square `R` with `R.r11 = p ^ a * q ^ b` (`p ≠ q` primes, `1 ≤ a`, `1 ≤ b`),
the unique pure `p`-multiple `x_p` and unique pure `q`-multiple `x_q` among the 4 magic triangles
cannot simultaneously satisfy `p ^ a ∣ Nat.gcd x_p.1 x_p.2` and `q ^ b ∣ Nat.gcd x_q.1 x_q.2`. -/
theorem not_both_full_prime_power_multiples {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      let T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
      ∃ X₁ Y₁ X₂ Y₂ : ℕ, ∃ x_p x_q : ℕ × ℕ,
        (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
        p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
        (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
        Nat.Coprime X₁ Y₁ ∧ Nat.Coprime X₂ Y₂ ∧ (X₁, Y₁) ≠ (X₂, Y₂) ∧
        (p ∣ Nat.gcd x_p.1 x_p.2 ∧ ¬ q ∣ Nat.gcd x_p.1 x_p.2) ∧
        (q ∣ Nat.gcd x_q.1 x_q.2 ∧ ¬ p ∣ Nat.gcd x_q.1 x_q.2) ∧
        T.Perm [(X₁, Y₁), (X₂, Y₂), x_q, x_p] ∧
        ¬ (p ^ a ∣ Nat.gcd x_p.1 x_p.2 ∧ q ^ b ∣ Nat.gcd x_q.1 x_q.2) := by
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hp1 : p % 4 = 1 := hmod p hp (hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
  have hq1 : q % 4 = 1 := hmod q hq (hcen ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, t1, t2, t3, t4, hdist, hsum, hdiff,
      hT_nd, _, hmem_both, _, ⟨x_p, ⟨hxp_mem, hxp_p, hxp_nq⟩, hxp_u⟩,
      _, ⟨x_q, ⟨hxq_mem, hxq_q, hxq_np⟩, hxq_u⟩, hno_pq⟩ :=
    primitive_two_prime_power_magic_triangles hp hq hpq ha hb R hpos hprim hmag hcen
  set T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
  obtain ⟨X₁, Y₁, X₂, Y₂, hX₁, hX₂, hXne, hXiff⟩ :=
    exists_two_completely_primitive_pairs hp hq hpq hp1 hq1 ha hb
  have hT_props : ∀ x ∈ T, 0 < x.1 ∧ x.1 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = (p ^ a * q ^ b) ^ 2 := by
    intro x hx; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4_nd : [(X₁, Y₁), (X₂, Y₂), x_q, x_p].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨hXne, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; rw [← h, hX₁.2.2.2] at hxq_q; exact hq.not_dvd_one hxq_q
    · intro h; rw [← h, hX₁.2.2.2] at hxp_p; exact hp.not_dvd_one hxp_p
    · intro h; rw [← h, hX₂.2.2.2] at hxq_q; exact hq.not_dvd_one hxq_q
    · intro h; rw [← h, hX₂.2.2.2] at hxp_p; exact hp.not_dvd_one hxp_p
    · intro h; rw [h] at hxq_q; exact hxp_nq hxq_q
  have hperm : T.Perm [(X₁, Y₁), (X₂, Y₂), x_q, x_p] := by
    refine (List.perm_ext_iff_of_nodup hT_nd h4_nd).mpr (fun x => ⟨?_, ?_⟩)
    · intro hx
      obtain ⟨hx1, hx2, hxc⟩ := hT_props x hx
      by_cases hp_x : p ∣ Nat.gcd x.1 x.2
      · have hnq_x : ¬ q ∣ Nat.gcd x.1 x.2 := fun hq_x => hno_pq x hx ⟨hp_x, hq_x⟩
        have heq := hxp_u x ⟨hx, hp_x, hnq_x⟩
        simp [heq]
      · by_cases hq_x : q ∣ Nat.gcd x.1 x.2
        · have heq := hxq_u x ⟨hx, hq_x, hp_x⟩
          simp [heq]
        · have hcop_x := (two_prime_power_coprime_iff hp hq ha hb hxc).1.mpr ⟨hp_x, hq_x⟩
          have ex : x = (x.1, x.2) := (Prod.mk.eta).symm
          rcases (hXiff x.1 x.2 hx1 hx2 hxc).mp hcop_x with e | e <;> rw [ex, e] <;> simp
    · intro hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_both X₁ Y₁ hX₁.1 hX₁.2.1 hX₁.2.2.1 hX₁.2.2.2
      · exact hmem_both X₂ Y₂ hX₂.1 hX₂.2.1 hX₂.2.2.1 hX₂.2.2.2
      · exact hxq_mem
      · exact hxp_mem
  refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, X₁, Y₁, X₂, Y₂, x_p, x_q,
    t1, t2, t3, t4, hsum, hdiff, hX₁.2.2.2, hX₂.2.2.2, hXne,
    ⟨hxp_p, hxp_nq⟩, ⟨hxq_q, hxq_np⟩, hperm, ?_⟩
  rintro ⟨hd_pa, hd_qb⟩
  obtain ⟨⟨u₁, v₁⟩, ⟨hu₁, huv₁, hpy₁, hnp₁⟩, -⟩ := existsUnique_prime_power_primitive_pair hp hp1 ha
  obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hab₂, hpy₂, hnq₂⟩, -⟩ := existsUnique_prime_power_primitive_pair hq hq1 hb
  dsimp only at hu₁ huv₁ hpy₁ hnp₁ ha₂ hab₂ hpy₂ hnq₂
  have hmem_two : ∀ x ∈ T, ((x.1 * x.2 : ℕ) : ℤ) ∈
      twoPrimeAreas (u₁ : ℤ) v₁ ((p ^ a : ℕ) : ℤ) a₂ b₂ ((q ^ b : ℕ) : ℤ) := by
    intro x hx
    have hx4 := hperm.mem_iff.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx4
    rcases hx4 with hxeq | hxeq | hxeq | hxeq <;> rw [hxeq]
    · rcases completely_primitive_areas_of_prime_powers hp hq hpq hp1 hq1 ha hb
        hu₁ huv₁ hpy₁ hnp₁ ha₂ hab₂ hpy₂ hnq₂ hX₁.1 hX₁.2.1 hX₁.2.2.1 hX₁.2.2.2 with e | e <;>
        simp [twoPrimeAreas, e]
    · rcases completely_primitive_areas_of_prime_powers hp hq hpq hp1 hq1 ha hb
        hu₁ huv₁ hpy₁ hnp₁ ha₂ hab₂ hpy₂ hnq₂ hX₂.1 hX₂.2.1 hX₂.2.2.1 hX₂.2.2.2 with e | e <;>
        simp [twoPrimeAreas, e]
    · obtain ⟨hq1', hq2', hqc'⟩ := hT_props x_q hxq_mem
      have hcomm : (p ^ a * q ^ b) ^ 2 = (q ^ b * p ^ a) ^ 2 := by ring
      have heq := (scaled_prime_pow_area hp hp1 hq.pos hu₁ huv₁ hpy₁ hnp₁ hq1' hq2'
        (hcomm ▸ hqc') hd_qb hxq_np).2.2
      have hp1p2 : |P₁ ((q ^ b : ℕ) : ℤ) u₁ * Q₁ ((q ^ b : ℕ) : ℤ) v₁| =
          |P₂ ((q ^ b : ℕ) : ℤ) u₁ * Q₂ ((q ^ b : ℕ) : ℤ) v₁| := rfl
      rw [hp1p2] at heq; simp [twoPrimeAreas, heq]
    · obtain ⟨hp1', hp2', hpc'⟩ := hT_props x_p hxp_mem
      have heq := (scaled_prime_pow_area hq hq1 hp.pos ha₂ hab₂ hpy₂ hnq₂ hp1' hp2'
        hpc' hd_pa hxp_nq).2.2
      simp [twoPrimeAreas, heq]
  obtain ⟨n12, -, n14, -, n24, -⟩ := hdist
  have ne_prod : ∀ {r₁ s₁ r₂ s₂ : ℕ}, 2 * r₁ * s₁ ≠ 2 * r₂ * s₂ →
      ((r₁ * s₁ : ℕ) : ℤ) ≠ ((r₂ * s₂ : ℕ) : ℤ) := by
    intro r₁ s₁ r₂ s₂ hne heq
    have heqN : r₁ * s₁ = r₂ * s₂ := Nat.cast_inj.mp heq
    exact hne (by linarith)
  have subZ : ∀ {x y z : ℕ}, 0 < z → z = x - y → (z : ℤ) = (x : ℤ) - (y : ℤ) := by
    intro x y z hz h
    have hle : y ≤ x := by by_contra hgt; have : x - y = 0 := Nat.sub_eq_zero_of_le (by omega); omega
    have hadd : z + y = x := by omega
    have hZ : ((z + y : ℕ) : ℤ) = (x : ℤ) := congrArg Nat.cast hadd
    push_cast at hZ; linarith
  exact two_prime_areas_no_four_sum_diff
    (Int.ofNat_pos.mpr hu₁) (Int.ofNat_pos.mpr (lt_trans hu₁ huv₁))
    (Int.ofNat_pos.mpr ha₂) (Int.ofNat_pos.mpr (lt_trans ha₂ hab₂))
    (by exact_mod_cast hpy₁) (by exact_mod_cast hpy₂)
    (by exact_mod_cast Nat.mul_pos t1.1 (lt_trans t1.1 t1.2.1))
    (by exact_mod_cast Nat.mul_pos t2.1 (lt_trans t2.1 t2.2.1))
    (by exact_mod_cast Nat.mul_pos t3.1 (lt_trans t3.1 t3.2.1))
    (by exact_mod_cast Nat.mul_pos t4.1 (lt_trans t4.1 t4.2.1))
    (ne_prod n12) (ne_prod n14) (ne_prod n24)
    (by exact_mod_cast hsum)
    (hdiff.imp (subZ (Nat.mul_pos t4.1 (lt_trans t4.1 t4.2.1)))
      (subZ (Nat.mul_pos t4.1 (lt_trans t4.1 t4.2.1))))
    (hmem_two (p₁, q₁) (by simp [T])) (hmem_two (p₂, q₂) (by simp [T]))
    (hmem_two (p₃, q₃) (by simp [T])) (hmem_two (p₄, q₄) (by simp [T]))

/-! ## Section 2: Exact 7-Triangle Area Catalog & Quadratic Syzygies on `c = p ^ 2 * q` -/

/-- Closed-form unsigned half-step areas (`A * B`) of all `7` Pythagorean triangles of `c = p ^ 2 * q`
from `0 < a₁ < b₁` (`a₁ ^ 2 + b₁ ^ 2 = p ^ 2`) and `0 < a₂ < b₂` (`a₂ ^ 2 + b₂ ^ 2 = q ^ 2`). -/
def areaPrim₁ (a₁ b₁ a₂ b₂ : ℤ) : ℤ :=
  |P₃ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂ * Q₃ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂|

def areaPrim₂ (a₁ b₁ a₂ b₂ : ℤ) : ℤ :=
  |P₄ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂ * Q₄ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂|

def areaPMult₁ (a₁ b₁ p a₂ b₂ : ℤ) : ℤ :=
  p ^ 2 * |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂|

def areaPMult₂ (a₁ b₁ p a₂ b₂ : ℤ) : ℤ :=
  p ^ 2 * |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂|

def areaP2Mult (p a₂ b₂ : ℤ) : ℤ := p ^ 4 * a₂ * b₂

def areaQMult (a₁ b₁ q : ℤ) : ℤ := 2 * q ^ 2 * a₁ * b₁ * (b₁ ^ 2 - a₁ ^ 2)

def areaPQMult (a₁ b₁ p q : ℤ) : ℤ := p ^ 2 * q ^ 2 * a₁ * b₁

/-- List of all `7` unsigned half-step areas on `c = p ^ 2 * q`. -/
def p2qSevenAreas (a₁ b₁ p a₂ b₂ q : ℤ) : List ℤ :=
  [areaPrim₁ a₁ b₁ a₂ b₂, areaPrim₂ a₁ b₁ a₂ b₂,
   areaPMult₁ a₁ b₁ p a₂ b₂, areaPMult₂ a₁ b₁ p a₂ b₂,
   areaP2Mult p a₂ b₂, areaQMult a₁ b₁ q, areaPQMult a₁ b₁ p q]

/-- **Cross-Stratum Quadratic Area Syzygies on `c = p ^ 2 * q`**:
Links the `p ^ 2`-multiple, `q`-multiple, `p * q`-multiple, `2` `p`-multiples, and `2` primitives. -/
theorem p2q_cross_stratum_quadratic_syzygies {a₁ b₁ p a₂ b₂ q : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    |(areaP2Mult p a₂ b₂) ^ 2 - (areaQMult a₁ b₁ q) ^ 2| =
      areaPrim₁ a₁ b₁ a₂ b₂ * areaPrim₂ a₁ b₁ a₂ b₂ ∧
    |(areaP2Mult p a₂ b₂) ^ 2 - (areaPQMult a₁ b₁ p q) ^ 2| =
      areaPMult₁ a₁ b₁ p a₂ b₂ * areaPMult₂ a₁ b₁ p a₂ b₂ ∧
    (areaPQMult a₁ b₁ p q) ^ 2 - (areaQMult a₁ b₁ q) ^ 2 =
      (P₃ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂ * Q₃ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂) *
        (P₄ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂ * Q₄ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂) -
      p ^ 4 * (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) * (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) := by
  have hp4 : (b₁ ^ 2 - a₁ ^ 2) ^ 2 + (2 * a₁ * b₁) ^ 2 = (p ^ 2) ^ 2 := by
    calc (b₁ ^ 2 - a₁ ^ 2) ^ 2 + (2 * a₁ * b₁) ^ 2 = (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by ring
      _ = (p ^ 2) ^ 2 := by rw [h₁]
  have id1 := area_sq_diff_P₁_P₂ hp4 h₂
  have id2 := area_sq_diff_P₁_P₂ h₁ h₂
  have eq_p2 : P₁ (p ^ 2) a₂ * Q₁ (p ^ 2) b₂ = areaP2Mult p a₂ b₂ := by
    simp only [P₁, Q₁, areaP2Mult]; ring
  have eq_q : P₂ q (b₁ ^ 2 - a₁ ^ 2) * Q₂ q (2 * a₁ * b₁) = areaQMult a₁ b₁ q := by
    simp only [P₂, Q₂, areaQMult]; ring
  have eq_p1q : p ^ 2 * (P₁ p a₂ * Q₁ p b₂) = areaP2Mult p a₂ b₂ := by
    simp only [P₁, Q₁, areaP2Mult]; ring
  have eq_pq : p ^ 2 * (P₂ q a₁ * Q₂ q b₁) = areaPQMult a₁ b₁ p q := by
    simp only [P₂, Q₂, areaPQMult]; ring
  rw [eq_p2, eq_q] at id1
  have id2_scaled : (areaP2Mult p a₂ b₂) ^ 2 - (areaPQMult a₁ b₁ p q) ^ 2 =
      p ^ 4 * ((P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) * (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂)) := by
    rw [← eq_p1q, ← eq_pq]
    calc (p ^ 2 * (P₁ p a₂ * Q₁ p b₂)) ^ 2 - (p ^ 2 * (P₂ q a₁ * Q₂ q b₁)) ^ 2
        = p ^ 4 * ((P₁ p a₂ * Q₁ p b₂) ^ 2 - (P₂ q a₁ * Q₂ q b₁) ^ 2) := by ring
      _ = p ^ 4 * ((P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) * (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂)) := by
        rw [id2]
  refine ⟨?_, ?_, by linarith⟩
  · rw [id1, abs_mul]; rfl
  · rw [id2_scaled, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p ^ 4)]
    dsimp [areaPMult₁, areaPMult₂]; ring

private theorem dvd_p2_q_proper_cases {g p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hg : g ∣ p ^ 2 * q) (hlt : g < p ^ 2 * q) :
    g = 1 ∨ g = p ∨ g = p ^ 2 ∨ g = q ∨ g = p * q := by
  have dvd_p2 : ∀ {d : ℕ}, d ∣ p ^ 2 → d = 1 ∨ d = p ∨ d = p ^ 2 := by
    intro d hd
    rcases hp.eq_one_or_self_of_dvd (Nat.gcd d p) (Nat.gcd_dvd_right d p) with h1 | hp'
    · have hcop : Nat.Coprime d p := h1
      have hd1 : d ∣ 1 := (hcop.pow_right 2).dvd_of_dvd_mul_left (by simpa using hd)
      exact Or.inl (Nat.eq_one_of_dvd_one hd1)
    · obtain ⟨d', rfl⟩ := hp' ▸ Nat.gcd_dvd_left d p
      have hd'p : d' ∣ p := (mul_dvd_mul_iff_left hp.ne_zero).mp (by rwa [sq] at hd)
      rcases hp.eq_one_or_self_of_dvd d' hd'p with rfl | hd'eq
      · exact Or.inr (Or.inl (mul_one p))
      · rw [hd'eq]; exact Or.inr (Or.inr (sq p).symm)
  rcases hq.eq_one_or_self_of_dvd (Nat.gcd g q) (Nat.gcd_dvd_right g q) with hq1 | hqq
  · have hcop : Nat.Coprime g q := hq1
    rcases dvd_p2 (hcop.dvd_of_dvd_mul_right hg) with rfl | hgeq | hgeq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hgeq)
    · exact Or.inr (Or.inr (Or.inl hgeq))
  · obtain ⟨g', rfl⟩ := hqq ▸ Nat.gcd_dvd_left g q
    have hg'p2 : g' ∣ p ^ 2 := (mul_dvd_mul_iff_left hq.ne_zero).mp (by rwa [mul_comm (p ^ 2) q] at hg)
    rcases dvd_p2 hg'p2 with rfl | hg'eq | hg'eq
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mul_one q))))
    · rw [hg'eq]; exact Or.inr (Or.inr (Or.inr (Or.inr (mul_comm q p))))
    · rw [hg'eq] at hlt; exfalso; linarith

private theorem p_sq_prim_pair_from_p {p a₁ b₁ : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) :
    let u₁ := min (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁)
    let v₁ := max (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁)
    0 < u₁ ∧ u₁ < v₁ ∧ u₁ ^ 2 + v₁ ^ 2 = (p ^ 2) ^ 2 ∧ ¬ p ∣ u₁ ∧
    ((u₁ * v₁ : ℕ) : ℤ) = 2 * (a₁ : ℤ) * b₁ * ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) ∧
    (∀ x₂ y₂ t : ℤ, InPrimAreaOrbit (u₁ : ℤ) v₁ x₂ y₂ t ↔
      InPrimAreaOrbit ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) (2 * (a₁ : ℤ) * b₁) x₂ y₂ t) := by
  intro u₁ v₁
  have hb₁ : 0 < b₁ := lt_trans ha₁ hab₁
  have ha₁_sq_lt : a₁ ^ 2 < b₁ ^ 2 := Nat.pow_lt_pow_left hab₁ (by decide)
  have hd_pos : 0 < b₁ ^ 2 - a₁ ^ 2 := Nat.sub_pos_of_lt ha₁_sq_lt
  have hm_pos : 0 < 2 * a₁ * b₁ := by positivity
  have hdZ : ((b₁ ^ 2 - a₁ ^ 2 : ℕ) : ℤ) = (b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2 := Int.ofNat_sub ha₁_sq_lt.le
  have hsq_sum : (b₁ ^ 2 - a₁ ^ 2) ^ 2 + (2 * a₁ * b₁) ^ 2 = (p ^ 2) ^ 2 := by
    have hZ : (((b₁ ^ 2 - a₁ ^ 2) ^ 2 + (2 * a₁ * b₁) ^ 2 : ℕ) : ℤ) = (((p ^ 2) ^ 2 : ℕ) : ℤ) := by
      have h1Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast h₁
      push_cast [hdZ]
      calc ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) ^ 2 + (2 * (a₁ : ℤ) * b₁) ^ 2
          = ((a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2) ^ 2 := by ring
        _ = ((p : ℤ) ^ 2) ^ 2 := by rw [h1Z]
    exact Nat.cast_inj.mp hZ
  have hpy_uv : u₁ ^ 2 + v₁ ^ 2 = (p ^ 2) ^ 2 := by
    dsimp [u₁, v₁]
    rcases le_total (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hsq_sum
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; linarith
  have hb_lt_p : b₁ < p := by
    by_contra hge; have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2; nlinarith [sq_pos_of_pos ha₁]
  have hnp_d : ¬ p ∣ (b₁ ^ 2 - a₁ ^ 2) := by
    intro hpd
    have hp2b : p ∣ 2 * b₁ ^ 2 := by
      have hsum : a₁ ^ 2 + b₁ ^ 2 + (b₁ ^ 2 - a₁ ^ 2) = 2 * b₁ ^ 2 := by omega
      rw [← hsum, h₁]; exact dvd_add (dvd_pow_self p (by decide)) hpd
    have hp2_not : ¬ p ∣ 2 := fun h2 => by
      have := (Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one; omega
    have hpb : p ∣ b₁ := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hp2b).resolve_left hp2_not)
    exact absurd (Nat.le_of_dvd (lt_trans ha₁ hab₁) hpb) (not_le_of_gt hb_lt_p)
  have hnp_m : ¬ p ∣ 2 * a₁ * b₁ := by
    intro hpm
    have hp2_not : ¬ p ∣ 2 := fun h2 => by
      have := (Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one; omega
    rcases hp.dvd_mul.mp hpm with h2a | hpb
    · have hpa := (hp.dvd_mul.mp h2a).resolve_left hp2_not
      exact absurd (Nat.le_of_dvd ha₁ hpa) (not_le_of_gt (lt_trans hab₁ hb_lt_p))
    · exact absurd (Nat.le_of_dvd (lt_trans ha₁ hab₁) hpb) (not_le_of_gt hb_lt_p)
  have hnp_u : ¬ p ∣ u₁ := by
    dsimp [u₁]; rcases le_total (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) with hle | hle
    · rwa [Nat.min_eq_left hle]
    · rwa [Nat.min_eq_right hle]
  have hu_pos : 0 < u₁ := lt_min hd_pos hm_pos
  have huv_ne : u₁ ≠ v₁ := by
    intro heq; rw [heq] at hpy_uv
    have h2sq : 2 ∣ (p ^ 2) ^ 2 := ⟨v₁ ^ 2, by linarith⟩
    have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow h2sq)
    have := (hp.eq_one_or_self_of_dvd 2 h2).resolve_left (by decide); omega
  refine ⟨hu_pos, lt_of_le_of_ne ((min_le_left _ _).trans (le_max_left _ _)) huv_ne,
    hpy_uv, hnp_u, ?_, ?_⟩
  · have hprod : u₁ * v₁ = (b₁ ^ 2 - a₁ ^ 2) * (2 * a₁ * b₁) := by
      dsimp [u₁, v₁]; rcases le_total (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) with hle | hle
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
      · rw [Nat.min_eq_right hle, Nat.max_eq_left hle, mul_comm]
    rw [hprod]; push_cast [hdZ]; ring
  · intro x₂ y₂ t; dsimp [u₁, v₁]
    rcases le_total (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) with hle | hle
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle, ← hdZ]; push_cast; rfl
    · rw [Nat.min_eq_right hle, Nat.max_eq_left hle, ← hdZ]; push_cast
      exact inPrimAreaOrbit_swap1 _ _ _ _ _

/-- **Exact 5-Stratum GCD & 7-Area Classification on `c = p ^ 2 * q`**:
Every ordered Pythagorean pair `0 < A < B` with `A ^ 2 + B ^ 2 = (p ^ 2 * q) ^ 2` satisfies
`Nat.gcd A B ∈ [1, p, p ^ 2, q, p * q]` and `((A * B : ℕ) : ℤ) ∈ p2qSevenAreas a₁ b₁ p a₂ b₂ q`. -/
theorem p2q_pythagorean_gcd_and_seven_areas {p q a₁ b₁ a₂ b₂ A B : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    (hA : 0 < A) (hAB : A < B) (hpy : A ^ 2 + B ^ 2 = (p ^ 2 * q) ^ 2) :
    let g := Nat.gcd A B
    (g = 1 ∧ (((A * B : ℕ) : ℤ) = areaPrim₁ a₁ b₁ a₂ b₂ ∨
              ((A * B : ℕ) : ℤ) = areaPrim₂ a₁ b₁ a₂ b₂)) ∨
    (g = p ∧ (((A * B : ℕ) : ℤ) = areaPMult₁ a₁ b₁ p a₂ b₂ ∨
              ((A * B : ℕ) : ℤ) = areaPMult₂ a₁ b₁ p a₂ b₂)) ∨
    (g = p ^ 2 ∧ ((A * B : ℕ) : ℤ) = areaP2Mult p a₂ b₂) ∨
    (g = q ∧ ((A * B : ℕ) : ℤ) = areaQMult a₁ b₁ q) ∨
    (g = p * q ∧ ((A * B : ℕ) : ℤ) = areaPQMult a₁ b₁ p q) := by
  intro g
  have hnp₁ : ¬ p ∣ a₁ := fun hd => by
    have hle := Nat.le_of_dvd ha₁ hd
    have := Nat.pow_lt_pow_left (lt_of_le_of_lt hle hab₁) (by decide : 2 ≠ 0); omega
  have hnq₂ : ¬ q ∣ a₂ := fun hd => by
    have hle := Nat.le_of_dvd ha₂ hd
    have := Nat.pow_lt_pow_left (lt_of_le_of_lt hle hab₂) (by decide : 2 ≠ 0); omega
  have hg_dvd : g ∣ p ^ 2 * q := by
    have hsq : g ^ 2 ∣ (p ^ 2 * q) ^ 2 := hpy ▸ dvd_add
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left A B) 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right A B) 2)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
  have hg_lt : g < p ^ 2 * q := by
    have hleA : g ≤ A := Nat.le_of_dvd hA (Nat.gcd_dvd_left A B)
    have hltB : g < B := lt_of_le_of_lt hleA hAB
    by_contra hge
    have := Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.le_of_not_lt hge) hltB) (by decide : 2 ≠ 0)
    omega
  obtain ⟨hu₁, huv₁, hpy_u₁, hnp_u₁, hprod_u₁, horb_u₁⟩ :=
    p_sq_prim_pair_from_p hp hp1 ha₁ hab₁ h₁
  have hpy21 : A ^ 2 + B ^ 2 = (p ^ 2 * q ^ 1) ^ 2 := by simpa using hpy
  rcases dvd_p2_q_proper_cases hp hq hg_dvd hg_lt with hg1 | hgp | hgp2 | hgq | hgpq
  · left; refine ⟨hg1, ?_⟩
    have hor := completely_primitive_areas_of_prime_powers hp hq hpq hp1 hq1 (by decide) (by decide)
      hu₁ huv₁ hpy_u₁ hnp_u₁ ha₂ hab₂ (by simpa using h₂) hnq₂ hA hAB hpy21 hg1
    exact (horb_u₁ a₂ b₂ ((A * B : ℕ) : ℤ)).mp hor
  · right; left; refine ⟨hgp, ?_⟩
    have hdA : p ∣ A := hgp ▸ (Nat.gcd_dvd_left A B : g ∣ A)
    have hdB : p ∣ B := hgp ▸ (Nat.gcd_dvd_right A B : g ∣ B)
    obtain ⟨A', hAeq⟩ := hdA
    obtain ⟨B', hBeq⟩ := hdB
    have hA' : 0 < A' := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hAeq; omega)
    have hAB' : A' < B' := by
      by_contra hge; have := Nat.mul_le_mul_left p (Nat.le_of_not_lt hge); omega
    have hpy' : A' ^ 2 + B' ^ 2 = (p ^ 1 * q ^ 1) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      calc p ^ 2 * (A' ^ 2 + B' ^ 2) = (p * A') ^ 2 + (p * B') ^ 2 := by ring
        _ = A ^ 2 + B ^ 2 := by rw [← hAeq, ← hBeq]
        _ = (p ^ 2 * q) ^ 2 := hpy
        _ = p ^ 2 * (p ^ 1 * q ^ 1) ^ 2 := by ring
    have hcop' : Nat.Coprime A' B' := by
      have hg_eq : p * Nat.gcd A' B' = p * 1 := by
        rw [← Nat.gcd_mul_left, ← hAeq, ← hBeq, mul_one]; exact hgp
      exact Nat.eq_of_mul_eq_mul_left hp.pos hg_eq
    have hab_mul : ((A * B : ℕ) : ℤ) = (p : ℤ) ^ 2 * ((A' * B' : ℕ) : ℤ) := by
      rw [hAeq, hBeq]; push_cast; ring
    rcases completely_primitive_areas_of_prime_powers hp hq hpq hp1 hq1 (by decide) (by decide)
        ha₁ hab₁ (by simpa using h₁) hnp₁ ha₂ hab₂ (by simpa using h₂) hnq₂
        hA' hAB' hpy' hcop' with e | e
    · exact Or.inl (by rw [hab_mul, e]; rfl)
    · exact Or.inr (by rw [hab_mul, e]; rfl)
  · right; right; left; refine ⟨hgp2, ?_⟩
    have hb₂ : 0 < b₂ := lt_trans ha₂ hab₂
    have hnq_g : ¬ q ∣ g := by
      rw [hgp2]; intro hqp2
      exact hpq ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqp2)).resolve_left hq.ne_one).symm
    have heq := (scaled_prime_pow_area hq hq1 hp.pos ha₂ hab₂ (by simpa using h₂) hnq₂
      hA hAB hpy21 (by rw [← hgp2]) hnq_g).2.2
    have hnn1 : (0 : ℤ) ≤ P₁ ((p ^ 2 : ℕ) : ℤ) a₂ * Q₁ ((p ^ 2 : ℕ) : ℤ) b₂ := by
      rw [area_P₁_Q₁]; positivity
    rw [heq, abs_of_nonneg hnn1, area_P₁_Q₁]; dsimp [areaP2Mult]; push_cast; ring
  · right; right; right; left; refine ⟨hgq, ?_⟩
    have hnp_g : ¬ p ∣ g := by
      rw [hgq]; intro hpq'
      exact hpq ((hq.eq_one_or_self_of_dvd p hpq').resolve_left hp.ne_one)
    have hcomm : (p ^ 2 * q ^ 1) ^ 2 = (q ^ 1 * p ^ 2) ^ 2 := by ring
    have hd_q1 : q ^ 1 ∣ Nat.gcd A B := by rw [pow_one, ← hgq]
    obtain ⟨rfl, rfl, _⟩ := scaled_prime_pow_area hp hp1 hq.pos hu₁ huv₁ hpy_u₁ hnp_u₁
      hA hAB (hcomm ▸ hpy21) hd_q1 hnp_g
    have hmul : ((q ^ 1 * min (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) *
        (q ^ 1 * max (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁)) : ℕ) : ℤ) =
        (q : ℤ) ^ 2 * ((min (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) *
          max (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) : ℕ) : ℤ) := by push_cast; ring
    rw [hmul, hprod_u₁]; dsimp [areaQMult]; ring
  · right; right; right; right; refine ⟨hgpq, ?_⟩
    have hdA : p * q ∣ A := hgpq ▸ (Nat.gcd_dvd_left A B : g ∣ A)
    have hdB : p * q ∣ B := hgpq ▸ (Nat.gcd_dvd_right A B : g ∣ B)
    obtain ⟨A', hAeq⟩ := hdA
    obtain ⟨B', hBeq⟩ := hdB
    have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    have hA' : 0 < A' := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hAeq; omega)
    have hAB' : A' < B' := by
      by_contra hge; have := Nat.mul_le_mul_left (p * q) (Nat.le_of_not_lt hge); omega
    have hpy' : A' ^ 2 + B' ^ 2 = p ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hpq_pos 2)
      calc (p * q) ^ 2 * (A' ^ 2 + B' ^ 2) = (p * q * A') ^ 2 + (p * q * B') ^ 2 := by ring
        _ = A ^ 2 + B ^ 2 := by rw [← hAeq, ← hBeq]
        _ = (p ^ 2 * q) ^ 2 := hpy
        _ = (p * q) ^ 2 * p ^ 2 := by ring
    have hnpA' : ¬ p ∣ A' := fun hd => by
      have := Nat.pow_lt_pow_left (lt_of_le_of_lt (Nat.le_of_dvd hA' hd) hAB') (by decide : 2 ≠ 0)
      omega
    obtain ⟨hA'eq, hB'eq⟩ :=
      @prime_mod_four_eq_one_primitive_pythagorean_unique p 1 A' B' a₁ b₁ hp hp1
        hA' hAB' (by simpa using hpy') hnpA' ha₁ hab₁ (by simpa using h₁) hnp₁
    rw [hAeq, hBeq, hA'eq, hB'eq]; dsimp [areaPQMult]; push_cast; ring

/-! ## Section 3: Exact 2-Subset Reduction (`C(7, 4) = 35 → 2`) & Bremner `c = 425` Benchmark -/

/-- **Valid 4-Subset Dichotomy Theorem on `c = p ^ 2 * q` (`C(7, 4) = 35 → 2`)**:
In ANY primitive magic square `R` with `R.r11 = p ^ 2 * q` (`p ≠ q` primes), out of all `35`
four-subsets of `p2qSevenAreas`, `33` are algebraically impossible (`gcd = p * q` and `gcd = p ^ 2`
are both excluded, and `gcd x_p = p`, `gcd x_q = q` are forced), leaving **at most 2** candidate
area multisets: `[areaPrim₁, areaPrim₂, areaQMult, areaPMult₁]` and
`[areaPrim₁, areaPrim₂, areaQMult, areaPMult₂]`. -/
theorem p2q_valid_four_subset_dichotomy {p q a₁ b₁ a₂ b₂ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      let areasT : List ℤ :=
        [((p₁ * q₁ : ℕ) : ℤ), ((p₂ * q₂ : ℕ) : ℤ), ((p₃ * q₃ : ℕ) : ℤ), ((p₄ * q₄ : ℕ) : ℤ)]
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
      (areasT.Perm [areaPrim₁ a₁ b₁ a₂ b₂, areaPrim₂ a₁ b₁ a₂ b₂,
          areaQMult a₁ b₁ q, areaPMult₁ a₁ b₁ p a₂ b₂] ∨
       areasT.Perm [areaPrim₁ a₁ b₁ a₂ b₂, areaPrim₂ a₁ b₁ a₂ b₂,
          areaQMult a₁ b₁ q, areaPMult₂ a₁ b₁ p a₂ b₂]) := by
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hp1 : p % 4 = 1 := hmod p hp (hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _)
  have hq1 : q % 4 = 1 := hmod q hq (hcen ▸ dvd_mul_left q (p ^ 2))
  have hcen21 : R.r11 = p ^ 2 * q ^ 1 := by simpa using hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, X₁, Y₁, X₂, Y₂, x_p, x_q,
      t1, t2, t3, t4, hsum, hdiff, hcop₁, hcop₂, hXne, ⟨hxp_p, hxp_nq⟩, ⟨hxq_q, hxq_np⟩,
      hpermT, hnot_both⟩ :=
    not_both_full_prime_power_multiples hp hq hpq (by decide) (by decide) R hpos hprim hmag hcen21
  have hnot_p2 : ¬ p ^ 2 ∣ Nat.gcd x_p.1 x_p.2 := fun hp2 => hnot_both ⟨hp2, by simpa using hxq_q⟩
  have hprops_mem : ∀ x ∈ [(X₁, Y₁), (X₂, Y₂), x_q, x_p],
      0 < x.1 ∧ x.1 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = (p ^ 2 * q) ^ 2 := by
    intro x hx
    have hxT := hpermT.mem_iff.mpr hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxT
    rcases hxT with rfl | rfl | rfl | rfl
    · exact ⟨t1.1, t1.2.1, by simpa using t1.2.2⟩
    · exact ⟨t2.1, t2.2.1, by simpa using t2.2.2⟩
    · exact ⟨t3.1, t3.2.1, by simpa using t3.2.2⟩
    · exact ⟨t4.1, t4.2.1, by simpa using t4.2.2⟩
  obtain ⟨hX1_0, hX1_lt, hX1_py⟩ := hprops_mem (X₁, Y₁) (by simp)
  obtain ⟨hX2_0, hX2_lt, hX2_py⟩ := hprops_mem (X₂, Y₂) (by simp)
  obtain ⟨hxq_0, hxq_lt, hxq_py⟩ := hprops_mem x_q (by simp)
  obtain ⟨hxp_0, hxp_lt, hxp_py⟩ := hprops_mem x_p (by simp)
  have cX₁ : ((X₁ * Y₁ : ℕ) : ℤ) = areaPrim₁ a₁ b₁ a₂ b₂ ∨
      ((X₁ * Y₁ : ℕ) : ℤ) = areaPrim₂ a₁ b₁ a₂ b₂ := by
    rcases p2q_pythagorean_gcd_and_seven_areas hp hq hpq hp1 hq1 ha₁ hab₁ h₁ ha₂ hab₂ h₂
      hX1_0 hX1_lt hX1_py with ⟨_, h⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
    · exact h
    · exact (hp.ne_one (hg.symm.trans hcop₁)).elim
    · exact (hp.not_dvd_one (hcop₁ ▸ hg ▸ dvd_pow_self p (by decide))).elim
    · exact (hq.ne_one (hg.symm.trans hcop₁)).elim
    · exact (hp.not_dvd_one (hcop₁ ▸ hg ▸ dvd_mul_right p q)).elim
  have cX₂ : ((X₂ * Y₂ : ℕ) : ℤ) = areaPrim₁ a₁ b₁ a₂ b₂ ∨
      ((X₂ * Y₂ : ℕ) : ℤ) = areaPrim₂ a₁ b₁ a₂ b₂ := by
    rcases p2q_pythagorean_gcd_and_seven_areas hp hq hpq hp1 hq1 ha₁ hab₁ h₁ ha₂ hab₂ h₂
      hX2_0 hX2_lt hX2_py with ⟨_, h⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
    · exact h
    · exact (hp.ne_one (hg.symm.trans hcop₂)).elim
    · exact (hp.not_dvd_one (hcop₂ ▸ hg ▸ dvd_pow_self p (by decide))).elim
    · exact (hq.ne_one (hg.symm.trans hcop₂)).elim
    · exact (hp.not_dvd_one (hcop₂ ▸ hg ▸ dvd_mul_right p q)).elim
  have hXY_ne : ((X₁ * Y₁ : ℕ) : ℤ) ≠ ((X₂ * Y₂ : ℕ) : ℤ) := by
    intro heq
    have heqN : 2 * X₁ * Y₁ = 2 * X₂ * Y₂ := by have := Nat.cast_inj.mp heq; linarith
    obtain ⟨e1, e2⟩ := pythagorean_legs_unique_of_prod hX1_py hX2_py hX1_0 hX1_lt hX2_0 hX2_lt heqN
    exact hXne (Prod.ext e1 e2)
  have cxq : ((x_q.1 * x_q.2 : ℕ) : ℤ) = areaQMult a₁ b₁ q := by
    rcases p2q_pythagorean_gcd_and_seven_areas hp hq hpq hp1 hq1 ha₁ hab₁ h₁ ha₂ hab₂ h₂
      hxq_0 hxq_lt hxq_py with ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨_, h⟩ | ⟨hg, _⟩
    · exact (hq.not_dvd_one (hg ▸ hxq_q)).elim
    · exact (hxq_np (hg ▸ dvd_rfl)).elim
    · exact (hxq_np (hg ▸ dvd_pow_self p (by decide))).elim
    · exact h
    · exact (hxq_np (hg ▸ dvd_mul_right p q)).elim
  have cxp : ((x_p.1 * x_p.2 : ℕ) : ℤ) = areaPMult₁ a₁ b₁ p a₂ b₂ ∨
      ((x_p.1 * x_p.2 : ℕ) : ℤ) = areaPMult₂ a₁ b₁ p a₂ b₂ := by
    rcases p2q_pythagorean_gcd_and_seven_areas hp hq hpq hp1 hq1 ha₁ hab₁ h₁ ha₂ hab₂ h₂
      hxp_0 hxp_lt hxp_py with ⟨hg, _⟩ | ⟨_, h⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
    · exact (hp.not_dvd_one (hg ▸ hxp_p)).elim
    · exact h
    · exact (hnot_p2 (hg ▸ dvd_rfl)).elim
    · exact (hxp_nq (hg ▸ dvd_rfl)).elim
    · exact (hxp_nq (hg ▸ dvd_mul_left q p)).elim
  have hmap_perm := hpermT.map (fun x : ℕ × ℕ => ((x.1 * x.2 : ℕ) : ℤ))
  simp only [List.map_cons, List.map_nil] at hmap_perm
  have hprim_perm : [((X₁ * Y₁ : ℕ) : ℤ), ((X₂ * Y₂ : ℕ) : ℤ)].Perm
      [areaPrim₁ a₁ b₁ a₂ b₂, areaPrim₂ a₁ b₁ a₂ b₂] := by
    rcases cX₁ with e1 | e1 <;> rcases cX₂ with e2 | e2
    · exact (hXY_ne (e1.trans e2.symm)).elim
    · rw [e1, e2]
    · rw [e1, e2]; exact List.Perm.swap _ _ []
    · exact (hXY_ne (e1.trans e2.symm)).elim
  refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, hsum, hdiff, ?_⟩
  rcases cxp with ep1 | ep2
  · left
    exact hmap_perm.trans (cxq ▸ ep1 ▸ hprim_perm.append_right _)
  · right
    exact hmap_perm.trans (cxq ▸ ep2 ▸ hprim_perm.append_right _)

/-- **Bremner `c = 425 = 5 ^ 2 * 17` Exact 7-Area Stratification & Near-Miss Discrepancy**:
Evaluates all `7` closed-form half-steps of `c = 425` (`(a₁, b₁) = (3, 4)`, `(a₂, b₂) = (8, 15)`)
and verifies that Bremner's 7-of-9 parameters `(u, v) = (138600, 41496)` realize `u = 2 * areaPMult₁`
(`gcd = 5`) and `u - v = 2 * areaQMult` (`gcd = 17`) while `u + v` and `v` miss `2 * areaPrim₁` and
`2 * areaPrim₂` (`180576 - 180096 = 480`). -/
theorem bremner_425_stratification_witness :
    p2qSevenAreas 3 4 5 8 15 17 = [90288, 36192, 69300, 27300, 75000, 48552, 86700] ∧
    (138600 : ℤ) = 2 * areaPMult₁ 3 4 5 8 15 ∧
    (138600 - 41496 : ℤ) = 2 * areaQMult 3 4 17 ∧
    2 * areaPrim₁ 3 4 8 15 - (138600 + 41496 : ℤ) = 480 := by
  simp only [p2qSevenAreas, areaPrim₁, areaPrim₂, areaPMult₁, areaPMult₂,
    areaP2Mult, areaQMult, areaPQMult, P₃, Q₃, P₄, Q₄]
  norm_num

end MagicSquared.Gaussian.P2QFourSubsetSyzygy
