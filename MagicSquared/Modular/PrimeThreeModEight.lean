import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.Tactic.Ring

/-!
# Primes `≡ 3 (mod 8)` never divide a root of a primitive magic square of squares

For a prime `p ≡ 3 (mod 8)`, both `2` and `-1` are quadratic non-residues mod `p`.

* If `x² + z² = 2c²` and `p ∣ x`, then `z² ≡ 2c²`, so `p ∣ c` (else `2` is a square) and
  then `p ∣ z`.
* If `x² + z² = 2c²` and `p ∣ c`, then `x² ≡ -z²`, so `p ∣ z` (else `-1` is a square) and
  then `p ∣ x`.

In a 3×3 magic square of squares with center root `c`, each of the four lines through the
center gives `x² + z² = 2c²`. Hence any such prime dividing one root divides all nine,
contradicting primitivity.
-/

open RootSquare3x3

open Finset in
/-- `2` is not a square mod a prime `p ≡ 3 (mod 8)` (second supplement, via Gauss' lemma).
This is the relevant half of `ZMod.exists_sq_eq_two_iff`, proved here directly so that the
file avoids the (memory-heavy) `QuadraticReciprocity` import. -/
theorem two_not_isSquare_of_mod_eight_three {p : ℕ} [hp : Fact p.Prime] (hp8 : p % 8 = 3) :
    ¬ IsSquare (2 : ZMod p) := by
  intro hsq
  have hp2 : p ≠ 2 := by omega
  have h20 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have hleg : legendreSym p 2 = 1 :=
    (legendreSym.eq_one_iff p h20).mpr (by simpa using hsq)
  have key : ∀ x ∈ Ico 1 (p / 2).succ, (((2 : ℤ) : ZMod p) * (x : ZMod p)).val = 2 * x := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have e : ((2 : ℤ) : ZMod p) * (x : ZMod p) = ((2 * x : ℕ) : ZMod p) := by
      push_cast
      ring
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hset : {x ∈ (Ico 1 (p / 2).succ : Finset ℕ) |
      p / 2 < (((2 : ℤ) : ZMod p) * ((x : ℕ) : ZMod p)).val} =
      (Ico (2 * (p / 8) + 1) (4 * (p / 8) + 2) : Finset ℕ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hx, h⟩
      rw [key x (Finset.mem_Ico.2 hx)] at h
      omega
    · intro hx
      refine ⟨by omega, ?_⟩
      rw [key x (Finset.mem_Ico.2 (by omega))]
      omega
  have hg := ZMod.gauss_lemma (p := p) (a := 2) hp2 h20
  rw [hset, Nat.card_Ico, hleg] at hg
  have hodd : 4 * (p / 8) + 2 - (2 * (p / 8) + 1) = 2 * (p / 8) + 1 := by omega
  rw [hodd, pow_succ, pow_mul] at hg
  norm_num at hg

/-- Core `ZMod p` fact: if `x² + z² = 2c²` and `x = 0`, then `c = 0` and `z = 0`. -/
private theorem zmod_leg_zero {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) (x c z : ZMod p)
    (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hx : x = 0) : c = 0 ∧ z = 0 := by
  subst hx
  have hz2 : z ^ 2 = 2 * c ^ 2 := by rw [← h]; ring
  have hc : c = 0 := by
    by_contra hc
    have hsq : IsSquare (2 : ZMod p) := by
      refine ⟨z * c⁻¹, ?_⟩
      rw [← sq, mul_pow, inv_pow, hz2, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc), mul_one]
    exact two_not_isSquare_of_mod_eight_three hp8 hsq
  refine ⟨hc, ?_⟩
  rw [hc] at hz2
  simpa using hz2

/-- Core `ZMod p` fact: if `x² + z² = 2c²` and `c = 0`, then `x = 0` and `z = 0`. -/
private theorem zmod_center_zero {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) (x c z : ZMod p)
    (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hc : c = 0) : x = 0 ∧ z = 0 := by
  subst hc
  have hx2 : x ^ 2 = -z ^ 2 := by linear_combination h
  have hz : z = 0 := by
    by_contra hz
    have hy : (x * z⁻¹) ^ 2 = -1 := by
      rw [mul_pow, inv_pow, hx2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hz)]
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hy (by omega)
  refine ⟨?_, hz⟩
  rw [hz] at hx2
  simpa using hx2

private theorem cast_leg_eq {p : ℕ} (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) :
    (x : ZMod p) ^ 2 + (z : ZMod p) ^ 2 = 2 * (c : ZMod p) ^ 2 := by
  have := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at this
  exact this

/-- If `p ≡ 3 (mod 8)` is prime, `x² + z² = 2c²` and `p ∣ x`, then `p ∣ c` and `p ∣ z`. -/
theorem prime_three_mod_eight_dvd_leg_imp_center {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3)
    (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hx : (p : ℤ) ∣ x) :
    (p : ℤ) ∣ c ∧ (p : ℤ) ∣ z := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact zmod_leg_zero hp8 _ _ _ (cast_leg_eq x c z h) hx

/-- If `p ≡ 3 (mod 8)` is prime, `x² + z² = 2c²` and `p ∣ c`, then `p ∣ x` and `p ∣ z`. -/
theorem prime_three_mod_eight_dvd_center_imp_legs {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3)
    (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hc : (p : ℤ) ∣ c) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ z := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact zmod_center_zero hp8 _ _ _ (cast_leg_eq x c z h) hc

/-- In a primitive magic square of squares, no prime `p ≡ 3 (mod 8)` (e.g. `3, 11, 19, 43, …`)
divides any of the nine roots. -/
theorem primitive_no_root_divisible_by_prime_three_mod_eight (R : RootSquare3x3)
    (_hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    ¬ (p ∣ R.r00 ∨ p ∣ R.r01 ∨ p ∣ R.r02 ∨ p ∣ R.r10 ∨ p ∣ R.r11 ∨ p ∣ R.r12 ∨
      p ∣ R.r20 ∨ p ∣ R.r21 ∨ p ∣ R.r22) := by
  obtain ⟨⟨M, hM⟩, _, _⟩ := hmagic
  obtain ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩ := hM
  simp only [toSquare] at hr0 hr1 hr2 hc0 hc1 hc2 hd0 hd1
  have e1 : (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  have e2 : (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  have e3 : (R.r01 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  have e4 : (R.r10 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  have leg := prime_three_mod_eight_dvd_leg_imp_center hp hp8
  have cen := prime_three_mod_eight_dvd_center_imp_legs hp hp8
  intro hdvd
  -- Step 1: `p` divides the center root.
  have hcen : (p : ℤ) ∣ (R.r11 : ℤ) := by
    simp only [← Int.natCast_dvd_natCast (m := p)] at hdvd
    rcases hdvd with h | h | h | h | h | h | h | h | h
    · exact (leg _ _ _ e1 h).1
    · exact (leg _ _ _ e3 h).1
    · exact (leg _ _ _ e2 h).1
    · exact (leg _ _ _ e4 h).1
    · exact h
    · exact (leg _ _ (R.r10 : ℤ) (by linarith) h).1
    · exact (leg _ _ (R.r02 : ℤ) (by linarith) h).1
    · exact (leg _ _ (R.r01 : ℤ) (by linarith) h).1
    · exact (leg _ _ (R.r00 : ℤ) (by linarith) h).1
  -- Step 2: `p` then divides every root, contradicting primitivity.
  obtain ⟨d00, d22⟩ := cen _ _ _ e1 hcen
  obtain ⟨d02, d20⟩ := cen _ _ _ e2 hcen
  obtain ⟨d01, d21⟩ := cen _ _ _ e3 hcen
  obtain ⟨d10, d12⟩ := cen _ _ _ e4 hcen
  rw [Int.natCast_dvd_natCast] at d00 d22 d02 d20 d01 d21 d10 d12 hcen
  exact hprim p hp ⟨d00, d01, d02, d10, hcen, d12, d20, d21, d22⟩
