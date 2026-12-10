import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Primes `3 mod 4` obstruction

A prime `p ≡ 3 (mod 4)` dividing `x ^ 2 + z ^ 2` divides both `x` and `z` (since `-1` is not a
square mod `p`). Applied to the four 3-term progressions `x ^ 2 + z ^ 2 = 2 * c ^ 2` through
the center of a magic square of squares, such a prime dividing the center root divides every
root. The same holds for `p = 2`, so in a primitive square every prime divisor of the center
root is `1 mod 4`, and hence the center root itself is `1 mod 4`.
-/

open RootSquare3x3

/-- A prime `p ≡ 3 (mod 4)` dividing `x ^ 2 + z ^ 2` divides both `x` and `z`. -/
theorem sum_sq_eq_zero_mod_prime_three_mod_four {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (x z : ℤ) (h : (p : ℤ) ∣ x ^ 2 + z ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ z := by
  haveI := Fact.mk hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hx : (p : ℤ) ∣ x := by
    by_contra hx
    have hx0 : (x : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x ^ 2 + z ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at h0
    have e : (x : ZMod p) * (x : ZMod p)⁻¹ - 1 = 0 := by
      rw [mul_inv_cancel₀ hx0, sub_self]
    refine ZMod.exists_sq_eq_neg_one_iff.1 ⟨(z : ZMod p) * (x : ZMod p)⁻¹, ?_⟩ hp3
    linear_combination (-((x : ZMod p)⁻¹) ^ 2) * h0 + ((x : ZMod p) * (x : ZMod p)⁻¹ + 1) * e
  exact ⟨hx, hpZ.dvd_of_dvd_pow ((dvd_add_right (dvd_pow hx two_ne_zero)).mp h)⟩

/-- The legs of a 3-term square progression `x ^ 2, c ^ 2, z ^ 2` are divisible by any prime
`p ≡ 3 (mod 4)` dividing the middle root. -/
theorem prime_three_mod_four_dvd_three_ap_legs {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hc : (p : ℤ) ∣ c) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ z :=
  sum_sq_eq_zero_mod_prime_three_mod_four hp hp3 x z
    (h ▸ dvd_mul_of_dvd_right (dvd_pow hc two_ne_zero) 2)

private theorem two_dvd_left (x z k : ℤ) (h : x ^ 2 + z ^ 2 = 2 * (2 * k) ^ 2) :
    (2 : ℤ) ∣ x := by
  rcases Int.even_or_odd x with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a, by omega⟩
  · exfalso
    subst ha
    rcases Int.even_or_odd z with ⟨b, hb⟩ | ⟨b, hb⟩
    · subst hb
      have : 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 - 4 * k ^ 2) + 1 = 0 := by linear_combination h
      omega
    · subst hb
      have : 4 * (a ^ 2 + a + b ^ 2 + b - 2 * k ^ 2) + 2 = 0 := by linear_combination h
      omega

/-- The `p = 2` analogue: an even middle root forces both legs even. -/
private theorem two_dvd_three_ap_legs (x c z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2)
    (hc : ((2 : ℕ) : ℤ) ∣ c) : ((2 : ℕ) : ℤ) ∣ x ∧ ((2 : ℕ) : ℤ) ∣ z := by
  obtain ⟨k, rfl⟩ := hc
  push_cast at h ⊢
  exact ⟨two_dvd_left x z k h, two_dvd_left z x k (by linear_combination h)⟩

/-- If a prime `p` has the "legs" property for 3-term square progressions and divides the
center root, it divides all 9 roots. -/
private theorem dvdAll_of_legs {p : ℕ} (R : RootSquare3x3)
    (hR : IsMagicSquareOfSquares R.toSquare) (hc : p ∣ R.r11)
    (hlegs : ∀ x c z : ℤ, x ^ 2 + z ^ 2 = 2 * c ^ 2 → (p : ℤ) ∣ c →
      (p : ℤ) ∣ x ∧ (p : ℤ) ∣ z) :
    DvdAll p R := by
  obtain ⟨⟨M, hM⟩, -, -⟩ := hR
  have hM3 := magic_sum_eq_three_center _ _ hM
  obtain ⟨-, h1, -, -, h4, -, h6, h7⟩ := hM
  simp only [toSquare] at h1 h4 h6 h7 hM3
  have key : ∀ x z : ℕ, (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 → p ∣ x ∧ p ∣ z := by
    intro x z h
    obtain ⟨hx, hz⟩ := hlegs _ _ _ h (Int.natCast_dvd_natCast.mpr hc)
    exact ⟨Int.natCast_dvd_natCast.mp hx, Int.natCast_dvd_natCast.mp hz⟩
  obtain ⟨d00, d22⟩ := key R.r00 R.r22 (by linarith)
  obtain ⟨d02, d20⟩ := key R.r02 R.r20 (by linarith)
  obtain ⟨d01, d21⟩ := key R.r01 R.r21 (by linarith)
  obtain ⟨d10, d12⟩ := key R.r10 R.r12 (by linarith)
  exact ⟨d00, d01, d02, d10, hc, d12, d20, d21, d22⟩

/-- A prime `p ≡ 3 (mod 4)` dividing the center root of a magic square of squares divides all
9 roots. -/
theorem prime_three_mod_four_dvd_all_roots {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (R : RootSquare3x3) (hR : IsMagicSquareOfSquares R.toSquare) (hc : p ∣ R.r11) :
    DvdAll p R :=
  dvdAll_of_legs R hR hc fun x c z h hc' =>
    prime_three_mod_four_dvd_three_ap_legs hp hp3 x c z h hc'

private theorem mod_four_eq_one_of_prime_factors :
    ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, Nat.Prime p → p ∣ n → p % 4 = 1) → n % 4 = 1 := by
  refine induction_on_primes (fun h => absurd rfl h) (fun _ _ => rfl) ?_
  intro p a hp ih hn h
  have ha : a ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.mul_mod, h p hp (dvd_mul_right p a),
    ih ha (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd p))]

/-- In a primitive positive magic square of squares, every prime dividing the center root is
`1 mod 4`, and hence the center root is `1 mod 4`. -/
theorem primitive_center_primes_one_mod_four (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) :
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧ R.r11 % 4 = 1 := by
  have hall : ∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1 := by
    intro p hp hd
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd (dvdAll_of_legs R hR hd two_dvd_three_ap_legs) (hprim 2 hp)
      · exact h
    have h3 : p % 4 ≠ 3 := fun h3 =>
      hprim p hp (prime_three_mod_four_dvd_all_roots hp h3 R hR hd)
    omega
  exact ⟨hall, mod_four_eq_one_of_prime_factors _ hpos.2.2.2.2.1.ne' hall⟩
