import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Modular.PrimeMod4
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Primes `3 mod 4` (`{7, 23, 31, 47, 71, 79}`) Center Obstructions and Mod-31 Step Divisibility

This module establishes two families of modular obstructions for `3 × 3` magic squares of squares:

1. **Primitive center non-divisibility for primes `p ≡ 3 (mod 4)` (`{7, 23, 31, 47, 71, 79}`)**:
   Using `PrimeMod4`, if any `p ∈ {7, 23, 31, 47, 71, 79}` divides `R.r11`, it divides all 9 roots
   of `R`; hence `¬ (p ∣ R.r11)` and `¬ ((p : ℤ) ∣ R.toSquare.a11)` for every positive primitive
   `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`).

2. **Fast `decide` local step divisibility in `ZMod 31` and lifting to `ℤ`**:
   Normalizing `C = 1` in `ZMod 31` shows there are 17 normalized survivors `(u, v)`, namely `(0, t)`
   and `(t, 0)` for `t ∈ {0, ±1, ±4, ±7, ±13}`. Consequently, every mod-31 Lucas square of squares
   satisfies the exact identities `u = 0 ∨ v = 0`, `u * v = 0`, and
   `u * v * (u + v) * (u - v) = 0` in `ZMod 31`. Over `ℤ`, `31 ∣ u ∨ 31 ∣ v`, `31 ∣ u * v`, and
   `31` divides the four-step product `u * v * (u + v) * (u - v)`.
-/

namespace MagicSquared.Modular.Mod31And47

open RootSquare3x3

/-! ## Part 1: Primes `p ∈ {7, 23, 31, 47, 71, 79}` and Primitive Center Non-Divisibility -/

/-- No prime `p ≡ 3 (mod 4)` divides `R.r11` for a positive primitive magic square of squares. -/
theorem not_prime_three_mod_four_dvd_primitive_center {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (p ∣ R.r11) := by
  intro hdvd
  have h1 := (primitive_center_primes_one_mod_four R hpos hprim hR).1 p hp hdvd
  omega

/-- No prime `p ≡ 3 (mod 4)` divides `R.toSquare.a11` for a positive primitive magic square. -/
theorem not_prime_three_mod_four_dvd_primitive_center_sq {p : ℕ} (hp : Nat.Prime p)
    (hp3 : p % 4 = 3) (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hR : IsMagicSquareOfSquares R.toSquare) : ¬ ((p : ℤ) ∣ R.toSquare.a11) := by
  intro hdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact not_prime_three_mod_four_dvd_primitive_center hp hp3 R hpos hprim hR
    (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hdvd))

private theorem prime_seven : Nat.Prime 7 := by decide
private theorem prime_twenty_three : Nat.Prime 23 := by decide
private theorem prime_thirty_one : Nat.Prime 31 := by decide
private theorem prime_forty_seven : Nat.Prime 47 := by decide
private theorem prime_seventy_one : Nat.Prime 71 := by decide
private theorem prime_seventy_nine : Nat.Prime 79 := by decide

/-- `7` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_seven_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (7 ∣ R.r11) :=
  not_prime_three_mod_four_dvd_primitive_center prime_seven (by norm_num) R hpos hprim hR

/-- `23` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_twenty_three_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (23 ∣ R.r11) :=
  not_prime_three_mod_four_dvd_primitive_center prime_twenty_three (by norm_num) R hpos hprim hR

/-- `31` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_thirty_one_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (31 ∣ R.r11) :=
  not_prime_three_mod_four_dvd_primitive_center prime_thirty_one (by norm_num) R hpos hprim hR

/-- `47` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_forty_seven_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (47 ∣ R.r11) :=
  not_prime_three_mod_four_dvd_primitive_center prime_forty_seven (by norm_num) R hpos hprim hR

/-- `71` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_seventy_one_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (71 ∣ R.r11) :=
  not_prime_three_mod_four_dvd_primitive_center prime_seventy_one (by norm_num) R hpos hprim hR

/-- `79` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_seventy_nine_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (79 ∣ R.r11) :=
  not_prime_three_mod_four_dvd_primitive_center prime_seventy_nine (by norm_num) R hpos hprim hR

/-- If `31` divides `R.r11` in any magic square of squares `R`, then `31` divides all 9 roots. -/
theorem thirty_one_dvd_all_roots_of_dvd_center (R : RootSquare3x3)
    (hR : IsMagicSquareOfSquares R.toSquare) (hc : 31 ∣ R.r11) : DvdAll 31 R :=
  prime_three_mod_four_dvd_all_roots prime_thirty_one (by norm_num) R hR hc

/-- If `47` divides `R.r11` in any magic square of squares `R`, then `47` divides all 9 roots. -/
theorem forty_seven_dvd_all_roots_of_dvd_center (R : RootSquare3x3)
    (hR : IsMagicSquareOfSquares R.toSquare) (hc : 47 ∣ R.r11) : DvdAll 47 R :=
  prime_three_mod_four_dvd_all_roots prime_forty_seven (by norm_num) R hR hc

/-- Conjunction form: none of `7, 23, 31, 47, 71, 79` divides `R.r11` for primitive `R`. -/
theorem primitive_center_coprime_7_23_31_47_71_79 (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) :
    ¬ (7 ∣ R.r11) ∧ ¬ (23 ∣ R.r11) ∧ ¬ (31 ∣ R.r11) ∧
    ¬ (47 ∣ R.r11) ∧ ¬ (71 ∣ R.r11) ∧ ¬ (79 ∣ R.r11) :=
  ⟨not_seven_dvd_primitive_center R hpos hprim hR,
   not_twenty_three_dvd_primitive_center R hpos hprim hR,
   not_thirty_one_dvd_primitive_center R hpos hprim hR,
   not_forty_seven_dvd_primitive_center R hpos hprim hR,
   not_seventy_one_dvd_primitive_center R hpos hprim hR,
   not_seventy_nine_dvd_primitive_center R hpos hprim hR⟩

/-- List-membership form: for every `p ∈ [7, 23, 31, 47, 71, 79]`, `¬ (p ∣ R.r11)`. -/
theorem not_mem_primes_three_mod_four_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : p ∈ ([7, 23, 31, 47, 71, 79] : List ℕ)) : ¬ (p ∣ R.r11) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_seven_dvd_primitive_center R hpos hprim hR
  · exact not_twenty_three_dvd_primitive_center R hpos hprim hR
  · exact not_thirty_one_dvd_primitive_center R hpos hprim hR
  · exact not_forty_seven_dvd_primitive_center R hpos hprim hR
  · exact not_seventy_one_dvd_primitive_center R hpos hprim hR
  · exact not_seventy_nine_dvd_primitive_center R hpos hprim hR

/-! ## Part 2: Fast Local Step Divisibility in `ZMod 31` -/

/-- `x : ZMod 31` is a square in `ZMod 31` (quadratic residue including `0`). -/
def IsSquareMod31 (x : ZMod 31) : Prop := ∃ r : ZMod 31, x = r ^ 2

/-- Fast lookup for the 16 squares `{0, 1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28}`
in `ZMod 31`. -/
def isSq31 (x : ZMod 31) : Bool :=
  match x.val with
  | 0 | 1 | 2 | 4 | 5 | 7 | 8 | 9 | 10 | 14 | 16 | 18 | 19 | 20 | 25 | 28 => true
  | _ => false

private def sqrt31 (x : ZMod 31) : ZMod 31 :=
  match x.val with
  | 0 => 0 | 1 => 1 | 2 => 8 | 4 => 2 | 5 => 6 | 7 => 10 | 8 => 15 | 9 => 3
  | 10 => 14 | 14 => 13 | 16 => 4 | 18 => 7 | 19 => 9 | 20 => 12 | 25 => 5 | 28 => 11
  | _ => 0

private theorem isSq31_mul_self : ∀ r : Fin 31, isSq31 ((r.1 : ZMod 31) * r.1) = true := by decide
private theorem sqrt31_mul_self :
    ∀ x : Fin 31, isSq31 x.1 = true → sqrt31 x.1 * sqrt31 x.1 = (x.1 : ZMod 31) := by decide
private theorem neg_sq31_eq_zero :
    ∀ x : Fin 31, isSq31 x.1 = true → isSq31 (-(x.1 : ZMod 31)) = true → (x.1 : ZMod 31) = 0 := by
  decide

/-- Equivalence between `isSq31` and `IsSquareMod31`. -/
theorem isSq31_eq_true_iff (x : ZMod 31) : isSq31 x = true ↔ IsSquareMod31 x := by
  constructor
  · intro hx
    have hs := sqrt31_mul_self ⟨x.val, ZMod.val_lt x⟩ (by rwa [ZMod.natCast_zmod_val])
    rw [ZMod.natCast_zmod_val] at hs; exact ⟨sqrt31 x, by rw [sq, hs]⟩
  · rintro ⟨r, rfl⟩; rw [sq, ← ZMod.natCast_zmod_val r]; exact isSq31_mul_self ⟨r.val, ZMod.val_lt r⟩

instance instDecidablePredIsSquareMod31 : DecidablePred IsSquareMod31 :=
  fun x => decidable_of_iff (isSq31 x = true) (isSq31_eq_true_iff x)

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 31`. -/
def AllLucasSquaresMod31 (C u v : ZMod 31) : Prop :=
  IsSquareMod31 (C - u) ∧ IsSquareMod31 (C + u + v) ∧ IsSquareMod31 (C - v) ∧
  IsSquareMod31 (C + u - v) ∧ IsSquareMod31 C ∧ IsSquareMod31 (C - u + v) ∧
  IsSquareMod31 (C + v) ∧ IsSquareMod31 (C - u - v) ∧ IsSquareMod31 (C + u)

/-- Allowed step ratios `t ∈ {0, ±1, ±4, ±7, ±13}` when `C = 1` in `ZMod 31`. -/
def isAllowedStepMod31 (t : ZMod 31) : Bool :=
  match t.val with
  | 0 | 1 | 4 | 7 | 13 | 18 | 24 | 27 | 30 => true
  | _ => false

private theorem isAllowedStepMod31_iff_pair_fin :
    ∀ t : Fin 31, (isSq31 (1 - (t.1 : ZMod 31)) && isSq31 (1 + (t.1 : ZMod 31))) =
      isAllowedStepMod31 t.1 := by decide

private theorem cross31_no_both_nonzero_fin :
    ∀ u : Fin 31, isAllowedStepMod31 u.1 = true → (u.1 : ZMod 31) ≠ 0 →
      ∀ v : Fin 31, isAllowedStepMod31 v.1 = true → (v.1 : ZMod 31) ≠ 0 →
        (isSq31 (1 + (u.1 : ZMod 31) + v.1) && isSq31 (1 + (u.1 : ZMod 31) - v.1) &&
         isSq31 (1 - (u.1 : ZMod 31) + v.1) && isSq31 (1 - (u.1 : ZMod 31) - v.1)) = false := by
  decide

private theorem sq_mul_sq (k : ZMod 31) {x : ZMod 31} (h : IsSquareMod31 x) :
    IsSquareMod31 (k ^ 2 * x) := by
  rcases h with ⟨r, rfl⟩; exact ⟨k * r, (mul_pow k r 2).symm⟩

private theorem scale_lucas31 {C u v : ZMod 31} (k : ZMod 31) (h : AllLucasSquaresMod31 C u v) :
    AllLucasSquaresMod31 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨by simpa [mul_sub] using sq_mul_sq k h0,
    by simpa [mul_add] using sq_mul_sq k h1, by simpa [mul_sub] using sq_mul_sq k h2,
    by simpa [mul_add, mul_sub] using sq_mul_sq k h3, sq_mul_sq k h4,
    by simpa [mul_add, mul_sub] using sq_mul_sq k h5, by simpa [mul_add] using sq_mul_sq k h6,
    by simpa [mul_sub] using sq_mul_sq k h7, by simpa [mul_add] using sq_mul_sq k h8⟩

/-- When `C = 0` in `ZMod 31`, the unique Lucas survivor is `(0, 0)`. -/
theorem allLucasSquaresMod31_zero_iff (u v : ZMod 31) :
    AllLucasSquaresMod31 0 u v ↔ u = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨h00, _, h02, _, _, _, h20, _, h22⟩
    simp only [zero_sub, zero_add, ← isSq31_eq_true_iff] at h00 h02 h20 h22
    have hu := neg_sq31_eq_zero ⟨u.val, ZMod.val_lt u⟩
      (by simpa [ZMod.natCast_zmod_val] using h22) (by simpa [ZMod.natCast_zmod_val] using h00)
    have hv := neg_sq31_eq_zero ⟨v.val, ZMod.val_lt v⟩
      (by simpa [ZMod.natCast_zmod_val] using h20) (by simpa [ZMod.natCast_zmod_val] using h02)
    rw [ZMod.natCast_zmod_val] at hu hv; exact ⟨hu, hv⟩
  · rintro ⟨rfl, rfl⟩; have h0 : IsSquareMod31 0 := ⟨0, by ring⟩; unfold AllLucasSquaresMod31; simp [h0]

/-- Exact survivor law at normalized center `C = 1` in `ZMod 31`: one of `u, v` is `0` and the
other lies in `{0, ±1, ±4, ±7, ±13}`. -/
theorem allLucasSquaresMod31_one_iff (u v : ZMod 31) :
    AllLucasSquaresMod31 1 u v ↔
      (u = 0 ∧ isAllowedStepMod31 v = true) ∨ (v = 0 ∧ isAllowedStepMod31 u = true) := by
  have pair31 : ∀ t : ZMod 31, (isSq31 (1 - t) && isSq31 (1 + t)) = isAllowedStepMod31 t := fun t => by
    simpa [ZMod.natCast_zmod_val] using isAllowedStepMod31_iff_pair_fin ⟨t.val, ZMod.val_lt t⟩
  constructor
  · rintro ⟨h00, h01, h02, h10, _, h12, h20, h21, h22⟩
    simp only [← isSq31_eq_true_iff] at h00 h01 h02 h10 h12 h20 h21 h22
    have hu_ax : isAllowedStepMod31 u = true := by rw [← pair31 u, Bool.and_eq_true]; exact ⟨h00, h22⟩
    have hv_ax : isAllowedStepMod31 v = true := by rw [← pair31 v, Bool.and_eq_true]; exact ⟨h02, h20⟩
    by_cases hu : u = 0
    · exact Or.inl ⟨hu, hv_ax⟩
    · by_cases hv : v = 0
      · exact Or.inr ⟨hv, hu_ax⟩
      · exfalso
        have hf := cross31_no_both_nonzero_fin ⟨u.val, ZMod.val_lt u⟩
          (by simpa [ZMod.natCast_zmod_val] using hu_ax) (by simpa [ZMod.natCast_zmod_val] using hu)
          ⟨v.val, ZMod.val_lt v⟩
          (by simpa [ZMod.natCast_zmod_val] using hv_ax) (by simpa [ZMod.natCast_zmod_val] using hv)
        simp [ZMod.natCast_zmod_val, h01, h10, h12, h21] at hf
  · have h1 : IsSquareMod31 1 := ⟨1, by ring⟩
    rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · rw [← pair31, Bool.and_eq_true, isSq31_eq_true_iff, isSq31_eq_true_iff] at hv
      unfold AllLucasSquaresMod31
      simpa [sub_eq_add_neg, add_assoc] using (⟨h1, hv.2, hv.1, hv.1, h1, hv.2, hv.2, hv.1, h1⟩ :
        IsSquareMod31 1 ∧ IsSquareMod31 (1 + v) ∧ IsSquareMod31 (1 - v) ∧
        IsSquareMod31 (1 - v) ∧ IsSquareMod31 1 ∧ IsSquareMod31 (1 + v) ∧
        IsSquareMod31 (1 + v) ∧ IsSquareMod31 (1 - v) ∧ IsSquareMod31 1)
    · rw [← pair31, Bool.and_eq_true, isSq31_eq_true_iff, isSq31_eq_true_iff] at hu
      unfold AllLucasSquaresMod31
      simpa [sub_eq_add_neg, add_assoc] using (⟨hu.1, hu.2, h1, hu.2, h1, hu.1, h1, hu.1, hu.2⟩ :
        IsSquareMod31 (1 - u) ∧ IsSquareMod31 (1 + u) ∧ IsSquareMod31 1 ∧
        IsSquareMod31 (1 + u) ∧ IsSquareMod31 1 ∧ IsSquareMod31 (1 - u) ∧
        IsSquareMod31 1 ∧ IsSquareMod31 (1 - u) ∧ IsSquareMod31 (1 + u))

/-- In `ZMod 31`, every Lucas square of squares satisfies `u = 0 ∨ v = 0`. -/
theorem lucas_mod31_u_eq_zero_or_v_eq_zero (C u v : ZMod 31) (h : AllLucasSquaresMod31 C u v) :
    u = 0 ∨ v = 0 := by
  by_cases hC : C = 0
  · subst hC; exact Or.inl ((allLucasSquaresMod31_zero_iff u v).mp h).1
  · haveI : Fact (Nat.Prime 31) := ⟨prime_thirty_one⟩
    rcases h.2.2.2.2.1 with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
    have hscaled := scale_lucas31 c⁻¹ h
    have h1 : (c⁻¹) ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]
    rw [h1] at hscaled
    have hinv : (c⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
    rcases (allLucasSquaresMod31_one_iff _ _).mp hscaled with ⟨hu0, _⟩ | ⟨hv0, _⟩
    · exact Or.inl ((mul_eq_zero.mp hu0).resolve_left hinv)
    · exact Or.inr ((mul_eq_zero.mp hv0).resolve_left hinv)

/-- Exact polynomial identity in `ZMod 31`: `u * v = 0` on all Lucas squares of squares. -/
theorem lucas_mod31_uv_eq_zero (C u v : ZMod 31) (h : AllLucasSquaresMod31 C u v) : u * v = 0 := by
  rcases lucas_mod31_u_eq_zero_or_v_eq_zero C u v h with rfl | rfl <;> ring

/-- Exact four-step product identity in `ZMod 31`: `u * v * (u + v) * (u - v) = 0`. -/
theorem lucas_mod31_step_prod_eq_zero (C u v : ZMod 31) (h : AllLucasSquaresMod31 C u v) :
    u * v * (u + v) * (u - v) = 0 := by
  rcases lucas_mod31_u_eq_zero_or_v_eq_zero C u v h with rfl | rfl <;> ring

/-! ## Part 3: Lifting Mod-31 Step Divisibility to `ℤ` and `Square3x3` -/

private theorem sq_entry {C u v : ℤ} (h : AllPositiveSquares (lucasSquare C u v))
    (i j : Fin 3) : IsSquareMod31 (((lucasSquare C u v).entry i j : ℤ) : ZMod 31) := by
  rcases ((allPositiveSquares_iff_entry _).mp h i j).2 with ⟨r, hr⟩
  exact ⟨r, by rw [hr]; push_cast; rfl⟩

/-- Reducing a positive-square Lucas square modulo 31 yields an `AllLucasSquaresMod31` tuple. -/
theorem allLucasSquaresMod31_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod31 (C : ZMod 31) (u : ZMod 31) (v : ZMod 31) :=
  ⟨by simpa [Square3x3.entry, lucasSquare] using sq_entry h 0 0,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 0 1,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 0 2,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 1 0,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 1 1,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 1 2,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 2 0,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 2 1,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry h 2 2⟩

/-- In any integer Lucas square of positive squares, `31 ∣ u` or `31 ∣ v`. -/
theorem thirty_one_dvd_u_or_v_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) : (31 : ℤ) ∣ u ∨ (31 : ℤ) ∣ v := by
  rcases lucas_mod31_u_eq_zero_or_v_eq_zero (C : ZMod 31) (u : ZMod 31) (v : ZMod 31)
      (allLucasSquaresMod31_of_allPositiveSquares C u v h) with hu | hv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 31).mp hu)
  · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd v 31).mp hv)

/-- In any integer Lucas square of positive squares, `31 ∣ u * v`. -/
theorem thirty_one_dvd_mul_uv_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) : (31 : ℤ) ∣ u * v := by
  rcases thirty_one_dvd_u_or_v_of_allPositiveSquares C u v h with hu | hv
  · exact dvd_mul_of_dvd_left hu v
  · exact dvd_mul_of_dvd_right hv u

/-- In any integer Lucas square of positive squares, `31 ∣ u * v * (u + v) * (u - v)`. -/
theorem thirty_one_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) : (31 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (thirty_one_dvd_mul_uv_of_allPositiveSquares C u v h) _) _

/-- In any `3 × 3` magic square of squares `S`, `31 ∣ (S.a22 - S.a11) ∨ 31 ∣ (S.a20 - S.a11)`. -/
theorem magicSquare_thirty_one_dvd_u_or_v (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (31 : ℤ) ∣ (S.a22 - S.a11) ∨ (31 : ℤ) ∣ (S.a20 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hpos
  exact thirty_one_dvd_u_or_v_of_allPositiveSquares S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

/-- In any `3 × 3` magic square of squares `S`, `31` divides the four-step product. -/
theorem magicSquare_thirty_one_dvd_step_prod (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (31 : ℤ) ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have ha01 := congrArg Square3x3.a01 hS; have ha10 := congrArg Square3x3.a10 hS
  dsimp [lucasSquare] at ha01 ha10
  have e01 : (S.a22 - S.a11) + (S.a20 - S.a11) = S.a01 - S.a11 := by linarith
  have e10 : (S.a22 - S.a11) - (S.a20 - S.a11) = S.a10 - S.a11 := by linarith
  rw [← e01, ← e10]; rw [hS] at hpos
  exact thirty_one_dvd_step_prod_of_allPositiveSquares S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

end MagicSquared.Modular.Mod31And47
