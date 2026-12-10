import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.PrimeMod4
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Primes `71` and `79` (`p ≡ 7 mod 8`, `p ≡ 3 mod 4`): Center Exclusions, Survivor Counts, and Edge Dichotomy

Both `71` and `79` satisfy `p % 8 = 7` and `p % 4 = 3` (`2` is a quadratic residue while `-1` is not):
1. **Primitive center exclusions (`PrimeMod4`)**: `¬ (71 ∣ R.r11)` and `¬ (79 ∣ R.r11)` on any
   positive primitive magic square of squares (`R.r11` is coprime to `71 * 79 = 5609`).
2. **Exact `C = 1` survivor classifications and counts (`65` each)**:
   - `ZMod 71`: `37` axis + `12` diagonal (`{±18, ±24, ±35}`) + `16` off-diagonal (`D₄` orbits of
     `(14, 15)` and `(23, 24)`) = **`65`** survivors. `(1, 14, 15)` has `Nodup` and nonzero step product,
     so `71` does not unconditionally divide `u * v * (u + v) * (u - v)` locally.
   - `ZMod 79`: `41` axis + `8` diagonal (`{±4, ±15}`) + `16` off-diagonal (`D₄` orbits of `(7, 8)`
     and `(30, 31)`) = **`65`** survivors. Both `(1, 7, 8)` and `(1, 30, 31)` have `Nodup` and nonzero
     step product, so `79` does not unconditionally divide `u * v * (u + v) * (u - v)` locally.
3. **Universal step-or-edge-entry divisibility**: Every off-diagonal survivor satisfies `u ± v = ±C`
   (an edge entry vanishes), so over `ℤ` each `p ∈ {71, 79}` divides `u * v * (u + v) * (u - v)` or
   divides the edge-entry product `S.a01 * S.a10 * S.a12 * S.a21` (hence divides one of the 4 edge entries).
-/

namespace MagicSquared.Modular.Mod71And79

open RootSquare3x3

/-! ## Part 1: Primes `71` and `79` (`p % 8 = 7`, `p % 4 = 3`) and Primitive Center Exclusions -/

theorem prime_seventy_one : Nat.Prime 71 ∧ 71 % 8 = 7 ∧ 71 % 4 = 3 := by decide
theorem prime_seventy_nine : Nat.Prime 79 ∧ 79 % 8 = 7 ∧ 79 % 4 = 3 := by decide

local instance : Fact (Nat.Prime 71) := ⟨prime_seventy_one.1⟩
local instance : Fact (Nat.Prime 79) := ⟨prime_seventy_nine.1⟩

private theorem neg_one_not_sq71 : ∀ r : ZMod 71, (-1 : ZMod 71) ≠ r * r := by decide
private theorem neg_one_not_sq79 : ∀ r : ZMod 79, (-1 : ZMod 79) ≠ r * r := by decide

/-- `2 = 12²` is a quadratic residue in `ZMod 71`, while `-1` is not. -/
theorem zmod71_two_sq_and_neg_one_nonsq :
    IsSquare (2 : ZMod 71) ∧ ¬ IsSquare (-1 : ZMod 71) :=
  ⟨⟨12, by decide⟩, fun ⟨r, hr⟩ => neg_one_not_sq71 r hr⟩

/-- `2 = 9²` is a quadratic residue in `ZMod 79`, while `-1` is not. -/
theorem zmod79_two_sq_and_neg_one_nonsq :
    IsSquare (2 : ZMod 79) ∧ ¬ IsSquare (-1 : ZMod 79) :=
  ⟨⟨9, by decide⟩, fun ⟨r, hr⟩ => neg_one_not_sq79 r hr⟩

/-- If `71 ∣ R.r11` in any magic square of squares `R`, then `71` divides all 9 roots. -/
theorem seventy_one_dvd_all_roots_of_dvd_center (R : RootSquare3x3)
    (hR : IsMagicSquareOfSquares R.toSquare) (hc : 71 ∣ R.r11) : DvdAll 71 R :=
  prime_three_mod_four_dvd_all_roots prime_seventy_one.1 prime_seventy_one.2.2 R hR hc

/-- If `79 ∣ R.r11` in any magic square of squares `R`, then `79` divides all 9 roots. -/
theorem seventy_nine_dvd_all_roots_of_dvd_center (R : RootSquare3x3)
    (hR : IsMagicSquareOfSquares R.toSquare) (hc : 79 ∣ R.r11) : DvdAll 79 R :=
  prime_three_mod_four_dvd_all_roots prime_seventy_nine.1 prime_seventy_nine.2.2 R hR hc

/-- `71` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_seventy_one_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (71 ∣ R.r11) := fun hd =>
  absurd ((primitive_center_primes_one_mod_four R hpos hprim hR).1 71 prime_seventy_one.1 hd)
    (by norm_num)

/-- `79` does not divide `R.r11` for any positive primitive magic square of squares `R`. -/
theorem not_seventy_nine_dvd_primitive_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) : ¬ (79 ∣ R.r11) := fun hd =>
  absurd ((primitive_center_primes_one_mod_four R hpos hprim hR).1 79 prime_seventy_nine.1 hd)
    (by norm_num)

/-- Neither `71` nor `79` divides the squared center entry `R.toSquare.a11` on primitives. -/
theorem not_71_or_79_dvd_primitive_center_sq (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) :
    ¬ ((71 : ℤ) ∣ R.toSquare.a11) ∧ ¬ ((79 : ℤ) ∣ R.toSquare.a11) := by
  have hp71 : Prime (71 : ℤ) := Nat.prime_iff_prime_int.mp prime_seventy_one.1
  have hp79 : Prime (79 : ℤ) := Nat.prime_iff_prime_int.mp prime_seventy_nine.1
  exact ⟨fun hd => not_seventy_one_dvd_primitive_center R hpos hprim hR
      (Int.natCast_dvd_natCast.mp (hp71.dvd_of_dvd_pow hd)),
    fun hd => not_seventy_nine_dvd_primitive_center R hpos hprim hR
      (Int.natCast_dvd_natCast.mp (hp79.dvd_of_dvd_pow hd))⟩

/-- On any positive primitive magic square of squares, `R.r11` is coprime to `71`, `79`, and `5609`. -/
theorem primitive_center_coprime_71_79_5609 (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) :
    Nat.Coprime R.r11 71 ∧ Nat.Coprime R.r11 79 ∧ Nat.Coprime R.r11 5609 := by
  have c71 := (prime_seventy_one.1.coprime_iff_not_dvd.mpr
    (not_seventy_one_dvd_primitive_center R hpos hprim hR)).symm
  have c79 := (prime_seventy_nine.1.coprime_iff_not_dvd.mpr
    (not_seventy_nine_dvd_primitive_center R hpos hprim hR)).symm
  exact ⟨c71, c79, (show 71 * 79 = 5609 by norm_num) ▸ c71.mul_right c79⟩

/-! ## Part 2: Exact Local Analysis in `ZMod 71` (`C = 1` Survivor Count = `65`) -/

def IsSquareMod71 (x : ZMod 71) : Prop := ∃ r : ZMod 71, x = r ^ 2

def isSq71 (x : ZMod 71) : Bool := ((0x1164729716b1d977f >>> x.val) &&& 1) == 1

private def sqrtTable71 : List (ZMod 71) :=
  [0, 1, 12, 28, 2, 17, 19, 0, 24, 3, 9, 0, 15, 0, 0, 21, 4, 0, 35, 27, 34, 0, 0, 0,
   33, 5, 0, 13, 0, 10, 32, 0, 23, 0, 0, 0, 6, 26, 31, 0, 18, 0, 0, 16, 0, 20, 0, 0,
   30, 7, 11, 0, 0, 0, 14, 0, 0, 25, 22, 0, 29, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]

private theorem isSq71_sq : ∀ r : ZMod 71, isSq71 (r ^ 2) = true := by decide
private theorem sqrt71_spec :
    ∀ x : ZMod 71, isSq71 x = true → x = (sqrtTable71.getD x.val 0) ^ 2 := by decide
private theorem neg_sq71_eq_zero :
    ∀ x : ZMod 71, isSq71 x = true → isSq71 (-x) = true → x = 0 := by decide

theorem isSq71_eq_true_iff (x : ZMod 71) : isSq71 x = true ↔ IsSquareMod71 x :=
  ⟨fun h => ⟨sqrtTable71.getD x.val 0, sqrt71_spec x h⟩, fun ⟨r, hr⟩ => hr ▸ isSq71_sq r⟩

instance instDecidablePredIsSquareMod71 : DecidablePred IsSquareMod71 :=
  fun x => decidable_of_iff (isSq71 x = true) (isSq71_eq_true_iff x)

def lucasEntriesMod71 (C u v : ZMod 71) : List (ZMod 71) :=
  [C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u]

def AllLucasSquaresMod71 (C u v : ZMod 71) : Prop :=
  IsSquareMod71 (C - u) ∧ IsSquareMod71 (C + u + v) ∧ IsSquareMod71 (C - v) ∧
  IsSquareMod71 (C + u - v) ∧ IsSquareMod71 C ∧ IsSquareMod71 (C - u + v) ∧
  IsSquareMod71 (C + v) ∧ IsSquareMod71 (C - u - v) ∧ IsSquareMod71 (C + u)

def allLucasSq71Bool (C u v : ZMod 71) : Bool :=
  isSq71 (C - u) && isSq71 (C + u + v) && isSq71 (C - v) &&
  isSq71 (C + u - v) && isSq71 C && isSq71 (C - u + v) &&
  isSq71 (C + v) && isSq71 (C - u - v) && isSq71 (C + u)

theorem allLucasSq71Bool_eq_true_iff (C u v : ZMod 71) :
    allLucasSq71Bool C u v = true ↔ AllLucasSquaresMod71 C u v := by
  simp only [allLucasSq71Bool, AllLucasSquaresMod71, Bool.and_eq_true, isSq71_eq_true_iff, and_assoc]

instance instDecidableAllLucasSquaresMod71 (C u v : ZMod 71) :
    Decidable (AllLucasSquaresMod71 C u v) :=
  decidable_of_iff _ (allLucasSq71Bool_eq_true_iff C u v)

def allowedSteps71 : List (ZMod 71) :=
  [0, 1, 8, 14, 15, 18, 23, 24, 29, 35, 36, 42, 47, 48, 53, 56, 57, 63, 70]

def isAllowedStep71 (t : ZMod 71) : Bool := decide (t ∈ allowedSteps71)

/-- Exact predicate for the 65 normalized `C = 1` survivors in `ZMod 71`. -/
def isC1Survivor71 (u v : ZMod 71) : Bool :=
  (u == 0 && isAllowedStep71 v) || (v == 0 && isAllowedStep71 u) ||
  ((u == 18 || u == -18) && (v == 18 || v == -18)) ||
  ((u == 24 || u == -24) && (v == 24 || v == -24)) ||
  ((u == 35 || u == -35) && (v == 35 || v == -35)) ||
  (((u == 14 || u == -14) && (v == 15 || v == -15)) ||
   ((u == 15 || u == -15) && (v == 14 || v == -14))) ||
  (((u == 23 || u == -23) && (v == 24 || v == -24)) ||
   ((u == 24 || u == -24) && (v == 23 || v == -23)))

private theorem mem_allowedSteps71_iff :
    ∀ t : ZMod 71, t ∈ allowedSteps71 ↔ (isSq71 (1 - t) && isSq71 (1 + t)) = true := by decide

private theorem c1_grid_eq_71 :
    (allowedSteps71.all fun u => allowedSteps71.all fun v =>
      allLucasSq71Bool 1 u v == isC1Survivor71 u v) = true := by decide

private theorem c1_survivor71_imp_allowed :
    ∀ t : ZMod 71, (t == 0 || t == 18 || t == -18 || t == 24 || t == -24 || t == 35 || t == -35 ||
      t == 14 || t == -14 || t == 15 || t == -15 || t == 23 || t == -23) = true →
      t ∈ allowedSteps71 := by decide

/-- Exact `C = 1` survivor classification in `ZMod 71`. -/
theorem allLucasSquaresMod71_one_iff (u v : ZMod 71) :
    AllLucasSquaresMod71 1 u v ↔ isC1Survivor71 u v = true := by
  rw [← allLucasSq71Bool_eq_true_iff]
  constructor
  · intro h
    have hu : u ∈ allowedSteps71 := (mem_allowedSteps71_iff u).mpr (by
      simp only [allLucasSq71Bool, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1.1.1.1.1.1.1, h.2⟩)
    have hv : v ∈ allowedSteps71 := (mem_allowedSteps71_iff v).mpr (by
      simp only [allLucasSq71Bool, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1.1.1.1.1.2, h.1.1.2⟩)
    have hgrid := List.all_eq_true.mp (List.all_eq_true.mp c1_grid_eq_71 u hu) v hv
    rwa [beq_iff_eq, h, eq_comm] at hgrid
  · intro hs
    have hmem : u ∈ allowedSteps71 ∧ v ∈ allowedSteps71 := by
      unfold isC1Survivor71 isAllowedStep71 at hs
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      rcases hs with ((((((⟨rfl, hv⟩ | ⟨rfl, hu⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩) |
          (⟨hu, hv⟩ | ⟨hu, hv⟩)) | (⟨hu, hv⟩ | ⟨hu, hv⟩))
      · exact ⟨c1_survivor71_imp_allowed 0 (by decide), hv⟩
      · exact ⟨hu, c1_survivor71_imp_allowed 0 (by decide)⟩
      all_goals exact ⟨by rcases hu with rfl | rfl <;> exact c1_survivor71_imp_allowed _ (by decide),
                       by rcases hv with rfl | rfl <;> exact c1_survivor71_imp_allowed _ (by decide)⟩
    have hgrid := List.all_eq_true.mp (List.all_eq_true.mp c1_grid_eq_71 u hmem.1) v hmem.2
    rwa [beq_iff_eq, hs] at hgrid

/-- Exact survivor count at normalized center `C = 1` in `ZMod 71`: `65` pairs `(u, v)`. -/
theorem card_allLucasSquaresMod71_center_one :
    (Finset.univ.filter (fun p : ZMod 71 × ZMod 71 => AllLucasSquaresMod71 1 p.1 p.2)).card = 65 := by
  let A : Finset (ZMod 71) := allowedSteps71.toFinset
  let S : Finset (ZMod 71 × ZMod 71) := (A ×ˢ A).filter (fun p => allLucasSq71Bool 1 p.1 p.2 = true)
  have hcard : S.card = 65 := by decide
  suffices h : Finset.univ.filter (fun p : ZMod 71 × ZMod 71 => AllLucasSquaresMod71 1 p.1 p.2) = S by
    rw [h, hcard]
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, A, Finset.mem_product,
    List.mem_toFinset, mem_allowedSteps71_iff, ← allLucasSq71Bool_eq_true_iff]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have h' := h
  simp only [allLucasSq71Bool, Bool.and_eq_true] at h' ⊢
  exact ⟨⟨h'.1.1.1.1.1.1.1.1, h'.2⟩, ⟨h'.1.1.1.1.1.1.2, h'.1.1.2⟩⟩

/-- Local non-divisibility witness in `ZMod 71`: `(C, u, v) = (1, 14, 15)` has `Nodup` and
`u * v * (u + v) * (u - v) ≠ 0`. -/
theorem mod71_nodup_nonzero_step_prod_witness :
    AllLucasSquaresMod71 1 14 15 ∧ (lucasEntriesMod71 1 14 15).Nodup ∧
    ((14 : ZMod 71) * 15 * (14 + 15) * (14 - 15) ≠ 0) := by
  rw [← allLucasSq71Bool_eq_true_iff]; exact ⟨by decide, by decide, by decide⟩

theorem allLucasSquaresMod71_zero_iff (u v : ZMod 71) :
    AllLucasSquaresMod71 0 u v ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun ⟨h00, _, h02, _, _, _, h20, _, h22⟩ => ?_, ?_⟩
  · simp only [zero_sub, zero_add, ← isSq71_eq_true_iff] at h00 h02 h20 h22
    exact ⟨neg_sq71_eq_zero u h22 h00, neg_sq71_eq_zero v h20 h02⟩
  · rintro ⟨rfl, rfl⟩; have h0 : IsSquareMod71 0 := ⟨0, by ring⟩; unfold AllLucasSquaresMod71; simp [h0]

private theorem scale_lucas71 {C u v : ZMod 71} (k : ZMod 71) (h : AllLucasSquaresMod71 C u v) :
    AllLucasSquaresMod71 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  have sq_mul : ∀ {x : ZMod 71}, IsSquareMod71 x → IsSquareMod71 (k ^ 2 * x) := by
    rintro _ ⟨r, rfl⟩; exact ⟨k * r, (mul_pow k r 2).symm⟩
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨by simpa [mul_sub] using sq_mul h0, by simpa [mul_add] using sq_mul h1,
    by simpa [mul_sub] using sq_mul h2, by simpa [mul_add, mul_sub] using sq_mul h3, sq_mul h4,
    by simpa [mul_add, mul_sub] using sq_mul h5, by simpa [mul_add] using sq_mul h6,
    by simpa [mul_sub] using sq_mul h7, by simpa [mul_add] using sq_mul h8⟩

private theorem c1_step_or_edge_zero_71 :
    (allowedSteps71.all fun u => allowedSteps71.all fun v =>
      (!allLucasSq71Bool 1 u v) ||
      ((u * v * (u + v) * (u - v) == 0) ||
       ((1 + u + v) * (1 + u - v) * (1 - u + v) * (1 - u - v) == 0))) = true := by decide

/-- Universal `ZMod 71` dichotomy: every survivor has vanishing step product or vanishing edge product. -/
theorem lucas_mod71_step_or_edge_zero (C u v : ZMod 71) (h : AllLucasSquaresMod71 C u v) :
    u * v * (u + v) * (u - v) = 0 ∨
    (C + u + v) * (C + u - v) * (C - u + v) * (C - u - v) = 0 := by
  by_cases hC : C = 0
  · subst hC; rcases (allLucasSquaresMod71_zero_iff u v).mp h with ⟨rfl, rfl⟩; exact Or.inl (by ring)
  · rcases h.2.2.2.2.1 with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
    have hsc := scale_lucas71 c⁻¹ h
    rw [show (c⁻¹) ^ 2 * c ^ 2 = 1 by rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]] at hsc
    set u' := (c⁻¹) ^ 2 * u; set v' := (c⁻¹) ^ 2 * v
    have hrec : ∀ x : ZMod 71, x = c ^ 2 * ((c⁻¹) ^ 2 * x) := fun x => by
      calc x = (c * c⁻¹) ^ 2 * x := by rw [mul_inv_cancel₀ hc, one_pow, one_mul]
        _ = c ^ 2 * ((c⁻¹) ^ 2 * x) := by ring
    have hb := (allLucasSq71Bool_eq_true_iff 1 u' v').mpr hsc
    have hu' : u' ∈ allowedSteps71 := (mem_allowedSteps71_iff u').mpr (by
      simp only [allLucasSq71Bool, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1.1.1.1.1.1.1.1, hb.2⟩)
    have hv' : v' ∈ allowedSteps71 := (mem_allowedSteps71_iff v').mpr (by
      simp only [allLucasSq71Bool, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1.1.1.1.1.1.2, hb.1.1.2⟩)
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp c1_step_or_edge_zero_71 u' hu') v' hv'
    simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with hs0 | he0
    · exact Or.inl (by rw [hrec u, hrec v]; calc
        (c ^ 2 * u') * (c ^ 2 * v') * (c ^ 2 * u' + c ^ 2 * v') * (c ^ 2 * u' - c ^ 2 * v')
          = c ^ 8 * (u' * v' * (u' + v') * (u' - v')) := by ring
        _ = 0 := by rw [hs0, mul_zero])
    · exact Or.inr (by rw [hrec u, hrec v]; calc
        (c ^ 2 + c ^ 2 * u' + c ^ 2 * v') * (c ^ 2 + c ^ 2 * u' - c ^ 2 * v') *
        (c ^ 2 - c ^ 2 * u' + c ^ 2 * v') * (c ^ 2 - c ^ 2 * u' - c ^ 2 * v')
          = c ^ 8 * ((1 + u' + v') * (1 + u' - v') * (1 - u' + v') * (1 - u' - v')) := by ring
        _ = 0 := by rw [he0, mul_zero])

/-! ## Part 3: Exact Local Analysis in `ZMod 79` (`C = 1` Survivor Count = `65`) -/

def IsSquareMod79 (x : ZMod 79) : Prop := ∃ r : ZMod 79, x = r ^ 2

def isSq79 (x : ZMod 79) : Bool := ((0x130b409e755186fd2f37 >>> x.val) &&& 1) == 1

private def sqrtTable79 : List (ZMod 79) :=
  [0, 1, 9, 0, 2, 20, 0, 0, 18, 3, 22, 13, 0, 31, 0, 0, 4, 0, 27, 16, 39, 10, 38, 24, 0, 5, 37,
   0, 0, 0, 0, 30, 36, 0, 0, 0, 6, 0, 14, 0, 35, 0, 11, 0, 26, 19, 21, 0, 0, 7, 34, 29, 17, 0,
   0, 23, 0, 0, 0, 0, 0, 0, 33, 0, 8, 12, 0, 15, 0, 0, 0, 0, 25, 28, 0, 0, 32, 0, 0]

private theorem isSq79_sq : ∀ r : ZMod 79, isSq79 (r ^ 2) = true := by decide
private theorem sqrt79_spec :
    ∀ x : ZMod 79, isSq79 x = true → x = (sqrtTable79.getD x.val 0) ^ 2 := by decide
private theorem neg_sq79_eq_zero :
    ∀ x : ZMod 79, isSq79 x = true → isSq79 (-x) = true → x = 0 := by decide

theorem isSq79_eq_true_iff (x : ZMod 79) : isSq79 x = true ↔ IsSquareMod79 x :=
  ⟨fun h => ⟨sqrtTable79.getD x.val 0, sqrt79_spec x h⟩, fun ⟨r, hr⟩ => hr ▸ isSq79_sq r⟩

instance instDecidablePredIsSquareMod79 : DecidablePred IsSquareMod79 :=
  fun x => decidable_of_iff (isSq79 x = true) (isSq79_eq_true_iff x)

def lucasEntriesMod79 (C u v : ZMod 79) : List (ZMod 79) :=
  [C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u]

def AllLucasSquaresMod79 (C u v : ZMod 79) : Prop :=
  IsSquareMod79 (C - u) ∧ IsSquareMod79 (C + u + v) ∧ IsSquareMod79 (C - v) ∧
  IsSquareMod79 (C + u - v) ∧ IsSquareMod79 C ∧ IsSquareMod79 (C - u + v) ∧
  IsSquareMod79 (C + v) ∧ IsSquareMod79 (C - u - v) ∧ IsSquareMod79 (C + u)

def allLucasSq79Bool (C u v : ZMod 79) : Bool :=
  isSq79 (C - u) && isSq79 (C + u + v) && isSq79 (C - v) &&
  isSq79 (C + u - v) && isSq79 C && isSq79 (C - u + v) &&
  isSq79 (C + v) && isSq79 (C - u - v) && isSq79 (C + u)

theorem allLucasSq79Bool_eq_true_iff (C u v : ZMod 79) :
    allLucasSq79Bool C u v = true ↔ AllLucasSquaresMod79 C u v := by
  simp only [allLucasSq79Bool, AllLucasSquaresMod79, Bool.and_eq_true, isSq79_eq_true_iff, and_assoc]

instance instDecidableAllLucasSquaresMod79 (C u v : ZMod 79) :
    Decidable (AllLucasSquaresMod79 C u v) :=
  decidable_of_iff _ (allLucasSq79Bool_eq_true_iff C u v)

def allowedSteps79 : List (ZMod 79) :=
  [0, 1, 4, 7, 8, 15, 18, 25, 30, 31, 35, 44, 48, 49, 54, 61, 64, 71, 72, 75, 78]

def isAllowedStep79 (t : ZMod 79) : Bool := decide (t ∈ allowedSteps79)

/-- Exact predicate for the 65 normalized `C = 1` survivors in `ZMod 79`. -/
def isC1Survivor79 (u v : ZMod 79) : Bool :=
  (u == 0 && isAllowedStep79 v) || (v == 0 && isAllowedStep79 u) ||
  ((u == 4 || u == -4) && (v == 4 || v == -4)) ||
  ((u == 15 || u == -15) && (v == 15 || v == -15)) ||
  (((u == 7 || u == -7) && (v == 8 || v == -8)) ||
   ((u == 8 || u == -8) && (v == 7 || v == -7))) ||
  (((u == 30 || u == -30) && (v == 31 || v == -31)) ||
   ((u == 31 || u == -31) && (v == 30 || v == -30)))

private theorem mem_allowedSteps79_iff :
    ∀ t : ZMod 79, t ∈ allowedSteps79 ↔ (isSq79 (1 - t) && isSq79 (1 + t)) = true := by decide

private theorem c1_grid_eq_79 :
    (allowedSteps79.all fun u => allowedSteps79.all fun v =>
      allLucasSq79Bool 1 u v == isC1Survivor79 u v) = true := by decide

private theorem c1_survivor79_imp_allowed :
    ∀ t : ZMod 79, (t == 0 || t == 4 || t == -4 || t == 15 || t == -15 ||
      t == 7 || t == -7 || t == 8 || t == -8 || t == 30 || t == -30 || t == 31 || t == -31) = true →
      t ∈ allowedSteps79 := by decide

/-- Exact `C = 1` survivor classification in `ZMod 79`. -/
theorem allLucasSquaresMod79_one_iff (u v : ZMod 79) :
    AllLucasSquaresMod79 1 u v ↔ isC1Survivor79 u v = true := by
  rw [← allLucasSq79Bool_eq_true_iff]
  constructor
  · intro h
    have hu : u ∈ allowedSteps79 := (mem_allowedSteps79_iff u).mpr (by
      simp only [allLucasSq79Bool, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1.1.1.1.1.1.1, h.2⟩)
    have hv : v ∈ allowedSteps79 := (mem_allowedSteps79_iff v).mpr (by
      simp only [allLucasSq79Bool, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1.1.1.1.1.2, h.1.1.2⟩)
    have hgrid := List.all_eq_true.mp (List.all_eq_true.mp c1_grid_eq_79 u hu) v hv
    rwa [beq_iff_eq, h, eq_comm] at hgrid
  · intro hs
    have hmem : u ∈ allowedSteps79 ∧ v ∈ allowedSteps79 := by
      unfold isC1Survivor79 isAllowedStep79 at hs
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      rcases hs with (((((⟨rfl, hv⟩ | ⟨rfl, hu⟩) | ⟨hu, hv⟩) | ⟨hu, hv⟩) |
          (⟨hu, hv⟩ | ⟨hu, hv⟩)) | (⟨hu, hv⟩ | ⟨hu, hv⟩))
      · exact ⟨c1_survivor79_imp_allowed 0 (by decide), hv⟩
      · exact ⟨hu, c1_survivor79_imp_allowed 0 (by decide)⟩
      all_goals exact ⟨by rcases hu with rfl | rfl <;> exact c1_survivor79_imp_allowed _ (by decide),
                       by rcases hv with rfl | rfl <;> exact c1_survivor79_imp_allowed _ (by decide)⟩
    have hgrid := List.all_eq_true.mp (List.all_eq_true.mp c1_grid_eq_79 u hmem.1) v hmem.2
    rwa [beq_iff_eq, hs] at hgrid

/-- Exact survivor count at normalized center `C = 1` in `ZMod 79`: `65` pairs `(u, v)`. -/
theorem card_allLucasSquaresMod79_center_one :
    (Finset.univ.filter (fun p : ZMod 79 × ZMod 79 => AllLucasSquaresMod79 1 p.1 p.2)).card = 65 := by
  let A : Finset (ZMod 79) := allowedSteps79.toFinset
  let S : Finset (ZMod 79 × ZMod 79) := (A ×ˢ A).filter (fun p => allLucasSq79Bool 1 p.1 p.2 = true)
  have hcard : S.card = 65 := by decide
  suffices h : Finset.univ.filter (fun p : ZMod 79 × ZMod 79 => AllLucasSquaresMod79 1 p.1 p.2) = S by
    rw [h, hcard]
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, A, Finset.mem_product,
    List.mem_toFinset, mem_allowedSteps79_iff, ← allLucasSq79Bool_eq_true_iff]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have h' := h
  simp only [allLucasSq79Bool, Bool.and_eq_true] at h' ⊢
  exact ⟨⟨h'.1.1.1.1.1.1.1.1, h'.2⟩, ⟨h'.1.1.1.1.1.1.2, h'.1.1.2⟩⟩

/-- Local non-divisibility witnesses in `ZMod 79`: both `(1, 7, 8)` and `(1, 30, 31)` have `Nodup`
and `u * v * (u + v) * (u - v) ≠ 0`. -/
theorem mod79_nodup_nonzero_step_prod_witnesses :
    (AllLucasSquaresMod79 1 7 8 ∧ (lucasEntriesMod79 1 7 8).Nodup ∧
      ((7 : ZMod 79) * 8 * (7 + 8) * (7 - 8) ≠ 0)) ∧
    (AllLucasSquaresMod79 1 30 31 ∧ (lucasEntriesMod79 1 30 31).Nodup ∧
      ((30 : ZMod 79) * 31 * (30 + 31) * (30 - 31) ≠ 0)) := by
  simp only [← allLucasSq79Bool_eq_true_iff]
  exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

theorem allLucasSquaresMod79_zero_iff (u v : ZMod 79) :
    AllLucasSquaresMod79 0 u v ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun ⟨h00, _, h02, _, _, _, h20, _, h22⟩ => ?_, ?_⟩
  · simp only [zero_sub, zero_add, ← isSq79_eq_true_iff] at h00 h02 h20 h22
    exact ⟨neg_sq79_eq_zero u h22 h00, neg_sq79_eq_zero v h20 h02⟩
  · rintro ⟨rfl, rfl⟩; have h0 : IsSquareMod79 0 := ⟨0, by ring⟩; unfold AllLucasSquaresMod79; simp [h0]

private theorem scale_lucas79 {C u v : ZMod 79} (k : ZMod 79) (h : AllLucasSquaresMod79 C u v) :
    AllLucasSquaresMod79 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  have sq_mul : ∀ {x : ZMod 79}, IsSquareMod79 x → IsSquareMod79 (k ^ 2 * x) := by
    rintro _ ⟨r, rfl⟩; exact ⟨k * r, (mul_pow k r 2).symm⟩
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨by simpa [mul_sub] using sq_mul h0, by simpa [mul_add] using sq_mul h1,
    by simpa [mul_sub] using sq_mul h2, by simpa [mul_add, mul_sub] using sq_mul h3, sq_mul h4,
    by simpa [mul_add, mul_sub] using sq_mul h5, by simpa [mul_add] using sq_mul h6,
    by simpa [mul_sub] using sq_mul h7, by simpa [mul_add] using sq_mul h8⟩

private theorem c1_step_or_edge_zero_79 :
    (allowedSteps79.all fun u => allowedSteps79.all fun v =>
      (!allLucasSq79Bool 1 u v) ||
      ((u * v * (u + v) * (u - v) == 0) ||
       ((1 + u + v) * (1 + u - v) * (1 - u + v) * (1 - u - v) == 0))) = true := by decide

/-- Universal `ZMod 79` dichotomy: every survivor has vanishing step product or vanishing edge product. -/
theorem lucas_mod79_step_or_edge_zero (C u v : ZMod 79) (h : AllLucasSquaresMod79 C u v) :
    u * v * (u + v) * (u - v) = 0 ∨
    (C + u + v) * (C + u - v) * (C - u + v) * (C - u - v) = 0 := by
  by_cases hC : C = 0
  · subst hC; rcases (allLucasSquaresMod79_zero_iff u v).mp h with ⟨rfl, rfl⟩; exact Or.inl (by ring)
  · rcases h.2.2.2.2.1 with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
    have hsc := scale_lucas79 c⁻¹ h
    rw [show (c⁻¹) ^ 2 * c ^ 2 = 1 by rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]] at hsc
    set u' := (c⁻¹) ^ 2 * u; set v' := (c⁻¹) ^ 2 * v
    have hrec : ∀ x : ZMod 79, x = c ^ 2 * ((c⁻¹) ^ 2 * x) := fun x => by
      calc x = (c * c⁻¹) ^ 2 * x := by rw [mul_inv_cancel₀ hc, one_pow, one_mul]
        _ = c ^ 2 * ((c⁻¹) ^ 2 * x) := by ring
    have hb := (allLucasSq79Bool_eq_true_iff 1 u' v').mpr hsc
    have hu' : u' ∈ allowedSteps79 := (mem_allowedSteps79_iff u').mpr (by
      simp only [allLucasSq79Bool, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1.1.1.1.1.1.1.1, hb.2⟩)
    have hv' : v' ∈ allowedSteps79 := (mem_allowedSteps79_iff v').mpr (by
      simp only [allLucasSq79Bool, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1.1.1.1.1.1.2, hb.1.1.2⟩)
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp c1_step_or_edge_zero_79 u' hu') v' hv'
    simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with hs0 | he0
    · exact Or.inl (by rw [hrec u, hrec v]; calc
        (c ^ 2 * u') * (c ^ 2 * v') * (c ^ 2 * u' + c ^ 2 * v') * (c ^ 2 * u' - c ^ 2 * v')
          = c ^ 8 * (u' * v' * (u' + v') * (u' - v')) := by ring
        _ = 0 := by rw [hs0, mul_zero])
    · exact Or.inr (by rw [hrec u, hrec v]; calc
        (c ^ 2 + c ^ 2 * u' + c ^ 2 * v') * (c ^ 2 + c ^ 2 * u' - c ^ 2 * v') *
        (c ^ 2 - c ^ 2 * u' + c ^ 2 * v') * (c ^ 2 - c ^ 2 * u' - c ^ 2 * v')
          = c ^ 8 * ((1 + u' + v') * (1 + u' - v') * (1 - u' + v') * (1 - u' - v')) := by ring
        _ = 0 := by rw [he0, mul_zero])

/-! ## Part 4: Lifting Step-or-Edge Divisibility to `ℤ` and `Square3x3` -/

private theorem sq71_entry {C u v : ℤ} (h : AllPositiveSquares (lucasSquare C u v))
    (i j : Fin 3) : IsSquareMod71 (((lucasSquare C u v).entry i j : ℤ) : ZMod 71) := by
  rcases ((allPositiveSquares_iff_entry _).mp h i j).2 with ⟨r, hr⟩; exact ⟨r, by rw [hr]; push_cast; rfl⟩

private theorem sq79_entry {C u v : ℤ} (h : AllPositiveSquares (lucasSquare C u v))
    (i j : Fin 3) : IsSquareMod79 (((lucasSquare C u v).entry i j : ℤ) : ZMod 79) := by
  rcases ((allPositiveSquares_iff_entry _).mp h i j).2 with ⟨r, hr⟩; exact ⟨r, by rw [hr]; push_cast; rfl⟩

theorem allLucasSquaresMod71_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod71 (C : ZMod 71) (u : ZMod 71) (v : ZMod 71) :=
  ⟨by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 0 0,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 0 1,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 0 2,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 1 0,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 1 1,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 1 2,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 2 0,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 2 1,
   by simpa [Square3x3.entry, lucasSquare] using sq71_entry h 2 2⟩

theorem allLucasSquaresMod79_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod79 (C : ZMod 79) (u : ZMod 79) (v : ZMod 79) :=
  ⟨by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 0 0,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 0 1,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 0 2,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 1 0,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 1 1,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 1 2,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 2 0,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 2 1,
   by simpa [Square3x3.entry, lucasSquare] using sq79_entry h 2 2⟩

/-- Over `ℤ`, in any Lucas square of positive squares, `71` divides either the 4-step product or
the product of the 4 edge entries. -/
theorem seventy_one_dvd_step_prod_or_edge_prod (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (71 : ℤ) ∣ u * v * (u + v) * (u - v) ∨
    (71 : ℤ) ∣ (C + u + v) * (C + u - v) * (C - u + v) * (C - u - v) := by
  rcases lucas_mod71_step_or_edge_zero (C : ZMod 71) (u : ZMod 71) (v : ZMod 71)
      (allLucasSquaresMod71_of_allPositiveSquares C u v h) with hs | he
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).mp (by push_cast; exact hs))
  · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).mp (by push_cast; exact he))

/-- Over `ℤ`, in any Lucas square of positive squares, `79` divides either the 4-step product or
the product of the 4 edge entries. -/
theorem seventy_nine_dvd_step_prod_or_edge_prod (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (79 : ℤ) ∣ u * v * (u + v) * (u - v) ∨
    (79 : ℤ) ∣ (C + u + v) * (C + u - v) * (C - u + v) * (C - u - v) := by
  rcases lucas_mod79_step_or_edge_zero (C : ZMod 79) (u : ZMod 79) (v : ZMod 79)
      (allLucasSquaresMod79_of_allPositiveSquares C u v h) with hs | he
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 79).mp (by push_cast; exact hs))
  · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 79).mp (by push_cast; exact he))

/-- Coordinate-free mod-71 step-or-edge dichotomy on any `3 × 3` magic square of squares `S`. -/
theorem magicSquare_seventy_one_dvd_step_or_edge (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (71 : ℤ) ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) ∨
    (71 : ℤ) ∣ S.a01 * S.a10 * S.a12 * S.a21 := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have ha01 := congrArg Square3x3.a01 hS; have ha10 := congrArg Square3x3.a10 hS
  have ha12 := congrArg Square3x3.a12 hS; have ha21 := congrArg Square3x3.a21 hS
  dsimp [lucasSquare] at ha01 ha10 ha12 ha21
  have e01 : (S.a22 - S.a11) + (S.a20 - S.a11) = S.a01 - S.a11 := by linarith
  have e10 : (S.a22 - S.a11) - (S.a20 - S.a11) = S.a10 - S.a11 := by linarith
  have p_edge : (S.a11 + (S.a22 - S.a11) + (S.a20 - S.a11)) *
      (S.a11 + (S.a22 - S.a11) - (S.a20 - S.a11)) *
      (S.a11 - (S.a22 - S.a11) + (S.a20 - S.a11)) *
      (S.a11 - (S.a22 - S.a11) - (S.a20 - S.a11)) = S.a01 * S.a10 * S.a12 * S.a21 := by
    rw [← ha01, ← ha10, ← ha12, ← ha21]
  rw [← e01, ← e10, ← p_edge]; rw [hS] at hpos
  exact seventy_one_dvd_step_prod_or_edge_prod S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

/-- Coordinate-free mod-79 step-or-edge dichotomy on any `3 × 3` magic square of squares `S`. -/
theorem magicSquare_seventy_nine_dvd_step_or_edge (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (79 : ℤ) ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) ∨
    (79 : ℤ) ∣ S.a01 * S.a10 * S.a12 * S.a21 := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have ha01 := congrArg Square3x3.a01 hS; have ha10 := congrArg Square3x3.a10 hS
  have ha12 := congrArg Square3x3.a12 hS; have ha21 := congrArg Square3x3.a21 hS
  dsimp [lucasSquare] at ha01 ha10 ha12 ha21
  have e01 : (S.a22 - S.a11) + (S.a20 - S.a11) = S.a01 - S.a11 := by linarith
  have e10 : (S.a22 - S.a11) - (S.a20 - S.a11) = S.a10 - S.a11 := by linarith
  have p_edge : (S.a11 + (S.a22 - S.a11) + (S.a20 - S.a11)) *
      (S.a11 + (S.a22 - S.a11) - (S.a20 - S.a11)) *
      (S.a11 - (S.a22 - S.a11) + (S.a20 - S.a11)) *
      (S.a11 - (S.a22 - S.a11) - (S.a20 - S.a11)) = S.a01 * S.a10 * S.a12 * S.a21 := by
    rw [← ha01, ← ha10, ← ha12, ← ha21]
  rw [← e01, ← e10, ← p_edge]; rw [hS] at hpos
  exact seventy_nine_dvd_step_prod_or_edge_prod S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

end MagicSquared.Modular.Mod71And79
