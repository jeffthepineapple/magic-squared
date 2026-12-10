import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 41

Exact local survivor laws in `ZMod 41` for `lucasSquare C u v` and integer lifts:
1. **Nonzero center (`C ≠ 0`, normalized to `C = 1`)**: 25 solutions `(u, v)` at `C = 1`
   (`u = 0` with `v ∈ {0, ±1, ±3, ±9, ±17, ±19}`, symmetric `v = 0`, or `(u, v) ∈ {±19}²`).
   Every solution satisfies `u * v * (u + v) * (u - v) = 0`, so none is `Nodup` mod 41.
2. **Zero center (`C = 0`)**: since `-1 = 9²` in `ZMod 41`, solutions satisfy `IsSquareMod41 u`,
   `IsSquareMod41 v`, and `u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 ∨ u² + v² = 0` (`v = ±9 * u`).
   Nondegenerate (`Nodup`) mod-41 solutions occur iff `C = 0`, `u` is a nonzero square, `v = ±9 * u`.
3. **Integer dichotomy**: either `41 ∣ C ∧ 41 ∣ (u² + v²)` or `41` divides one of `u, v, u ± v`.
-/

namespace MagicSquared.Modular.Mod41

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- An element of `ZMod 41` is a quadratic residue (including `0`). -/
def IsSquareMod41 (x : ZMod 41) : Prop :=
  ∃ r : ZMod 41, x = r ^ 2

/-- O(1) bitmask test for the 21 quadratic residues in `ZMod 41`. -/
def isSquareMod41Bool (x : ZMod 41) : Bool :=
  ((0x1b382b50737 >>> x.val) &&& 1) == 1

private def sqrtTable41 : List (ZMod 41) :=
  [0, 1, 17, 0, 2, 13, 0, 0, 7, 3, 16, 0, 0, 0, 0, 0, 4, 0, 10, 0, 15,
   12, 0, 8, 0, 5, 0, 0, 0, 0, 0, 20, 14, 19, 0, 0, 6, 18, 0, 11, 9]

private def sqrtMod41 (x : ZMod 41) : ZMod 41 :=
  sqrtTable41.getD x.val 0

private theorem isSquareMod41Bool_sq : ∀ r : ZMod 41, isSquareMod41Bool (r ^ 2) = true := by decide

private theorem sqrtMod41_spec :
    ∀ x : ZMod 41, isSquareMod41Bool x = true → x = (sqrtMod41 x) ^ 2 := by decide

theorem isSquareMod41Bool_eq_true_iff (x : ZMod 41) :
    isSquareMod41Bool x = true ↔ IsSquareMod41 x :=
  ⟨fun h => ⟨sqrtMod41 x, sqrtMod41_spec x h⟩, fun ⟨r, hr⟩ => hr ▸ isSquareMod41Bool_sq r⟩

instance instDecidablePredIsSquareMod41 : DecidablePred IsSquareMod41 :=
  fun x => decidable_of_iff (isSquareMod41Bool x = true) (isSquareMod41Bool_eq_true_iff x)

/-- Row-major list of the 9 entries of the Lucas square `(C, u, v)` in `ZMod 41`. -/
def lucasEntriesMod41 (C u v : ZMod 41) : List (ZMod 41) :=
  [C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u]

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 41`. -/
def LucasAllSquaresMod41 (C u v : ZMod 41) : Prop :=
  IsSquareMod41 (C - u) ∧ IsSquareMod41 (C + u + v) ∧ IsSquareMod41 (C - v) ∧
  IsSquareMod41 (C + u - v) ∧ IsSquareMod41 C ∧ IsSquareMod41 (C - u + v) ∧
  IsSquareMod41 (C + v) ∧ IsSquareMod41 (C - u - v) ∧ IsSquareMod41 (C + u)

/-- Computable boolean version of `LucasAllSquaresMod41`. -/
def lucasAllSquaresMod41Bool (C u v : ZMod 41) : Bool :=
  isSquareMod41Bool (C - u) && isSquareMod41Bool (C + u + v) && isSquareMod41Bool (C - v) &&
  isSquareMod41Bool (C + u - v) && isSquareMod41Bool C && isSquareMod41Bool (C - u + v) &&
  isSquareMod41Bool (C + v) && isSquareMod41Bool (C - u - v) && isSquareMod41Bool (C + u)

theorem lucasAllSquaresMod41Bool_eq_true_iff (C u v : ZMod 41) :
    lucasAllSquaresMod41Bool C u v = true ↔ LucasAllSquaresMod41 C u v := by
  simp only [lucasAllSquaresMod41Bool, LucasAllSquaresMod41, Bool.and_eq_true,
    isSquareMod41Bool_eq_true_iff, and_assoc]

instance instDecidableLucasAllSquaresMod41 (C u v : ZMod 41) :
    Decidable (LucasAllSquaresMod41 C u v) :=
  decidable_of_iff _ (lucasAllSquaresMod41Bool_eq_true_iff C u v)

/-- Allowed single-axis steps `t` at `C = 1` (`1 ± t` both squares): `{0, ±1, ±3, ±9, ±17, ±19}`. -/
def isAllowedStepMod41 (t : ZMod 41) : Bool :=
  ((0x141014a020b >>> t.val) &&& 1) == 1

private def nonzeroAllowed41 : List (ZMod 41) :=
  [1, -1, 3, -3, 9, -9, 17, -17, 19, -19]

theorem isAllowedStepMod41_eq_true_iff (t : ZMod 41) :
    isAllowedStepMod41 t = true ↔ IsSquareMod41 (1 + t) ∧ IsSquareMod41 (1 - t) := by
  have h : ∀ x : ZMod 41, isAllowedStepMod41 x = true ↔
      isSquareMod41Bool (1 + x) = true ∧ isSquareMod41Bool (1 - x) = true := by decide
  simpa only [isSquareMod41Bool_eq_true_iff] using h t

theorem isAllowedStepMod41_iff_mem (t : ZMod 41) :
    isAllowedStepMod41 t = true ↔
      t = 0 ∨ t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3 ∨
      t = 9 ∨ t = -9 ∨ t = 17 ∨ t = -17 ∨ t = 19 ∨ t = -19 := by
  revert t; decide

private theorem isAllowedStepMod41_iff_zero_or_list :
    ∀ t : ZMod 41, isAllowedStepMod41 t = true ↔ t = 0 ∨ t ∈ nonzeroAllowed41 := by decide

private theorem nonzeroAllowed41_pairs :
    (nonzeroAllowed41.all fun u => nonzeroAllowed41.all fun v =>
      lucasAllSquaresMod41Bool 1 u v == ((u == 19 || u == -19) && (v == 19 || v == -19))) = true := by
  decide

theorem isSquareMod41_neg {x : ZMod 41} (h : IsSquareMod41 x) : IsSquareMod41 (-x) := by
  rcases h with ⟨r, rfl⟩
  have h9 : (9 : ZMod 41) ^ 2 = -1 := by decide
  exact ⟨9 * r, by calc -(r ^ 2) = (-1) * r ^ 2 := by ring
    _ = (9 : ZMod 41) ^ 2 * r ^ 2 := by rw [h9]
    _ = (9 * r) ^ 2 := by ring⟩

theorem isSquareMod41_mul_sq {x : ZMod 41} (k : ZMod 41) (h : IsSquareMod41 x) :
    IsSquareMod41 (k ^ 2 * x) := by
  rcases h with ⟨r, rfl⟩; exact ⟨k * r, by ring⟩

theorem lucasAllSquaresMod41_mul_sq {C u v : ZMod 41} (k : ZMod 41)
    (h : LucasAllSquaresMod41 C u v) :
    LucasAllSquaresMod41 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨by simpa [mul_sub] using isSquareMod41_mul_sq k h00, ?_,
    by simpa [mul_sub] using isSquareMod41_mul_sq k h02, ?_, isSquareMod41_mul_sq k h11, ?_,
    by simpa [mul_add] using isSquareMod41_mul_sq k h20, ?_,
    by simpa [mul_add] using isSquareMod41_mul_sq k h22⟩
  · rw [show k ^ 2 * C + k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C + u + v) by ring]
    exact isSquareMod41_mul_sq k h01
  · rw [show k ^ 2 * C + k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C + u - v) by ring]
    exact isSquareMod41_mul_sq k h10
  · rw [show k ^ 2 * C - k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C - u + v) by ring]
    exact isSquareMod41_mul_sq k h12
  · rw [show k ^ 2 * C - k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C - u - v) by ring]
    exact isSquareMod41_mul_sq k h21

/-- Exact survivor law for center `C = 1` in `ZMod 41` (25 solutions). -/
theorem lucas_mod41_center_one_iff (u v : ZMod 41) :
    LucasAllSquaresMod41 1 u v ↔
      (u = 0 ∧ isAllowedStepMod41 v = true) ∨
      (v = 0 ∧ isAllowedStepMod41 u = true) ∨
      ((u = 19 ∨ u = -19) ∧ (v = 19 ∨ v = -19)) := by
  constructor
  · intro h
    have hu_al := (isAllowedStepMod41_eq_true_iff u).mpr ⟨h.2.2.2.2.2.2.2.2, h.1⟩
    have hv_al := (isAllowedStepMod41_eq_true_iff v).mpr ⟨h.2.2.2.2.2.2.1, h.2.2.1⟩
    rcases (isAllowedStepMod41_iff_zero_or_list u).mp hu_al with rfl | hu_mem
    · exact Or.inl ⟨rfl, hv_al⟩
    · rcases (isAllowedStepMod41_iff_zero_or_list v).mp hv_al with rfl | hv_mem
      · exact Or.inr (Or.inl ⟨rfl, hu_al⟩)
      · have hbool := (lucasAllSquaresMod41Bool_eq_true_iff 1 u v).mpr h
        have hpair := List.all_eq_true.mp (List.all_eq_true.mp nonzeroAllowed41_pairs u hu_mem) v hv_mem
        rw [hbool, Bool.true_beq] at hpair
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpair
        exact Or.inr (Or.inr hpair)
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu19, hv19⟩)
    · rcases (isAllowedStepMod41_eq_true_iff v).mp hv with ⟨hp, hm⟩
      have h1 : IsSquareMod41 (1 : ZMod 41) := ⟨1, by ring⟩
      refine ⟨?_, ?_, hm, ?_, h1, ?_, hp, ?_, ?_⟩ <;> simpa using ‹_›
    · rcases (isAllowedStepMod41_eq_true_iff u).mp hu with ⟨hp, hm⟩
      have h1 : IsSquareMod41 (1 : ZMod 41) := ⟨1, by ring⟩
      refine ⟨hm, ?_, ?_, ?_, h1, ?_, ?_, ?_, hp⟩ <;> simpa using ‹_›
    · rw [← lucasAllSquaresMod41Bool_eq_true_iff]
      rcases hu19 with rfl | rfl <;> rcases hv19 with rfl | rfl <;> decide

/-- At `C = 1` in `ZMod 41`, at least one of the four Lucas steps vanishes. -/
theorem lucas_mod41_center_one_step_zero (u v : ZMod 41) (h : LucasAllSquaresMod41 1 u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  rcases (lucas_mod41_center_one_iff u v).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hu, hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))

/-- Exact 1D survivor law for `(C, u) = (0, 1)` in `ZMod 41`: `v ∈ {0, ±1, ±9}`. -/
theorem lucas_mod41_center_zero_u_one_iff (v : ZMod 41) :
    LucasAllSquaresMod41 0 1 v ↔ v = 0 ∨ v = 1 ∨ v = -1 ∨ v = 9 ∨ v = -9 := by
  rw [← lucasAllSquaresMod41Bool_eq_true_iff]; revert v; decide

/-- Exact survivor law for `C = 0` in `ZMod 41`. -/
theorem lucas_mod41_center_zero_iff (u v : ZMod 41) :
    LucasAllSquaresMod41 0 u v ↔
      IsSquareMod41 u ∧ IsSquareMod41 v ∧
        (u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 ∨ u ^ 2 + v ^ 2 = 0) := by
  have h0_iff : ∀ a b : ZMod 41, LucasAllSquaresMod41 0 a b ↔
      IsSquareMod41 a ∧ IsSquareMod41 b ∧ IsSquareMod41 (a + b) ∧ IsSquareMod41 (a - b) := by
    intro a b; constructor
    · rintro ⟨_, h01, _, h10, _, _, h20, _, h22⟩
      exact ⟨by simpa using h22, by simpa using h20, by simpa using h01, by simpa using h10⟩
    · rintro ⟨ha, hb, hab, hmab⟩
      refine ⟨by simpa using isSquareMod41_neg ha, by simpa using hab,
        by simpa using isSquareMod41_neg hb, by simpa using hmab, ⟨0, by ring⟩, ?_,
        by simpa using hb, ?_, by simpa using ha⟩
      · rw [show (0 : ZMod 41) - a + b = -(a - b) by ring]; exact isSquareMod41_neg hmab
      · rw [show (0 : ZMod 41) - a - b = -(a + b) by ring]; exact isSquareMod41_neg hab
  rw [h0_iff]; constructor
  · rintro ⟨hu, hv, huv, hmuv⟩
    refine ⟨hu, hv, ?_⟩
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · rcases hu with ⟨r, rfl⟩
      have hr0 : r ≠ 0 := fun h0 => hu0 (by rw [h0]; ring)
      have hsc : LucasAllSquaresMod41 0 ((r⁻¹) ^ 2 * r ^ 2) ((r⁻¹) ^ 2 * v) := by
        simpa using lucasAllSquaresMod41_mul_sq r⁻¹ ((h0_iff (r ^ 2) v).mpr ⟨⟨r, rfl⟩, hv, huv, hmuv⟩)
      rw [show (r⁻¹) ^ 2 * r ^ 2 = (1 : ZMod 41) by rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]] at hsc
      have hv_rec : v = r ^ 2 * ((r⁻¹) ^ 2 * v) := by
        calc v = (r * r⁻¹) ^ 2 * v := by rw [mul_inv_cancel₀ hr0, one_pow, one_mul]
          _ = r ^ 2 * ((r⁻¹) ^ 2 * v) := by ring
      have h82 : (82 : ZMod 41) = 0 := by decide
      rcases (lucas_mod41_center_zero_u_one_iff ((r⁻¹) ^ 2 * v)).mp hsc with
        ht | ht | ht | ht | ht <;> rw [ht] at hv_rec
      · exact Or.inr (Or.inl (by rw [hv_rec]; ring))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hv_rec]; ring))))
      · exact Or.inr (Or.inr (Or.inl (by rw [hv_rec]; ring)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by
          rw [hv_rec, show (r ^ 2) ^ 2 + (r ^ 2 * 9) ^ 2 = (82 : ZMod 41) * r ^ 4 by ring, h82, zero_mul]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by
          rw [hv_rec, show (r ^ 2) ^ 2 + (r ^ 2 * -9) ^ 2 = (82 : ZMod 41) * r ^ 4 by ring, h82, zero_mul]))))
  · rintro ⟨hu, hv, hrel⟩
    refine ⟨hu, hv, ?_⟩
    rcases hu with ⟨r, rfl⟩
    have h2 : (17 : ZMod 41) ^ 2 = 2 := by decide
    have h10 : (16 : ZMod 41) ^ 2 = 10 := by decide
    have hm8 : (22 : ZMod 41) ^ 2 = -8 := by decide
    rcases hrel with hu0 | rfl | huv0 | hmuv0 | hsum0
    · rw [hu0]; exact ⟨by simpa using hv, by simpa using isSquareMod41_neg hv⟩
    · exact ⟨⟨r, by ring⟩, ⟨r, by ring⟩⟩
    · rw [eq_neg_of_add_eq_zero_right huv0]
      exact ⟨⟨0, by ring⟩, ⟨17 * r, by rw [mul_pow, h2]; ring⟩⟩
    · rw [(sub_eq_zero.mp hmuv0).symm]
      exact ⟨⟨17 * r, by rw [mul_pow, h2]; ring⟩, ⟨0, by ring⟩⟩
    · have h82 : (82 : ZMod 41) = 0 := by decide
      have hfac : (v - 9 * r ^ 2) * (v + 9 * r ^ 2) = 0 := by
        calc (v - 9 * r ^ 2) * (v + 9 * r ^ 2)
            = (r ^ 2) ^ 2 + v ^ 2 - (82 : ZMod 41) * r ^ 4 := by ring
          _ = 0 := by rw [hsum0, h82]; ring
      rcases mul_eq_zero.mp hfac with hm | hp
      · rw [sub_eq_zero.mp hm]
        exact ⟨⟨16 * r, by rw [mul_pow, h10]; ring⟩, ⟨22 * r, by rw [mul_pow, hm8]; ring⟩⟩
      · rw [eq_neg_of_add_eq_zero_left hp]
        exact ⟨⟨22 * r, by rw [mul_pow, hm8]; ring⟩, ⟨16 * r, by rw [mul_pow, h10]; ring⟩⟩

/-- Exact survivor law for any nonzero center `C ≠ 0` in `ZMod 41`. -/
theorem lucas_mod41_center_ne_zero_iff {C : ZMod 41} (hC : C ≠ 0) (u v : ZMod 41) :
    LucasAllSquaresMod41 C u v ↔
      IsSquareMod41 C ∧
        ((u = 0 ∧ IsSquareMod41 (C + v) ∧ IsSquareMod41 (C - v)) ∨
         (v = 0 ∧ IsSquareMod41 (C + u) ∧ IsSquareMod41 (C - u)) ∨
         ((u = 19 * C ∨ u = -19 * C) ∧ (v = 19 * C ∨ v = -19 * C))) := by
  constructor
  · intro h
    rcases h.2.2.2.2.1 with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
    have hsc := lucasAllSquaresMod41_mul_sq c⁻¹ h
    rw [show (c⁻¹) ^ 2 * c ^ 2 = (1 : ZMod 41) by rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]] at hsc
    have hrec : ∀ x : ZMod 41, x = c ^ 2 * ((c⁻¹) ^ 2 * x) := fun x => by
      calc x = (c * c⁻¹) ^ 2 * x := by rw [mul_inv_cancel₀ hc0, one_pow, one_mul]
        _ = c ^ 2 * ((c⁻¹) ^ 2 * x) := by ring
    refine ⟨⟨c, rfl⟩, ?_⟩
    rcases (lucas_mod41_center_one_iff ((c⁻¹) ^ 2 * u) ((c⁻¹) ^ 2 * v)).mp hsc with
      ⟨hu0, _⟩ | ⟨hv0, _⟩ | ⟨hu19, hv19⟩
    · exact Or.inl ⟨by rw [hrec u, hu0, mul_zero], h.2.2.2.2.2.2.1, h.2.2.1⟩
    · exact Or.inr (Or.inl ⟨by rw [hrec v, hv0, mul_zero], h.2.2.2.2.2.2.2.2, h.1⟩)
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rcases hu19 with h19 | hm19
        · exact Or.inl (by rw [hrec u, h19]; ring)
        · exact Or.inr (by rw [hrec u, hm19]; ring)
      · rcases hv19 with h19 | hm19
        · exact Or.inl (by rw [hrec v, h19]; ring)
        · exact Or.inr (by rw [hrec v, hm19]; ring)
  · rintro ⟨hCsq, ⟨rfl, hCv, hCmv⟩ | ⟨rfl, hCu, hCmu⟩ | ⟨hu19, hv19⟩⟩
    · exact ⟨by simpa using hCsq, by simpa using hCv, hCmv, by simpa using hCmv, hCsq,
        by simpa using hCv, hCv, by simpa using hCmv, by simpa using hCsq⟩
    · exact ⟨hCmu, by simpa using hCu, by simpa using hCsq, by simpa using hCu, hCsq,
        by simpa using hCmu, by simpa using hCsq, by simpa using hCmu, hCu⟩
    · rcases hCsq with ⟨c, rfl⟩
      rcases hu19 with rfl | rfl <;> rcases hv19 with rfl | rfl
      · simpa [mul_comm (c ^ 2)] using lucasAllSquaresMod41_mul_sq c
          ((lucas_mod41_center_one_iff 19 19).mpr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * 19 = 19 * c ^ 2 by ring,
          show c ^ 2 * (-19) = -19 * c ^ 2 by ring] using lucasAllSquaresMod41_mul_sq c
          ((lucas_mod41_center_one_iff 19 (-19)).mpr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * (-19) = -19 * c ^ 2 by ring,
          show c ^ 2 * 19 = 19 * c ^ 2 by ring] using lucasAllSquaresMod41_mul_sq c
          ((lucas_mod41_center_one_iff (-19) 19).mpr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * (-19) = -19 * c ^ 2 by ring] using
          lucasAllSquaresMod41_mul_sq c
          ((lucas_mod41_center_one_iff (-19) (-19)).mpr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)))

/-- Exact universal mod-41 survivor law across all `(C, u, v) ∈ (ZMod 41)³`. -/
theorem lucas_mod41_survivor_iff (C u v : ZMod 41) :
    LucasAllSquaresMod41 C u v ↔
      (C = 0 ∧ IsSquareMod41 u ∧ IsSquareMod41 v ∧
        (u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 ∨ u ^ 2 + v ^ 2 = 0)) ∨
      (C ≠ 0 ∧ IsSquareMod41 C ∧
        ((u = 0 ∧ IsSquareMod41 (C + v) ∧ IsSquareMod41 (C - v)) ∨
         (v = 0 ∧ IsSquareMod41 (C + u) ∧ IsSquareMod41 (C - u)) ∨
         ((u = 19 * C ∨ u = -19 * C) ∧ (v = 19 * C ∨ v = -19 * C)))) := by
  by_cases hC : C = 0
  · subst hC; simp [lucas_mod41_center_zero_iff]
  · simp [hC, lucas_mod41_center_ne_zero_iff hC]

/-- Whenever `C ≠ 0` in `ZMod 41`, any Lucas square of mod-41 squares has a zero step. -/
theorem lucas_mod41_step_zero_of_center_ne_zero {C u v : ZMod 41}
    (hC : C ≠ 0) (h : LucasAllSquaresMod41 C u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  rcases (lucas_mod41_center_ne_zero_iff hC u v).mp h with
    ⟨_, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hu19, hv19⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases hu19 with rfl | rfl <;> rcases hv19 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))

/-- Fundamental mod-41 dichotomy for all `(C, u, v) ∈ (ZMod 41)³`. -/
theorem lucas_mod41_dichotomy (C u v : ZMod 41) (h : LucasAllSquaresMod41 C u v) :
    (C = 0 ∧ u ^ 2 + v ^ 2 = 0) ∨ u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  by_cases hC : C = 0
  · subst hC
    rcases ((lucas_mod41_center_zero_iff u v).mp h).2.2 with hu | hv | huv | hmuv | hsum
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl huv)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hmuv)))
    · exact Or.inl ⟨rfl, hsum⟩
  · exact Or.inr (lucas_mod41_step_zero_of_center_ne_zero hC h)

/-- Any `Nodup` Lucas square of squares in `ZMod 41` forces `C = 0` and `v = ±9 * u` (`u² + v² = 0`). -/
theorem lucas_mod41_of_nodup {C u v : ZMod 41}
    (h : LucasAllSquaresMod41 C u v) (hnd : (lucasEntriesMod41 C u v).Nodup) :
    C = 0 ∧ u ≠ 0 ∧ IsSquareMod41 u ∧ (v = 9 * u ∨ v = -9 * u) ∧ u ^ 2 + v ^ 2 = 0 := by
  have hstep : u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
    unfold lucasEntriesMod41 at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    refine ⟨fun hu => hnd.1.2.2.2.1 (by rw [hu]; ring), fun hv => hnd.2.2.1.2.1 (by rw [hv]; ring),
      fun huv => hnd.2.1.2.2.1 (by calc C + u + v = C + (u + v) := by ring
        _ = C := by rw [huv]; ring),
      fun hmuv => hnd.2.2.2.1.1 (by calc C + u - v = C + (u - v) := by ring
        _ = C := by rw [hmuv]; ring)⟩
  rcases lucas_mod41_dichotomy C u v h with ⟨rfl, hsum⟩ | hu | hv | huv | hmuv
  · have h82 : (82 : ZMod 41) = 0 := by decide
    have hfac : (v - 9 * u) * (v + 9 * u) = 0 := by
      calc (v - 9 * u) * (v + 9 * u) = u ^ 2 + v ^ 2 - (82 : ZMod 41) * u ^ 2 := by ring
        _ = 0 := by rw [hsum, h82]; ring
    have hv9 : v = 9 * u ∨ v = -9 * u :=
      (mul_eq_zero.mp hfac).imp sub_eq_zero.mp (fun hp => by
        rw [eq_neg_of_add_eq_zero_left hp]; ring)
    exact ⟨rfl, hstep.1, ((lucas_mod41_center_zero_iff u v).mp h).1, hv9, hsum⟩
  · exact False.elim (hstep.1 hu)
  · exact False.elim (hstep.2.1 hv)
  · exact False.elim (hstep.2.2.1 huv)
  · exact False.elim (hstep.2.2.2 hmuv)

/-- Universal polynomial identities on `(ZMod 41)³` survivors. -/
theorem lucas_mod41_universal_prod_zero (C u v : ZMod 41) (h : LucasAllSquaresMod41 C u v) :
    C * u * v * (u + v) * (u - v) = 0 ∧ u * v * (u + v) * (u - v) * (u ^ 2 + v ^ 2) = 0 := by
  rcases lucas_mod41_dichotomy C u v h with ⟨rfl, hsum⟩ | rfl | rfl | huv | hmuv
  · exact ⟨by ring, by rw [hsum]; ring⟩
  · exact ⟨by ring, by ring⟩
  · exact ⟨by ring, by ring⟩
  · exact ⟨by rw [huv]; ring, by rw [huv]; ring⟩
  · exact ⟨by rw [hmuv]; ring, by rw [hmuv]; ring⟩

theorem isSquareMod41_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    IsSquareMod41 (n : ZMod 41) := by
  rcases h with ⟨r, rfl⟩; exact ⟨(r : ZMod 41), by push_cast; rfl⟩

theorem lucasAllSquaresMod41_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    LucasAllSquaresMod41 (C : ZMod 41) (u : ZMod 41) (v : ZMod 41) := by
  have hent := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp h
  have h00 := isSquareMod41_of_isSquareInt (hent 0 0).2
  have h01 := isSquareMod41_of_isSquareInt (hent 0 1).2
  have h02 := isSquareMod41_of_isSquareInt (hent 0 2).2
  have h10 := isSquareMod41_of_isSquareInt (hent 1 0).2
  have h11 := isSquareMod41_of_isSquareInt (hent 1 1).2
  have h12 := isSquareMod41_of_isSquareInt (hent 1 2).2
  have h20 := isSquareMod41_of_isSquareInt (hent 2 0).2
  have h21 := isSquareMod41_of_isSquareInt (hent 2 1).2
  have h22 := isSquareMod41_of_isSquareInt (hent 2 2).2
  dsimp [Square3x3.entry, lucasSquare] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  push_cast at h00 h01 h02 h10 h11 h12 h20 h21 h22
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

/-- Integer dichotomy modulo 41 for any Lucas square of positive squares. -/
theorem lucas_mod41_dichotomy_int (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    ((41 : ℤ) ∣ C ∧ (41 : ℤ) ∣ (u ^ 2 + v ^ 2)) ∨
    (41 : ℤ) ∣ u ∨ (41 : ℤ) ∣ v ∨ (41 : ℤ) ∣ (u + v) ∨ (41 : ℤ) ∣ (u - v) := by
  rcases lucas_mod41_dichotomy (C : ZMod 41) (u : ZMod 41) (v : ZMod 41)
    (lucasAllSquaresMod41_of_allPositiveSquares C u v h) with ⟨hC, hsum⟩ | hu | hv | huv | hmuv
  · exact Or.inl ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd C 41).mp hC,
      (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 + v ^ 2) 41).mp (by push_cast; exact hsum)⟩
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 41).mp hu))
  · exact Or.inr (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 41).mp hv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 41).mp (by push_cast; exact huv)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 41).mp (by push_cast; exact hmuv)))))

/-- If `41 ∤ C`, then `41` divides at least one of the four steps `u, v, u + v, u - v`. -/
theorem lucas_mod41_step_dvd_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (41 : ℤ) ∣ C) :
    (41 : ℤ) ∣ u ∨ (41 : ℤ) ∣ v ∨ (41 : ℤ) ∣ (u + v) ∨ (41 : ℤ) ∣ (u - v) :=
  (lucas_mod41_dichotomy_int C u v h).resolve_left fun ⟨hC41, _⟩ => hC hC41

/-- Universal 41-divisibility laws on `lucasSquare C u v`. -/
theorem lucas_mod41_dvd_products (C u v : ℤ) (h : AllPositiveSquares (lucasSquare C u v)) :
    (41 : ℤ) ∣ C * u * v * (u + v) * (u - v) ∧
    (41 : ℤ) ∣ u * v * (u + v) * (u - v) * (u ^ 2 + v ^ 2) := by
  rcases lucas_mod41_universal_prod_zero (C : ZMod 41) (u : ZMod 41) (v : ZMod 41)
    (lucasAllSquaresMod41_of_allPositiveSquares C u v h) with ⟨hp1, hp2⟩
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 41).mp (by push_cast; exact hp1),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 41).mp (by push_cast; exact hp2)⟩

/-- Mod-41 constraint for any 3×3 magic square of squares `S`. -/
theorem magic_square_mod41_dichotomy (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    ((41 : ℤ) ∣ S.a11 ∧ (41 : ℤ) ∣ ((S.a22 - S.a11) ^ 2 + (S.a20 - S.a11) ^ 2)) ∨
    (41 : ℤ) ∣ (S.a22 - S.a11) ∨ (41 : ℤ) ∣ (S.a20 - S.a11) ∨
    (41 : ℤ) ∣ (S.a01 - S.a11) ∨ (41 : ℤ) ∣ (S.a10 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  have hposL : AllPositiveSquares (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := by
    rwa [← hS]
  have ha01 : S.a01 - S.a11 = (S.a22 - S.a11) + (S.a20 - S.a11) := by
    have h1 := congrArg Square3x3.a01 hS; dsimp [lucasSquare] at h1; rw [h1]; ring
  have ha10 : S.a10 - S.a11 = (S.a22 - S.a11) - (S.a20 - S.a11) := by
    have h1 := congrArg Square3x3.a10 hS; dsimp [lucasSquare] at h1; rw [h1]; ring
  rw [ha01, ha10]
  exact lucas_mod41_dichotomy_int S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hposL

end MagicSquared.Modular.Mod41
