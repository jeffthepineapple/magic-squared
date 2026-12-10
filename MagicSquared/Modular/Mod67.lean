import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 67

This file establishes the exact local survivor classification for `lucasSquare C u v` in `ZMod 67`
(`67` is the 18th and largest prime `p ≤ 83` where normalized `C = 1` forces a vanishing step) and
lifts it to unconditional integer step-product divisibility and primitive root exclusion:

1. **Zero center (`C = 0`)**: Since `-1` is a non-square mod `67`, the unique survivor at `C = 0`
   is `(u, v) = (0, 0)`.
2. **Unit center (`C = 1`)**: Exactly 41 pairs `(u, v)` survive: single-axis pairs `(0, t)` and
   `(t, 0)` for `t ∈ {0, ±3, ±8, ±9, ±13, ±14, ±21, ±28, ±32}` (17 values), plus the 8 diagonal
   pairs `(±14, ±14)` and `(±32, ±32)`. Every survivor satisfies `u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0`.
3. **Unconditional integer lift & root exclusion (`sixty_seven_dvd_step_prod_of_allPositiveSquares`,
   `not_sixty_seven_dvd_primitive_root`)**: `67 ∣ u * v * (u + v) * (u - v)` holds unconditionally
   on every integer Lucas square of positive squares, and since `2` and `-1` are non-squares mod `67`,
   `67` divides none of the 9 roots of any primitive `RootSquare3x3` (`Nat.Coprime 67 R.r11`).
-/

namespace MagicSquared.Modular.Mod67

/-- `x : ZMod 67` is a square in `ZMod 67` (quadratic residue including `0`). -/
def IsSquareMod67 (x : ZMod 67) : Prop := ∃ r : ZMod 67, x = r ^ 2

private def qrMask67 : ℕ :=
  (List.range 67).foldl (fun m r => m ||| (1 <<< ((r * r) % 67))) 0

/-- O(1) bitmask lookup for the 34 quadratic residues in `ZMod 67`. -/
def isSq67 (x : ZMod 67) : Bool := ((qrMask67 >>> x.val) &&& 1) == 1

private def findSqrt67 (x : ℕ) : ℕ :=
  ((List.range 67).find? fun r => (r * r) % 67 == x).getD 0

private def findInv67 (x : ℕ) : ℕ :=
  ((List.range 67).find? fun s => (x * s) % 67 == 1).getD 0

private theorem mask67_sound :
    ((List.range 67).all fun r => ((qrMask67 >>> ((r * r) % 67)) &&& 1) == 1) = true ∧
    ((List.range 67).all fun x => !(((qrMask67 >>> x) &&& 1) == 1) ||
      ((findSqrt67 x * findSqrt67 x) % 67 == x)) = true ∧
    ((List.range 67).all fun r => r == 0 || (r * findInv67 r) % 67 == 1) = true ∧
    isSq67 2 = false := by
  decide

theorem isSq67_eq_true_iff (x : ZMod 67) : isSq67 x = true ↔ IsSquareMod67 x := by
  unfold isSq67
  constructor
  · intro hx
    have hsq := List.all_eq_true.mp mask67_sound.2.1 x.val (List.mem_range.mpr (ZMod.val_lt x))
    rw [hx, Bool.not_true, Bool.false_or, beq_iff_eq] at hsq
    refine ⟨(findSqrt67 x.val : ZMod 67), ?_⟩
    have hc : (((findSqrt67 x.val * findSqrt67 x.val) % 67 : ℕ) : ZMod 67) = (x.val : ZMod 67) :=
      congrArg Nat.cast hsq
    rw [ZMod.natCast_mod, ZMod.natCast_zmod_val, Nat.cast_mul] at hc
    exact hc.symm.trans (sq _).symm
  · rintro ⟨r, rfl⟩
    have hc : ((r.val * r.val : ℕ) : ZMod 67) = r ^ 2 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, sq]
    have hmod : (((r.val * r.val) % 67 : ℕ) : ZMod 67) = r ^ 2 := by rwa [ZMod.natCast_mod]
    have hval : (r ^ 2).val = (r.val * r.val) % 67 := by
      rw [← hmod, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    rw [hval]
    exact List.all_eq_true.mp mask67_sound.1 r.val (List.mem_range.mpr (ZMod.val_lt r))

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 67`. -/
def AllLucasSquaresMod67 (C u v : ZMod 67) : Prop :=
  IsSquareMod67 (C - u) ∧ IsSquareMod67 (C + u + v) ∧ IsSquareMod67 (C - v) ∧
  IsSquareMod67 (C + u - v) ∧ IsSquareMod67 C ∧ IsSquareMod67 (C - u + v) ∧
  IsSquareMod67 (C + v) ∧ IsSquareMod67 (C - u - v) ∧ IsSquareMod67 (C + u)

/-- Allowed 1D steps `t ∈ {0, ±3, ±8, ±9, ±13, ±14, ±21, ±28, ±32}` at `C = 1` in `ZMod 67`. -/
def isAllowedStepMod67 (t : ZMod 67) : Bool :=
  isSq67 (1 - t) && isSq67 (1 + t)

private def allowedSteps67Nat : List ℕ :=
  (List.range 67).filter fun t =>
    (((qrMask67 >>> ((68 - t) % 67)) &&& 1) == 1) && (((qrMask67 >>> ((1 + t) % 67)) &&& 1) == 1)

private theorem c0_neg_sq67_zero :
    ((List.range 67).all fun u =>
      !((((qrMask67 >>> ((67 - u) % 67)) &&& 1) == 1) && (((qrMask67 >>> u) &&& 1) == 1)) ||
      u == 0) = true := by
  decide

private theorem c1_cross67_classification :
    (allowedSteps67Nat.all fun u => allowedSteps67Nat.all fun v =>
      !((((qrMask67 >>> ((1 + u + v) % 67)) &&& 1) == 1) &&
        (((qrMask67 >>> ((68 + u - v) % 67)) &&& 1) == 1) &&
        (((qrMask67 >>> ((68 + v - u) % 67)) &&& 1) == 1) &&
        (((qrMask67 >>> ((135 - (u + v)) % 67)) &&& 1) == 1)) ||
      (u == 0 || v == 0 ||
       ((u == 14 || u == 53) && (v == 14 || v == 53)) ||
       ((u == 32 || u == 35) && (v == 32 || v == 35)))) = true := by
  decide

private theorem val_mod67_of_cast {k : ℕ} {z : ZMod 67} (hz : (k : ZMod 67) = z) :
    z.val = k % 67 := by
  have hc : ((k % 67 : ℕ) : ZMod 67) = z := by rwa [ZMod.natCast_mod]
  rw [← hc, ZMod.val_natCast_of_lt (Nat.mod_lt k (by omega))]

private theorem exists_inv67 {r : ZMod 67} (hr : r ≠ 0) : ∃ s : ZMod 67, r * s = 1 := by
  have hr_val : r.val ≠ 0 := fun h0 => hr (by rw [← ZMod.natCast_zmod_val r, h0]; rfl)
  have hinv := List.all_eq_true.mp mask67_sound.2.2.1 r.val (List.mem_range.mpr (ZMod.val_lt r))
  simp only [Bool.or_eq_true, beq_iff_eq] at hinv
  refine ⟨(findInv67 r.val : ZMod 67), ?_⟩
  have hc : (((r.val * findInv67 r.val) % 67 : ℕ) : ZMod 67) = ((1 : ℕ) : ZMod 67) := by
    rw [hinv.resolve_left hr_val]
  rwa [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one] at hc

private theorem sq_mul_sq67 (k : ZMod 67) {x : ZMod 67} (h : IsSquareMod67 x) :
    IsSquareMod67 (k ^ 2 * x) := by rcases h with ⟨r, rfl⟩; exact ⟨k * r, by ring⟩

theorem scale_allLucasSquaresMod67 (k : ZMod 67) {C u v : ZMod 67}
    (h : AllLucasSquaresMod67 C u v) :
    AllLucasSquaresMod67 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨by simpa [mul_sub] using sq_mul_sq67 k h0,
    by rw [show k ^ 2 * C + k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C + u + v) by ring]; exact sq_mul_sq67 k h1,
    by simpa [mul_sub] using sq_mul_sq67 k h2,
    by rw [show k ^ 2 * C + k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C + u - v) by ring]; exact sq_mul_sq67 k h3,
    sq_mul_sq67 k h4,
    by rw [show k ^ 2 * C - k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C - u + v) by ring]; exact sq_mul_sq67 k h5,
    by simpa [mul_add] using sq_mul_sq67 k h6,
    by rw [show k ^ 2 * C - k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C - u - v) by ring]; exact sq_mul_sq67 k h7,
    by simpa [mul_add] using sq_mul_sq67 k h8⟩

private theorem zero_of_pm_sq67 {w : ZMod 67}
    (hm : IsSquareMod67 (0 - w)) (hp : IsSquareMod67 (0 + w)) : w = 0 := by
  have hm' := (isSq67_eq_true_iff _).mpr hm
  have hp' := (isSq67_eq_true_iff _).mpr hp
  unfold isSq67 at hm' hp'
  have hw_lt := ZMod.val_lt w
  have vm : (0 - w).val = (67 - w.val) % 67 := val_mod67_of_cast (by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val])
  rw [vm] at hm'; rw [zero_add] at hp'
  have hc := List.all_eq_true.mp c0_neg_sq67_zero w.val (List.mem_range.mpr hw_lt)
  simp only [hm', hp', Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
  rw [← ZMod.natCast_zmod_val w, hc]; rfl

/-- At `C = 0` in `ZMod 67`, the unique Lucas survivor is `(0, 0)`. -/
theorem allLucasSquaresMod67_zero_iff (u v : ZMod 67) :
    AllLucasSquaresMod67 0 u v ↔ u = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨h00, _, h02, _, _, _, h20, _, h22⟩
    exact ⟨zero_of_pm_sq67 h00 h22, zero_of_pm_sq67 h02 h20⟩
  · rintro ⟨rfl, rfl⟩; have h0 : IsSquareMod67 0 := ⟨0, by ring⟩; unfold AllLucasSquaresMod67; simp [h0]

/-- Exact survivor classification at normalized center `C = 1` in `ZMod 67` (41 solutions). -/
theorem allLucasSquaresMod67_one_iff (u v : ZMod 67) :
    AllLucasSquaresMod67 1 u v ↔
      (u = 0 ∧ isAllowedStepMod67 v = true) ∨
      (v = 0 ∧ isAllowedStepMod67 u = true) ∨
      ((u = 14 ∨ u = -14) ∧ (v = 14 ∨ v = -14)) ∨
      ((u = 32 ∨ u = -32) ∧ (v = 32 ∨ v = -32)) := by
  constructor
  · rintro ⟨h00, h01, h02, h10, _, h12, h20, h21, h22⟩
    have hu_al : isAllowedStepMod67 u = true := by
      unfold isAllowedStepMod67; simp [(isSq67_eq_true_iff _).mpr h00, (isSq67_eq_true_iff _).mpr h22]
    have hv_al : isAllowedStepMod67 v = true := by
      unfold isAllowedStepMod67; simp [(isSq67_eq_true_iff _).mpr h02, (isSq67_eq_true_iff _).mpr h20]
    have mem_al : ∀ w : ZMod 67, isAllowedStepMod67 w = true → w.val ∈ allowedSteps67Nat := by
      intro w hw; unfold isAllowedStepMod67 isSq67 at hw
      have hw_lt := ZMod.val_lt w
      have vm : (1 - w).val = (68 - w.val) % 67 := val_mod67_of_cast (by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
        have : ((68 : ℕ) : ZMod 67) = 1 := by decide
        rw [this])
      have vp : (1 + w).val = (1 + w.val) % 67 := val_mod67_of_cast (by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val])
      rw [vm, vp] at hw
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hw_lt, hw⟩
    have hu_lt := ZMod.val_lt u; have hv_lt := ZMod.val_lt v
    have h68 : ((68 : ℕ) : ZMod 67) = 1 := by decide
    have h135 : ((135 : ℕ) : ZMod 67) = 1 := by decide
    have b01 := (isSq67_eq_true_iff _).mpr h01; unfold isSq67 at b01
    have b10 := (isSq67_eq_true_iff _).mpr h10; unfold isSq67 at b10
    have b12 := (isSq67_eq_true_iff _).mpr h12; unfold isSq67 at b12
    have b21 := (isSq67_eq_true_iff _).mpr h21; unfold isSq67 at b21
    rw [val_mod67_of_cast (k := 1 + u.val + v.val) (by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])] at b01
    rw [val_mod67_of_cast (k := 68 + u.val - v.val) (by
      rw [Nat.cast_sub (by omega), Nat.cast_add, h68, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])] at b10
    rw [val_mod67_of_cast (k := 68 + v.val - u.val) (by
      rw [Nat.cast_sub (by omega), Nat.cast_add, h68, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring)] at b12
    rw [val_mod67_of_cast (k := 135 - (u.val + v.val)) (by
      rw [Nat.cast_sub (by omega), Nat.cast_add, h135, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring)] at b21
    have hm := List.all_eq_true.mp (List.all_eq_true.mp c1_cross67_classification
      u.val (mem_al u hu_al)) v.val (mem_al v hv_al)
    simp only [b01, b10, b12, b21, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ((hu0 | hv0) | ⟨hu14, hv14⟩) | ⟨hu32, hv32⟩
    · exact Or.inl ⟨by rw [← ZMod.natCast_zmod_val u, hu0]; rfl, hv_al⟩
    · exact Or.inr (Or.inl ⟨by rw [← ZMod.natCast_zmod_val v, hv0]; rfl, hu_al⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rcases hu14 with h | h <;> [exact Or.inl (by rw [← ZMod.natCast_zmod_val u, h]; rfl);
          exact Or.inr (by rw [← ZMod.natCast_zmod_val u, h]; decide)]
      · rcases hv14 with h | h <;> [exact Or.inl (by rw [← ZMod.natCast_zmod_val v, h]; rfl);
          exact Or.inr (by rw [← ZMod.natCast_zmod_val v, h]; decide)]
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · rcases hu32 with h | h <;> [exact Or.inl (by rw [← ZMod.natCast_zmod_val u, h]; rfl);
          exact Or.inr (by rw [← ZMod.natCast_zmod_val u, h]; decide)]
      · rcases hv32 with h | h <;> [exact Or.inl (by rw [← ZMod.natCast_zmod_val v, h]; rfl);
          exact Or.inr (by rw [← ZMod.natCast_zmod_val v, h]; decide)]
  · have h1 : IsSquareMod67 1 := ⟨1, by ring⟩
    rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu14, hv14⟩ | ⟨hu32, hv32⟩)
    · unfold isAllowedStepMod67 at hv
      simp only [Bool.and_eq_true, isSq67_eq_true_iff] at hv
      exact ⟨h1, by simpa using hv.2, hv.1, by simpa using hv.1, h1, by simpa using hv.2,
        hv.2, by simpa [sub_eq_add_neg] using hv.1, h1⟩
    · unfold isAllowedStepMod67 at hu
      simp only [Bool.and_eq_true, isSq67_eq_true_iff] at hu
      exact ⟨hu.1, by simpa using hu.2, h1, by simpa using hu.2, h1, by simpa using hu.1,
        h1, by simpa using hu.1, hu.2⟩
    · rcases hu14 with rfl | rfl <;> rcases hv14 with rfl | rfl <;>
        (unfold AllLucasSquaresMod67; simp only [← isSq67_eq_true_iff]; decide)
    · rcases hu32 with rfl | rfl <;> rcases hv32 with rfl | rfl <;>
        (unfold AllLucasSquaresMod67; simp only [← isSq67_eq_true_iff]; decide)

/-- Across ALL `(C, u, v) ∈ (ZMod 67)³`, `AllLucasSquaresMod67 C u v` forces at least one of the
four steps `u, v, u + v, u - v` to vanish in `ZMod 67`! -/
theorem lucas_mod67_step_zero (C u v : ZMod 67) (h : AllLucasSquaresMod67 C u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  by_cases hC : C = 0
  · subst hC; exact Or.inl ((allLucasSquaresMod67_zero_iff u v).mp h).1
  · rcases h.2.2.2.2.1 with ⟨r, rfl⟩
    have hr : r ≠ 0 := fun h0 => hC (by rw [h0]; ring)
    rcases exists_inv67 hr with ⟨s, hrs⟩
    have hs1 : s ^ 2 * r ^ 2 = 1 := by calc s ^ 2 * r ^ 2 = (r * s) ^ 2 := by ring
      _ = 1 := by rw [hrs]; ring
    have hsc := scale_allLucasSquaresMod67 s h
    rw [hs1] at hsc
    have cancel_s : ∀ w : ZMod 67, s ^ 2 * w = 0 → w = 0 := fun w hw => by
      calc w = (r * s) ^ 2 * w := by rw [hrs]; ring
        _ = r ^ 2 * (s ^ 2 * w) := by ring
        _ = 0 := by rw [hw]; ring
    have h1_step : s ^ 2 * u = 0 ∨ s ^ 2 * v = 0 ∨
        s ^ 2 * u + s ^ 2 * v = 0 ∨ s ^ 2 * u - s ^ 2 * v = 0 := by
      rcases (allLucasSquaresMod67_one_iff _ _).mp hsc with
        ⟨hu0, _⟩ | ⟨hv0, _⟩ | ⟨hu14, hv14⟩ | ⟨hu32, hv32⟩
      · exact Or.inl hu0
      · exact Or.inr (Or.inl hv0)
      · rcases hu14 with h1 | h1 <;> rcases hv14 with h2 | h2 <;> rw [h1, h2]
        · exact Or.inr (Or.inr (Or.inr (by ring)))
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inr (by ring)))
      · rcases hu32 with h1 | h1 <;> rcases hv32 with h2 | h2 <;> rw [h1, h2]
        · exact Or.inr (Or.inr (Or.inr (by ring)))
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inr (by ring)))
    rcases h1_step with hu0 | hv0 | huv0 | hmuv0
    · exact Or.inl (cancel_s u hu0)
    · exact Or.inr (Or.inl (cancel_s v hv0))
    · exact Or.inr (Or.inr (Or.inl (cancel_s (u + v) (by rw [mul_add]; exact huv0))))
    · exact Or.inr (Or.inr (Or.inr (cancel_s (u - v) (by rw [mul_sub]; exact hmuv0))))

theorem lucas_mod67_step_prod_eq_zero (C u v : ZMod 67) (h : AllLucasSquaresMod67 C u v) :
    u * v * (u + v) * (u - v) = 0 := by
  rcases lucas_mod67_step_zero C u v h with rfl | rfl | huv | hmuv <;>
    [ring; ring; (rw [huv]; ring); (rw [hmuv]; ring)]

private theorem sq_entry67 {C u v : ℤ} (h : AllPositiveSquares (lucasSquare C u v))
    (i j : Fin 3) : IsSquareMod67 (((lucasSquare C u v).entry i j : ℤ) : ZMod 67) := by
  rcases ((allPositiveSquares_iff_entry _).mp h i j).2 with ⟨r, hr⟩
  exact ⟨r, by rw [hr]; push_cast; rfl⟩

theorem allLucasSquaresMod67_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod67 (C : ZMod 67) (u : ZMod 67) (v : ZMod 67) :=
  ⟨by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 0 0,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 0 1,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 0 2,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 1 0,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 1 1,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 1 2,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 2 0,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 2 1,
   by simpa [Square3x3.entry, lucasSquare] using sq_entry67 h 2 2⟩

/-- **Unconditional Mod-67 Step-Product Divisibility**: `67` divides one of `u, v, u + v, u - v`
(hence `67 ∣ u * v * (u + v) * (u - v)`) for EVERY integer Lucas square of positive squares! -/
theorem sixty_seven_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    ((67 : ℤ) ∣ u ∨ (67 : ℤ) ∣ v ∨ (67 : ℤ) ∣ (u + v) ∨ (67 : ℤ) ∣ (u - v)) ∧
    (67 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hm := allLucasSquaresMod67_of_allPositiveSquares C u v h
  refine ⟨?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 67).mp
    (by push_cast; exact lucas_mod67_step_prod_eq_zero _ _ _ hm)⟩
  rcases lucas_mod67_step_zero _ _ _ hm with h0 | h0 | h0 | h0
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 67).mp h0)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 67).mp h0))
  · exact Or.inr (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 67).mp (by push_cast; exact h0))))
  · exact Or.inr (Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 67).mp (by push_cast; exact h0))))

/-- In any `IsMagicSquareOfSquares S`, `67` divides the four-step product unconditionally. -/
theorem magicSquare_sixty_seven_dvd_step_prod (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (67 : ℤ) ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have ha01 := congrArg Square3x3.a01 hS; have ha10 := congrArg Square3x3.a10 hS
  dsimp [lucasSquare] at ha01 ha10
  have e01 : (S.a22 - S.a11) + (S.a20 - S.a11) = S.a01 - S.a11 := by linarith
  have e10 : (S.a22 - S.a11) - (S.a20 - S.a11) = S.a10 - S.a11 := by linarith
  rw [← e01, ← e10]; rw [hS] at hpos
  exact (sixty_seven_dvd_step_prod_of_allPositiveSquares S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos).2

private theorem ap67_dvd_both {x c z : ℕ}
    (hap : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2) :
    (67 ∣ c → 67 ∣ x ∧ 67 ∣ z) ∧ (67 ∣ x → 67 ∣ c) ∧ (67 ∣ z → 67 ∣ c) := by
  have hp67 : Nat.Prime 67 := by decide
  have toZ : ∀ {n : ℕ}, 67 ∣ n ↔ ((n : ℤ) : ZMod 67) = 0 := fun {n} => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd]
  have hmod : ((x : ZMod 67)) ^ 2 + (z : ZMod 67) ^ 2 = 2 * (c : ZMod 67) ^ 2 := by
    have hc := congrArg (fun t : ℤ => (t : ZMod 67)) hap; push_cast at hc; exact hc
  have leg_to_c : ∀ a b : ZMod 67, a = 0 → a ^ 2 + b ^ 2 = 2 * (c : ZMod 67) ^ 2 →
      (c : ZMod 67) = 0 := by
    intro a b ha heq; rw [ha] at heq
    by_contra hc_ne
    rcases exists_inv67 hc_ne with ⟨s, hcs⟩
    have h2sq : IsSquareMod67 2 := ⟨b * s, by
      calc (2 : ZMod 67) = 2 * ((c : ZMod 67) * s) ^ 2 := by rw [hcs]; ring
        _ = (2 * (c : ZMod 67) ^ 2) * s ^ 2 := by ring
        _ = (0 ^ 2 + b ^ 2) * s ^ 2 := by rw [← heq]
        _ = (b * s) ^ 2 := by ring⟩
    have htrue := (isSq67_eq_true_iff 2).mpr h2sq
    rw [mask67_sound.2.2.2] at htrue; exact Bool.noConfusion htrue
  refine ⟨fun hc => ?_, fun hx => ?_, fun hz => ?_⟩
  · have hc0 : (c : ZMod 67) = 0 := by simpa using toZ.mp hc
    rw [hc0] at hmod
    have hpm : (0 : ZMod 67) - (x : ZMod 67) ^ 2 = (z : ZMod 67) ^ 2 := by
      calc (0 : ZMod 67) - (x : ZMod 67) ^ 2
          = 2 * (0 : ZMod 67) ^ 2 - ((x : ZMod 67) ^ 2 + (z : ZMod 67) ^ 2) + (z : ZMod 67) ^ 2 := by ring
        _ = (z : ZMod 67) ^ 2 := by rw [← hmod]; ring
    have hx2_zero : (x : ZMod 67) ^ 2 = 0 :=
      zero_of_pm_sq67 ⟨z, hpm⟩ ⟨x, by ring⟩
    have hx_dvd : 67 ∣ x ^ 2 := by
      have hcz : (((x ^ 2 : ℕ) : ℤ) : ZMod 67) = 0 := by push_cast; exact hx2_zero
      exact toZ.mpr hcz
    have hx67 : 67 ∣ x := hp67.dvd_of_dvd_pow hx_dvd
    have hx0 : (x : ZMod 67) = 0 := by simpa using toZ.mp hx67
    rw [hx0] at hmod
    have hz_dvd : 67 ∣ z ^ 2 := by
      have hcz : (((z ^ 2 : ℕ) : ℤ) : ZMod 67) = 0 := by push_cast; simpa using hmod
      exact toZ.mpr hcz
    exact ⟨hx67, hp67.dvd_of_dvd_pow hz_dvd⟩
  · have hx0 : (x : ZMod 67) = 0 := by simpa using toZ.mp hx
    exact toZ.mpr (by simpa using leg_to_c _ _ hx0 hmod)
  · have hz0 : (z : ZMod 67) = 0 := by simpa using toZ.mp hz
    exact toZ.mpr (by simpa using leg_to_c _ _ hz0 (by rw [add_comm]; exact hmod))

/-- Because `-1` and `2` are non-squares mod `67`, `67` divides none of the 9 roots of any
primitive `RootSquare3x3` (in particular `Nat.Coprime 67 R.r11`). -/
theorem not_sixty_seven_dvd_primitive_root (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ¬ (67 ∣ R.r00 ∨ 67 ∣ R.r01 ∨ 67 ∣ R.r02 ∨ 67 ∣ R.r10 ∨ 67 ∣ R.r11 ∨
       67 ∣ R.r12 ∨ 67 ∣ R.r20 ∨ 67 ∣ R.r21 ∨ 67 ∣ R.r22) ∧
    Nat.Coprime 67 R.r11 := by
  have hp67 : Nat.Prime 67 := by decide
  rcases hmag.1 with ⟨M, hM⟩
  rcases hM with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  dsimp [RootSquare3x3.toSquare] at hr0 hr1 hr2 hc0 hc1 hc2 hd0 hd1
  have a1 := ap67_dvd_both (x := R.r00) (c := R.r11) (z := R.r22) (by linarith)
  have a2 := ap67_dvd_both (x := R.r02) (c := R.r11) (z := R.r20) (by linarith)
  have a3 := ap67_dvd_both (x := R.r01) (c := R.r11) (z := R.r21) (by linarith)
  have a4 := ap67_dvd_both (x := R.r10) (c := R.r11) (z := R.r12) (by linarith)
  have hno : ¬ (67 ∣ R.r00 ∨ 67 ∣ R.r01 ∨ 67 ∣ R.r02 ∨ 67 ∣ R.r10 ∨ 67 ∣ R.r11 ∨
      67 ∣ R.r12 ∨ 67 ∣ R.r20 ∨ 67 ∣ R.r21 ∨ 67 ∣ R.r22) := by
    intro hdvd
    have hc : 67 ∣ R.r11 := by
      rcases hdvd with h | h | h | h | h | h | h | h | h
      · exact a1.2.1 h
      · exact a3.2.1 h
      · exact a2.2.1 h
      · exact a4.2.1 h
      · exact h
      · exact a4.2.2 h
      · exact a2.2.2 h
      · exact a3.2.2 h
      · exact a1.2.2 h
    exact hprim 67 hp67 ⟨(a1.1 hc).1, (a3.1 hc).1, (a2.1 hc).1, (a4.1 hc).1, hc,
      (a4.1 hc).2, (a2.1 hc).2, (a3.1 hc).2, (a1.1 hc).2⟩
  exact ⟨hno, hp67.coprime_iff_not_dvd.mpr fun hd =>
    hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd)))))⟩

end MagicSquared.Modular.Mod67
