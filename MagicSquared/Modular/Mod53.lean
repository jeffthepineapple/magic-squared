import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 53

Exact `ZMod 53` (`53 % 4 = 1`, `-1 = 23²`) local survivor laws, exact survivor counts, and
integer divisibility lifts for `lucasSquare C u v`:
- **`C = 1`**: Exactly `33` pairs `(u, v) ∈ (ZMod 53)²` survive: `25` axis pairs (`u = 0` or
  `v = 0` with the other step in `{0, ±5, ±8, ±10, ±12, ±14, ±16}`), plus `4` diagonal pairs
  `(u, v) ∈ {±5}²` and `4` diagonal pairs `(u, v) ∈ {±8}²`. Every solution satisfies
  `u * v * (u + v) * (u - v) = 0`, and all 9 entries are nonzero in `ZMod 53`.
- **`C = 0` (`53 ∣ C`)**: Exactly `157` pairs `(u, v) ∈ (ZMod 53)²` survive (`u, v, u + v, u - v`
  all squares in `ZMod 53`; ratio `v / u ∈ {0, ±10, ±16}` when `u ≠ 0`).
- **Over `ℤ`**: `53 ∣ C * u * v * (u + v) * (u - v)` and `53 ∣ S.a11 ↔ ∃ x ∈ S.toList, 53 ∣ x`.
-/

namespace MagicSquared.Modular.Mod53

local instance : Fact (Nat.Prime 53) := ⟨by decide⟩

/-- An element of `ZMod 53` is a quadratic residue (including `0`). -/
def IsSquareMod53 (x : ZMod 53) : Prop :=
  ∃ r : ZMod 53, x = r ^ 2

/-- O(1) bitmask test for the 27 quadratic residues in `ZMod 53`. -/
def isSquareMod53Bool (x : ZMod 53) : Bool :=
  ((0x12dd703303aed3 >>> x.val) &&& 1) == 1

private def sqrtTable53 : List (ZMod 53) :=
  [0, 1, 0, 0, 2, 0, 18, 22, 0, 3, 13, 8, 0, 15, 0, 11, 4, 21, 0, 0, 0, 0, 0, 0, 17, 5, 0,
   0, 9, 20, 0, 0, 0, 0, 0, 0, 6, 14, 12, 0, 26, 0, 25, 19, 16, 0, 24, 10, 0, 7, 0, 0, 23]

private def sqrtMod53 (x : ZMod 53) : ZMod 53 :=
  sqrtTable53.getD x.val 0

private theorem isSquareMod53Bool_sq : ∀ r : ZMod 53, isSquareMod53Bool (r ^ 2) = true := by decide

private theorem sqrtMod53_spec :
    ∀ x : ZMod 53, isSquareMod53Bool x = true → x = (sqrtMod53 x) ^ 2 := by decide

theorem isSquareMod53Bool_eq_true_iff (x : ZMod 53) :
    isSquareMod53Bool x = true ↔ IsSquareMod53 x :=
  ⟨fun h => ⟨sqrtMod53 x, sqrtMod53_spec x h⟩, fun ⟨r, hr⟩ => hr ▸ isSquareMod53Bool_sq r⟩

instance instDecidablePredIsSquareMod53 : DecidablePred IsSquareMod53 :=
  fun x => decidable_of_iff (isSquareMod53Bool x = true) (isSquareMod53Bool_eq_true_iff x)

/-- Row-major list of the 9 entries of the Lucas square `(C, u, v)` in `ZMod 53`. -/
def lucasEntriesMod53 (C u v : ZMod 53) : List (ZMod 53) :=
  [C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u]

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 53`. -/
def LucasAllSquaresMod53 (C u v : ZMod 53) : Prop :=
  IsSquareMod53 (C - u) ∧ IsSquareMod53 (C + u + v) ∧ IsSquareMod53 (C - v) ∧
  IsSquareMod53 (C + u - v) ∧ IsSquareMod53 C ∧ IsSquareMod53 (C - u + v) ∧
  IsSquareMod53 (C + v) ∧ IsSquareMod53 (C - u - v) ∧ IsSquareMod53 (C + u)

/-- Computable boolean version of `LucasAllSquaresMod53`. -/
def lucasAllSquaresMod53Bool (C u v : ZMod 53) : Bool :=
  isSquareMod53Bool (C - u) && isSquareMod53Bool (C + u + v) && isSquareMod53Bool (C - v) &&
  isSquareMod53Bool (C + u - v) && isSquareMod53Bool C && isSquareMod53Bool (C - u + v) &&
  isSquareMod53Bool (C + v) && isSquareMod53Bool (C - u - v) && isSquareMod53Bool (C + u)

theorem lucasAllSquaresMod53Bool_eq_true_iff (C u v : ZMod 53) :
    lucasAllSquaresMod53Bool C u v = true ↔ LucasAllSquaresMod53 C u v := by
  simp only [lucasAllSquaresMod53Bool, LucasAllSquaresMod53, Bool.and_eq_true,
    isSquareMod53Bool_eq_true_iff, and_assoc]

instance instDecidableLucasAllSquaresMod53 (C u v : ZMod 53) :
    Decidable (LucasAllSquaresMod53 C u v) :=
  decidable_of_iff _ (lucasAllSquaresMod53Bool_eq_true_iff C u v)

/-- Allowed single-axis steps `t` at `C = 1` (`1 ± t` both squares): `{0, ±5, ±8, ±10, ±12, ±14, ±16}`. -/
def isAllowedStepMod53 (t : ZMod 53) : Bool :=
  ((0x12aa000015521 >>> t.val) &&& 1) == 1

/-- Allowed ratios `v / u` at `C = 0` (`u ≠ 0`): `{0, ±10, ±16}`. -/
def isAllowedZeroCenterRatioMod53 (t : ZMod 53) : Bool :=
  ((0x82000010401 >>> t.val) &&& 1) == 1

private def nonzeroAllowed53 : List (ZMod 53) :=
  [5, -5, 8, -8, 10, -10, 12, -12, 14, -14, 16, -16]

theorem isAllowedStepMod53_eq_true_iff (t : ZMod 53) :
    isAllowedStepMod53 t = true ↔ IsSquareMod53 (1 + t) ∧ IsSquareMod53 (1 - t) := by
  have h : ∀ x : ZMod 53, isAllowedStepMod53 x = true ↔
      isSquareMod53Bool (1 + x) = true ∧ isSquareMod53Bool (1 - x) = true := by decide
  simpa only [isSquareMod53Bool_eq_true_iff] using h t

theorem isAllowedStepMod53_iff_mem (t : ZMod 53) :
    isAllowedStepMod53 t = true ↔
      t = 0 ∨ t = 5 ∨ t = -5 ∨ t = 8 ∨ t = -8 ∨ t = 10 ∨ t = -10 ∨
      t = 12 ∨ t = -12 ∨ t = 14 ∨ t = -14 ∨ t = 16 ∨ t = -16 := by
  revert t; decide

private theorem isAllowedStepMod53_iff_zero_or_list :
    ∀ t : ZMod 53, isAllowedStepMod53 t = true ↔ t = 0 ∨ t ∈ nonzeroAllowed53 := by decide

private theorem nonzeroAllowed53_pairs :
    (nonzeroAllowed53.all fun u => nonzeroAllowed53.all fun v =>
      lucasAllSquaresMod53Bool 1 u v ==
        (((u == 5 || u == -5) && (v == 5 || v == -5)) ||
         ((u == 8 || u == -8) && (v == 8 || v == -8)))) = true := by
  decide

private theorem allowedStepMod53_add_sub_ne_zero :
    ∀ t : ZMod 53, isAllowedStepMod53 t = true → 1 + t ≠ 0 ∧ 1 - t ≠ 0 := by decide

theorem isAllowedZeroCenterRatioMod53_iff (t : ZMod 53) :
    isAllowedZeroCenterRatioMod53 t = true ↔
      IsSquareMod53 t ∧ IsSquareMod53 (1 + t) ∧ IsSquareMod53 (1 - t) := by
  have h : ∀ x : ZMod 53, isAllowedZeroCenterRatioMod53 x = true ↔
      isSquareMod53Bool x = true ∧ isSquareMod53Bool (1 + x) = true ∧
      isSquareMod53Bool (1 - x) = true := by decide
  simpa only [isSquareMod53Bool_eq_true_iff] using h t

theorem isAllowedZeroCenterRatioMod53_iff_mem (t : ZMod 53) :
    isAllowedZeroCenterRatioMod53 t = true ↔
      t = 0 ∨ t = 10 ∨ t = -10 ∨ t = 16 ∨ t = -16 := by
  revert t; decide

theorem isSquareMod53_neg {x : ZMod 53} (h : IsSquareMod53 x) : IsSquareMod53 (-x) := by
  rcases h with ⟨r, rfl⟩
  have h23 : (23 : ZMod 53) ^ 2 = -1 := by decide
  exact ⟨23 * r, by calc -(r ^ 2) = (-1) * r ^ 2 := by ring
    _ = (23 : ZMod 53) ^ 2 * r ^ 2 := by rw [h23]
    _ = (23 * r) ^ 2 := by ring⟩

theorem isSquareMod53_mul_sq {x : ZMod 53} (k : ZMod 53) (h : IsSquareMod53 x) :
    IsSquareMod53 (k ^ 2 * x) := by
  rcases h with ⟨r, rfl⟩; exact ⟨k * r, by ring⟩

theorem lucasAllSquaresMod53_mul_sq {C u v : ZMod 53} (k : ZMod 53)
    (h : LucasAllSquaresMod53 C u v) :
    LucasAllSquaresMod53 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨by simpa [mul_sub] using isSquareMod53_mul_sq k h00, ?_,
    by simpa [mul_sub] using isSquareMod53_mul_sq k h02, ?_, isSquareMod53_mul_sq k h11, ?_,
    by simpa [mul_add] using isSquareMod53_mul_sq k h20, ?_,
    by simpa [mul_add] using isSquareMod53_mul_sq k h22⟩
  · rw [show k ^ 2 * C + k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C + u + v) by ring]
    exact isSquareMod53_mul_sq k h01
  · rw [show k ^ 2 * C + k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C + u - v) by ring]
    exact isSquareMod53_mul_sq k h10
  · rw [show k ^ 2 * C - k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C - u + v) by ring]
    exact isSquareMod53_mul_sq k h12
  · rw [show k ^ 2 * C - k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C - u - v) by ring]
    exact isSquareMod53_mul_sq k h21

/-- Exact survivor law for center `C = 1` in `ZMod 53` (33 solutions). -/
theorem lucas_mod53_center_one_iff (u v : ZMod 53) :
    LucasAllSquaresMod53 1 u v ↔
      (u = 0 ∧ isAllowedStepMod53 v = true) ∨
      (v = 0 ∧ isAllowedStepMod53 u = true) ∨
      ((u = 5 ∨ u = -5) ∧ (v = 5 ∨ v = -5)) ∨
      ((u = 8 ∨ u = -8) ∧ (v = 8 ∨ v = -8)) := by
  constructor
  · intro h
    have hu_al := (isAllowedStepMod53_eq_true_iff u).mpr ⟨h.2.2.2.2.2.2.2.2, h.1⟩
    have hv_al := (isAllowedStepMod53_eq_true_iff v).mpr ⟨h.2.2.2.2.2.2.1, h.2.2.1⟩
    rcases (isAllowedStepMod53_iff_zero_or_list u).mp hu_al with rfl | hu_mem
    · exact Or.inl ⟨rfl, hv_al⟩
    · rcases (isAllowedStepMod53_iff_zero_or_list v).mp hv_al with rfl | hv_mem
      · exact Or.inr (Or.inl ⟨rfl, hu_al⟩)
      · have hbool := (lucasAllSquaresMod53Bool_eq_true_iff 1 u v).mpr h
        have hpair := List.all_eq_true.mp (List.all_eq_true.mp nonzeroAllowed53_pairs u hu_mem) v hv_mem
        rw [hbool, Bool.true_beq] at hpair
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpair
        exact Or.inr (Or.inr hpair)
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu5, hv5⟩ | ⟨hu8, hv8⟩)
    · rcases (isAllowedStepMod53_eq_true_iff v).mp hv with ⟨hp, hm⟩
      have h1 : IsSquareMod53 (1 : ZMod 53) := ⟨1, by ring⟩
      refine ⟨?_, ?_, hm, ?_, h1, ?_, hp, ?_, ?_⟩ <;> simpa using ‹_›
    · rcases (isAllowedStepMod53_eq_true_iff u).mp hu with ⟨hp, hm⟩
      have h1 : IsSquareMod53 (1 : ZMod 53) := ⟨1, by ring⟩
      refine ⟨hm, ?_, ?_, ?_, h1, ?_, ?_, ?_, hp⟩ <;> simpa using ‹_›
    · rw [← lucasAllSquaresMod53Bool_eq_true_iff]
      rcases hu5 with rfl | rfl <;> rcases hv5 with rfl | rfl <;> decide
    · rw [← lucasAllSquaresMod53Bool_eq_true_iff]
      rcases hu8 with rfl | rfl <;> rcases hv8 with rfl | rfl <;> decide

/-- Exact survivor count at `C = 1` in `(ZMod 53)²`: `25` axis pairs + `8` diagonal pairs = `33`. -/
theorem card_lucasAllSquaresMod53_center_one :
    (Finset.univ.filter (fun p : ZMod 53 × ZMod 53 => LucasAllSquaresMod53 1 p.1 p.2)).card = 33 := by
  let A : Finset (ZMod 53) := Finset.univ.filter (fun t => isAllowedStepMod53 t = true)
  let Axis : Finset (ZMod 53 × ZMod 53) :=
    (({0} : Finset (ZMod 53)) ×ˢ A) ∪ (A ×ˢ ({0} : Finset (ZMod 53)))
  let D5 : Finset (ZMod 53) := {5, -5}
  let D8 : Finset (ZMod 53) := {8, -8}
  let Diag : Finset (ZMod 53 × ZMod 53) := (D5 ×ˢ D5) ∪ (D8 ×ˢ D8)
  have hA : A.card = 13 := by decide
  have h0A : (0 : ZMod 53) ∈ A := by decide
  have h5ne : (5 : ZMod 53) ≠ -5 := by decide
  have h8ne : (8 : ZMod 53) ≠ -8 := by decide
  have h58 : (5 : ZMod 53) ≠ 8 ∧ (5 : ZMod 53) ≠ -8 ∧ (-5 : ZMod 53) ≠ 8 ∧ (-5 : ZMod 53) ≠ -8 := by
    decide
  have hnz : (5 : ZMod 53) ≠ 0 ∧ (-5 : ZMod 53) ≠ 0 ∧ (8 : ZMod 53) ≠ 0 ∧ (-8 : ZMod 53) ≠ 0 := by
    decide
  have heq : (Finset.univ.filter (fun p : ZMod 53 × ZMod 53 => LucasAllSquaresMod53 1 p.1 p.2)) =
      Axis ∪ Diag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lucas_mod53_center_one_iff,
      Axis, Diag, D5, D8, A, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨h2.2, h2.1⟩)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    · rintro ((h1 | h2) | (h3 | h4))
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h2.2, h2.1⟩)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
  have hinter : (({0} : Finset (ZMod 53)) ×ˢ A) ∩ (A ×ˢ ({0} : Finset (ZMod 53))) = {(0, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hu, _⟩, ⟨_, hv⟩⟩ => ⟨hu, hv⟩, fun ⟨hu, hv⟩ => ⟨⟨hu, hv ▸ h0A⟩, ⟨hu ▸ h0A, hv⟩⟩⟩
  have hAxis : Axis.card = 25 := by
    have hcard := Finset.card_union_add_card_inter
      (({0} : Finset (ZMod 53)) ×ˢ A) (A ×ˢ ({0} : Finset (ZMod 53)))
    rw [hinter, Finset.card_singleton, Finset.card_product, Finset.card_product,
      Finset.card_singleton, hA] at hcard
    dsimp only [Axis]; omega
  have hDdisj : Disjoint (D5 ×ˢ D5) (D8 ×ˢ D8) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, _⟩ h1 h2
    simp only [D5, D8, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1.1 with rfl | rfl <;> rcases h2.1 with h | h
    · exact h58.1 h
    · exact h58.2.1 h
    · exact h58.2.2.1 h
    · exact h58.2.2.2 h
  have hDiag : Diag.card = 8 := by
    dsimp only [Diag]
    rw [Finset.card_union_of_disjoint hDdisj, Finset.card_product, Finset.card_product,
      Finset.card_pair h5ne, Finset.card_pair h8ne]
  have hdisj : Disjoint Axis Diag := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hax hdg
    simp only [Axis, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hax
    simp only [Diag, D5, D8, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hdg
    rcases hax with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · rcases hdg with ⟨h | h, _⟩ | ⟨h | h, _⟩
      · exact hnz.1 h.symm
      · exact hnz.2.1 h.symm
      · exact hnz.2.2.1 h.symm
      · exact hnz.2.2.2 h.symm
    · rcases hdg with ⟨_, h | h⟩ | ⟨_, h | h⟩
      · exact hnz.1 h.symm
      · exact hnz.2.1 h.symm
      · exact hnz.2.2.1 h.symm
      · exact hnz.2.2.2 h.symm
  rw [heq, Finset.card_union_of_disjoint hdisj, hAxis, hDiag]

/-- At `C = 1` in `ZMod 53`, at least one of the four Lucas steps vanishes. -/
theorem lucas_mod53_center_one_step_zero (u v : ZMod 53) (h : LucasAllSquaresMod53 1 u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  rcases (lucas_mod53_center_one_iff u v).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))

theorem lucas_mod53_center_one_step_prod_eq_zero (u v : ZMod 53) (h : LucasAllSquaresMod53 1 u v) :
    u * v * (u + v) * (u - v) = 0 := by
  rcases lucas_mod53_center_one_step_zero u v h with rfl | rfl | huv | hmuv
  · ring
  · ring
  · rw [huv]; ring
  · rw [hmuv]; ring

theorem lucas_mod53_center_one_entries_nonzero (u v : ZMod 53) (h : LucasAllSquaresMod53 1 u v) :
    1 - u ≠ 0 ∧ 1 + u + v ≠ 0 ∧ 1 - v ≠ 0 ∧ 1 + u - v ≠ 0 ∧ (1 : ZMod 53) ≠ 0 ∧
    1 - u + v ≠ 0 ∧ 1 + v ≠ 0 ∧ 1 - u - v ≠ 0 ∧ 1 + u ≠ 0 := by
  have h10 : (1 : ZMod 53) ≠ 0 := by decide
  rcases (lucas_mod53_center_one_iff u v).mp h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu5, hv5⟩ | ⟨hu8, hv8⟩
  · rcases allowedStepMod53_add_sub_ne_zero v hv with ⟨hp, hm⟩
    exact ⟨by simp [h10], by simpa using hp, hm, by simpa using hm, h10,
      by simpa using hp, hp, by simpa using hm, by simp [h10]⟩
  · rcases allowedStepMod53_add_sub_ne_zero u hu with ⟨hp, hm⟩
    exact ⟨hm, by simpa using hp, by simp [h10], by simpa using hp, h10,
      by simpa using hm, by simp [h10], by simpa using hm, hp⟩
  · rcases hu5 with rfl | rfl <;> rcases hv5 with rfl | rfl <;> decide
  · rcases hu8 with rfl | rfl <;> rcases hv8 with rfl | rfl <;> decide

/-- Exact survivor law for center `C = 0` in `ZMod 53`. -/
theorem lucas_mod53_center_zero_iff (u v : ZMod 53) :
    LucasAllSquaresMod53 0 u v ↔
      IsSquareMod53 u ∧ IsSquareMod53 v ∧ IsSquareMod53 (u + v) ∧ IsSquareMod53 (u - v) := by
  constructor
  · rintro ⟨_, h01, _, h10, _, _, h20, _, h22⟩
    exact ⟨by simpa using h22, by simpa using h20, by simpa using h01, by simpa using h10⟩
  · rintro ⟨hu, hv, huv, hmuv⟩
    refine ⟨by simpa using isSquareMod53_neg hu, by simpa using huv,
      by simpa using isSquareMod53_neg hv, by simpa using hmuv, ⟨0, by ring⟩, ?_,
      by simpa using hv, ?_, by simpa using hu⟩
    · rw [show (0 : ZMod 53) - u + v = -(u - v) by ring]; exact isSquareMod53_neg hmuv
    · rw [show (0 : ZMod 53) - u - v = -(u + v) by ring]; exact isSquareMod53_neg huv

theorem lucas_mod53_center_zero_u_one_iff (v : ZMod 53) :
    LucasAllSquaresMod53 0 1 v ↔ isAllowedZeroCenterRatioMod53 v = true := by
  rw [lucas_mod53_center_zero_iff, isAllowedZeroCenterRatioMod53_iff]
  have h1 : IsSquareMod53 (1 : ZMod 53) := ⟨1, by ring⟩; simp [h1]

theorem lucas_mod53_center_zero_ratio_iff (u v : ZMod 53) :
    LucasAllSquaresMod53 0 u v ↔
      (u = 0 ∧ IsSquareMod53 v) ∨
      (u ≠ 0 ∧ IsSquareMod53 u ∧
        ∃ t : ZMod 53, isAllowedZeroCenterRatioMod53 t = true ∧ v = u * t) := by
  by_cases hu : u = 0
  · subst hu
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, lucas_mod53_center_zero_iff]
    exact ⟨fun h => h.2.1,
      fun hv => ⟨⟨0, by ring⟩, hv, by simpa using hv, by simpa using isSquareMod53_neg hv⟩⟩
  · simp only [hu, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro h
      rcases ((lucas_mod53_center_zero_iff u v).mp h).1 with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun h0 => hu (by rw [h0]; ring)
      have hsc : LucasAllSquaresMod53 0 ((c⁻¹) ^ 2 * c ^ 2) ((c⁻¹) ^ 2 * v) := by
        simpa using lucasAllSquaresMod53_mul_sq c⁻¹ h
      rw [show (c⁻¹) ^ 2 * c ^ 2 = (1 : ZMod 53) by rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]] at hsc
      refine ⟨⟨c, rfl⟩, (c⁻¹) ^ 2 * v, (lucas_mod53_center_zero_u_one_iff _).mp hsc, ?_⟩
      calc v = (c * c⁻¹) ^ 2 * v := by rw [mul_inv_cancel₀ hc0, one_pow, one_mul]
        _ = c ^ 2 * ((c⁻¹) ^ 2 * v) := by ring
    · rintro ⟨⟨c, rfl⟩, t, ht, rfl⟩
      simpa using lucasAllSquaresMod53_mul_sq c ((lucas_mod53_center_zero_u_one_iff t).mpr ht)

/-- Exact survivor count at `C = 0` in `(ZMod 53)²`: `27 + 26 * 5 = 157`. -/
theorem card_lucasAllSquaresMod53_center_zero :
    (Finset.univ.filter (fun p : ZMod 53 × ZMod 53 => LucasAllSquaresMod53 0 p.1 p.2)).card = 157 := by
  let S0 : Finset (ZMod 53) := Finset.univ.filter (fun x => isSquareMod53Bool x = true)
  let U : Finset (ZMod 53) := Finset.univ.filter (fun u => u ≠ 0 ∧ isSquareMod53Bool u = true)
  let T : Finset (ZMod 53) := Finset.univ.filter (fun t => isAllowedZeroCenterRatioMod53 t = true)
  have hS0 : S0.card = 27 := by decide
  have hU : U.card = 26 := by decide
  have hT : T.card = 5 := by decide
  let B : Finset (ZMod 53 × ZMod 53) := U.biUnion (fun u => T.image (fun t => (u, u * t)))
  have heq : (Finset.univ.filter (fun p : ZMod 53 × ZMod 53 =>
      LucasAllSquaresMod53 0 p.1 p.2)) = (({0} : Finset (ZMod 53)) ×ˢ S0) ∪ B := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lucas_mod53_center_zero_ratio_iff,
      ← isSquareMod53Bool_eq_true_iff, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, B, U, T, S0, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, hv⟩ | ⟨hu0, husq, t, ht, rfl⟩)
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨u, ⟨hu0, husq⟩, t, ht, rfl, rfl⟩
    · rintro (⟨rfl, hv⟩ | ⟨u', ⟨hu0, husq⟩, t, ht, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨hu0, husq, t, ht, rfl⟩
  have hdisj : Disjoint (({0} : Finset (ZMod 53)) ×ˢ S0) B := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1
    simp only [B, U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, ⟨hu0, _⟩, _, _, rfl, _⟩; exact hu0 h1.1
  have hBdisj : (U : Set (ZMod 53)).PairwiseDisjoint (fun u => T.image (fun t => (u, u * t))) := by
    intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, h2a, _⟩; exact hne h2a.symm
  have himg : ∀ u ∈ U, (T.image (fun t => (u, u * t))).card = 5 := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2.1
    rw [Finset.card_image_of_injective T]
    · exact hT
    · intro t₁ t₂ h
      exact mul_left_cancel₀ hu0 (Prod.mk.inj h).2
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_singleton, hS0,
    Finset.card_biUnion hBdisj, Finset.sum_congr rfl himg, Finset.sum_const, hU]; rfl

/-- Exact survivor law for any nonzero center `C ≠ 0` in `ZMod 53`. -/
theorem lucas_mod53_center_ne_zero_iff {C : ZMod 53} (hC : C ≠ 0) (u v : ZMod 53) :
    LucasAllSquaresMod53 C u v ↔
      IsSquareMod53 C ∧
        ((u = 0 ∧ IsSquareMod53 (C + v) ∧ IsSquareMod53 (C - v)) ∨
         (v = 0 ∧ IsSquareMod53 (C + u) ∧ IsSquareMod53 (C - u)) ∨
         ((u = 5 * C ∨ u = -5 * C) ∧ (v = 5 * C ∨ v = -5 * C)) ∨
         ((u = 8 * C ∨ u = -8 * C) ∧ (v = 8 * C ∨ v = -8 * C))) := by
  constructor
  · intro h
    rcases h.2.2.2.2.1 with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
    have hsc := lucasAllSquaresMod53_mul_sq c⁻¹ h
    rw [show (c⁻¹) ^ 2 * c ^ 2 = (1 : ZMod 53) by rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]] at hsc
    have hrec : ∀ x : ZMod 53, x = c ^ 2 * ((c⁻¹) ^ 2 * x) := fun x => by
      calc x = (c * c⁻¹) ^ 2 * x := by rw [mul_inv_cancel₀ hc0, one_pow, one_mul]
        _ = c ^ 2 * ((c⁻¹) ^ 2 * x) := by ring
    refine ⟨⟨c, rfl⟩, ?_⟩
    rcases (lucas_mod53_center_one_iff ((c⁻¹) ^ 2 * u) ((c⁻¹) ^ 2 * v)).mp hsc with
      ⟨hu0, _⟩ | ⟨hv0, _⟩ | ⟨hu5, hv5⟩ | ⟨hu8, hv8⟩
    · exact Or.inl ⟨by rw [hrec u, hu0, mul_zero], h.2.2.2.2.2.2.1, h.2.2.1⟩
    · exact Or.inr (Or.inl ⟨by rw [hrec v, hv0, mul_zero], h.2.2.2.2.2.2.2.2, h.1⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · rcases hu5 with h5 | hm5
        · exact Or.inl (by rw [hrec u, h5]; ring)
        · exact Or.inr (by rw [hrec u, hm5]; ring)
      · rcases hv5 with h5 | hm5
        · exact Or.inl (by rw [hrec v, h5]; ring)
        · exact Or.inr (by rw [hrec v, hm5]; ring)
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · rcases hu8 with h8 | hm8
        · exact Or.inl (by rw [hrec u, h8]; ring)
        · exact Or.inr (by rw [hrec u, hm8]; ring)
      · rcases hv8 with h8 | hm8
        · exact Or.inl (by rw [hrec v, h8]; ring)
        · exact Or.inr (by rw [hrec v, hm8]; ring)
  · rintro ⟨hCsq, ⟨rfl, hCv, hCmv⟩ | ⟨rfl, hCu, hCmu⟩ | ⟨hu5, hv5⟩ | ⟨hu8, hv8⟩⟩
    · exact ⟨by simpa using hCsq, by simpa using hCv, hCmv, by simpa using hCmv, hCsq,
        by simpa using hCv, hCv, by simpa using hCmv, by simpa using hCsq⟩
    · exact ⟨hCmu, by simpa using hCu, by simpa using hCsq, by simpa using hCu, hCsq,
        by simpa using hCmu, by simpa using hCsq, by simpa using hCmu, hCu⟩
    · rcases hCsq with ⟨c, rfl⟩
      rcases hu5 with rfl | rfl <;> rcases hv5 with rfl | rfl
      · simpa [mul_comm (c ^ 2)] using lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff 5 5).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * 5 = 5 * c ^ 2 by ring,
          show c ^ 2 * (-5) = -5 * c ^ 2 by ring] using lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff 5 (-5)).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * (-5) = -5 * c ^ 2 by ring,
          show c ^ 2 * 5 = 5 * c ^ 2 by ring] using lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff (-5) 5).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * (-5) = -5 * c ^ 2 by ring] using
          lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff (-5) (-5)).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩))))
    · rcases hCsq with ⟨c, rfl⟩
      rcases hu8 with rfl | rfl <;> rcases hv8 with rfl | rfl
      · simpa [mul_comm (c ^ 2)] using lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff 8 8).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * 8 = 8 * c ^ 2 by ring,
          show c ^ 2 * (-8) = -8 * c ^ 2 by ring] using lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff 8 (-8)).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * (-8) = -8 * c ^ 2 by ring,
          show c ^ 2 * 8 = 8 * c ^ 2 by ring] using lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff (-8) 8).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))))
      · simpa [show c ^ 2 * 1 = c ^ 2 by ring, show c ^ 2 * (-8) = -8 * c ^ 2 by ring] using
          lucasAllSquaresMod53_mul_sq c
          ((lucas_mod53_center_one_iff (-8) (-8)).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩))))

theorem lucas_mod53_entries_nonzero_of_center_ne_zero {C u v : ZMod 53}
    (h : LucasAllSquaresMod53 C u v) (hC : C ≠ 0) :
    C - u ≠ 0 ∧ C + u + v ≠ 0 ∧ C - v ≠ 0 ∧ C + u - v ≠ 0 ∧ C ≠ 0 ∧
    C - u + v ≠ 0 ∧ C + v ≠ 0 ∧ C - u - v ≠ 0 ∧ C + u ≠ 0 := by
  rcases h.2.2.2.2.1 with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
  have hd2c2 : (c⁻¹) ^ 2 * c ^ 2 = (1 : ZMod 53) := by rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
  have hsc := lucasAllSquaresMod53_mul_sq c⁻¹ h
  rw [hd2c2] at hsc
  rcases lucas_mod53_center_one_entries_nonzero _ _ hsc with
    ⟨e00, e01, e02, e10, _, e12, e20, e21, e22⟩
  have nz : ∀ x : ZMod 53, (c⁻¹) ^ 2 * x ≠ 0 → x ≠ 0 := fun x hdx hx => by
    subst hx; exact hdx (by ring)
  refine ⟨nz _ ?_, nz _ ?_, nz _ ?_, nz _ ?_, hC, nz _ ?_, nz _ ?_, nz _ ?_, nz _ ?_⟩
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - u) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * u by ring, hd2c2]; exact e00
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + u + v) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * u + (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e01
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - v) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e02
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + u - v) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * u - (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e10
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - u + v) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * u + (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e12
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + v) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e20
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - u - v) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * u - (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e21
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + u) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * u by ring, hd2c2]; exact e22

/-- Universal mod-53 survivor law across all `(C, u, v) ∈ (ZMod 53)³`. -/
theorem lucas_mod53_survivor_iff (C u v : ZMod 53) :
    LucasAllSquaresMod53 C u v ↔
      (C = 0 ∧ IsSquareMod53 u ∧ IsSquareMod53 v ∧
        IsSquareMod53 (u + v) ∧ IsSquareMod53 (u - v)) ∨
      (C ≠ 0 ∧ IsSquareMod53 C ∧
        ((u = 0 ∧ IsSquareMod53 (C + v) ∧ IsSquareMod53 (C - v)) ∨
         (v = 0 ∧ IsSquareMod53 (C + u) ∧ IsSquareMod53 (C - u)) ∨
         ((u = 5 * C ∨ u = -5 * C) ∧ (v = 5 * C ∨ v = -5 * C)) ∨
         ((u = 8 * C ∨ u = -8 * C) ∧ (v = 8 * C ∨ v = -8 * C)))) := by
  by_cases hC : C = 0
  · subst hC; simp [lucas_mod53_center_zero_iff]
  · simp [hC, lucas_mod53_center_ne_zero_iff hC]

theorem lucas_mod53_step_zero_of_center_ne_zero {C u v : ZMod 53}
    (hC : C ≠ 0) (h : LucasAllSquaresMod53 C u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  rcases (lucas_mod53_center_ne_zero_iff hC u v).mp h with
    ⟨_, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hu5, hv5⟩ | ⟨hu8, hv8⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases hu5 with rfl | rfl <;> rcases hv5 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
  · rcases hu8 with rfl | rfl <;> rcases hv8 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))

/-- Fundamental mod-53 dichotomy: either `C = 0` or one of the four steps `u, v, u ± v` vanishes. -/
theorem lucas_mod53_dichotomy (C u v : ZMod 53) (h : LucasAllSquaresMod53 C u v) :
    C = 0 ∨ u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  by_cases hC : C = 0
  · exact Or.inl hC
  · exact Or.inr (lucas_mod53_step_zero_of_center_ne_zero hC h)

/-- Universal polynomial identity on `(ZMod 53)³` survivors: `C * u * v * (u + v) * (u - v) = 0`. -/
theorem lucas_mod53_universal_prod_zero (C u v : ZMod 53) (h : LucasAllSquaresMod53 C u v) :
    C * u * v * (u + v) * (u - v) = 0 := by
  rcases lucas_mod53_dichotomy C u v h with rfl | rfl | rfl | huv | hmuv
  · ring
  · ring
  · ring
  · rw [huv]; ring
  · rw [hmuv]; ring

/-- Any `Nodup` Lucas square of squares in `ZMod 53` forces `C = 0` and `v / u ∈ {±10, ±16}`. -/
theorem lucas_mod53_of_nodup {C u v : ZMod 53}
    (h : LucasAllSquaresMod53 C u v) (hnd : (lucasEntriesMod53 C u v).Nodup) :
    C = 0 ∧ u ≠ 0 ∧ IsSquareMod53 u ∧
      (v = 10 * u ∨ v = -10 * u ∨ v = 16 * u ∨ v = -16 * u) := by
  have hstep : u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
    unfold lucasEntriesMod53 at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    refine ⟨fun hu => hnd.1.2.2.2.1 (by rw [hu]; ring), fun hv => hnd.2.2.1.2.1 (by rw [hv]; ring),
      fun huv => hnd.2.1.2.2.1 (by calc C + u + v = C + (u + v) := by ring
        _ = C := by rw [huv]; ring),
      fun hmuv => hnd.2.2.2.1.1 (by calc C + u - v = C + (u - v) := by ring
        _ = C := by rw [hmuv]; ring)⟩
  rcases lucas_mod53_dichotomy C u v h with rfl | hu | hv | huv | hmuv
  · rcases (lucas_mod53_center_zero_ratio_iff u v).mp h with ⟨hu0, _⟩ | ⟨hu0, husq, t, ht, rfl⟩
    · exact False.elim (hstep.1 hu0)
    · refine ⟨rfl, hu0, husq, ?_⟩
      rcases (isAllowedZeroCenterRatioMod53_iff_mem t).mp ht with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hstep.2.1 (by ring))
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact False.elim (hstep.1 hu)
  · exact False.elim (hstep.2.1 hv)
  · exact False.elim (hstep.2.2.1 huv)
  · exact False.elim (hstep.2.2.2 hmuv)

theorem isSquareMod53_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    IsSquareMod53 (n : ZMod 53) := by
  rcases h with ⟨r, rfl⟩; exact ⟨(r : ZMod 53), by push_cast; rfl⟩

theorem lucasAllSquaresMod53_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    LucasAllSquaresMod53 (C : ZMod 53) (u : ZMod 53) (v : ZMod 53) := by
  have hent := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp h
  have sq := fun i j => isSquareMod53_of_isSquareInt (hent i j).2
  have h00 := sq 0 0; have h01 := sq 0 1; have h02 := sq 0 2
  have h10 := sq 1 0; have h11 := sq 1 1; have h12 := sq 1 2
  have h20 := sq 2 0; have h21 := sq 2 1; have h22 := sq 2 2
  dsimp [Square3x3.entry, lucasSquare] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  push_cast at h00 h01 h02 h10 h11 h12 h20 h21 h22
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

/-- Over `ℤ`, if all 9 entries of `lucasSquare C u v` are positive squares, `53` divides `C` or
one of the four Lucas steps `u, v, u + v, u - v`. -/
theorem lucas_dvd_53_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (53 : ℤ) ∣ C ∨ (53 : ℤ) ∣ u ∨ (53 : ℤ) ∣ v ∨ (53 : ℤ) ∣ (u + v) ∨ (53 : ℤ) ∣ (u - v) := by
  rcases lucas_mod53_dichotomy (C : ZMod 53) (u : ZMod 53) (v : ZMod 53)
    (lucasAllSquaresMod53_of_allPositiveSquares C u v h) with hC | hu | hv | huv | hmuv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd C 53).mp hC)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 53).mp hu))
  · exact Or.inr (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 53).mp hv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 53).mp (by push_cast; exact huv)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 53).mp (by push_cast; exact hmuv)))))

theorem lucas_dvd_53_product_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (53 : ℤ) ∣ C * u * v * (u + v) * (u - v) := by
  have hmod := lucas_mod53_universal_prod_zero (C : ZMod 53) (u : ZMod 53) (v : ZMod 53)
    (lucasAllSquaresMod53_of_allPositiveSquares C u v h)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 53).mp (by push_cast; exact hmod)

theorem lucas_dvd_53_step_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (53 : ℤ) ∣ C) :
    (53 : ℤ) ∣ u ∨ (53 : ℤ) ∣ v ∨ (53 : ℤ) ∣ (u + v) ∨ (53 : ℤ) ∣ (u - v) :=
  (lucas_dvd_53_of_allPositiveSquares C u v h).resolve_left hC

theorem lucas_dvd_53_step_prod_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (53 : ℤ) ∣ C) :
    (53 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases lucas_dvd_53_step_of_not_dvd_center C u v h hC with hu | hv | huv | hmuv
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huv (u * v)) (u - v)
  · exact dvd_mul_of_dvd_right hmuv (u * v * (u + v))

theorem lucas_not_dvd_53_entry_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (53 : ℤ) ∣ C) :
    ∀ x ∈ (lucasSquare C u v).toList, ¬ (53 : ℤ) ∣ x := by
  have hCz : (C : ZMod 53) ≠ 0 := fun h0 => hC ((ZMod.intCast_zmod_eq_zero_iff_dvd C 53).mp h0)
  rcases lucas_mod53_entries_nonzero_of_center_ne_zero
    (lucasAllSquaresMod53_of_allPositiveSquares C u v h) hCz with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx hdvd
  have hxz : (x : ZMod 53) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 53).mpr hdvd
  unfold Square3x3.toList lucasSquare at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at hxz <;>
    first | exact h00 hxz | exact h01 hxz | exact h02 hxz | exact h10 hxz | exact h11 hxz
          | exact h12 hxz | exact h20 hxz | exact h21 hxz | exact h22 hxz

theorem lucas_center_dvd_53_steps_squares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : (53 : ℤ) ∣ C) :
    IsSquareMod53 (u : ZMod 53) ∧ IsSquareMod53 (v : ZMod 53) ∧
    IsSquareMod53 ((u + v : ℤ) : ZMod 53) ∧ IsSquareMod53 ((u - v : ℤ) : ZMod 53) := by
  have hmod := lucasAllSquaresMod53_of_allPositiveSquares C u v h
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd C 53).mpr hC] at hmod
  simpa only [Int.cast_add, Int.cast_sub] using (lucas_mod53_center_zero_iff _ _).mp hmod

theorem lucas_dvd_53_of_magic (C u v : ℤ) (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (53 : ℤ) ∣ C ∨ (53 : ℤ) ∣ u ∨ (53 : ℤ) ∣ v ∨ (53 : ℤ) ∣ (u + v) ∨ (53 : ℤ) ∣ (u - v) :=
  lucas_dvd_53_of_allPositiveSquares C u v h.2.2

/-- Main mod-53 divisibility law on Lucas magic squares of squares:
`53 ∣ C * u * v * (u + v) * (u - v)`. -/
theorem lucas_dvd_53_product_of_magic (C u v : ℤ) (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (53 : ℤ) ∣ C * u * v * (u + v) * (u - v) :=
  lucas_dvd_53_product_of_allPositiveSquares C u v h.2.2

/-- Mod-53 divisibility law for any 3×3 magic square of squares `S`. -/
theorem magic_square_dvd_53 (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (53 : ℤ) ∣ S.a11 ∨ (53 : ℤ) ∣ (S.a22 - S.a11) ∨ (53 : ℤ) ∣ (S.a20 - S.a11) ∨
    (53 : ℤ) ∣ (S.a01 - S.a11) ∨ (53 : ℤ) ∣ (S.a10 - S.a11) := by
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
  exact lucas_dvd_53_of_allPositiveSquares S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hposL

theorem magic_square_dvd_53_product (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (53 : ℤ) ∣ S.a11 * (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) := by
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
  exact lucas_dvd_53_product_of_allPositiveSquares S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hposL

theorem magic_square_53_dvd_center_iff_exists_entry (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (53 : ℤ) ∣ S.a11 ↔ ∃ x ∈ S.toList, (53 : ℤ) ∣ x := by
  refine ⟨fun hC => ⟨S.a11, by simp [Square3x3.toList], hC⟩, ?_⟩
  rintro ⟨x, hx, hdvd⟩; by_contra hC; rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2; rw [hS] at hpos hx
  exact lucas_not_dvd_53_entry_of_not_dvd_center _ _ _ hpos hC x hx hdvd

end MagicSquared.Modular.Mod53
