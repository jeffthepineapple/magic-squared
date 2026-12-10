import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 61

Exact `ZMod 61` local survivor laws (`61 % 4 = 1`, `-1 = 11²`) and integer lifts for `lucasSquare C u v`:
- **`C = 1`**: Exactly `37` pairs `(u, v) ∈ (ZMod 61)²` survive: `u = 0` with `v` in the 15-element set
  `{0, ±2, ±4, ±13, ±14, ±15, ±21, ±26}`, symmetric `v = 0`, or `(u, v) ∈ {±2}² ∪ {±13}²`.
  Every survivor has `u * v * (u + v) * (u - v) = 0` and all 9 entries nonzero in `ZMod 61`.
- **`C = 0` (`61 ∣ C`)**: Exactly `301` pairs `(u, v) ∈ (ZMod 61)²` survive (`u, v, u + v, u - v` all
  squares in `ZMod 61`; ratio `v / u ∈ {0, ±4, ±13, ±14, ±15}` when `u ≠ 0`).
- **Over `ℤ`**: `61 ∣ C * u * v * (u + v) * (u - v)`, `¬ (61 ∣ C) → 61 ∣ u * v * (u + v) * (u - v)`,
  and `61 ∣ S.a11 ↔ ∃ x ∈ S.toList, 61 ∣ x`.
-/

namespace MagicSquared.Modular.Mod61

local instance : Fact (Nat.Prime 61) := ⟨by decide⟩

def IsSquareMod61 (x : ZMod 61) : Prop := ∃ r : ZMod 61, x = r ^ 2

def isSquareMod61Bool (x : ZMod 61) : Bool :=
  match x.val with
  | 0 | 1 | 3 | 4 | 5 | 9 | 12 | 13 | 14 | 15 | 16 | 19 | 20 | 22 | 25 | 27
  | 34 | 36 | 39 | 41 | 42 | 45 | 46 | 47 | 48 | 49 | 52 | 56 | 57 | 58 | 60 => true
  | _ => false

private def sqrtTable61 : List (ZMod 61) :=
  [0, 1, 0, 8, 2, 26, 0, 0, 0, 3, 0, 0, 16, 14, 21, 25, 4, 0, 0, 18, 9,
   0, 12, 0, 0, 5, 0, 24, 0, 0, 0, 0, 0, 0, 20, 0, 6, 0, 0, 10, 0,
   23, 15, 0, 0, 17, 30, 13, 29, 7, 0, 0, 28, 0, 0, 0, 19, 22, 27, 0, 11]

private def sqrtMod61 (x : ZMod 61) : ZMod 61 := sqrtTable61.getD x.val 0
private theorem isSquareMod61Bool_sq : ∀ r : ZMod 61, isSquareMod61Bool (r ^ 2) = true := by decide
private theorem sqrtMod61_spec :
    ∀ x : ZMod 61, isSquareMod61Bool x = true → x = (sqrtMod61 x) ^ 2 := by decide

theorem isSquareMod61Bool_eq_true_iff (x : ZMod 61) :
    isSquareMod61Bool x = true ↔ IsSquareMod61 x :=
  ⟨fun h => ⟨sqrtMod61 x, sqrtMod61_spec x h⟩, fun ⟨r, hr⟩ => hr ▸ isSquareMod61Bool_sq r⟩

instance instDecidablePredIsSquareMod61 : DecidablePred IsSquareMod61 :=
  fun x => decidable_of_iff (isSquareMod61Bool x = true) (isSquareMod61Bool_eq_true_iff x)

def lucasEntriesMod61 (C u v : ZMod 61) : List (ZMod 61) :=
  [C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u]

def LucasAllSquaresMod61 (C u v : ZMod 61) : Prop :=
  IsSquareMod61 (C - u) ∧ IsSquareMod61 (C + u + v) ∧ IsSquareMod61 (C - v) ∧
  IsSquareMod61 (C + u - v) ∧ IsSquareMod61 C ∧ IsSquareMod61 (C - u + v) ∧
  IsSquareMod61 (C + v) ∧ IsSquareMod61 (C - u - v) ∧ IsSquareMod61 (C + u)

def lucasAllSquaresMod61Bool (C u v : ZMod 61) : Bool :=
  isSquareMod61Bool (C - u) && isSquareMod61Bool (C + u + v) && isSquareMod61Bool (C - v) &&
  isSquareMod61Bool (C + u - v) && isSquareMod61Bool C && isSquareMod61Bool (C - u + v) &&
  isSquareMod61Bool (C + v) && isSquareMod61Bool (C - u - v) && isSquareMod61Bool (C + u)

theorem lucasAllSquaresMod61Bool_eq_true_iff (C u v : ZMod 61) :
    lucasAllSquaresMod61Bool C u v = true ↔ LucasAllSquaresMod61 C u v := by
  simp only [lucasAllSquaresMod61Bool, LucasAllSquaresMod61, Bool.and_eq_true,
    isSquareMod61Bool_eq_true_iff, and_assoc]

instance instDecidableLucasAllSquaresMod61 (C u v : ZMod 61) :
    Decidable (LucasAllSquaresMod61 C u v) :=
  decidable_of_iff _ (lucasAllSquaresMod61Bool_eq_true_iff C u v)

def isAllowedStepMod61 (t : ZMod 61) : Bool :=
  match t.val with
  | 0 | 2 | 4 | 13 | 14 | 15 | 21 | 26 | 35 | 40 | 46 | 47 | 48 | 57 | 59 => true
  | _ => false

def isAllowedZeroCenterRatioMod61 (t : ZMod 61) : Bool :=
  match t.val with
  | 0 | 4 | 13 | 14 | 15 | 46 | 47 | 48 | 57 => true
  | _ => false

private def nonzeroAllowed61 : List (ZMod 61) :=
  [2, -2, 4, -4, 13, -13, 14, -14, 15, -15, 21, -21, 26, -26]

theorem isAllowedStepMod61_eq_true_iff (t : ZMod 61) :
    isAllowedStepMod61 t = true ↔ IsSquareMod61 (1 + t) ∧ IsSquareMod61 (1 - t) := by
  have h : ∀ x : ZMod 61, isAllowedStepMod61 x = true ↔
      isSquareMod61Bool (1 + x) = true ∧ isSquareMod61Bool (1 - x) = true := by decide
  simpa only [isSquareMod61Bool_eq_true_iff] using h t

theorem isAllowedStepMod61_iff_mem (t : ZMod 61) : isAllowedStepMod61 t = true ↔
    t = 0 ∨ t = 2 ∨ t = -2 ∨ t = 4 ∨ t = -4 ∨ t = 13 ∨ t = -13 ∨
    t = 14 ∨ t = -14 ∨ t = 15 ∨ t = -15 ∨ t = 21 ∨ t = -21 ∨ t = 26 ∨ t = -26 := by
  revert t; decide

theorem isAllowedZeroCenterRatioMod61_iff (t : ZMod 61) :
    isAllowedZeroCenterRatioMod61 t = true ↔
      IsSquareMod61 t ∧ IsSquareMod61 (1 + t) ∧ IsSquareMod61 (1 - t) := by
  have h : ∀ x : ZMod 61, isAllowedZeroCenterRatioMod61 x = true ↔
      isSquareMod61Bool x = true ∧ isSquareMod61Bool (1 + x) = true ∧
      isSquareMod61Bool (1 - x) = true := by decide
  simpa only [isSquareMod61Bool_eq_true_iff] using h t

theorem isAllowedZeroCenterRatioMod61_iff_mem (t : ZMod 61) :
    isAllowedZeroCenterRatioMod61 t = true ↔
      t = 0 ∨ t = 4 ∨ t = -4 ∨ t = 13 ∨ t = -13 ∨ t = 14 ∨ t = -14 ∨ t = 15 ∨ t = -15 := by
  revert t; decide

private theorem isAllowedStepMod61_iff_zero_or_list :
    ∀ t : ZMod 61, isAllowedStepMod61 t = true ↔ t = 0 ∨ t ∈ nonzeroAllowed61 := by decide
private theorem allowedStepMod61_add_sub_ne_zero :
    ∀ t : ZMod 61, isAllowedStepMod61 t = true → 1 + t ≠ 0 ∧ 1 - t ≠ 0 := by decide
private theorem nonzeroAllowed61_pairs :
    (nonzeroAllowed61.all fun u => nonzeroAllowed61.all fun v =>
      lucasAllSquaresMod61Bool 1 u v ==
        (((u == 2 || u == -2) && (v == 2 || v == -2)) ||
         ((u == 13 || u == -13) && (v == 13 || v == -13)))) = true := by decide

theorem isSquareMod61_neg {x : ZMod 61} (h : IsSquareMod61 x) : IsSquareMod61 (-x) := by
  rcases h with ⟨r, rfl⟩; have h11 : (11 : ZMod 61) ^ 2 = -1 := by decide
  exact ⟨11 * r, by calc -(r ^ 2) = (-1) * r ^ 2 := by ring
    _ = (11 * r) ^ 2 := by rw [← h11]; ring⟩

theorem isSquareMod61_mul_sq {x : ZMod 61} (k : ZMod 61) (h : IsSquareMod61 x) :
    IsSquareMod61 (k ^ 2 * x) := by rcases h with ⟨r, rfl⟩; exact ⟨k * r, by ring⟩

theorem lucasAllSquaresMod61_mul_sq {C u v : ZMod 61} (k : ZMod 61) (h : LucasAllSquaresMod61 C u v) :
    LucasAllSquaresMod61 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨by simpa [mul_sub] using isSquareMod61_mul_sq k h00, ?_,
    by simpa [mul_sub] using isSquareMod61_mul_sq k h02, ?_, isSquareMod61_mul_sq k h11, ?_,
    by simpa [mul_add] using isSquareMod61_mul_sq k h20, ?_, by simpa [mul_add] using isSquareMod61_mul_sq k h22⟩
  · rw [show k ^ 2 * C + k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C + u + v) by ring]; exact isSquareMod61_mul_sq k h01
  · rw [show k ^ 2 * C + k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C + u - v) by ring]; exact isSquareMod61_mul_sq k h10
  · rw [show k ^ 2 * C - k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C - u + v) by ring]; exact isSquareMod61_mul_sq k h12
  · rw [show k ^ 2 * C - k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C - u - v) by ring]; exact isSquareMod61_mul_sq k h21

theorem lucas_mod61_center_one_iff (u v : ZMod 61) :
    LucasAllSquaresMod61 1 u v ↔
      (u = 0 ∧ isAllowedStepMod61 v = true) ∨ (v = 0 ∧ isAllowedStepMod61 u = true) ∨
      ((u = 2 ∨ u = -2) ∧ (v = 2 ∨ v = -2)) ∨ ((u = 13 ∨ u = -13) ∧ (v = 13 ∨ v = -13)) := by
  constructor
  · intro h
    have hu_al := (isAllowedStepMod61_eq_true_iff u).mpr ⟨h.2.2.2.2.2.2.2.2, h.1⟩
    have hv_al := (isAllowedStepMod61_eq_true_iff v).mpr ⟨h.2.2.2.2.2.2.1, h.2.2.1⟩
    rcases (isAllowedStepMod61_iff_zero_or_list u).mp hu_al with rfl | hu_mem
    · exact Or.inl ⟨rfl, hv_al⟩
    · rcases (isAllowedStepMod61_iff_zero_or_list v).mp hv_al with rfl | hv_mem
      · exact Or.inr (Or.inl ⟨rfl, hu_al⟩)
      · have hpair := List.all_eq_true.mp (List.all_eq_true.mp nonzeroAllowed61_pairs u hu_mem) v hv_mem
        rw [(lucasAllSquaresMod61Bool_eq_true_iff 1 u v).mpr h, Bool.true_beq] at hpair
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair; exact Or.inr (Or.inr hpair)
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu2, hv2⟩ | ⟨hu13, hv13⟩)
    · rcases (isAllowedStepMod61_eq_true_iff v).mp hv with ⟨hp, hm⟩
      have h1 : IsSquareMod61 (1 : ZMod 61) := ⟨1, by ring⟩
      refine ⟨?_, ?_, hm, ?_, h1, ?_, hp, ?_, ?_⟩ <;> simpa using ‹_›
    · rcases (isAllowedStepMod61_eq_true_iff u).mp hu with ⟨hp, hm⟩
      have h1 : IsSquareMod61 (1 : ZMod 61) := ⟨1, by ring⟩
      refine ⟨hm, ?_, ?_, ?_, h1, ?_, ?_, ?_, hp⟩ <;> simpa using ‹_›
    · rw [← lucasAllSquaresMod61Bool_eq_true_iff]; rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> decide
    · rw [← lucasAllSquaresMod61Bool_eq_true_iff]; rcases hu13 with rfl | rfl <;> rcases hv13 with rfl | rfl <;> decide

theorem card_lucasAllSquaresMod61_center_one :
    (Finset.univ.filter (fun p : ZMod 61 × ZMod 61 => LucasAllSquaresMod61 1 p.1 p.2)).card = 37 := by
  let A : Finset (ZMod 61) := Finset.univ.filter (fun t => isAllowedStepMod61 t = true)
  let P2 : Finset (ZMod 61) := Finset.univ.filter (fun t => t = 2 ∨ t = -2)
  let P13 : Finset (ZMod 61) := Finset.univ.filter (fun t => t = 13 ∨ t = -13)
  let Axis : Finset (ZMod 61 × ZMod 61) := (({0} : Finset (ZMod 61)) ×ˢ A) ∪ (A ×ˢ ({0} : Finset (ZMod 61)))
  let Off : Finset (ZMod 61 × ZMod 61) := (P2 ×ˢ P2) ∪ (P13 ×ˢ P13)
  have hA : A.card = 15 := by decide
  have h0A : (0 : ZMod 61) ∈ A := by decide
  have hP2 : P2.card = 2 := by decide
  have hP13 : P13.card = 2 := by decide
  have hP2_nz : ∀ x ∈ P2, x ≠ 0 := by decide
  have hP13_nz : ∀ x ∈ P13, x ≠ 0 := by decide
  have hP2_P13 : ∀ x ∈ P2, x ∉ P13 := by decide
  have heq : (Finset.univ.filter (fun p : ZMod 61 × ZMod 61 => LucasAllSquaresMod61 1 p.1 p.2)) = Axis ∪ Off := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lucas_mod61_center_one_iff,
      Axis, Off, A, P2, P13, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun | Or.inl h1 => Or.inl (Or.inl h1) | Or.inr (Or.inl ⟨hv, hu⟩) => Or.inl (Or.inr ⟨hu, hv⟩)
               | Or.inr (Or.inr (Or.inl h3)) => Or.inr (Or.inl h3) | Or.inr (Or.inr (Or.inr h4)) => Or.inr (Or.inr h4),
           fun | Or.inl (Or.inl h1) => Or.inl h1 | Or.inl (Or.inr ⟨hu, hv⟩) => Or.inr (Or.inl ⟨hv, hu⟩)
               | Or.inr (Or.inl h3) => Or.inr (Or.inr (Or.inl h3)) | Or.inr (Or.inr h4) => Or.inr (Or.inr (Or.inr h4))⟩
  have hinter : (({0} : Finset (ZMod 61)) ×ˢ A) ∩ (A ×ˢ ({0} : Finset (ZMod 61))) = {(0, 0)} := by
    ext ⟨u, v⟩; simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hu, _⟩, ⟨_, hv⟩⟩ => ⟨hu, hv⟩, fun ⟨hu, hv⟩ => ⟨⟨hu, hv ▸ h0A⟩, ⟨hu ▸ h0A, hv⟩⟩⟩
  have hAxis : Axis.card = 29 := by
    have hc := Finset.card_union_add_card_inter (({0} : Finset (ZMod 61)) ×ˢ A) (A ×ˢ ({0} : Finset (ZMod 61)))
    rw [hinter, Finset.card_singleton, Finset.card_product, Finset.card_product, Finset.card_singleton, hA] at hc
    change Axis.card + 1 = 1 * 15 + 15 * 1 at hc; omega
  have hOff_disj : Disjoint (P2 ×ˢ P2) (P13 ×ˢ P13) := by
    rw [Finset.disjoint_left]; intro ⟨u, _⟩ h1 h2; exact hP2_P13 u (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hOff : Off.card = 8 := by
    rw [Finset.card_union_of_disjoint hOff_disj, Finset.card_product, Finset.card_product, hP2, hP13]
  have hdisj : Disjoint Axis Off := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ hpA hpO
    simp only [Axis, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hpA
    simp only [Off, Finset.mem_union, Finset.mem_product] at hpO
    rcases hpA with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases hpO with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hP2_nz 0 hu rfl
    · exact hP13_nz 0 hu rfl
    · exact hP2_nz 0 hv rfl
    · exact hP13_nz 0 hv rfl
  rw [heq, Finset.card_union_of_disjoint hdisj, hAxis, hOff]

theorem lucas_mod61_center_one_step_zero (u v : ZMod 61) (h : LucasAllSquaresMod61 1 u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  rcases (lucas_mod61_center_one_iff u v).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))

theorem lucas_mod61_center_one_step_prod_eq_zero (u v : ZMod 61) (h : LucasAllSquaresMod61 1 u v) :
    u * v * (u + v) * (u - v) = 0 := by
  rcases lucas_mod61_center_one_step_zero u v h with rfl | rfl | huv | hmuv <;> [ring; ring; (rw [huv]; ring); (rw [hmuv]; ring)]

theorem lucas_mod61_center_one_entries_nonzero (u v : ZMod 61) (h : LucasAllSquaresMod61 1 u v) :
    1 - u ≠ 0 ∧ 1 + u + v ≠ 0 ∧ 1 - v ≠ 0 ∧ 1 + u - v ≠ 0 ∧ (1 : ZMod 61) ≠ 0 ∧
    1 - u + v ≠ 0 ∧ 1 + v ≠ 0 ∧ 1 - u - v ≠ 0 ∧ 1 + u ≠ 0 := by
  have h10 : (1 : ZMod 61) ≠ 0 := by decide
  rcases (lucas_mod61_center_one_iff u v).mp h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rcases allowedStepMod61_add_sub_ne_zero v hv with ⟨hp, hm⟩
    exact ⟨by simp [h10], by simpa using hp, hm, by simpa using hm, h10, by simpa using hp, hp, by simpa using hm, by simp [h10]⟩
  · rcases allowedStepMod61_add_sub_ne_zero u hu with ⟨hp, hm⟩
    exact ⟨hm, by simpa using hp, by simp [h10], by simpa using hp, h10, by simpa using hm, by simp [h10], by simpa using hm, hp⟩
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

theorem lucas_mod61_center_zero_iff (u v : ZMod 61) :
    LucasAllSquaresMod61 0 u v ↔
      IsSquareMod61 u ∧ IsSquareMod61 v ∧ IsSquareMod61 (u + v) ∧ IsSquareMod61 (u - v) := by
  refine ⟨fun ⟨_, h01, _, h10, _, _, h20, _, h22⟩ =>
    ⟨by simpa using h22, by simpa using h20, by simpa using h01, by simpa using h10⟩, fun ⟨hu, hv, huv, hmuv⟩ => ?_⟩
  refine ⟨by simpa using isSquareMod61_neg hu, by simpa using huv, by simpa using isSquareMod61_neg hv,
    by simpa using hmuv, ⟨0, by ring⟩, ?_, by simpa using hv, ?_, by simpa using hu⟩
  · rw [show (0 : ZMod 61) - u + v = -(u - v) by ring]; exact isSquareMod61_neg hmuv
  · rw [show (0 : ZMod 61) - u - v = -(u + v) by ring]; exact isSquareMod61_neg huv

theorem lucas_mod61_center_zero_u_one_iff (v : ZMod 61) :
    LucasAllSquaresMod61 0 1 v ↔ isAllowedZeroCenterRatioMod61 v = true := by
  rw [lucas_mod61_center_zero_iff, isAllowedZeroCenterRatioMod61_iff]
  have h1 : IsSquareMod61 (1 : ZMod 61) := ⟨1, by ring⟩; simp [h1]

theorem lucas_mod61_center_zero_ratio_iff (u v : ZMod 61) :
    LucasAllSquaresMod61 0 u v ↔
      (u = 0 ∧ IsSquareMod61 v) ∨
      (u ≠ 0 ∧ IsSquareMod61 u ∧ ∃ t : ZMod 61, isAllowedZeroCenterRatioMod61 t = true ∧ v = u * t) := by
  by_cases hu : u = 0
  · subst hu; simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, lucas_mod61_center_zero_iff]
    exact ⟨fun h => h.2.1, fun hv => ⟨⟨0, by ring⟩, hv, by simpa using hv, by simpa using isSquareMod61_neg hv⟩⟩
  · simp only [hu, false_and, false_or, ne_eq, not_false_eq_true, true_and]; constructor
    · intro h; rcases ((lucas_mod61_center_zero_iff u v).mp h).1 with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun h0 => hu (by rw [h0]; ring)
      have hsc := lucasAllSquaresMod61_mul_sq c⁻¹ h
      rw [show (c⁻¹) ^ 2 * c ^ 2 = (1 : ZMod 61) by rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]] at hsc
      refine ⟨⟨c, rfl⟩, (c⁻¹) ^ 2 * v, (lucas_mod61_center_zero_u_one_iff _).mp hsc, ?_⟩
      calc v = (c * c⁻¹) ^ 2 * v := by rw [mul_inv_cancel₀ hc0, one_pow, one_mul]
        _ = c ^ 2 * ((c⁻¹) ^ 2 * v) := by ring
    · rintro ⟨⟨c, rfl⟩, t, ht, rfl⟩
      simpa using lucasAllSquaresMod61_mul_sq c ((lucas_mod61_center_zero_u_one_iff t).mpr ht)

theorem card_lucasAllSquaresMod61_center_zero :
    (Finset.univ.filter (fun p : ZMod 61 × ZMod 61 => LucasAllSquaresMod61 0 p.1 p.2)).card = 301 := by
  let S0 : Finset (ZMod 61) := Finset.univ.filter (fun x => isSquareMod61Bool x = true)
  let U : Finset (ZMod 61) := Finset.univ.filter (fun u => u ≠ 0 ∧ isSquareMod61Bool u = true)
  let T : Finset (ZMod 61) := Finset.univ.filter (fun t => isAllowedZeroCenterRatioMod61 t = true)
  have hS0 : S0.card = 31 := by decide
  have hU : U.card = 30 := by decide
  have hT : T.card = 9 := by decide
  let B : Finset (ZMod 61 × ZMod 61) := U.biUnion (fun u => T.image (fun t => (u, u * t)))
  have heq : (Finset.univ.filter (fun p : ZMod 61 × ZMod 61 =>
      LucasAllSquaresMod61 0 p.1 p.2)) = (({0} : Finset (ZMod 61)) ×ˢ S0) ∪ B := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lucas_mod61_center_zero_ratio_iff,
      ← isSquareMod61Bool_eq_true_iff, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, B, U, T, S0, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h => h.imp id fun ⟨hu0, husq, t, ht, hvt⟩ => ⟨u, ⟨hu0, husq⟩, t, ht, rfl, hvt.symm⟩,
      fun h => h.imp id fun ⟨u', ⟨hu0, husq⟩, t, ht, hu, hvt⟩ => by subst hu; exact ⟨hu0, husq, t, ht, hvt.symm⟩⟩
  have hdisj : Disjoint (({0} : Finset (ZMod 61)) ×ˢ S0) B := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1
    simp only [B, U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, ⟨hu0, _⟩, _, _, rfl, _⟩; exact hu0 h1.1
  have hBdisj : (U : Set (ZMod 61)).PairwiseDisjoint (fun u => T.image (fun t => (u, u * t))) := by
    intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, h2a, _⟩; exact hne h2a.symm
  have himg : ∀ u ∈ U, (T.image (fun t => (u, u * t))).card = 9 := by
    intro u hu; rw [Finset.card_image_of_injective T]; · exact hT
    intro t₁ t₂ h; exact mul_left_cancel₀ (Finset.mem_filter.mp hu).2.1 (Prod.mk.inj h).2
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_singleton, hS0,
    Finset.card_biUnion hBdisj, Finset.sum_congr rfl himg, Finset.sum_const, hU]; rfl

theorem lucas_mod61_center_ne_zero_iff {C : ZMod 61} (hC : C ≠ 0) (u v : ZMod 61) :
    LucasAllSquaresMod61 C u v ↔ IsSquareMod61 C ∧
      ((u = 0 ∧ IsSquareMod61 (C + v) ∧ IsSquareMod61 (C - v)) ∨
       (v = 0 ∧ IsSquareMod61 (C + u) ∧ IsSquareMod61 (C - u)) ∨
       ((u = 2 * C ∨ u = -2 * C) ∧ (v = 2 * C ∨ v = -2 * C)) ∨
       ((u = 13 * C ∨ u = -13 * C) ∧ (v = 13 * C ∨ v = -13 * C))) := by
  constructor
  · intro h; rcases h.2.2.2.2.1 with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
    have hsc := lucasAllSquaresMod61_mul_sq c⁻¹ h
    rw [show (c⁻¹) ^ 2 * c ^ 2 = (1 : ZMod 61) by rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]] at hsc
    have hrec : ∀ x : ZMod 61, x = c ^ 2 * ((c⁻¹) ^ 2 * x) := fun x => by
      calc x = (c * c⁻¹) ^ 2 * x := by rw [mul_inv_cancel₀ hc0, one_pow, one_mul]
        _ = c ^ 2 * ((c⁻¹) ^ 2 * x) := by ring
    refine ⟨⟨c, rfl⟩, ?_⟩
    rcases (lucas_mod61_center_one_iff ((c⁻¹) ^ 2 * u) ((c⁻¹) ^ 2 * v)).mp hsc with
      ⟨hu0, _⟩ | ⟨hv0, _⟩ | ⟨hu2, hv2⟩ | ⟨hu13, hv13⟩
    · exact Or.inl ⟨by rw [hrec u, hu0, mul_zero], h.2.2.2.2.2.2.1, h.2.2.1⟩
    · exact Or.inr (Or.inl ⟨by rw [hrec v, hv0, mul_zero], h.2.2.2.2.2.2.2.2, h.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hu2.imp (fun e => by rw [hrec u, e]; ring) (fun e => by rw [hrec u, e]; ring),
        hv2.imp (fun e => by rw [hrec v, e]; ring) (fun e => by rw [hrec v, e]; ring)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu13.imp (fun e => by rw [hrec u, e]; ring) (fun e => by rw [hrec u, e]; ring),
        hv13.imp (fun e => by rw [hrec v, e]; ring) (fun e => by rw [hrec v, e]; ring)⟩))
  · rintro ⟨hCsq, ⟨rfl, hCv, hCmv⟩ | ⟨rfl, hCu, hCmu⟩ | ⟨hu2, hv2⟩ | ⟨hu13, hv13⟩⟩
    · exact ⟨by simpa using hCsq, by simpa using hCv, hCmv, by simpa using hCmv, hCsq,
        by simpa using hCv, hCv, by simpa using hCmv, by simpa using hCsq⟩
    · exact ⟨hCmu, by simpa using hCu, by simpa using hCsq, by simpa using hCu, hCsq,
        by simpa using hCmu, by simpa using hCsq, by simpa using hCmu, hCu⟩
    · rcases hCsq with ⟨c, rfl⟩
      have sc : ∀ a b : ZMod 61, LucasAllSquaresMod61 1 a b → LucasAllSquaresMod61 (c ^ 2) (a * c ^ 2) (b * c ^ 2) :=
        fun a b hab => by simpa [mul_comm (c ^ 2)] using lucasAllSquaresMod61_mul_sq c hab
      rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
      · exact sc 2 2 ((lucas_mod61_center_one_iff 2 2).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))))
      · exact sc 2 (-2) ((lucas_mod61_center_one_iff 2 (-2)).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))))
      · exact sc (-2) 2 ((lucas_mod61_center_one_iff (-2) 2).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))))
      · exact sc (-2) (-2) ((lucas_mod61_center_one_iff (-2) (-2)).mpr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩))))
    · rcases hCsq with ⟨c, rfl⟩
      have sc : ∀ a b : ZMod 61, LucasAllSquaresMod61 1 a b → LucasAllSquaresMod61 (c ^ 2) (a * c ^ 2) (b * c ^ 2) :=
        fun a b hab => by simpa [mul_comm (c ^ 2)] using lucasAllSquaresMod61_mul_sq c hab
      rcases hu13 with rfl | rfl <;> rcases hv13 with rfl | rfl
      · exact sc 13 13 ((lucas_mod61_center_one_iff 13 13).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))))
      · exact sc 13 (-13) ((lucas_mod61_center_one_iff 13 (-13)).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))))
      · exact sc (-13) 13 ((lucas_mod61_center_one_iff (-13) 13).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))))
      · exact sc (-13) (-13) ((lucas_mod61_center_one_iff (-13) (-13)).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩))))

theorem lucas_mod61_survivor_iff (C u v : ZMod 61) :
    LucasAllSquaresMod61 C u v ↔
      (C = 0 ∧ IsSquareMod61 u ∧ IsSquareMod61 v ∧ IsSquareMod61 (u + v) ∧ IsSquareMod61 (u - v)) ∨
      (C ≠ 0 ∧ IsSquareMod61 C ∧
        ((u = 0 ∧ IsSquareMod61 (C + v) ∧ IsSquareMod61 (C - v)) ∨
         (v = 0 ∧ IsSquareMod61 (C + u) ∧ IsSquareMod61 (C - u)) ∨
         ((u = 2 * C ∨ u = -2 * C) ∧ (v = 2 * C ∨ v = -2 * C)) ∨
         ((u = 13 * C ∨ u = -13 * C) ∧ (v = 13 * C ∨ v = -13 * C)))) := by
  by_cases hC : C = 0; · subst hC; simp [lucas_mod61_center_zero_iff]
  · simp [hC, lucas_mod61_center_ne_zero_iff hC]

theorem lucas_mod61_step_zero_of_center_ne_zero {C u v : ZMod 61}
    (hC : C ≠ 0) (h : LucasAllSquaresMod61 C u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  rcases (lucas_mod61_center_ne_zero_iff hC u v).mp h with
    ⟨_, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))

theorem lucas_mod61_entries_nonzero_of_center_ne_zero {C u v : ZMod 61}
    (h : LucasAllSquaresMod61 C u v) (hC : C ≠ 0) :
    C - u ≠ 0 ∧ C + u + v ≠ 0 ∧ C - v ≠ 0 ∧ C + u - v ≠ 0 ∧ C ≠ 0 ∧
    C - u + v ≠ 0 ∧ C + v ≠ 0 ∧ C - u - v ≠ 0 ∧ C + u ≠ 0 := by
  rcases h.2.2.2.2.1 with ⟨c, rfl⟩; have hc0 : c ≠ 0 := fun h0 => hC (by rw [h0]; ring)
  have hd2c2 : (c⁻¹) ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
  have hsc := lucasAllSquaresMod61_mul_sq c⁻¹ h; rw [hd2c2] at hsc
  rcases lucas_mod61_center_one_entries_nonzero _ _ hsc with ⟨e00, e01, e02, e10, _, e12, e20, e21, e22⟩
  have nz : ∀ x : ZMod 61, (c⁻¹) ^ 2 * x ≠ 0 → x ≠ 0 := fun x hdx hx => by subst hx; exact hdx (by ring)
  refine ⟨nz _ ?_, nz _ ?_, nz _ ?_, nz _ ?_, hC, nz _ ?_, nz _ ?_, nz _ ?_, nz _ ?_⟩
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - u) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * u by ring, hd2c2]; exact e00
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + u + v) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * u + (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e01
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - v) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e02
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + u - v) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * u - (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e10
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - u + v) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * u + (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e12
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + v) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e20
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 - u - v) = (c⁻¹) ^ 2 * c ^ 2 - (c⁻¹) ^ 2 * u - (c⁻¹) ^ 2 * v by ring, hd2c2]; exact e21
  · rw [show (c⁻¹) ^ 2 * (c ^ 2 + u) = (c⁻¹) ^ 2 * c ^ 2 + (c⁻¹) ^ 2 * u by ring, hd2c2]; exact e22

theorem lucas_mod61_dichotomy (C u v : ZMod 61) (h : LucasAllSquaresMod61 C u v) :
    C = 0 ∨ u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  by_cases hC : C = 0; · exact Or.inl hC
  · exact Or.inr (lucas_mod61_step_zero_of_center_ne_zero hC h)

theorem lucas_mod61_universal_prod_zero (C u v : ZMod 61) (h : LucasAllSquaresMod61 C u v) :
    C * u * v * (u + v) * (u - v) = 0 := by
  rcases lucas_mod61_dichotomy C u v h with rfl | rfl | rfl | huv | hmuv <;> [ring; ring; ring; (rw [huv]; ring); (rw [hmuv]; ring)]

theorem lucas_mod61_of_nodup {C u v : ZMod 61}
    (h : LucasAllSquaresMod61 C u v) (hnd : (lucasEntriesMod61 C u v).Nodup) :
    C = 0 ∧ u ≠ 0 ∧ IsSquareMod61 u ∧
      ∃ t : ZMod 61, t ≠ 0 ∧ isAllowedZeroCenterRatioMod61 t = true ∧ v = u * t := by
  have hstep : u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
    unfold lucasEntriesMod61 at hnd; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    refine ⟨fun hu => hnd.1.2.2.2.1 (by rw [hu]; ring), fun hv => hnd.2.2.1.2.1 (by rw [hv]; ring),
      fun huv => hnd.2.1.2.2.1 (by calc C + u + v = C + (u + v) := by ring
        _ = C := by rw [huv]; ring),
      fun hmuv => hnd.2.2.2.1.1 (by calc C + u - v = C + (u - v) := by ring
        _ = C := by rw [hmuv]; ring)⟩
  rcases lucas_mod61_dichotomy C u v h with rfl | hu | hv | huv | hmuv
  · rcases (lucas_mod61_center_zero_ratio_iff u v).mp h with ⟨hu0, _⟩ | ⟨hu0, husq, t, ht, hvt⟩
    · exact False.elim (hstep.1 hu0)
    · exact ⟨rfl, hu0, husq, t, fun ht0 => hstep.2.1 (by rw [hvt, ht0]; ring), ht, hvt⟩
  · exact False.elim (hstep.1 hu)
  · exact False.elim (hstep.2.1 hv)
  · exact False.elim (hstep.2.2.1 huv)
  · exact False.elim (hstep.2.2.2 hmuv)

theorem isSquareMod61_of_isSquareInt {n : ℤ} (h : IsSquareInt n) : IsSquareMod61 (n : ZMod 61) := by
  rcases h with ⟨r, rfl⟩; exact ⟨(r : ZMod 61), by push_cast; rfl⟩

theorem lucasAllSquaresMod61_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    LucasAllSquaresMod61 (C : ZMod 61) (u : ZMod 61) (v : ZMod 61) := by
  have hent := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp h
  have sq := fun i j => isSquareMod61_of_isSquareInt (hent i j).2
  have h00 := sq 0 0; have h01 := sq 0 1; have h02 := sq 0 2
  have h10 := sq 1 0; have h11 := sq 1 1; have h12 := sq 1 2
  have h20 := sq 2 0; have h21 := sq 2 1; have h22 := sq 2 2
  dsimp [Square3x3.entry, lucasSquare] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  push_cast at h00 h01 h02 h10 h11 h12 h20 h21 h22
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

theorem lucas_mod61_dichotomy_int (C u v : ℤ) (h : AllPositiveSquares (lucasSquare C u v)) :
    (61 : ℤ) ∣ C ∨ (61 : ℤ) ∣ u ∨ (61 : ℤ) ∣ v ∨ (61 : ℤ) ∣ (u + v) ∨ (61 : ℤ) ∣ (u - v) := by
  rcases lucas_mod61_dichotomy (C : ZMod 61) (u : ZMod 61) (v : ZMod 61)
    (lucasAllSquaresMod61_of_allPositiveSquares C u v h) with hC | hu | hv | huv | hmuv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd C 61).mp hC)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 61).mp hu))
  · exact Or.inr (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 61).mp hv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 61).mp (by push_cast; exact huv)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 61).mp (by push_cast; exact hmuv)))))

theorem lucas_dvd_61_product_of_allPositiveSquares (C u v : ℤ) (h : AllPositiveSquares (lucasSquare C u v)) :
    (61 : ℤ) ∣ C * u * v * (u + v) * (u - v) := by
  have hmod := lucas_mod61_universal_prod_zero (C : ZMod 61) (u : ZMod 61) (v : ZMod 61)
    (lucasAllSquaresMod61_of_allPositiveSquares C u v h)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 61).mp (by push_cast; exact hmod)

theorem lucas_dvd_61_product_of_magic (C u v : ℤ) (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (61 : ℤ) ∣ C * u * v * (u + v) * (u - v) :=
  lucas_dvd_61_product_of_allPositiveSquares C u v h.2.2

theorem lucas_mod61_step_dvd_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (61 : ℤ) ∣ C) :
    (61 : ℤ) ∣ u ∨ (61 : ℤ) ∣ v ∨ (61 : ℤ) ∣ (u + v) ∨ (61 : ℤ) ∣ (u - v) :=
  (lucas_mod61_dichotomy_int C u v h).resolve_left hC

theorem lucas_dvd_61_step_prod_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (61 : ℤ) ∣ C) :
    (61 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hCz : (C : ZMod 61) ≠ 0 := fun h0 => hC ((ZMod.intCast_zmod_eq_zero_iff_dvd C 61).mp h0)
  have hmod : (u : ZMod 61) * v * (u + v) * (u - v) = 0 := by
    rcases lucas_mod61_step_zero_of_center_ne_zero hCz
      (lucasAllSquaresMod61_of_allPositiveSquares C u v h) with hu | hv | huv | hmuv
    · rw [hu]; ring
    · rw [hv]; ring
    · rw [huv]; ring
    · rw [hmuv]; ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 61).mp (by push_cast; exact hmod)

theorem lucas_not_dvd_61_entry_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (61 : ℤ) ∣ C) :
    ∀ x ∈ (lucasSquare C u v).toList, ¬ (61 : ℤ) ∣ x := by
  have hCz : (C : ZMod 61) ≠ 0 := fun h0 => hC ((ZMod.intCast_zmod_eq_zero_iff_dvd C 61).mp h0)
  rcases lucas_mod61_entries_nonzero_of_center_ne_zero
    (lucasAllSquaresMod61_of_allPositiveSquares C u v h) hCz with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx hdvd
  have hxz : (x : ZMod 61) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 61).mpr hdvd
  unfold Square3x3.toList lucasSquare at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at hxz <;>
    first | exact h00 hxz | exact h01 hxz | exact h02 hxz | exact h10 hxz | exact h11 hxz
          | exact h12 hxz | exact h20 hxz | exact h21 hxz | exact h22 hxz

theorem lucas_center_dvd_61_steps_squares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : (61 : ℤ) ∣ C) :
    IsSquareMod61 (u : ZMod 61) ∧ IsSquareMod61 (v : ZMod 61) ∧
    IsSquareMod61 ((u + v : ℤ) : ZMod 61) ∧ IsSquareMod61 ((u - v : ℤ) : ZMod 61) := by
  have hmod := lucasAllSquaresMod61_of_allPositiveSquares C u v h
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd C 61).mpr hC] at hmod
  simpa only [Int.cast_add, Int.cast_sub] using (lucas_mod61_center_zero_iff _ _).mp hmod

theorem magic_square_mod61_dichotomy (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (61 : ℤ) ∣ S.a11 ∨ (61 : ℤ) ∣ (S.a22 - S.a11) ∨ (61 : ℤ) ∣ (S.a20 - S.a11) ∨
    (61 : ℤ) ∣ (S.a01 - S.a11) ∨ (61 : ℤ) ∣ (S.a10 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) := ((isMagic_iff_lucas S M).mp hM).2
  have hposL : AllPositiveSquares (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := by rwa [← hS]
  have ha01 : S.a01 - S.a11 = (S.a22 - S.a11) + (S.a20 - S.a11) := by
    have h1 := congrArg Square3x3.a01 hS; dsimp [lucasSquare] at h1; rw [h1]; ring
  have ha10 : S.a10 - S.a11 = (S.a22 - S.a11) - (S.a20 - S.a11) := by
    have h1 := congrArg Square3x3.a10 hS; dsimp [lucasSquare] at h1; rw [h1]; ring
  rw [ha01, ha10]; exact lucas_mod61_dichotomy_int S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hposL

theorem magic_square_61_dvd_center_iff_exists_entry (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (61 : ℤ) ∣ S.a11 ↔ ∃ x ∈ S.toList, (61 : ℤ) ∣ x := by
  refine ⟨fun hC => ⟨S.a11, by simp [Square3x3.toList], hC⟩, ?_⟩
  rintro ⟨x, hx, hdvd⟩; by_contra hC; rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2; rw [hS] at hpos hx
  exact lucas_not_dvd_61_entry_of_not_dvd_center _ _ _ hpos hC x hx hdvd

end MagicSquared.Modular.Mod61
