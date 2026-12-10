import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 37

Exact `ZMod 37` local obstructions, classifications, and survivor counts for `lucasSquare C u v`:
- **`C = 1`**: Exactly `17` pairs `(u, v) ∈ (ZMod 37)²` survive (`u = 0` or `v = 0`, nonzero step in
  `{0, ±2, ±8, ±10, ±11}`), so `u * v = 0`, `u * v * (u + v) * (u - v) = 0`, and all 9 entries are `≠ 0`.
- **`C = 0` (`37 ∣ C`)**: Exactly `109` pairs `(u, v) ∈ (ZMod 37)²` survive (`u, v, u + v, u - v` all
  squares in `ZMod 37`; ratio `v / u ∈ {0, ±10, ±11}` when `u ≠ 0`).
- **Over `ℤ`**: `37 ∣ C ∨ 37 ∣ u ∨ 37 ∣ v` (`37 ∣ C * u * v`) and `37 ∣ S.a11 ↔ ∃ x ∈ S.toList, 37 ∣ x`.
-/

namespace MagicSquared.Modular.Mod37

def IsSquareMod37 (x : ZMod 37) : Prop := ∃ r : ZMod 37, x = r ^ 2

def isSquareMod37Bool (x : ZMod 37) : Bool :=
  match x.val with
  | 0 | 1 | 3 | 4 | 7 | 9 | 10 | 11 | 12 | 16 | 21 | 25 | 26 | 27 | 28 | 30 | 33 | 34 | 36 => true
  | _ => false

def LucasAllSquaresMod37 (C u v : ZMod 37) : Prop :=
  IsSquareMod37 (C - u) ∧ IsSquareMod37 (C + u + v) ∧ IsSquareMod37 (C - v) ∧
  IsSquareMod37 (C + u - v) ∧ IsSquareMod37 C ∧ IsSquareMod37 (C - u + v) ∧
  IsSquareMod37 (C + v) ∧ IsSquareMod37 (C - u - v) ∧ IsSquareMod37 (C + u)

def lucasAllSquaresMod37Bool (C u v : ZMod 37) : Bool :=
  isSquareMod37Bool (C - u) && isSquareMod37Bool (C + u + v) && isSquareMod37Bool (C - v) &&
  isSquareMod37Bool (C + u - v) && isSquareMod37Bool C && isSquareMod37Bool (C - u + v) &&
  isSquareMod37Bool (C + v) && isSquareMod37Bool (C - u - v) && isSquareMod37Bool (C + u)

def isAllowedStepMod37 (t : ZMod 37) : Bool :=
  match t.val with
  | 0 | 2 | 8 | 10 | 11 | 26 | 27 | 29 | 35 => true
  | _ => false

def isAllowedZeroCenterRatioMod37 (t : ZMod 37) : Bool :=
  match t.val with
  | 0 | 10 | 11 | 26 | 27 => true
  | _ => false

theorem isSquareMod37Bool_eq_true_iff (x : ZMod 37) :
    isSquareMod37Bool x = true ↔ IsSquareMod37 x := by
  unfold IsSquareMod37; revert x; decide

instance instDecidablePredIsSquareMod37 : DecidablePred IsSquareMod37 :=
  fun x => decidable_of_iff (isSquareMod37Bool x = true) (isSquareMod37Bool_eq_true_iff x)

theorem lucasAllSquaresMod37Bool_eq_true_iff (C u v : ZMod 37) :
    lucasAllSquaresMod37Bool C u v = true ↔ LucasAllSquaresMod37 C u v := by
  simp only [lucasAllSquaresMod37Bool, LucasAllSquaresMod37, Bool.and_eq_true,
    isSquareMod37Bool_eq_true_iff, and_assoc]

instance instDecidableLucasAllSquaresMod37 (C u v : ZMod 37) :
    Decidable (LucasAllSquaresMod37 C u v) :=
  decidable_of_iff (lucasAllSquaresMod37Bool C u v = true) (lucasAllSquaresMod37Bool_eq_true_iff C u v)

theorem isAllowedStepMod37_eq_true_iff (t : ZMod 37) :
    isAllowedStepMod37 t = true ↔ IsSquareMod37 (1 + t) ∧ IsSquareMod37 (1 - t) := by
  have h : ∀ x : ZMod 37, isAllowedStepMod37 x = true ↔
      isSquareMod37Bool (1 + x) = true ∧ isSquareMod37Bool (1 - x) = true := by decide
  simpa only [isSquareMod37Bool_eq_true_iff] using h t

theorem isAllowedStepMod37_iff_mem (t : ZMod 37) : isAllowedStepMod37 t = true ↔
    t = 0 ∨ t = 2 ∨ t = 8 ∨ t = 10 ∨ t = 11 ∨ t = 26 ∨ t = 27 ∨ t = 29 ∨ t = 35 := by
  revert t; decide

theorem isAllowedZeroCenterRatioMod37_iff (t : ZMod 37) :
    isAllowedZeroCenterRatioMod37 t = true ↔
      IsSquareMod37 t ∧ IsSquareMod37 (1 + t) ∧ IsSquareMod37 (1 - t) := by
  have h : ∀ x : ZMod 37, isAllowedZeroCenterRatioMod37 x = true ↔
      isSquareMod37Bool x = true ∧ isSquareMod37Bool (1 + x) = true ∧
      isSquareMod37Bool (1 - x) = true := by decide
  simpa only [isSquareMod37Bool_eq_true_iff] using h t

theorem isAllowedZeroCenterRatioMod37_iff_mem (t : ZMod 37) :
    isAllowedZeroCenterRatioMod37 t = true ↔ t = 0 ∨ t = 10 ∨ t = 11 ∨ t = 26 ∨ t = 27 := by
  revert t; decide

private theorem exists_inv_mod37 : ∀ c : ZMod 37, c ≠ 0 → ∃ d : ZMod 37, c * d = 1 := by decide
private theorem inv_sq_mod37 {c d : ZMod 37} (hcd : c * d = 1) : d ^ 2 * c ^ 2 = 1 := by
  calc d ^ 2 * c ^ 2 = (c * d) ^ 2 := by ring
    _ = 1 := by rw [hcd]; ring
private theorem allowedStepMod37_add_sub_ne_zero :
    ∀ t : ZMod 37, isAllowedStepMod37 t = true → 1 + t ≠ 0 ∧ 1 - t ≠ 0 := by decide

theorem isSquareMod37_neg {x : ZMod 37} (h : IsSquareMod37 x) : IsSquareMod37 (-x) := by
  rcases h with ⟨r, rfl⟩; have h6 : (6 : ZMod 37) ^ 2 = -1 := by decide
  exact ⟨6 * r, by calc -(r ^ 2) = (-1) * r ^ 2 := by ring
    _ = (6 * r) ^ 2 := by rw [← h6]; ring⟩

theorem isSquareMod37_mul_sq {x : ZMod 37} (k : ZMod 37) (h : IsSquareMod37 x) :
    IsSquareMod37 (k ^ 2 * x) := by rcases h with ⟨r, rfl⟩; exact ⟨k * r, by ring⟩

theorem lucasAllSquaresMod37_mul_sq {C u v : ZMod 37} (k : ZMod 37) (h : LucasAllSquaresMod37 C u v) :
    LucasAllSquaresMod37 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨by simpa [mul_sub] using isSquareMod37_mul_sq k h00, ?_,
    by simpa [mul_sub] using isSquareMod37_mul_sq k h02, ?_, isSquareMod37_mul_sq k h11, ?_,
    by simpa [mul_add] using isSquareMod37_mul_sq k h20, ?_, by simpa [mul_add] using isSquareMod37_mul_sq k h22⟩
  · rw [show k ^ 2 * C + k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C + u + v) by ring]; exact isSquareMod37_mul_sq k h01
  · rw [show k ^ 2 * C + k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C + u - v) by ring]; exact isSquareMod37_mul_sq k h10
  · rw [show k ^ 2 * C - k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C - u + v) by ring]; exact isSquareMod37_mul_sq k h12
  · rw [show k ^ 2 * C - k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C - u - v) by ring]; exact isSquareMod37_mul_sq k h21

private theorem lucas_mod37_center_one_aux :
    ∀ u : ZMod 37, isAllowedStepMod37 u = true → ∀ v : ZMod 37, isAllowedStepMod37 v = true →
      isSquareMod37Bool (1 + u + v) = true → isSquareMod37Bool (1 + u - v) = true →
      isSquareMod37Bool (1 - u + v) = true → isSquareMod37Bool (1 - u - v) = true →
      u = 0 ∨ v = 0 := by decide

theorem lucas_mod37_center_one_iff (u v : ZMod 37) :
    LucasAllSquaresMod37 1 u v ↔
      (u = 0 ∧ isAllowedStepMod37 v = true) ∨ (v = 0 ∧ isAllowedStepMod37 u = true) := by
  constructor
  · rintro ⟨h00, h01, h02, h10, _, h12, h20, h21, h22⟩
    have hu := (isAllowedStepMod37_eq_true_iff u).mpr ⟨h22, h00⟩
    have hv := (isAllowedStepMod37_eq_true_iff v).mpr ⟨h20, h02⟩
    rcases lucas_mod37_center_one_aux u hu v hv
      ((isSquareMod37Bool_eq_true_iff _).mpr h01) ((isSquareMod37Bool_eq_true_iff _).mpr h10)
      ((isSquareMod37Bool_eq_true_iff _).mpr h12) ((isSquareMod37Bool_eq_true_iff _).mpr h21) with rfl | rfl
    · exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨rfl, hu⟩
  · have h1 : IsSquareMod37 (1 : ZMod 37) := ⟨1, by ring⟩
    rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · rcases (isAllowedStepMod37_eq_true_iff v).mp hv with ⟨hp, hm⟩
      exact ⟨by simpa using h1, by simpa using hp, hm, by simpa using hm, h1,
        by simpa using hp, hp, by simpa using hm, by simpa using h1⟩
    · rcases (isAllowedStepMod37_eq_true_iff u).mp hu with ⟨hp, hm⟩
      exact ⟨hm, by simpa using hp, by simpa using h1, by simpa using hp, h1,
        by simpa using hm, by simpa using h1, by simpa using hm, hp⟩

theorem lucas_mod37_center_one_u_or_v_zero (u v : ZMod 37) (h : LucasAllSquaresMod37 1 u v) : u = 0 ∨ v = 0 := by
  rcases (lucas_mod37_center_one_iff u v).mp h with ⟨hu, _⟩ | ⟨hv, _⟩; exact Or.inl hu; exact Or.inr hv

theorem lucas_mod37_center_one_uv_eq_zero (u v : ZMod 37) (h : LucasAllSquaresMod37 1 u v) : u * v = 0 := by
  rcases lucas_mod37_center_one_u_or_v_zero u v h with rfl | rfl <;> ring

theorem lucas_mod37_center_one_step_prod_eq_zero (u v : ZMod 37) (h : LucasAllSquaresMod37 1 u v) :
    u * v * (u + v) * (u - v) = 0 := by rw [lucas_mod37_center_one_uv_eq_zero u v h]; ring

theorem lucas_mod37_center_one_entries_nonzero (u v : ZMod 37) (h : LucasAllSquaresMod37 1 u v) :
    1 - u ≠ 0 ∧ 1 + u + v ≠ 0 ∧ 1 - v ≠ 0 ∧ 1 + u - v ≠ 0 ∧ (1 : ZMod 37) ≠ 0 ∧
    1 - u + v ≠ 0 ∧ 1 + v ≠ 0 ∧ 1 - u - v ≠ 0 ∧ 1 + u ≠ 0 := by
  have h10 : (1 : ZMod 37) ≠ 0 := by decide
  rcases (lucas_mod37_center_one_iff u v).mp h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
  · rcases allowedStepMod37_add_sub_ne_zero v hv with ⟨hp, hm⟩
    exact ⟨by simpa using h10, by simpa using hp, hm, by simpa using hm, h10,
      by simpa using hp, hp, by simpa using hm, by simpa using h10⟩
  · rcases allowedStepMod37_add_sub_ne_zero u hu with ⟨hp, hm⟩
    exact ⟨hm, by simpa using hp, by simpa using h10, by simpa using hp, h10,
      by simpa using hm, by simpa using h10, by simpa using hm, hp⟩

theorem card_lucasAllSquaresMod37_center_one :
    (Finset.univ.filter (fun p : ZMod 37 × ZMod 37 => LucasAllSquaresMod37 1 p.1 p.2)).card = 17 := by
  let A : Finset (ZMod 37) := Finset.univ.filter (fun t => isAllowedStepMod37 t = true)
  have hA : A.card = 9 := by decide
  have h0A : (0 : ZMod 37) ∈ A := by decide
  have heq : (Finset.univ.filter (fun p : ZMod 37 × ZMod 37 => LucasAllSquaresMod37 1 p.1 p.2)) =
      (({0} : Finset (ZMod 37)) ×ˢ A) ∪ (A ×ˢ ({0} : Finset (ZMod 37))) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lucas_mod37_center_one_iff,
      Finset.mem_union, Finset.mem_product, Finset.mem_singleton, A]; tauto
  have hinter : (({0} : Finset (ZMod 37)) ×ˢ A) ∩ (A ×ˢ ({0} : Finset (ZMod 37))) = {(0, 0)} := by
    ext ⟨u, v⟩; simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hu, _⟩, ⟨_, hv⟩⟩ => ⟨hu, hv⟩, fun ⟨hu, hv⟩ => ⟨⟨hu, hv ▸ h0A⟩, ⟨hu ▸ h0A, hv⟩⟩⟩
  have hcard := Finset.card_union_add_card_inter
    (({0} : Finset (ZMod 37)) ×ˢ A) (A ×ˢ ({0} : Finset (ZMod 37)))
  rw [heq]; rw [hinter, Finset.card_singleton, Finset.card_product, Finset.card_product,
    Finset.card_singleton, hA] at hcard; omega

theorem lucas_mod37_center_zero_iff (u v : ZMod 37) :
    LucasAllSquaresMod37 0 u v ↔
      IsSquareMod37 u ∧ IsSquareMod37 v ∧ IsSquareMod37 (u + v) ∧ IsSquareMod37 (u - v) := by
  constructor
  · rintro ⟨_, h01, _, h10, _, _, h20, _, h22⟩
    exact ⟨by simpa using h22, by simpa using h20, by simpa using h01, by simpa using h10⟩
  · rintro ⟨hu, hv, huv, hmuv⟩
    refine ⟨by simpa using isSquareMod37_neg hu, by simpa using huv,
      by simpa using isSquareMod37_neg hv, by simpa using hmuv, ⟨0, by ring⟩, ?_,
      by simpa using hv, ?_, by simpa using hu⟩
    · rw [show (0 : ZMod 37) - u + v = -(u - v) by ring]; exact isSquareMod37_neg hmuv
    · rw [show (0 : ZMod 37) - u - v = -(u + v) by ring]; exact isSquareMod37_neg huv

theorem lucas_mod37_center_zero_u_one_iff (v : ZMod 37) :
    LucasAllSquaresMod37 0 1 v ↔ isAllowedZeroCenterRatioMod37 v = true := by
  rw [lucas_mod37_center_zero_iff, isAllowedZeroCenterRatioMod37_iff]
  have h1 : IsSquareMod37 (1 : ZMod 37) := ⟨1, by ring⟩; simp [h1]

theorem lucas_mod37_center_zero_ratio_iff (u v : ZMod 37) :
    LucasAllSquaresMod37 0 u v ↔
      (u = 0 ∧ IsSquareMod37 v) ∨
      (u ≠ 0 ∧ IsSquareMod37 u ∧ ∃ t : ZMod 37, isAllowedZeroCenterRatioMod37 t = true ∧ v = u * t) := by
  by_cases hu : u = 0
  · subst hu; simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, lucas_mod37_center_zero_iff]
    exact ⟨fun h => h.2.1, fun hv => ⟨⟨0, by ring⟩, hv, by simpa using hv, by simpa using isSquareMod37_neg hv⟩⟩
  · simp only [hu, false_and, false_or, ne_eq, not_false_eq_true, true_and]; constructor
    · intro h; rcases ((lucas_mod37_center_zero_iff u v).mp h).1 with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := by rintro rfl; exact hu (by ring)
      rcases exists_inv_mod37 c hc0 with ⟨d, hcd⟩; have hd2c2 := inv_sq_mod37 hcd
      have hsc : LucasAllSquaresMod37 0 1 (d ^ 2 * v) := by simpa [hd2c2] using lucasAllSquaresMod37_mul_sq d h
      refine ⟨⟨c, rfl⟩, d ^ 2 * v, (lucas_mod37_center_zero_u_one_iff _).mp hsc, ?_⟩
      calc v = (d ^ 2 * c ^ 2) * v := by rw [hd2c2]; ring
        _ = c ^ 2 * (d ^ 2 * v) := by ring
    · rintro ⟨⟨c, rfl⟩, t, ht, rfl⟩
      simpa using lucasAllSquaresMod37_mul_sq c ((lucas_mod37_center_zero_u_one_iff t).mpr ht)

theorem card_lucasAllSquaresMod37_center_zero :
    (Finset.univ.filter (fun p : ZMod 37 × ZMod 37 => LucasAllSquaresMod37 0 p.1 p.2)).card = 109 := by
  let S0 : Finset (ZMod 37) := Finset.univ.filter (fun x => isSquareMod37Bool x = true)
  let U : Finset (ZMod 37) := Finset.univ.filter (fun u => u ≠ 0 ∧ isSquareMod37Bool u = true)
  let T : Finset (ZMod 37) := Finset.univ.filter (fun t => isAllowedZeroCenterRatioMod37 t = true)
  have hS0 : S0.card = 19 := by decide
  have hU : U.card = 18 := by decide
  have hT : T.card = 5 := by decide
  let B : Finset (ZMod 37 × ZMod 37) := U.biUnion (fun u => T.image (fun t => (u, u * t)))
  have heq : (Finset.univ.filter (fun p : ZMod 37 × ZMod 37 =>
      LucasAllSquaresMod37 0 p.1 p.2)) = (({0} : Finset (ZMod 37)) ×ˢ S0) ∪ B := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lucas_mod37_center_zero_ratio_iff,
      ← isSquareMod37Bool_eq_true_iff, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, B, U, T, S0, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, hv⟩ | ⟨hu0, husq, t, ht, rfl⟩)
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨u, ⟨hu0, husq⟩, t, ht, rfl, rfl⟩
    · rintro (⟨rfl, hv⟩ | ⟨u', ⟨hu0, husq⟩, t, ht, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨hu0, husq, t, ht, rfl⟩
  have hdisj : Disjoint (({0} : Finset (ZMod 37)) ×ˢ S0) B := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1
    simp only [B, U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, ⟨hu0, _⟩, _, _, rfl, _⟩; exact hu0 h1.1
  have hBdisj : (U : Set (ZMod 37)).PairwiseDisjoint (fun u => T.image (fun t => (u, u * t))) := by
    intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, h2a, _⟩; exact hne h2a.symm
  have himg : ∀ u ∈ U, (T.image (fun t => (u, u * t))).card = 5 := by
    intro u hu; rcases exists_inv_mod37 u (Finset.mem_filter.mp hu).2.1 with ⟨d, hud⟩
    rw [Finset.card_image_of_injective T]; · exact hT
    intro t₁ t₂ h; have h' : u * t₁ = u * t₂ := (Prod.mk.inj h).2
    calc t₁ = (u * d) * t₁ := by rw [hud]; ring
      _ = d * (u * t₂) := by rw [← h']; ring
      _ = t₂ := by rw [show d * (u * t₂) = (u * d) * t₂ by ring, hud]; ring
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_singleton, hS0,
    Finset.card_biUnion hBdisj, Finset.sum_congr rfl himg, Finset.sum_const, hU]; rfl

theorem lucas_mod37_center_ne_zero_iff {C : ZMod 37} (hC : C ≠ 0) (u v : ZMod 37) :
    LucasAllSquaresMod37 C u v ↔ IsSquareMod37 C ∧
      ((u = 0 ∧ IsSquareMod37 (C + v) ∧ IsSquareMod37 (C - v)) ∨
       (v = 0 ∧ IsSquareMod37 (C + u) ∧ IsSquareMod37 (C - u))) := by
  constructor
  · intro h; rcases h.2.2.2.2.1 with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hC (by ring)
    rcases exists_inv_mod37 c hc0 with ⟨d, hcd⟩; have hd2c2 := inv_sq_mod37 hcd
    have hsc : LucasAllSquaresMod37 1 (d ^ 2 * u) (d ^ 2 * v) := by simpa [hd2c2] using lucasAllSquaresMod37_mul_sq d h
    have hdc : ∀ x : ZMod 37, d ^ 2 * x = 0 → x = 0 := fun x hx => by
      calc x = c ^ 2 * (d ^ 2 * x) := by rw [← mul_assoc, mul_comm (c ^ 2), hd2c2, one_mul]
        _ = 0 := by rw [hx]; ring
    refine ⟨⟨c, rfl⟩, ?_⟩; rcases (lucas_mod37_center_one_iff _ _).mp hsc with ⟨hu0, _⟩ | ⟨hv0, _⟩
    · exact Or.inl ⟨hdc u hu0, h.2.2.2.2.2.2.1, h.2.2.1⟩
    · exact Or.inr ⟨hdc v hv0, h.2.2.2.2.2.2.2.2, h.1⟩
  · rintro ⟨hCsq, ⟨rfl, hCv, hCmv⟩ | ⟨rfl, hCu, hCmu⟩⟩
    · exact ⟨by simpa using hCsq, by simpa using hCv, hCmv, by simpa using hCmv, hCsq,
        by simpa using hCv, hCv, by simpa using hCmv, by simpa using hCsq⟩
    · exact ⟨hCmu, by simpa using hCu, by simpa using hCsq, by simpa using hCu, hCsq,
        by simpa using hCmu, by simpa using hCsq, by simpa using hCmu, hCu⟩

theorem lucas_mod37_entries_nonzero_of_center_ne_zero {C u v : ZMod 37}
    (h : LucasAllSquaresMod37 C u v) (hC : C ≠ 0) :
    C - u ≠ 0 ∧ C + u + v ≠ 0 ∧ C - v ≠ 0 ∧ C + u - v ≠ 0 ∧ C ≠ 0 ∧
    C - u + v ≠ 0 ∧ C + v ≠ 0 ∧ C - u - v ≠ 0 ∧ C + u ≠ 0 := by
  rcases h.2.2.2.2.1 with ⟨c, rfl⟩; have hc0 : c ≠ 0 := by rintro rfl; exact hC (by ring)
  rcases exists_inv_mod37 c hc0 with ⟨d, hcd⟩; have hd2c2 := inv_sq_mod37 hcd
  have hsc : LucasAllSquaresMod37 1 (d ^ 2 * u) (d ^ 2 * v) := by simpa [hd2c2] using lucasAllSquaresMod37_mul_sq d h
  rcases lucas_mod37_center_one_entries_nonzero _ _ hsc with ⟨e00, e01, e02, e10, _, e12, e20, e21, e22⟩
  have nz : ∀ x : ZMod 37, d ^ 2 * x ≠ 0 → x ≠ 0 := fun x hdx hx => by subst hx; exact hdx (by ring)
  refine ⟨nz _ ?_, nz _ ?_, nz _ ?_, nz _ ?_, hC, nz _ ?_, nz _ ?_, nz _ ?_, nz _ ?_⟩
  · rw [show d ^ 2 * (c ^ 2 - u) = d ^ 2 * c ^ 2 - d ^ 2 * u by ring, hd2c2]; exact e00
  · rw [show d ^ 2 * (c ^ 2 + u + v) = d ^ 2 * c ^ 2 + d ^ 2 * u + d ^ 2 * v by ring, hd2c2]; exact e01
  · rw [show d ^ 2 * (c ^ 2 - v) = d ^ 2 * c ^ 2 - d ^ 2 * v by ring, hd2c2]; exact e02
  · rw [show d ^ 2 * (c ^ 2 + u - v) = d ^ 2 * c ^ 2 + d ^ 2 * u - d ^ 2 * v by ring, hd2c2]; exact e10
  · rw [show d ^ 2 * (c ^ 2 - u + v) = d ^ 2 * c ^ 2 - d ^ 2 * u + d ^ 2 * v by ring, hd2c2]; exact e12
  · rw [show d ^ 2 * (c ^ 2 + v) = d ^ 2 * c ^ 2 + d ^ 2 * v by ring, hd2c2]; exact e20
  · rw [show d ^ 2 * (c ^ 2 - u - v) = d ^ 2 * c ^ 2 - d ^ 2 * u - d ^ 2 * v by ring, hd2c2]; exact e21
  · rw [show d ^ 2 * (c ^ 2 + u) = d ^ 2 * c ^ 2 + d ^ 2 * u by ring, hd2c2]; exact e22

theorem lucas_mod37_survivor_iff (C u v : ZMod 37) :
    LucasAllSquaresMod37 C u v ↔
      (C = 0 ∧ IsSquareMod37 u ∧ IsSquareMod37 v ∧ IsSquareMod37 (u + v) ∧ IsSquareMod37 (u - v)) ∨
      (C ≠ 0 ∧ IsSquareMod37 C ∧ ((u = 0 ∧ IsSquareMod37 (C + v) ∧ IsSquareMod37 (C - v)) ∨
        (v = 0 ∧ IsSquareMod37 (C + u) ∧ IsSquareMod37 (C - u)))) := by
  by_cases hC : C = 0; · subst hC; simp [lucas_mod37_center_zero_iff]
  · simp [hC, lucas_mod37_center_ne_zero_iff hC]

theorem lucas_mod37_dichotomy (C u v : ZMod 37) (h : LucasAllSquaresMod37 C u v) : C = 0 ∨ u = 0 ∨ v = 0 := by
  rcases (lucas_mod37_survivor_iff C u v).mp h with ⟨hC, _, _, _, _⟩ | ⟨_, _, ⟨hu, _, _⟩ | ⟨hv, _, _⟩⟩
  · exact Or.inl hC
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr hv)

theorem lucas_mod37_not_all_nonzero {C u v : ZMod 37} (hC : C ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ LucasAllSquaresMod37 C u v := by
  intro h; rcases lucas_mod37_dichotomy C u v h with rfl | rfl | rfl; exact hC rfl; exact hu rfl; exact hv rfl

theorem lucas_mod37_mul_eq_zero (C u v : ZMod 37) (h : LucasAllSquaresMod37 C u v) : C * u * v = 0 := by
  rcases lucas_mod37_dichotomy C u v h with rfl | rfl | rfl <;> ring

theorem lucas_mod37_step_prod_eq_zero_of_center_ne_zero {C u v : ZMod 37}
    (h : LucasAllSquaresMod37 C u v) (hC : C ≠ 0) : u * v * (u + v) * (u - v) = 0 := by
  rcases lucas_mod37_dichotomy C u v h with rfl | rfl | rfl; exact absurd rfl hC; ring; ring

theorem isSquareMod37_of_isSquareInt {n : ℤ} (h : IsSquareInt n) : IsSquareMod37 (n : ZMod 37) := by
  rcases h with ⟨r, rfl⟩; exact ⟨(r : ZMod 37), by push_cast; rfl⟩

theorem lucasAllSquaresMod37_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    LucasAllSquaresMod37 (C : ZMod 37) (u : ZMod 37) (v : ZMod 37) := by
  have hent := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp h
  have sq := fun i j => isSquareMod37_of_isSquareInt (hent i j).2
  have h00 := sq 0 0; have h01 := sq 0 1; have h02 := sq 0 2
  have h10 := sq 1 0; have h11 := sq 1 1; have h12 := sq 1 2
  have h20 := sq 2 0; have h21 := sq 2 1; have h22 := sq 2 2
  dsimp [Square3x3.entry, lucasSquare] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  push_cast at h00 h01 h02 h10 h11 h12 h20 h21 h22
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

theorem lucas_dvd_37_of_allPositiveSquares (C u v : ℤ) (h : AllPositiveSquares (lucasSquare C u v)) :
    (37 : ℤ) ∣ C ∨ (37 : ℤ) ∣ u ∨ (37 : ℤ) ∣ v := by
  rcases lucas_mod37_dichotomy (C : ZMod 37) (u : ZMod 37) (v : ZMod 37)
    (lucasAllSquaresMod37_of_allPositiveSquares C u v h) with hC | hu | hv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd C 37).mp hC)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 37).mp hu))
  · exact Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd v 37).mp hv))

theorem lucas_dvd_37_u_or_v_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (37 : ℤ) ∣ C) : (37 : ℤ) ∣ u ∨ (37 : ℤ) ∣ v := by
  rcases lucas_dvd_37_of_allPositiveSquares C u v h with hCd | hu | hv
  · exact absurd hCd hC
  · exact Or.inl hu
  · exact Or.inr hv

theorem lucas_dvd_37_step_prod_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (37 : ℤ) ∣ C) :
    (37 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases lucas_dvd_37_u_or_v_of_not_dvd_center C u v h hC with hu | hv
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u + v)) (u - v)

theorem lucas_not_dvd_37_entry_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (37 : ℤ) ∣ C) :
    ∀ x ∈ (lucasSquare C u v).toList, ¬ (37 : ℤ) ∣ x := by
  have hCz : (C : ZMod 37) ≠ 0 := fun h0 => hC ((ZMod.intCast_zmod_eq_zero_iff_dvd C 37).mp h0)
  rcases lucas_mod37_entries_nonzero_of_center_ne_zero
    (lucasAllSquaresMod37_of_allPositiveSquares C u v h) hCz with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx hdvd
  have hxz : (x : ZMod 37) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 37).mpr hdvd
  unfold Square3x3.toList lucasSquare at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at hxz <;>
    first | exact h00 hxz | exact h01 hxz | exact h02 hxz | exact h10 hxz | exact h11 hxz
          | exact h12 hxz | exact h20 hxz | exact h21 hxz | exact h22 hxz

theorem lucas_center_dvd_37_steps_squares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : (37 : ℤ) ∣ C) :
    IsSquareMod37 (u : ZMod 37) ∧ IsSquareMod37 (v : ZMod 37) ∧
    IsSquareMod37 ((u + v : ℤ) : ZMod 37) ∧ IsSquareMod37 ((u - v : ℤ) : ZMod 37) := by
  have hmod := lucasAllSquaresMod37_of_allPositiveSquares C u v h
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd C 37).mpr hC] at hmod
  simpa only [Int.cast_add, Int.cast_sub] using (lucas_mod37_center_zero_iff _ _).mp hmod

theorem lucas_dvd_37_of_magic (C u v : ℤ) (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (37 : ℤ) ∣ C ∨ (37 : ℤ) ∣ u ∨ (37 : ℤ) ∣ v := lucas_dvd_37_of_allPositiveSquares C u v h.2.2

theorem lucas_dvd_37_product_of_magic (C u v : ℤ) (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (37 : ℤ) ∣ C * u * v := by
  have hmod := lucas_mod37_mul_eq_zero (C : ZMod 37) (u : ZMod 37) (v : ZMod 37)
    (lucasAllSquaresMod37_of_allPositiveSquares C u v h.2.2)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (C * u * v) 37).mp (by push_cast; exact hmod)

theorem magic_square_dvd_37 (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (37 : ℤ) ∣ S.a11 ∨ (37 : ℤ) ∣ (S.a22 - S.a11) ∨ (37 : ℤ) ∣ (S.a20 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩; rw [((isMagic_iff_lucas S M).mp hM).2] at hpos
  exact lucas_dvd_37_of_allPositiveSquares S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

theorem magic_square_37_dvd_center_iff_exists_entry (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (37 : ℤ) ∣ S.a11 ↔ ∃ x ∈ S.toList, (37 : ℤ) ∣ x := by
  refine ⟨fun hC => ⟨S.a11, by simp [Square3x3.toList], hC⟩, ?_⟩
  rintro ⟨x, hx, hdvd⟩; by_contra hC; rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2; rw [hS] at hpos hx
  exact lucas_not_dvd_37_entry_of_not_dvd_center _ _ _ hpos hC x hx hdvd

end MagicSquared.Modular.Mod37
