import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 11

This file classifies all triples `(C, u, v) ∈ (ZMod 11)³` for which all 9 entries of the Lucas
parametrization `lucasSquare C u v` are quadratic residues modulo 11.

There are exactly 26 such triples in `(ZMod 11)³`:
- 1 triple with `C = 0`, namely `(0, 0, 0)`.
- 25 triples with `C ≠ 0` (5 nonzero squares for `C`, each with
  `(u, v) ∈ {(0, 0), (0, 3C), (0, -3C), (3C, 0), (-3C, 0)}`).

Key consequences formalized here:
- When `C ≠ 0` in `ZMod 11`, none of the 9 Lucas entries vanishes modulo 11.
- Universal polynomial and divisibility identities modulo 11:
  `u * v = 0`, `u * (u^2 - 9 * C^2) = 0`, `v * (v^2 - 9 * C^2) = 0`,
  `(u^2 + v^2) * (u^2 + v^2 - 9 * C^2) = 0`, and every entry lies in `{C, 4C, 9C}`.
- Lifted to `ℤ`: for any `lucasSquare C u v` whose entries are all integer squares (and in
  particular for any `IsMagicSquareOfSquares S`), `11 ∣ u ∨ 11 ∣ v`, and either `11` divides
  all 9 entries or `11` divides none of them.
-/

namespace MagicSquared.Modular.Mod11

/-- Predicate stating that `x : ZMod 11` is a square in `ZMod 11`. -/
def IsSquareMod11 (x : ZMod 11) : Prop :=
  ∃ r : ZMod 11, r ^ 2 = x

instance (x : ZMod 11) : Decidable (IsSquareMod11 x) :=
  inferInstanceAs (Decidable (∃ r : ZMod 11, r ^ 2 = x))

/-- Fast Boolean test for quadratic residues modulo 11. -/
def isSq11 (x : ZMod 11) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 4 || x == 5 || x == 9

/-- Explicit list of quadratic residues modulo 11. -/
theorem isSquareMod11_iff (x : ZMod 11) :
    IsSquareMod11 x ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9 := by
  revert x
  decide

/-- Equivalence between `IsSquareMod11` and the fast Boolean test `isSq11`. -/
theorem isSquareMod11_iff_isSq11 (x : ZMod 11) :
    IsSquareMod11 x ↔ isSq11 x = true := by
  revert x
  decide

/-- The 9 entries of the Lucas square reduced modulo 11, in row-major order. -/
def lucasEntriesMod11 (C u v : ZMod 11) : List (ZMod 11) :=
  [C - u, C + u + v, C - v, C + u - v, C, C - u + v, C + v, C - u - v, C + u]

/-- All 9 entries of the Lucas parametrization `(C, u, v)` are squares in `ZMod 11`. -/
def AllLucasSquaresMod11 (C u v : ZMod 11) : Prop :=
  IsSquareMod11 (C - u) ∧
  IsSquareMod11 (C + u + v) ∧
  IsSquareMod11 (C - v) ∧
  IsSquareMod11 (C + u - v) ∧
  IsSquareMod11 C ∧
  IsSquareMod11 (C - u + v) ∧
  IsSquareMod11 (C + v) ∧
  IsSquareMod11 (C - u - v) ∧
  IsSquareMod11 (C + u)

/-- Fast Boolean test for `AllLucasSquaresMod11`. -/
def allLucasSquaresMod11Bool (C u v : ZMod 11) : Bool :=
  isSq11 (C - u) &&
  isSq11 (C + u + v) &&
  isSq11 (C - v) &&
  isSq11 (C + u - v) &&
  isSq11 C &&
  isSq11 (C - u + v) &&
  isSq11 (C + v) &&
  isSq11 (C - u - v) &&
  isSq11 (C + u)

/-- Equivalence between `AllLucasSquaresMod11` and `allLucasSquaresMod11Bool`. -/
theorem allLucasSquaresMod11_iff_bool (C u v : ZMod 11) :
    AllLucasSquaresMod11 C u v ↔ allLucasSquaresMod11Bool C u v = true := by
  unfold AllLucasSquaresMod11 allLucasSquaresMod11Bool
  simp only [isSquareMod11_iff_isSq11, Bool.and_eq_true, and_assoc]

/-- Equivalence between `AllLucasSquaresMod11` and list membership quantification. -/
theorem allLucasSquaresMod11_iff_forall_mem (C u v : ZMod 11) :
    AllLucasSquaresMod11 C u v ↔ ∀ x ∈ lucasEntriesMod11 C u v, IsSquareMod11 x := by
  unfold AllLucasSquaresMod11 lucasEntriesMod11
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp),
      h _ (by simp), h _ (by simp), h _ (by simp)⟩

private theorem isSquareMod11_mul_sq {r x : ZMod 11} (hx : IsSquareMod11 x) :
    IsSquareMod11 (r ^ 2 * x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨r * a, by ring⟩

private theorem exists_sq_inv_of_isSquareMod11 :
    ∀ C : ZMod 11, IsSquareMod11 C → C ≠ 0 → ∃ r : ZMod 11, r ^ 2 * C = 1 := by
  decide

private theorem eq_zero_of_isSquareMod11_and_neg :
    ∀ x : ZMod 11, IsSquareMod11 x → IsSquareMod11 (-x) → x = 0 := by
  decide

private theorem lucas_no_zero_at_one :
    ∀ u v : ZMod 11, allLucasSquaresMod11Bool 1 u v = true →
      1 - u ≠ 0 ∧ 1 + u + v ≠ 0 ∧ 1 - v ≠ 0 ∧
      1 + u - v ≠ 0 ∧ (1 : ZMod 11) ≠ 0 ∧ 1 - u + v ≠ 0 ∧
      1 + v ≠ 0 ∧ 1 - u - v ≠ 0 ∧ 1 + u ≠ 0 := by
  decide

private theorem allLucasSquaresMod11_at_one_iff :
    ∀ u v : ZMod 11, allLucasSquaresMod11Bool 1 u v = true ↔
      (u = 0 ∧ (v = 0 ∨ v = 3 ∨ v = -3)) ∨
      (v = 0 ∧ (u = 3 ∨ u = -3)) := by
  decide

private theorem allLucasSquaresMod11_scale (r C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    AllLucasSquaresMod11 (r ^ 2 * C) (r ^ 2 * u) (r ^ 2 * v) := by
  rcases hsq with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mul_sub] using isSquareMod11_mul_sq (r := r) h00
  · simpa [mul_add, add_assoc] using isSquareMod11_mul_sq (r := r) h01
  · simpa [mul_sub] using isSquareMod11_mul_sq (r := r) h02
  · simpa [mul_add, mul_sub] using isSquareMod11_mul_sq (r := r) h10
  · exact isSquareMod11_mul_sq (r := r) h11
  · simpa [mul_add, mul_sub] using isSquareMod11_mul_sq (r := r) h12
  · simpa [mul_add] using isSquareMod11_mul_sq (r := r) h20
  · simpa [mul_sub] using isSquareMod11_mul_sq (r := r) h21
  · simpa [mul_add] using isSquareMod11_mul_sq (r := r) h22

/-- If all 9 Lucas entries are squares in `ZMod 11` and `C ≠ 0`, then none of the 9 entries is `0`. -/
theorem lucas_no_zero_entry_of_center_ne_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) (hC : C ≠ 0) :
    C - u ≠ 0 ∧ C + u + v ≠ 0 ∧ C - v ≠ 0 ∧
    C + u - v ≠ 0 ∧ C ≠ 0 ∧ C - u + v ≠ 0 ∧
    C + v ≠ 0 ∧ C - u - v ≠ 0 ∧ C + u ≠ 0 := by
  rcases exists_sq_inv_of_isSquareMod11 C hsq.2.2.2.2.1 hC with ⟨r, hr⟩
  have hscaled := allLucasSquaresMod11_scale r C u v hsq
  rw [hr] at hscaled
  have hbool := (allLucasSquaresMod11_iff_bool 1 (r ^ 2 * u) (r ^ 2 * v)).mp hscaled
  rcases lucas_no_zero_at_one (r ^ 2 * u) (r ^ 2 * v) hbool with
    ⟨h00, h01, h02, h10, _h11, h12, h20, h21, h22⟩
  refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩
  · intro h; apply h00; calc 1 - r ^ 2 * u = r ^ 2 * (C - u) := by rw [mul_sub, hr]
      _ = 0 := by rw [h, mul_zero]
  · intro h; apply h01; calc 1 + r ^ 2 * u + r ^ 2 * v = r ^ 2 * (C + u + v) := by rw [mul_add, mul_add, hr]
      _ = 0 := by rw [h, mul_zero]
  · intro h; apply h02; calc 1 - r ^ 2 * v = r ^ 2 * (C - v) := by rw [mul_sub, hr]
      _ = 0 := by rw [h, mul_zero]
  · intro h; apply h10; calc 1 + r ^ 2 * u - r ^ 2 * v = r ^ 2 * (C + u - v) := by rw [mul_sub, mul_add, hr]
      _ = 0 := by rw [h, mul_zero]
  · intro h; apply h12; calc 1 - r ^ 2 * u + r ^ 2 * v = r ^ 2 * (C - u + v) := by rw [mul_add, mul_sub, hr]
      _ = 0 := by rw [h, mul_zero]
  · intro h; apply h20; calc 1 + r ^ 2 * v = r ^ 2 * (C + v) := by rw [mul_add, hr]
      _ = 0 := by rw [h, mul_zero]
  · intro h; apply h21; calc 1 - r ^ 2 * u - r ^ 2 * v = r ^ 2 * (C - u - v) := by rw [mul_sub, mul_sub, hr]
      _ = 0 := by rw [h, mul_zero]
  · intro h; apply h22; calc 1 + r ^ 2 * u = r ^ 2 * (C + u) := by rw [mul_add, hr]
      _ = 0 := by rw [h, mul_zero]

/-- List-membership formulation: when `C ≠ 0`, `0` does not appear among the 9 Lucas entries mod 11. -/
theorem zero_not_mem_lucasEntriesMod11 (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) (hC : C ≠ 0) :
    (0 : ZMod 11) ∉ lucasEntriesMod11 C u v := by
  rcases lucas_no_zero_entry_of_center_ne_zero C u v hsq hC with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  unfold lucasEntriesMod11
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h00.symm, h01.symm, h02.symm, h10.symm, h11.symm, h12.symm, h20.symm, h21.symm, h22.symm⟩

/-- If `C = 0` in `ZMod 11` and all 9 Lucas entries are squares, then `u = 0` and `v = 0`. -/
theorem center_zero_imp_params_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) (hC : C = 0) :
    u = 0 ∧ v = 0 := by
  subst hC
  rcases hsq with ⟨h00, _, h02, _, _, _, h20, _, h22⟩
  simp only [zero_sub, zero_add] at h00 h02 h20 h22
  exact ⟨eq_zero_of_isSquareMod11_and_neg u h22 h00,
         eq_zero_of_isSquareMod11_and_neg v h20 h02⟩

/-- Complete classification of all triples `(C, u, v) ∈ (ZMod 11)³` whose 9 Lucas entries are squares. -/
theorem allLucasSquaresMod11_iff (C u v : ZMod 11) :
    AllLucasSquaresMod11 C u v ↔
      IsSquareMod11 C ∧
      ((u = 0 ∧ (v = 0 ∨ v = 3 * C ∨ v = -3 * C)) ∨
       (v = 0 ∧ (u = 3 * C ∨ u = -3 * C))) := by
  constructor
  · intro hsq
    refine ⟨hsq.2.2.2.2.1, ?_⟩
    by_cases hC : C = 0
    · rcases center_zero_imp_params_zero C u v hsq hC with ⟨hu, hv⟩
      exact Or.inl ⟨hu, Or.inl hv⟩
    · rcases exists_sq_inv_of_isSquareMod11 C hsq.2.2.2.2.1 hC with ⟨r, hr⟩
      have hscaled := allLucasSquaresMod11_scale r C u v hsq
      rw [hr] at hscaled
      have h1 := (allLucasSquaresMod11_at_one_iff (r ^ 2 * u) (r ^ 2 * v)).mp
        ((allLucasSquaresMod11_iff_bool 1 (r ^ 2 * u) (r ^ 2 * v)).mp hscaled)
      have unscale : ∀ x k : ZMod 11, r ^ 2 * x = k → x = k * C := by
        intro x k hxk
        calc x = 1 * x := (one_mul x).symm
          _ = (r ^ 2 * C) * x := by rw [hr]
          _ = (r ^ 2 * x) * C := by ring
          _ = k * C := by rw [hxk]
      rcases h1 with ⟨hu, hv | hv | hv⟩ | ⟨hv, hu | hu⟩
      · left; exact ⟨by simpa using unscale u 0 hu, Or.inl (by simpa using unscale v 0 hv)⟩
      · left; exact ⟨by simpa using unscale u 0 hu, Or.inr (Or.inl (unscale v 3 hv))⟩
      · left; exact ⟨by simpa using unscale u 0 hu, Or.inr (Or.inr (unscale v (-3) hv))⟩
      · right; exact ⟨by simpa using unscale v 0 hv, Or.inl (unscale u 3 hu)⟩
      · right; exact ⟨by simpa using unscale v 0 hv, Or.inr (unscale u (-3) hu)⟩
  · rintro ⟨hCsq, hcases⟩
    rcases hCsq with ⟨c, rfl⟩
    have h1 : ∀ u0 v0 : ZMod 11,
        ((u0 = 0 ∧ (v0 = 0 ∨ v0 = 3 ∨ v0 = -3)) ∨ (v0 = 0 ∧ (u0 = 3 ∨ u0 = -3))) →
        AllLucasSquaresMod11 (c ^ 2) (c ^ 2 * u0) (c ^ 2 * v0) := by
      intro u0 v0 h0
      have hsq1 : AllLucasSquaresMod11 1 u0 v0 :=
        (allLucasSquaresMod11_iff_bool 1 u0 v0).mpr ((allLucasSquaresMod11_at_one_iff u0 v0).mpr h0)
      simpa using allLucasSquaresMod11_scale c 1 u0 v0 hsq1
    rcases hcases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · simpa using h1 0 0 (Or.inl ⟨rfl, Or.inl rfl⟩)
    · simpa [mul_comm] using h1 0 3 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · simpa [mul_comm] using h1 0 (-3) (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    · simpa [mul_comm] using h1 3 0 (Or.inr ⟨rfl, Or.inl rfl⟩)
    · simpa [mul_comm] using h1 (-3) 0 (Or.inr ⟨rfl, Or.inr rfl⟩)

/-- Universal divisibility identity mod 11: at least one of `u` or `v` is `0` in `ZMod 11`. -/
theorem lucas_u_eq_zero_or_v_eq_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    u = 0 ∨ v = 0 := by
  rcases ((allLucasSquaresMod11_iff C u v).mp hsq).2 with ⟨hu, _⟩ | ⟨hv, _⟩
  · exact Or.inl hu
  · exact Or.inr hv

/-- Universal polynomial identity mod 11: `u * v = 0`. -/
theorem lucas_uv_eq_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    u * v = 0 := by
  rcases lucas_u_eq_zero_or_v_eq_zero C u v hsq with rfl | rfl <;> simp

/-- Universal cubic polynomial identity mod 11 for `u`: `u * (u ^ 2 - 9 * C ^ 2) = 0`. -/
theorem lucas_u_poly_eq_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    u * (u ^ 2 - 9 * C ^ 2) = 0 := by
  rcases ((allLucasSquaresMod11_iff C u v).mp hsq).2 with ⟨hu, _⟩ | ⟨_, hu | hu⟩
  · simp [hu]
  · rw [hu]; ring
  · rw [hu]; ring

/-- Universal cubic polynomial identity mod 11 for `v`: `v * (v ^ 2 - 9 * C ^ 2) = 0`. -/
theorem lucas_v_poly_eq_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    v * (v ^ 2 - 9 * C ^ 2) = 0 := by
  rcases ((allLucasSquaresMod11_iff C u v).mp hsq).2 with ⟨_, hv | hv | hv⟩ | ⟨hv, _⟩
  · simp [hv]
  · rw [hv]; ring
  · rw [hv]; ring
  · simp [hv]

/-- Universal quartic polynomial identity mod 11: `(u^2 + v^2) * (u^2 + v^2 - 9 * C^2) = 0`. -/
theorem lucas_sq_sum_poly_eq_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2 - 9 * C ^ 2) = 0 := by
  rcases ((allLucasSquaresMod11_iff C u v).mp hsq).2 with ⟨hu, hv | hv | hv⟩ | ⟨hv, hu | hu⟩
  · simp [hu, hv]
  · rw [hu, hv]; ring
  · rw [hu, hv]; ring
  · rw [hu, hv]; ring
  · rw [hu, hv]; ring

/-- Every Lucas entry in a valid mod-11 square lies in `{C, 4 * C, 9 * C}`. -/
theorem lucas_entry_mem_three_multiples (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    ∀ x ∈ lucasEntriesMod11 C u v, x = C ∨ x = 4 * C ∨ x = 9 * C := by
  have hcls := ((allLucasSquaresMod11_iff C u v).mp hsq).2
  clear hsq
  rcases hcls with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    (revert C; decide)

/-- Every Lucas entry `x` in a valid mod-11 square satisfies `(x - C) * (x - 4*C) * (x - 9*C) = 0`. -/
theorem lucas_entry_poly_eq_zero (C u v : ZMod 11)
    (hsq : AllLucasSquaresMod11 C u v) :
    ∀ x ∈ lucasEntriesMod11 C u v, (x - C) * (x - 4 * C) * (x - 9 * C) = 0 := by
  intro x hx
  rcases lucas_entry_mem_three_multiples C u v hsq x hx with rfl | rfl | rfl <;> ring

/-! ### Lifting to Integer Magic Squares -/

/-- Any integer square reduces to a square in `ZMod 11`. -/
theorem isSquareMod11_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    IsSquareMod11 (n : ZMod 11) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨(r : ZMod 11), by push_cast; rfl⟩

/-- If all 9 entries of `lucasSquare C u v` are integer squares, then `(C, u, v)` satisfies
`AllLucasSquaresMod11` after reduction modulo 11. -/
theorem allLucasSquaresMod11_of_allSquaresInt (C u v : ℤ)
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    AllLucasSquaresMod11 (C : ZMod 11) (u : ZMod 11) (v : ZMod 11) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, IsSquareMod11 (x : ZMod 11) :=
    fun x hx => isSquareMod11_of_isSquareInt (h x hx)
  unfold Square3x3.toList lucasSquare at hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hmem (C - u) (by simp)
  · simpa using hmem (C + u + v) (by simp)
  · simpa using hmem (C - v) (by simp)
  · simpa using hmem (C + u - v) (by simp)
  · simpa using hmem C (by simp)
  · simpa using hmem (C - u + v) (by simp)
  · simpa using hmem (C + v) (by simp)
  · simpa using hmem (C - u - v) (by simp)
  · simpa using hmem (C + u) (by simp)

/-- If `lucasSquare C u v` has all positive square entries, then `(C, u, v)` satisfies
`AllLucasSquaresMod11` modulo 11. -/
theorem allLucasSquaresMod11_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod11 (C : ZMod 11) (u : ZMod 11) (v : ZMod 11) :=
  allLucasSquaresMod11_of_allSquaresInt C u v (fun x hx => (h x hx).2)

/-- For any integer Lucas square of squares, `11 ∣ u` or `11 ∣ v`. -/
theorem dvd_u_or_dvd_v_of_allSquaresInt (C u v : ℤ)
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (11 : ℤ) ∣ u ∨ (11 : ℤ) ∣ v := by
  have hmod := lucas_u_eq_zero_or_v_eq_zero (C : ZMod 11) (u : ZMod 11) (v : ZMod 11)
    (allLucasSquaresMod11_of_allSquaresInt C u v h)
  rcases hmod with hu | hv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 11).mp hu)
  · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd v 11).mp hv)

/-- For any integer Lucas square of squares, `11 ∣ u * v`. -/
theorem dvd_mul_uv_of_allSquaresInt (C u v : ℤ)
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (11 : ℤ) ∣ u * v := by
  have hmod := lucas_uv_eq_zero (C : ZMod 11) (u : ZMod 11) (v : ZMod 11)
    (allLucasSquaresMod11_of_allSquaresInt C u v h)
  have hcast : ((u * v : ℤ) : ZMod 11) = 0 := by
    push_cast
    exact hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u * v) 11).mp hcast

/-- For any integer Lucas square of squares, `11 ∣ u * (u ^ 2 - 9 * C ^ 2)`. -/
theorem dvd_u_poly_of_allSquaresInt (C u v : ℤ)
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (11 : ℤ) ∣ u * (u ^ 2 - 9 * C ^ 2) := by
  have hmod := lucas_u_poly_eq_zero (C : ZMod 11) (u : ZMod 11) (v : ZMod 11)
    (allLucasSquaresMod11_of_allSquaresInt C u v h)
  have hcast : ((u * (u ^ 2 - 9 * C ^ 2) : ℤ) : ZMod 11) = 0 := by
    push_cast
    exact hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hcast

/-- For any integer Lucas square of squares, `11 ∣ v * (v ^ 2 - 9 * C ^ 2)`. -/
theorem dvd_v_poly_of_allSquaresInt (C u v : ℤ)
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (11 : ℤ) ∣ v * (v ^ 2 - 9 * C ^ 2) := by
  have hmod := lucas_v_poly_eq_zero (C : ZMod 11) (u : ZMod 11) (v : ZMod 11)
    (allLucasSquaresMod11_of_allSquaresInt C u v h)
  have hcast : ((v * (v ^ 2 - 9 * C ^ 2) : ℤ) : ZMod 11) = 0 := by
    push_cast
    exact hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hcast

/-- If `11 ∣ C` in an integer Lucas square of squares, then `11 ∣ u` and `11 ∣ v`. -/
theorem dvd_u_and_v_of_dvd_center (C u v : ℤ)
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x)
    (hC : (11 : ℤ) ∣ C) :
    (11 : ℤ) ∣ u ∧ (11 : ℤ) ∣ v := by
  have hC0 : (C : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd C 11).mpr hC
  rcases center_zero_imp_params_zero (C : ZMod 11) (u : ZMod 11) (v : ZMod 11)
      (allLucasSquaresMod11_of_allSquaresInt C u v h) hC0 with ⟨hu, hv⟩
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 11).mp hu,
         (ZMod.intCast_zmod_eq_zero_iff_dvd v 11).mp hv⟩

/-- If `11 ∤ C` in an integer Lucas square of squares, then `11` divides none of the 9 entries. -/
theorem not_dvd_entry_of_not_dvd_center (C u v : ℤ)
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x)
    (hC : ¬ (11 : ℤ) ∣ C) :
    ∀ x ∈ (lucasSquare C u v).toList, ¬ (11 : ℤ) ∣ x := by
  have hCne : (C : ZMod 11) ≠ 0 := by
    intro h0
    exact hC ((ZMod.intCast_zmod_eq_zero_iff_dvd C 11).mp h0)
  have hno0 := lucas_no_zero_entry_of_center_ne_zero (C : ZMod 11) (u : ZMod 11) (v : ZMod 11)
    (allLucasSquaresMod11_of_allSquaresInt C u v h) hCne
  rcases hno0 with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx hdvd
  have hx0 : (x : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mpr hdvd
  unfold Square3x3.toList lucasSquare at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (push_cast at hx0; contradiction)

/-- For any 3×3 magic square of squares `S`, either `11` divides all 9 entries or `11` divides
none of them. -/
theorem magic_square_eleven_dichotomy (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (∀ x ∈ S.toList, (11 : ℤ) ∣ x) ∨ (∀ x ∈ S.toList, ¬ (11 : ℤ) ∣ x) := by
  rcases h with ⟨⟨M, hM⟩, _hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := by
    intro x hx
    rw [← hS] at hx
    exact (hpos x hx).2
  by_cases hC : (11 : ℤ) ∣ C
  · left
    rcases dvd_u_and_v_of_dvd_center C u v hsq hC with ⟨hu, hv⟩
    intro x hx
    rw [hS] at hx
    unfold Square3x3.toList lucasSquare at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dvd_sub hC hu
    · exact dvd_add (dvd_add hC hu) hv
    · exact dvd_sub hC hv
    · exact dvd_sub (dvd_add hC hu) hv
    · exact hC
    · exact dvd_add (dvd_sub hC hu) hv
    · exact dvd_add hC hv
    · exact dvd_sub (dvd_sub hC hu) hv
    · exact dvd_add hC hu
  · right
    intro x hx
    rw [hS] at hx
    exact not_dvd_entry_of_not_dvd_center C u v hsq hC x hx

end MagicSquared.Modular.Mod11
