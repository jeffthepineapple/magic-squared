import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic

/-!
# Local Analysis Modulo 7 for 3×3 Magic Squares of Squares

This file analyzes the Lucas parametrization `lucasSquare C u v` over `ZMod 7`, where the
quadratic residues are `{0, 1, 2, 4}`.

## Main Results

Exhaustive verification over `(ZMod 7)^3` (343 tuples) shows that **exactly 16 tuples** have
all 9 Lucas entries equal to squares in `ZMod 7`:
- 1 tuple with `C = 0`: `(0, 0, 0)`,
- 15 tuples with `C ≠ 0`: for each `C ∈ {1, 2, 4}`, the 5 pairs
  `(u, v) ∈ {(0, 0), (0, C), (0, -C), (C, 0), (-C, 0)}`.

In particular:
- `C = 0 → u = 0 ∧ v = 0` in `ZMod 7` (if `7 ∣ C`, then `7` divides `u`, `v`, and all 9 entries).
- For every valid `(C, u, v)`, `u = 0 ∨ v = 0`, hence `u * v = 0` and
  `u * v * (u + v) * (u - v) = 0` in `ZMod 7` (0 surviving tuples have all four steps nonzero).
- If `C ≠ 0` and `(u, v) ≠ (0, 0)`, then at least one entry of the Lucas square vanishes mod 7.
-/

namespace MagicSquared.Mod7

/-- `x : ZMod 7` is a quadratic residue (including `0`) in `ZMod 7`. -/
def isSquareMod7 (x : ZMod 7) : Prop :=
  ∃ r : ZMod 7, x = r ^ 2

instance instDecidableIsSquareMod7 (x : ZMod 7) : Decidable (isSquareMod7 x) :=
  inferInstanceAs (Decidable (∃ r : ZMod 7, x = r ^ 2))

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 7`. -/
def LucasAllSquaresMod7 (C u v : ZMod 7) : Prop :=
  isSquareMod7 (C - u) ∧
  isSquareMod7 (C + u + v) ∧
  isSquareMod7 (C - v) ∧
  isSquareMod7 (C + u - v) ∧
  isSquareMod7 C ∧
  isSquareMod7 (C - u + v) ∧
  isSquareMod7 (C + v) ∧
  isSquareMod7 (C - u - v) ∧
  isSquareMod7 (C + u)

instance instDecidableLucasAllSquaresMod7 (C u v : ZMod 7) :
    Decidable (LucasAllSquaresMod7 C u v) :=
  inferInstanceAs (Decidable (
    isSquareMod7 (C - u) ∧
    isSquareMod7 (C + u + v) ∧
    isSquareMod7 (C - v) ∧
    isSquareMod7 (C + u - v) ∧
    isSquareMod7 C ∧
    isSquareMod7 (C - u + v) ∧
    isSquareMod7 (C + v) ∧
    isSquareMod7 (C - u - v) ∧
    isSquareMod7 (C + u)))

/-- The squares in `ZMod 7` are precisely `{0, 1, 2, 4}`. -/
theorem isSquareMod7_iff (x : ZMod 7) :
    isSquareMod7 x ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 := by
  revert x
  decide

/-- Complete characterization of `(C, u, v) ∈ (ZMod 7)^3` for which all 9 Lucas entries
are squares in `ZMod 7`. -/
theorem lucasAllSquaresMod7_iff (C u v : ZMod 7) :
    LucasAllSquaresMod7 C u v ↔
      isSquareMod7 C ∧
        ((u = 0 ∧ (v = 0 ∨ v = C ∨ v = -C)) ∨
         (v = 0 ∧ (u = 0 ∨ u = C ∨ u = -C))) := by
  revert C u v
  decide

/-- If the center vanishes mod 7, then both Lucas parameters vanish mod 7. -/
theorem lucasAllSquaresMod7_center_zero (C u v : ZMod 7)
    (h : LucasAllSquaresMod7 C u v) (hC : C = 0) : u = 0 ∧ v = 0 := by
  revert C u v h hC
  decide

/-- In any mod-7 Lucas square of squares, at least one of `u` or `v` is `0` mod 7. -/
theorem lucasAllSquaresMod7_u_or_v_zero (C u v : ZMod 7)
    (h : LucasAllSquaresMod7 C u v) : u = 0 ∨ v = 0 := by
  revert C u v h
  decide

/-- In any mod-7 Lucas square of squares, `u * v = 0` in `ZMod 7`. -/
theorem lucasAllSquaresMod7_uv_eq_zero (C u v : ZMod 7)
    (h : LucasAllSquaresMod7 C u v) : u * v = 0 := by
  revert C u v h
  decide

/-- In any mod-7 Lucas square of squares, the four-step product `u * v * (u + v) * (u - v)`
vanishes in `ZMod 7`. -/
theorem lucasAllSquaresMod7_four_steps_prod_zero (C u v : ZMod 7)
    (h : LucasAllSquaresMod7 C u v) : u * v * (u + v) * (u - v) = 0 := by
  revert C u v h
  decide

/-- Exact constraints when `C ≠ 0` in `ZMod 7`: `C ∈ {1, 2, 4}`, `u * v = 0`, and
both `u, v ∈ {0, C, -C}`. -/
theorem lucasAllSquaresMod7_nonzero_center (C u v : ZMod 7)
    (h : LucasAllSquaresMod7 C u v) (hC : C ≠ 0) :
    (C = 1 ∨ C = 2 ∨ C = 4) ∧
    u * v = 0 ∧
    (u = 0 ∨ u = C ∨ u = -C) ∧
    (v = 0 ∨ v = C ∨ v = -C) := by
  revert C u v h hC
  decide

/-- If all 9 Lucas entries are nonzero squares in `ZMod 7`, then `u = 0` and `v = 0`. -/
theorem lucasAllSquaresMod7_all_entries_nonzero (C u v : ZMod 7)
    (h : LucasAllSquaresMod7 C u v)
    (hnz : C - u ≠ 0 ∧ C + u + v ≠ 0 ∧ C - v ≠ 0 ∧ C + u - v ≠ 0 ∧ C ≠ 0 ∧
           C - u + v ≠ 0 ∧ C + v ≠ 0 ∧ C - u - v ≠ 0 ∧ C + u ≠ 0) :
    u = 0 ∧ v = 0 := by
  revert C u v h hnz
  decide

/-- Exactly 16 out of the 343 tuples `(C, u, v) ∈ (ZMod 7)^3` satisfy `LucasAllSquaresMod7`. -/
theorem card_lucasAllSquaresMod7 :
    (Finset.univ.filter (fun t : ZMod 7 × ZMod 7 × ZMod 7 =>
      LucasAllSquaresMod7 t.1 t.2.1 t.2.2)).card = 16 := by
  decide

/-- Exactly 1 tuple with `C = 0` satisfies `LucasAllSquaresMod7`. -/
theorem card_lucasAllSquaresMod7_center_zero :
    (Finset.univ.filter (fun t : ZMod 7 × ZMod 7 × ZMod 7 =>
      LucasAllSquaresMod7 t.1 t.2.1 t.2.2 ∧ t.1 = 0)).card = 1 := by
  decide

/-- Exactly 15 tuples with `C ≠ 0` satisfy `LucasAllSquaresMod7`. -/
theorem card_lucasAllSquaresMod7_center_nonzero :
    (Finset.univ.filter (fun t : ZMod 7 × ZMod 7 × ZMod 7 =>
      LucasAllSquaresMod7 t.1 t.2.1 t.2.2 ∧ t.1 ≠ 0)).card = 15 := by
  decide

/-- Exactly 12 tuples with `C ≠ 0` and `(u, v) ≠ (0, 0)` satisfy `LucasAllSquaresMod7`. -/
theorem card_lucasAllSquaresMod7_nontrivial :
    (Finset.univ.filter (fun t : ZMod 7 × ZMod 7 × ZMod 7 =>
      LucasAllSquaresMod7 t.1 t.2.1 t.2.2 ∧ t.1 ≠ 0 ∧ (t.2.1 ≠ 0 ∨ t.2.2 ≠ 0))).card = 12 := by
  decide

/-- Zero tuples in `(ZMod 7)^3` satisfy `LucasAllSquaresMod7` with `u * v * (u + v) * (u - v) ≠ 0`. -/
theorem card_lucasAllSquaresMod7_four_steps_nonzero :
    (Finset.univ.filter (fun t : ZMod 7 × ZMod 7 × ZMod 7 =>
      LucasAllSquaresMod7 t.1 t.2.1 t.2.2 ∧
        t.2.1 * t.2.2 * (t.2.1 + t.2.2) * (t.2.1 - t.2.2) ≠ 0)).card = 0 := by
  decide

/-! ## Lifting to Integer Lucas Squares and `IsMagicSquareOfSquares` -/

/-- Any integer perfect square reduces to a square in `ZMod 7`. -/
theorem isSquareMod7_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    isSquareMod7 (n : ZMod 7) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨(r : ZMod 7), by push_cast; rfl⟩

/-- Any positive integer perfect square reduces to a square in `ZMod 7`. -/
theorem isSquareMod7_of_isPosSquare {n : ℤ} (h : IsPosSquare n) :
    isSquareMod7 (n : ZMod 7) :=
  isSquareMod7_of_isSquareInt h.2

/-- If all 9 entries of `lucasSquare C u v` are positive squares in `ℤ`, then their reductions
satisfy `LucasAllSquaresMod7` in `ZMod 7`. -/
theorem lucasAllSquaresMod7_of_allPositiveSquares {C u v : ℤ}
    (h : AllPositiveSquares (lucasSquare C u v)) :
    LucasAllSquaresMod7 (C : ZMod 7) (u : ZMod 7) (v : ZMod 7) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, isSquareMod7 (x : ZMod 7) :=
    fun x hx => isSquareMod7_of_isPosSquare (h x hx)
  unfold LucasAllSquaresMod7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [lucasSquare, Square3x3.toList] using hmem (C - u) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem (C + u + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem (C - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem (C + u - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem C (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem (C - u + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem (C + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem (C - u - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hmem (C + u) (by simp [lucasSquare, Square3x3.toList])

/-- In any integer Lucas square of positive squares, if `7 ∣ C` then `7 ∣ u` and `7 ∣ v`. -/
theorem seven_dvd_uv_of_seven_dvd_center {C u v : ℤ}
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : (7 : ℤ) ∣ C) :
    (7 : ℤ) ∣ u ∧ (7 : ℤ) ∣ v := by
  have hmod := lucasAllSquaresMod7_of_allPositiveSquares h
  have hC0 : (C : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd C 7).mpr hC
  have ⟨hu0, hv0⟩ := lucasAllSquaresMod7_center_zero (C : ZMod 7) (u : ZMod 7) (v : ZMod 7) hmod hC0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu0,
         (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp hv0⟩

/-- In any integer Lucas square of positive squares, `7 ∣ u ∨ 7 ∣ v`. -/
theorem seven_dvd_u_or_v {C u v : ℤ}
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v := by
  have hmod := lucasAllSquaresMod7_of_allPositiveSquares h
  rcases lucasAllSquaresMod7_u_or_v_zero (C : ZMod 7) (u : ZMod 7) (v : ZMod 7) hmod with hu0 | hv0
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu0)
  · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp hv0)

/-- In any integer Lucas square of positive squares, `7 ∣ u * v`. -/
theorem seven_dvd_mul_uv {C u v : ℤ}
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (7 : ℤ) ∣ u * v := by
  rcases seven_dvd_u_or_v h with hu | hv
  · exact dvd_mul_of_dvd_left hu v
  · exact dvd_mul_of_dvd_right hv u

/-- In any integer Lucas square of positive squares, `7 ∣ u * v * (u + v) * (u - v)`. -/
theorem seven_dvd_four_steps_prod {C u v : ℤ}
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (7 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have huv := seven_dvd_mul_uv h
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left huv (u + v)) (u - v)

/-- In any 3×3 magic square of positive squares, if `7` divides the center entry `S.a11`,
then `7` divides every entry of `S`. -/
theorem seven_dvd_all_entries_of_center_dvd {S : Square3x3}
    (h : IsMagicSquareOfSquares S) (hC : (7 : ℤ) ∣ S.a11) :
    ∀ x ∈ S.toList, (7 : ℤ) ∣ x := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hpos ⊢
  have ⟨hu, hv⟩ := seven_dvd_uv_of_seven_dvd_center hpos hC
  intro x hx
  simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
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

end MagicSquared.Mod7
