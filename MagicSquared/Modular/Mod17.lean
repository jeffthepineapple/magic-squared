import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic

/-!
# Local Analysis Modulo 17 for 3×3 Magic Squares of Squares

This file establishes the exact survivor law for `(C, u, v) ∈ (ZMod 17)³` such that all 9 entries
of the Lucas square `lucasSquare C u v` are quadratic residues (squares) modulo 17.

## Main Results

- `mod17_survivor_law_iff`: Exact characterization of all 105 triples `(C, u, v) ∈ (ZMod 17)³`
  whose 9 Lucas entries are all squares in `ZMod 17`:
  - When `C = 0` (33 survivors): `u` and `v` are squares in `ZMod 17` and
    `u = 0 ∨ v = 0 ∨ u = v ∨ u = -v`.
  - When `C ≠ 0` (72 survivors): `C` is a nonzero square in `ZMod 17` and either
    `u = 0` with `v ∈ {0, ±C, ±3C}` or `v = 0` with `u ∈ {0, ±C, ±3C}`.
- `mod17_survivor_u_or_v_zero_of_center_ne_zero`: Whenever `C ≠ 0` in `ZMod 17`, every survivor
  satisfies `u = 0 ∨ v = 0`.
- `lucas_mod17_dvd_u_or_v_of_not_dvd_C`: For any integer Lucas square of positive squares with
  `17 ∤ C`, we must have `17 ∣ u ∨ 17 ∣ v`.
- `lucas_mod17_dvd_step`: For any integer Lucas square of positive squares, `17` divides at least
  one of the four Lucas steps `u`, `v`, `u - v`, or `u + v`.
-/

namespace MagicSquared.Modular.Mod17

/-- An element of `ZMod 17` is a square (quadratic residue or zero). -/
def IsSquareMod17 (x : ZMod 17) : Prop :=
  ∃ r : ZMod 17, x = r ^ 2

/-- Fast boolean decision procedure for squares in `ZMod 17`. -/
def isSq17 (x : ZMod 17) : Bool :=
  match x.val with
  | 0 | 1 | 2 | 4 | 8 | 9 | 13 | 15 | 16 => true
  | _ => false

theorem isSquareMod17_iff_isSq17 (x : ZMod 17) :
    IsSquareMod17 x ↔ isSq17 x = true := by
  unfold IsSquareMod17
  revert x
  decide

theorem isSquareMod17_iff_mem (x : ZMod 17) :
    IsSquareMod17 x ↔
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 9 ∨ x = 13 ∨ x = 15 ∨ x = 16 := by
  rw [isSquareMod17_iff_isSq17]
  revert x
  decide

/-- Reduction of an integer square to `ZMod 17` is a square in `ZMod 17`. -/
theorem isSquareMod17_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    IsSquareMod17 (n : ZMod 17) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨(r : ZMod 17), by push_cast; rfl⟩

/-- Predicate stating that all 9 Lucas entries of `(C, u, v)` are squares in `ZMod 17`. -/
def AllLucasSquaresMod17 (C u v : ZMod 17) : Prop :=
  IsSquareMod17 (C - u) ∧
  IsSquareMod17 (C + u + v) ∧
  IsSquareMod17 (C - v) ∧
  IsSquareMod17 (C + u - v) ∧
  IsSquareMod17 C ∧
  IsSquareMod17 (C - u + v) ∧
  IsSquareMod17 (C + v) ∧
  IsSquareMod17 (C - u - v) ∧
  IsSquareMod17 (C + u)

/-- Fast boolean predicate for `AllLucasSquaresMod17`. -/
def allLucasSq17 (C u v : ZMod 17) : Bool :=
  isSq17 (C - u) &&
  isSq17 (C + u + v) &&
  isSq17 (C - v) &&
  isSq17 (C + u - v) &&
  isSq17 C &&
  isSq17 (C - u + v) &&
  isSq17 (C + v) &&
  isSq17 (C - u - v) &&
  isSq17 (C + u)

theorem allLucasSquaresMod17_iff_bool (C u v : ZMod 17) :
    AllLucasSquaresMod17 C u v ↔ allLucasSq17 C u v = true := by
  unfold AllLucasSquaresMod17 allLucasSq17
  simp only [Bool.and_eq_true, isSquareMod17_iff_isSq17]
  tauto

/-- Exact boolean characterization of the mod-17 survivor law at `C = 0`. -/
def survivorLaw17Zero (u v : ZMod 17) : Bool :=
  isSq17 u && isSq17 v && (u == 0 || v == 0 || u == v || u == -v)

/-- Exact boolean characterization of the mod-17 survivor law at `C = 1`. -/
def survivorLaw17One (u v : ZMod 17) : Bool :=
  (u == 0 && (v == 0 || v == 1 || v == -1 || v == 3 || v == -3)) ||
  (v == 0 && (u == 0 || u == 1 || u == -1 || u == 3 || u == -3))

private theorem allLucasSq17_zero :
    ∀ u v : ZMod 17, allLucasSq17 0 u v = survivorLaw17Zero u v := by
  decide

private theorem allLucasSq17_one :
    ∀ u v : ZMod 17, allLucasSq17 1 u v = survivorLaw17One u v := by
  decide

private theorem exists_sq_mul_eq_one :
    ∀ C : ZMod 17, C ≠ 0 → isSq17 C = true → ∃ s : ZMod 17, s ^ 2 * C = 1 := by
  decide

private theorem isSquareMod17_mul_sq_iff {C s : ZMod 17}
    (hCsq : IsSquareMod17 C) (hsC : s ^ 2 * C = 1) (x : ZMod 17) :
    IsSquareMod17 x ↔ IsSquareMod17 (s ^ 2 * x) := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨s * r, by ring⟩
  · rintro ⟨r, hr⟩
    rcases hCsq with ⟨c, rfl⟩
    refine ⟨c * r, ?_⟩
    calc
      x = 1 * x := (one_mul x).symm
      _ = (s ^ 2 * c ^ 2) * x := by rw [hsC]
      _ = c ^ 2 * (s ^ 2 * x) := by ring
      _ = c ^ 2 * r ^ 2 := by rw [hr]
      _ = (c * r) ^ 2 := by ring

private theorem allLucasSquaresMod17_scale_iff {C s u v : ZMod 17}
    (hCsq : IsSquareMod17 C) (hsC : s ^ 2 * C = 1) :
    AllLucasSquaresMod17 C u v ↔ AllLucasSquaresMod17 1 (s ^ 2 * u) (s ^ 2 * v) := by
  unfold AllLucasSquaresMod17
  have h := isSquareMod17_mul_sq_iff hCsq hsC
  rw [h (C - u), h (C + u + v), h (C - v), h (C + u - v), h C,
    h (C - u + v), h (C + v), h (C - u - v), h (C + u)]
  have e1 : s ^ 2 * (C - u) = 1 - s ^ 2 * u := by rw [← hsC]; ring
  have e2 : s ^ 2 * (C + u + v) = 1 + s ^ 2 * u + s ^ 2 * v := by rw [← hsC]; ring
  have e3 : s ^ 2 * (C - v) = 1 - s ^ 2 * v := by rw [← hsC]; ring
  have e4 : s ^ 2 * (C + u - v) = 1 + s ^ 2 * u - s ^ 2 * v := by rw [← hsC]; ring
  have e5 : s ^ 2 * (C - u + v) = 1 - s ^ 2 * u + s ^ 2 * v := by rw [← hsC]; ring
  have e6 : s ^ 2 * (C + v) = 1 + s ^ 2 * v := by rw [← hsC]; ring
  have e7 : s ^ 2 * (C - u - v) = 1 - s ^ 2 * u - s ^ 2 * v := by rw [← hsC]; ring
  have e8 : s ^ 2 * (C + u) = 1 + s ^ 2 * u := by rw [← hsC]; ring
  rw [e1, e2, e3, e4, hsC, e5, e6, e7, e8]

private theorem mod17_survivor_law_zero (u v : ZMod 17) :
    AllLucasSquaresMod17 0 u v ↔
      IsSquareMod17 u ∧ IsSquareMod17 v ∧ (u = 0 ∨ v = 0 ∨ u = v ∨ u = -v) := by
  rw [allLucasSquaresMod17_iff_bool, allLucasSq17_zero u v]
  unfold survivorLaw17Zero
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, isSquareMod17_iff_isSq17]
  tauto

private theorem mod17_survivor_law_one (u v : ZMod 17) :
    AllLucasSquaresMod17 1 u v ↔
      (u = 0 ∧ (v = 0 ∨ v = 1 ∨ v = -1 ∨ v = 3 ∨ v = -3)) ∨
      (v = 0 ∧ (u = 0 ∨ u = 1 ∨ u = -1 ∨ u = 3 ∨ u = -3)) := by
  rw [allLucasSquaresMod17_iff_bool, allLucasSq17_one u v]
  unfold survivorLaw17One
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  tauto

/-- The exact mod-17 survivor law for all `(C, u, v) ∈ (ZMod 17)³`:
all 9 Lucas entries are squares in `ZMod 17` if and only if either:
- `C = 0`, `u` and `v` are squares, and `u = 0 ∨ v = 0 ∨ u = v ∨ u = -v`, or
- `C ≠ 0`, `C` is a square, and one of `u, v` is `0` while the other lies in `{0, ±C, ±3C}`. -/
theorem mod17_survivor_law_iff (C u v : ZMod 17) :
    AllLucasSquaresMod17 C u v ↔
      (C = 0 ∧ IsSquareMod17 u ∧ IsSquareMod17 v ∧
        (u = 0 ∨ v = 0 ∨ u = v ∨ u = -v)) ∨
      (C ≠ 0 ∧ IsSquareMod17 C ∧
        ((u = 0 ∧ (v = 0 ∨ v = C ∨ v = -C ∨ v = 3 * C ∨ v = -3 * C)) ∨
         (v = 0 ∧ (u = 0 ∨ u = C ∨ u = -C ∨ u = 3 * C ∨ u = -3 * C)))) := by
  by_cases hC : C = 0
  · subst hC
    rw [mod17_survivor_law_zero]
    simp
  · simp only [hC, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    by_cases hCsq : IsSquareMod17 C
    · have hCsqBool : isSq17 C = true := (isSquareMod17_iff_isSq17 C).mp hCsq
      rcases exists_sq_mul_eq_one C hC hCsqBool with ⟨s, hsC⟩
      have hscale : ∀ a b : ZMod 17, s ^ 2 * a = b ↔ a = b * C := by
        intro a b
        constructor
        · intro h
          calc
            a = 1 * a := (one_mul a).symm
            _ = (s ^ 2 * C) * a := by rw [hsC]
            _ = (s ^ 2 * a) * C := by ring
            _ = b * C := by rw [h]
        · intro h
          rw [h]
          calc
            s ^ 2 * (b * C) = b * (s ^ 2 * C) := by ring
            _ = b * 1 := by rw [hsC]
            _ = b := mul_one b
      rw [allLucasSquaresMod17_scale_iff hCsq hsC, mod17_survivor_law_one]
      simp only [hCsq, true_and, hscale, zero_mul, one_mul, neg_mul]
    · constructor
      · intro h
        exact absurd h.2.2.2.2.1 hCsq
      · rintro ⟨h, _⟩
        exact absurd h hCsq

/-- When `C ≠ 0` in `ZMod 17`, any survivor must satisfy `u = 0` (with `v ∈ {0, ±C, ±3C}`)
or `v = 0` (with `u ∈ {0, ±C, ±3C}`). -/
theorem mod17_survivor_of_center_ne_zero {C u v : ZMod 17}
    (h : AllLucasSquaresMod17 C u v) (hC : C ≠ 0) :
    IsSquareMod17 C ∧
      ((u = 0 ∧ (v = 0 ∨ v = C ∨ v = -C ∨ v = 3 * C ∨ v = -3 * C)) ∨
       (v = 0 ∧ (u = 0 ∨ u = C ∨ u = -C ∨ u = 3 * C ∨ u = -3 * C))) := by
  rcases (mod17_survivor_law_iff C u v).mp h with ⟨hC0, _⟩ | ⟨_, hCsq, huv⟩
  · exact absurd hC0 hC
  · exact ⟨hCsq, huv⟩

/-- When `C ≠ 0` in `ZMod 17`, any survivor satisfies `u = 0 ∨ v = 0`. -/
theorem mod17_survivor_u_or_v_zero_of_center_ne_zero {C u v : ZMod 17}
    (h : AllLucasSquaresMod17 C u v) (hC : C ≠ 0) :
    u = 0 ∨ v = 0 := by
  rcases (mod17_survivor_of_center_ne_zero h hC).2 with ⟨hu, _⟩ | ⟨hv, _⟩
  · exact Or.inl hu
  · exact Or.inr hv

/-- When `C = 0` in `ZMod 17`, any survivor has `u` and `v` squares and
`u = 0 ∨ v = 0 ∨ u = v ∨ u = -v`. -/
theorem mod17_survivor_of_center_eq_zero {u v : ZMod 17}
    (h : AllLucasSquaresMod17 0 u v) :
    IsSquareMod17 u ∧ IsSquareMod17 v ∧ (u = 0 ∨ v = 0 ∨ u = v ∨ u = -v) :=
  (mod17_survivor_law_zero u v).mp h

/-- Every mod-17 survivor satisfies `u = 0 ∨ v = 0 ∨ u = v ∨ u = -v`. -/
theorem mod17_survivor_step_zero {C u v : ZMod 17}
    (h : AllLucasSquaresMod17 C u v) :
    u = 0 ∨ v = 0 ∨ u = v ∨ u = -v := by
  by_cases hC : C = 0
  · subst hC
    exact (mod17_survivor_of_center_eq_zero h).2.2
  · rcases mod17_survivor_u_or_v_zero_of_center_ne_zero h hC with hu | hv
    · exact Or.inl hu
    · exact Or.inr (Or.inl hv)

/-- Every mod-17 survivor satisfies `u * v * (u - v) * (u + v) = 0`. -/
theorem mod17_survivor_prod_steps_eq_zero {C u v : ZMod 17}
    (h : AllLucasSquaresMod17 C u v) :
    u * v * (u - v) * (u + v) = 0 := by
  rcases mod17_survivor_step_zero h with rfl | rfl | rfl | rfl <;> ring

/-- No non-degenerate `(C, u, v)` in `(ZMod 17)³` (with `u, v, u - v, u + v` all nonzero)
has all 9 Lucas entries squares in `ZMod 17`. -/
theorem mod17_no_nondegenerate_survivor (C u v : ZMod 17)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hunv : u ≠ -v) :
    ¬ AllLucasSquaresMod17 C u v := by
  intro h
  rcases mod17_survivor_step_zero h with rfl | rfl | rfl | rfl
  · exact hu rfl
  · exact hv rfl
  · exact huv rfl
  · exact hunv rfl

/-- Reduction from an integer Lucas square of positive squares to `AllLucasSquaresMod17`. -/
theorem allLucasSquaresMod17_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod17 (C : ZMod 17) (u : ZMod 17) (v : ZMod 17) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := fun x hx => (h x hx).2
  unfold AllLucasSquaresMod17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isSquareMod17_of_isSquareInt (hmem (C - u) (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem (C + u + v) (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem (C - v) (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem (C + u - v) (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem C (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem (C - u + v) (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem (C + v) (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem (C - u - v) (by simp [Square3x3.toList, lucasSquare]))
  · simpa using isSquareMod17_of_isSquareInt (hmem (C + u) (by simp [Square3x3.toList, lucasSquare]))

/-- For any integer Lucas square of positive squares with `17 ∤ C`, either `17 ∣ u` or `17 ∣ v`. -/
theorem lucas_mod17_dvd_u_or_v_of_not_dvd_C (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ (17 : ℤ) ∣ C) :
    (17 : ℤ) ∣ u ∨ (17 : ℤ) ∣ v := by
  have hmod := allLucasSquaresMod17_of_allPositiveSquares C u v h
  have hCne : (C : ZMod 17) ≠ 0 := by
    intro h0
    exact hC ((ZMod.intCast_zmod_eq_zero_iff_dvd C 17).mp h0)
  rcases mod17_survivor_u_or_v_zero_of_center_ne_zero hmod hCne with hu | hv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 17).mp hu)
  · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd v 17).mp hv)

/-- For any integer Lucas square of positive squares, `17` divides at least one of the four
Lucas steps `u`, `v`, `u - v`, or `u + v`. -/
theorem lucas_mod17_dvd_step (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (17 : ℤ) ∣ u ∨ (17 : ℤ) ∣ v ∨ (17 : ℤ) ∣ (u - v) ∨ (17 : ℤ) ∣ (u + v) := by
  have hmod := allLucasSquaresMod17_of_allPositiveSquares C u v h
  rcases mod17_survivor_step_zero hmod with hu | hv | huv | hunv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 17).mp hu)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 17).mp hv))
  · refine Or.inr (Or.inr (Or.inl ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 17).mp
    push_cast
    exact sub_eq_zero.mpr huv
  · refine Or.inr (Or.inr (Or.inr ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 17).mp
    push_cast
    rw [hunv, neg_add_cancel]

/-- For any integer Lucas square of positive squares, `17` divides `u * v * (u - v) * (u + v)`. -/
theorem lucas_mod17_dvd_prod_steps (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (17 : ℤ) ∣ u * v * (u - v) * (u + v) := by
  have hmod := allLucasSquaresMod17_of_allPositiveSquares C u v h
  have h0 := mod17_survivor_prod_steps_eq_zero hmod
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u * v * (u - v) * (u + v)) 17).mp
  push_cast
  exact h0

/-- For any 3×3 magic square of distinct positive squares whose center is not divisible by `17`,
either `17 ∣ (S.a22 - S.a11)` or `17 ∣ (S.a20 - S.a11)`. -/
theorem magicSquare_mod17_dvd_step_of_not_dvd_center (S : Square3x3)
    (h : IsMagicSquareOfSquares S) (hC : ¬ (17 : ℤ) ∣ S.a11) :
    (17 : ℤ) ∣ (S.a22 - S.a11) ∨ (17 : ℤ) ∣ (S.a20 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hpos
  exact lucas_mod17_dvd_u_or_v_of_not_dvd_C S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos hC

end MagicSquared.Modular.Mod17
