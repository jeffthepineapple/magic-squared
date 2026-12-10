import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis Modulo 23 for 3×3 Magic Squares of Squares

This file establishes the exact survivor law in `(ZMod 23)³` for Lucas triples `(C, u, v)` whose
9 entries are all quadratic residues (squares) modulo 23:

- Every survivor `(C, u, v)` satisfies `Mod23SurvivorLaw C u v`: `C` is a square in `ZMod 23`, and
  either `u = 0` with `v ∈ {0, ±C, ±8C, ±11C}`, or `v = 0` with `u ∈ {0, ±C, ±8C, ±11C}`, or
  `u, v ∈ {±11C}` (where `±11 ≡ ∓1/2 (mod 23)`).
- In particular, there are **no** non-degenerate survivors modulo 23: every survivor satisfies
  `u = 0 ∨ v = 0 ∨ u = v ∨ u = -v`, i.e. `u * v * (u + v) * (u - v) = 0` in `ZMod 23`.
- When `C = 0` in `ZMod 23`, the unique survivor is `(0, 0, 0)`.
- Lifting back to `ℤ`, for any 3×3 magic square of squares `lucasSquare C u v`:
  1. `23` divides at least one of the four Lucas steps `u`, `v`, `u + v`, `u - v`.
  2. If `23 ∣ C`, then `23 ∣ u` and `23 ∣ v`.
-/

namespace MagicSquared.Modular.Mod23

/-- Fast decidable lookup for squares (quadratic residues including 0) in `ZMod 23`. -/
def isSq23 (x : ZMod 23) : Bool :=
  match x.val with
  | 0 | 1 | 2 | 3 | 4 | 6 | 8 | 9 | 12 | 13 | 16 | 18 => true
  | _ => false

/-- `IsSquare x` in `ZMod 23` is equivalent to the fast boolean lookup `isSq23 x = true`. -/
theorem isSquare_zmod23_iff (x : ZMod 23) : IsSquare x ↔ isSq23 x = true := by
  unfold IsSquare
  revert x
  decide

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 23`. -/
def AllLucasSquaresMod23 (C u v : ZMod 23) : Prop :=
  IsSquare (C - u) ∧
  IsSquare (C + u + v) ∧
  IsSquare (C - v) ∧
  IsSquare (C + u - v) ∧
  IsSquare C ∧
  IsSquare (C - u + v) ∧
  IsSquare (C + v) ∧
  IsSquare (C - u - v) ∧
  IsSquare (C + u)

/-- Fast boolean version of `AllLucasSquaresMod23` for `decide`. -/
private def allLucasSq23Bool (C u v : ZMod 23) : Bool :=
  isSq23 (C - u) &&
  isSq23 (C + u + v) &&
  isSq23 (C - v) &&
  isSq23 (C + u - v) &&
  isSq23 C &&
  isSq23 (C - u + v) &&
  isSq23 (C + v) &&
  isSq23 (C - u - v) &&
  isSq23 (C + u)

private theorem allLucasSquaresMod23_iff_bool (C u v : ZMod 23) :
    AllLucasSquaresMod23 C u v ↔ allLucasSq23Bool C u v = true := by
  unfold AllLucasSquaresMod23 allLucasSq23Bool
  simp only [isSquare_zmod23_iff, Bool.and_eq_true]
  tauto

/-- The exact mod-23 survivor law for Lucas triples `(C, u, v) ∈ (ZMod 23)³`.
When `C = 0`, this collapses to `u = 0 ∧ v = 0`.
When `C ≠ 0` is a nonzero square (11 values), there are exactly 17 surviving `(u, v)` pairs,
giving `1 + 11 × 17 = 188` survivors in total. -/
def Mod23SurvivorLaw (C u v : ZMod 23) : Prop :=
  IsSquare C ∧
    ((u = 0 ∧ (v = 0 ∨ v = C ∨ v = -C ∨ v = 8 * C ∨ v = -8 * C ∨ v = 11 * C ∨ v = -11 * C)) ∨
     (v = 0 ∧ (u = 0 ∨ u = C ∨ u = -C ∨ u = 8 * C ∨ u = -8 * C ∨ u = 11 * C ∨ u = -11 * C)) ∨
     ((u = 11 * C ∨ u = -11 * C) ∧ (v = 11 * C ∨ v = -11 * C)))

/-- For `C = 0`, the unique mod-23 survivor is `(0, 0, 0)`. -/
theorem allLucasSquaresMod23_zero_iff (u v : ZMod 23) :
    AllLucasSquaresMod23 0 u v ↔ u = 0 ∧ v = 0 := by
  rw [allLucasSquaresMod23_iff_bool]
  revert u v
  decide

private theorem allLucasSq23Bool_one_iff (u v : ZMod 23) :
    allLucasSq23Bool 1 u v = true ↔
      ((u = 0 ∧ (v = 0 ∨ v = 1 ∨ v = -1 ∨ v = 8 ∨ v = -8 ∨ v = 11 ∨ v = -11)) ∨
       (v = 0 ∧ (u = 0 ∨ u = 1 ∨ u = -1 ∨ u = 8 ∨ u = -8 ∨ u = 11 ∨ u = -11)) ∨
       ((u = 11 ∨ u = -11) ∧ (v = 11 ∨ v = -11))) := by
  revert u v
  decide

/-- For `C = 1`, the 17 normalized survivors match `Mod23SurvivorLaw 1 u v`. -/
theorem allLucasSquaresMod23_one_iff (u v : ZMod 23) :
    AllLucasSquaresMod23 1 u v ↔ Mod23SurvivorLaw 1 u v := by
  rw [allLucasSquaresMod23_iff_bool, allLucasSq23Bool_one_iff]
  unfold Mod23SurvivorLaw
  have h1 : IsSquare (1 : ZMod 23) := ⟨1, by decide⟩
  simp only [h1, true_and, mul_one]

private theorem zmod23_nonzero_sq_exists_sq_inv (C : ZMod 23) :
    C ≠ 0 → isSq23 C = true → ∃ d : ZMod 23, d * C = 1 ∧ d ≠ 0 ∧ isSq23 d = true := by
  revert C
  decide

private theorem zmod23_isSq23_mul_iff (d x : ZMod 23) :
    d ≠ 0 → isSq23 d = true → (isSq23 (d * x) = true ↔ isSq23 x = true) := by
  revert d x
  decide

private theorem allLucasSquaresMod23_mul_iff (C u v d : ZMod 23)
    (hd0 : d ≠ 0) (hdsq : IsSquare d) :
    AllLucasSquaresMod23 (d * C) (d * u) (d * v) ↔ AllLucasSquaresMod23 C u v := by
  have hd_bool : isSq23 d = true := (isSquare_zmod23_iff d).mp hdsq
  have hmul : ∀ x : ZMod 23, IsSquare (d * x) ↔ IsSquare x := fun x => by
    rw [isSquare_zmod23_iff, isSquare_zmod23_iff]
    exact zmod23_isSq23_mul_iff d x hd0 hd_bool
  unfold AllLucasSquaresMod23
  have e1 : d * C - d * u = d * (C - u) := by ring
  have e2 : d * C + d * u + d * v = d * (C + u + v) := by ring
  have e3 : d * C - d * v = d * (C - v) := by ring
  have e4 : d * C + d * u - d * v = d * (C + u - v) := by ring
  have e6 : d * C - d * u + d * v = d * (C - u + v) := by ring
  have e7 : d * C + d * v = d * (C + v) := by ring
  have e8 : d * C - d * u - d * v = d * (C - u - v) := by ring
  have e9 : d * C + d * u = d * (C + u) := by ring
  rw [e2, e4, e6, e8, e1, e3, e7, e9]
  simp only [hmul]

private theorem mod23SurvivorLaw_scale (C u v d : ZMod 23)
    (hdC : d * C = 1) (hCsq : IsSquare C) :
    Mod23SurvivorLaw 1 (d * u) (d * v) ↔ Mod23SurvivorLaw C u v := by
  have hC1 : C * d = 1 := by rw [mul_comm]; exact hdC
  have hcancel : ∀ x k : ZMod 23, d * x = k ↔ x = k * C := fun x k => by
    constructor
    · intro h
      calc x = 1 * x := (one_mul x).symm
        _ = (C * d) * x := by rw [hC1]
        _ = C * (d * x) := by ring
        _ = C * k := by rw [h]
        _ = k * C := by ring
    · intro h
      rw [h]
      calc d * (k * C) = k * (d * C) := by ring
        _ = k * 1 := by rw [hdC]
        _ = k := mul_one k
  have h1sq : IsSquare (1 : ZMod 23) := ⟨1, by decide⟩
  unfold Mod23SurvivorLaw
  simp only [h1sq, hCsq, true_and, mul_one, hcancel, zero_mul, one_mul, neg_mul]

/-- **Exact Mod-23 Survivor Law**: a Lucas triple `(C, u, v) ∈ (ZMod 23)³` has all 9 entries
squares in `ZMod 23` if and only if `Mod23SurvivorLaw C u v` holds. -/
theorem allLucasSquaresMod23_iff (C u v : ZMod 23) :
    AllLucasSquaresMod23 C u v ↔ Mod23SurvivorLaw C u v := by
  by_cases hC0 : C = 0
  · subst hC0
    rw [allLucasSquaresMod23_zero_iff]
    unfold Mod23SurvivorLaw
    have h0sq : IsSquare (0 : ZMod 23) := ⟨0, by decide⟩
    simp [h0sq]
    tauto
  · constructor
    · intro h
      have hCsq : IsSquare C := h.2.2.2.2.1
      obtain ⟨d, hdC, hd0, hd_bool⟩ :=
        zmod23_nonzero_sq_exists_sq_inv C hC0 ((isSquare_zmod23_iff C).mp hCsq)
      have hdsq : IsSquare d := (isSquare_zmod23_iff d).mpr hd_bool
      have h1 : AllLucasSquaresMod23 1 (d * u) (d * v) := by
        rw [← hdC]
        exact (allLucasSquaresMod23_mul_iff C u v d hd0 hdsq).mpr h
      exact (mod23SurvivorLaw_scale C u v d hdC hCsq).mp
        ((allLucasSquaresMod23_one_iff (d * u) (d * v)).mp h1)
    · intro h
      have hCsq : IsSquare C := h.1
      obtain ⟨d, hdC, hd0, hd_bool⟩ :=
        zmod23_nonzero_sq_exists_sq_inv C hC0 ((isSquare_zmod23_iff C).mp hCsq)
      have hdsq : IsSquare d := (isSquare_zmod23_iff d).mpr hd_bool
      have h1 : Mod23SurvivorLaw 1 (d * u) (d * v) :=
        (mod23SurvivorLaw_scale C u v d hdC hCsq).mpr h
      have h1' : AllLucasSquaresMod23 1 (d * u) (d * v) :=
        (allLucasSquaresMod23_one_iff (d * u) (d * v)).mpr h1
      rw [← hdC] at h1'
      exact (allLucasSquaresMod23_mul_iff C u v d hd0 hdsq).mp h1'

/-- Every mod-23 survivor is degenerate: at least one of `u`, `v`, `u - v`, `u + v` vanishes. -/
theorem mod23_step_vanishes (C u v : ZMod 23) (h : AllLucasSquaresMod23 C u v) :
    u = 0 ∨ v = 0 ∨ u = v ∨ u = -v := by
  have hs := (allLucasSquaresMod23_iff C u v).mp h
  rcases hs.2 with ⟨hu, _⟩ | ⟨hv, _⟩ | ⟨hu, hv⟩
  · exact Or.inl hu
  · exact Or.inr (Or.inl hv)
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- Equivalent polynomial form: `u * v * (u + v) * (u - v) = 0` in `ZMod 23` for every survivor. -/
theorem mod23_step_product_zero (C u v : ZMod 23) (h : AllLucasSquaresMod23 C u v) :
    u * v * (u + v) * (u - v) = 0 := by
  rcases mod23_step_vanishes C u v h with rfl | rfl | rfl | rfl <;> ring

/-- There are no non-degenerate survivors in `(ZMod 23)³`. -/
theorem mod23_no_distinct_survivors (C u v : ZMod 23) (h : AllLucasSquaresMod23 C u v) :
    ¬(u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v) := by
  rintro ⟨hu, hv, huv, hunv⟩
  rcases mod23_step_vanishes C u v h with h1 | h2 | h3 | h4
  · exact hu h1
  · exact hv h2
  · exact huv h3
  · exact hunv h4

/-! ### Lifting to Integer 3×3 Magic Squares of Squares -/

private theorem isSquare_intCast_zmod23 {n : ℤ} (hn : IsPosSquare n) :
    IsSquare (n : ZMod 23) := by
  rcases hn.2 with ⟨r, rfl⟩
  refine ⟨(r : ZMod 23), ?_⟩
  push_cast
  ring

/-- Reducing a positive-square Lucas square modulo 23 yields a `ZMod 23` survivor. -/
theorem allLucasSquaresMod23_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod23 (C : ZMod 23) (u : ZMod 23) (v : ZMod 23) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, IsSquare (x : ZMod 23) :=
    fun x hx => isSquare_intCast_zmod23 (h x hx)
  unfold AllLucasSquaresMod23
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

/-- Every 3×3 magic square of squares in Lucas form satisfies the exact mod-23 survivor law. -/
theorem magicSquare_mod23_survivor_law (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    Mod23SurvivorLaw (C : ZMod 23) (u : ZMod 23) (v : ZMod 23) :=
  (allLucasSquaresMod23_iff _ _ _).mp (allLucasSquaresMod23_of_allPositiveSquares C u v h.2.2)

/-- In any 3×3 magic square of squares `lucasSquare C u v`, `23` divides at least one of the four
Lucas steps `u`, `v`, `u + v`, `u - v`. -/
theorem magicSquare_mod23_step_dvd (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (23 : ℤ) ∣ u ∨ (23 : ℤ) ∣ v ∨ (23 : ℤ) ∣ (u + v) ∨ (23 : ℤ) ∣ (u - v) := by
  have hmod := allLucasSquaresMod23_of_allPositiveSquares C u v h.2.2
  rcases mod23_step_vanishes _ _ _ hmod with hu | hv | huv | hunv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 23).mp hu)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 23).mp hv))
  · refine Or.inr (Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 23).mp ?_)))
    push_cast
    exact sub_eq_zero.mpr huv
  · refine Or.inr (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 23).mp ?_)))
    push_cast
    rw [hunv]
    ring

/-- If `23` divides the center `C` of a 3×3 magic square of squares `lucasSquare C u v`, then
`23` divides both `u` and `v`. -/
theorem magicSquare_mod23_center_dvd (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hC : (23 : ℤ) ∣ C) :
    (23 : ℤ) ∣ u ∧ (23 : ℤ) ∣ v := by
  have hmod := allLucasSquaresMod23_of_allPositiveSquares C u v h.2.2
  have hC0 : (C : ZMod 23) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd C 23).mpr hC
  rw [hC0] at hmod
  have ⟨hu, hv⟩ := (allLucasSquaresMod23_zero_iff (u : ZMod 23) (v : ZMod 23)).mp hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 23).mp hu,
         (ZMod.intCast_zmod_eq_zero_iff_dvd v 23).mp hv⟩

/-- Coordinate-free form: for any 3×3 magic square of squares `S`, `23` divides at least one of
the four step differences from the center `S.a11`. -/
theorem magicSquare_mod23_exists_step_dvd (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (23 : ℤ) ∣ (S.a22 - S.a11) ∨
    (23 : ℤ) ∣ (S.a20 - S.a11) ∨
    (23 : ℤ) ∣ (S.a01 - S.a11) ∨
    (23 : ℤ) ∣ (S.a10 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  have hL : IsMagicSquareOfSquares (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := by
    rw [← hS]
    exact ⟨⟨M, hM⟩, hdist, hpos⟩
  have hstep := magicSquare_mod23_step_dvd S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hL
  have ha01 : (S.a22 - S.a11) + (S.a20 - S.a11) = S.a01 - S.a11 := by
    have := congrArg Square3x3.a01 hS
    dsimp [lucasSquare] at this
    linarith
  have ha10 : (S.a22 - S.a11) - (S.a20 - S.a11) = S.a10 - S.a11 := by
    have := congrArg Square3x3.a10 hS
    dsimp [lucasSquare] at this
    linarith
  rw [ha01, ha10] at hstep
  exact hstep

end MagicSquared.Modular.Mod23
