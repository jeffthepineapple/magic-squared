import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 25

This file classifies all triples `(C, u, v) ∈ (ZMod 25)^3` such that all 9 entries of the
Lucas square `lucasSquare C u v` are squares in `ZMod 25`, and derives the exact divisibility
constraints in `ℤ` for integer Lucas squares and `IsMagicSquareOfSquares`.

## Main Results

1. **Exact `ZMod 25` classification** (`allLucasSquaresMod25_iff`):
   All 9 Lucas entries are squares in `ZMod 25` if and only if either:
   - `C = 0` and `(u = 0 ∧ IsSquare v) ∨ (v = 0 ∧ IsSquare u)`, or
   - `IsSquare C`, `C ≠ 0`, `5 * u = 0`, and `5 * v = 0` (i.e. `5 ∣ u` and `5 ∣ v`).

2. **Case `5 ∣ C`** (`lucas_mod25_of_five_dvd_C`):
   `25 ∣ C` and `(25 ∣ u ∨ 25 ∣ v)`.

3. **Case `¬ (5 ∣ C)`** (`lucas_mod25_of_not_five_dvd_C`,
   `lucas_625_dvd_four_steps_of_not_five_dvd_C`):
   `5 ∣ u` and `5 ∣ v`, hence `5 ∣ u + v`, `5 ∣ u - v`, `25 ∣ u * v`, and
   `625 ∣ u * v * (u + v) * (u - v)`.

4. **Unconditional divisibility** (`lucas_twentyfive_dvd_uv`,
   `lucas_twentyfive_dvd_four_steps_prod`):
   In all cases (whether `5 ∣ C` or `¬ (5 ∣ C)`), `25 ∣ u * v` and
   `25 ∣ u * v * (u + v) * (u - v)`.
-/

namespace MagicSquared.Modular.Mod25

/-- Fast boolean test for whether an element of `ZMod 25` is a square. -/
def isSqMod25 (x : ZMod 25) : Bool :=
  match x.val with
  | 0 | 1 | 4 | 6 | 9 | 11 | 14 | 16 | 19 | 21 | 24 => true
  | _ => false

/-- `isSqMod25` is equivalent to `IsSquare` in `ZMod 25`. -/
theorem isSqMod25_iff_isSquare (x : ZMod 25) : isSqMod25 x = true ↔ IsSquare x := by
  unfold IsSquare
  revert x
  decide

/-- A square in `ZMod 25` divisible by `5` must be `0`. -/
theorem isSquare_eq_zero_of_five_mul_eq_zero {x : ZMod 25} (hsq : IsSquare x) (h5 : 5 * x = 0) :
    x = 0 := by
  have h : ∀ y : ZMod 25, isSqMod25 y = true → 5 * y = 0 → y = 0 := by decide
  exact h x ((isSqMod25_iff_isSquare x).mpr hsq) h5

/-- Fast boolean test for all 9 Lucas entries being squares in `ZMod 25`. -/
def allLucasSq25 (C u v : ZMod 25) : Bool :=
  isSqMod25 (C - u) &&
  isSqMod25 (C + u + v) &&
  isSqMod25 (C - v) &&
  isSqMod25 (C + u - v) &&
  isSqMod25 C &&
  isSqMod25 (C - u + v) &&
  isSqMod25 (C + v) &&
  isSqMod25 (C - u - v) &&
  isSqMod25 (C + u)

/-- Predicate stating that all 9 Lucas entries are squares in `ZMod 25`. -/
def AllLucasSquaresMod25 (C u v : ZMod 25) : Prop :=
  IsSquare (C - u) ∧
  IsSquare (C + u + v) ∧
  IsSquare (C - v) ∧
  IsSquare (C + u - v) ∧
  IsSquare C ∧
  IsSquare (C - u + v) ∧
  IsSquare (C + v) ∧
  IsSquare (C - u - v) ∧
  IsSquare (C + u)

/-- Equivalence between the fast boolean predicate `allLucasSq25` and `AllLucasSquaresMod25`. -/
theorem allLucasSq25_iff (C u v : ZMod 25) :
    allLucasSq25 C u v = true ↔ AllLucasSquaresMod25 C u v := by
  unfold allLucasSq25 AllLucasSquaresMod25
  simp only [Bool.and_eq_true, isSqMod25_iff_isSquare]
  tauto

/-- Exhaustive `ZMod 25` check for the case `C = 0` (625 pairs `(u, v)`). -/
private theorem allLucasSq25_zero_bool :
    ∀ u v : ZMod 25,
      (allLucasSq25 0 u v == ((u == 0 && isSqMod25 v) || (v == 0 && isSqMod25 u))) = true := by
  decide

/-- Exhaustive `ZMod 25` check for the case `C = 1` (625 pairs `(u, v)`). -/
private theorem allLucasSq25_one_bool :
    ∀ u v : ZMod 25,
      (allLucasSq25 1 u v == ((5 * u == 0) && (5 * v == 0))) = true := by
  decide

/-- Every element of `ZMod 25` whose square is nonzero is invertible. -/
private theorem exists_inv_of_sq_ne_zero :
    ∀ r : ZMod 25, r * r ≠ 0 → ∃ s : ZMod 25, r * s = 1 := by
  decide

/-- Exact classification for `C = 0` in `ZMod 25`. -/
theorem allLucasSquaresMod25_zero_iff (u v : ZMod 25) :
    AllLucasSquaresMod25 0 u v ↔ (u = 0 ∧ IsSquare v) ∨ (v = 0 ∧ IsSquare u) := by
  rw [← allLucasSq25_iff]
  have h := allLucasSq25_zero_bool u v
  rw [beq_iff_eq] at h
  rw [h]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isSqMod25_iff_isSquare]

/-- Exact classification for `C = 1` in `ZMod 25`. -/
theorem allLucasSquaresMod25_one_iff (u v : ZMod 25) :
    AllLucasSquaresMod25 1 u v ↔ 5 * u = 0 ∧ 5 * v = 0 := by
  rw [← allLucasSq25_iff]
  have h := allLucasSq25_one_bool u v
  rw [beq_iff_eq] at h
  rw [h]
  simp only [Bool.and_eq_true, beq_iff_eq]

/-- Scaling by a unit square preserves `IsSquare` in `ZMod 25`. -/
private theorem isSquare_mul_unit_sq_iff {r s x : ZMod 25} (hrs : r * s = 1) :
    IsSquare (s * s * x) ↔ IsSquare x := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨r * t, ?_⟩
    calc
      x = (r * s) * (r * s) * x := by rw [hrs]; ring
      _ = r * r * (s * s * x) := by ring
      _ = r * r * (t * t) := by rw [ht]
      _ = (r * t) * (r * t) := by ring
  · rintro ⟨t, rfl⟩
    exact ⟨s * t, by ring⟩

/-- Scaling by a unit square preserves `5 * x = 0` in `ZMod 25`. -/
private theorem five_mul_unit_sq_eq_zero_iff {r s x : ZMod 25} (hrs : r * s = 1) :
    5 * (s * s * x) = 0 ↔ 5 * x = 0 := by
  constructor
  · intro h
    calc
      5 * x = (r * s) * (r * s) * (5 * x) := by rw [hrs]; ring
      _ = r * r * (5 * (s * s * x)) := by ring
      _ = r * r * 0 := by rw [h]
      _ = 0 := by ring
  · intro h
    calc
      5 * (s * s * x) = s * s * (5 * x) := by ring
      _ = s * s * 0 := by rw [h]
      _ = 0 := by ring

/-- Exact classification of all `(C, u, v) ∈ (ZMod 25)^3` whose 9 Lucas entries are squares
in `ZMod 25`. -/
theorem allLucasSquaresMod25_iff (C u v : ZMod 25) :
    AllLucasSquaresMod25 C u v ↔
      (C = 0 ∧ ((u = 0 ∧ IsSquare v) ∨ (v = 0 ∧ IsSquare u))) ∨
      (IsSquare C ∧ C ≠ 0 ∧ 5 * u = 0 ∧ 5 * v = 0) := by
  by_cases hC0 : C = 0
  · subst hC0
    simp only [true_and, ne_eq, not_true_eq_false, false_and, and_false, or_false]
    exact allLucasSquaresMod25_zero_iff u v
  · simp only [hC0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    by_cases hsqC : IsSquare C
    · simp only [hsqC, true_and]
      rcases hsqC with ⟨r, rfl⟩
      rcases exists_inv_of_sq_ne_zero r hC0 with ⟨s, hrs⟩
      have hC1 : s * s * (r * r) = 1 := by
        calc
          s * s * (r * r) = (r * s) * (r * s) := by ring
          _ = 1 * 1 := by rw [hrs]
          _ = 1 := by ring
      have hscale :
          AllLucasSquaresMod25 (r * r) u v ↔
            AllLucasSquaresMod25 1 (s * s * u) (s * s * v) := by
        unfold AllLucasSquaresMod25
        have e1 : 1 - s * s * u = s * s * (r * r - u) := by rw [← hC1]; ring
        have e2 : 1 + s * s * u + s * s * v = s * s * (r * r + u + v) := by rw [← hC1]; ring
        have e3 : 1 - s * s * v = s * s * (r * r - v) := by rw [← hC1]; ring
        have e4 : 1 + s * s * u - s * s * v = s * s * (r * r + u - v) := by rw [← hC1]; ring
        have e5 : (1 : ZMod 25) = s * s * (r * r) := hC1.symm
        have e6 : 1 - s * s * u + s * s * v = s * s * (r * r - u + v) := by rw [← hC1]; ring
        have e7 : 1 + s * s * v = s * s * (r * r + v) := by rw [← hC1]; ring
        have e8 : 1 - s * s * u - s * s * v = s * s * (r * r - u - v) := by rw [← hC1]; ring
        have e9 : 1 + s * s * u = s * s * (r * r + u) := by rw [← hC1]; ring
        rw [e2, e4, e6, e8, e1, e3, e7, e9, e5]
        simp only [isSquare_mul_unit_sq_iff hrs]
      rw [hscale, allLucasSquaresMod25_one_iff,
        five_mul_unit_sq_eq_zero_iff hrs, five_mul_unit_sq_eq_zero_iff hrs]
    · simp only [hsqC, false_and, iff_false]
      intro h
      exact hsqC h.2.2.2.2.1

/-- In `ZMod 25`, if `5 * C = 0` and all 9 Lucas entries are squares, then `C = 0` and either
`u = 0` (with `v` a square) or `v = 0` (with `u` a square). -/
theorem mod25_case_five_dvd_C (C u v : ZMod 25)
    (h : AllLucasSquaresMod25 C u v) (hC : 5 * C = 0) :
    C = 0 ∧ ((u = 0 ∧ IsSquare v) ∨ (v = 0 ∧ IsSquare u)) := by
  rcases (allLucasSquaresMod25_iff C u v).mp h with h1 | ⟨hsqC, hne, _, _⟩
  · exact h1
  · exact absurd (isSquare_eq_zero_of_five_mul_eq_zero hsqC hC) hne

/-- In `ZMod 25`, if `5 * C ≠ 0` and all 9 Lucas entries are squares, then `C` is a nonzero square
and `5 * u = 0 ∧ 5 * v = 0` (i.e. `5 ∣ u` and `5 ∣ v`). -/
theorem mod25_case_not_five_dvd_C (C u v : ZMod 25)
    (h : AllLucasSquaresMod25 C u v) (hC : 5 * C ≠ 0) :
    IsSquare C ∧ C ≠ 0 ∧ 5 * u = 0 ∧ 5 * v = 0 := by
  rcases (allLucasSquaresMod25_iff C u v).mp h with ⟨rfl, _⟩ | h2
  · simp at hC
  · exact h2

/-- Unconditionally in `ZMod 25`, if all 9 Lucas entries are squares then `u * v = 0`. -/
theorem mod25_uv_eq_zero (C u v : ZMod 25) (h : AllLucasSquaresMod25 C u v) :
    u * v = 0 := by
  have hmul : ∀ x y : ZMod 25, 5 * x = 0 → 5 * y = 0 → x * y = 0 := by decide
  rcases (allLucasSquaresMod25_iff C u v).mp h with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, hu, hv⟩
  · simp
  · simp
  · exact hmul u v hu hv

/-- Unconditionally in `ZMod 25`, if all 9 Lucas entries are squares then
`u * v * (u + v) * (u - v) = 0`. -/
theorem mod25_four_steps_prod_eq_zero (C u v : ZMod 25) (h : AllLucasSquaresMod25 C u v) :
    u * v * (u + v) * (u - v) = 0 := by
  rw [mod25_uv_eq_zero C u v h]
  ring

/-! ### Bridges between `ℤ` and `ZMod 25` -/

/-- An integer perfect square casts to a square in `ZMod 25`. -/
theorem isSquare_zmod25_of_isSquareInt {n : ℤ} (h : IsSquareInt n) : IsSquare (n : ZMod 25) := by
  rcases h with ⟨r, rfl⟩
  refine ⟨(r : ZMod 25), ?_⟩
  push_cast
  ring

/-- Casting an integer to `ZMod 25` gives `0` iff `25 ∣ n`. -/
theorem intCast_zmod25_eq_zero_iff (n : ℤ) : (n : ZMod 25) = 0 ↔ (25 : ℤ) ∣ n := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd n 25)

/-- Multiplying `(n : ZMod 25)` by `5` gives `0` iff `5 ∣ n`. -/
theorem five_mul_intCast_zmod25_eq_zero_iff (n : ℤ) :
    (5 : ZMod 25) * (n : ZMod 25) = 0 ↔ (5 : ℤ) ∣ n := by
  have hcast : (5 : ZMod 25) * (n : ZMod 25) = ((5 * n : ℤ) : ZMod 25) := by push_cast; rfl
  rw [hcast, intCast_zmod25_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- If all 9 entries of `lucasSquare C u v` are integer squares, then `(C, u, v)` satisfies
`AllLucasSquaresMod25` in `ZMod 25`. -/
theorem allLucasSquaresMod25_of_allSquaresInt {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    AllLucasSquaresMod25 (C : ZMod 25) (u : ZMod 25) (v : ZMod 25) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, IsSquare (x : ZMod 25) :=
    fun x hx => isSquare_zmod25_of_isSquareInt (h x hx)
  unfold AllLucasSquaresMod25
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
`AllLucasSquaresMod25`. -/
theorem allLucasSquaresMod25_of_allPositiveSquares {C u v : ℤ}
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod25 (C : ZMod 25) (u : ZMod 25) (v : ZMod 25) :=
  allLucasSquaresMod25_of_allSquaresInt (fun x hx => (h x hx).2)

/-! ### Integer Divisibility Constraints for Lucas Squares -/

/-- **Case `5 ∣ C`**: If all 9 entries of `lucasSquare C u v` are integer squares and `5 ∣ C`,
then `25 ∣ C` and either `25 ∣ u` (with `v` a square mod 25) or `25 ∣ v` (with `u` a square mod 25). -/
theorem lucas_mod25_of_five_dvd_C {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) (hC : (5 : ℤ) ∣ C) :
    (25 : ℤ) ∣ C ∧
      (((25 : ℤ) ∣ u ∧ IsSquare (v : ZMod 25)) ∨ ((25 : ℤ) ∣ v ∧ IsSquare (u : ZMod 25))) := by
  have hmod := allLucasSquaresMod25_of_allSquaresInt h
  have hC' : (5 : ZMod 25) * (C : ZMod 25) = 0 :=
    (five_mul_intCast_zmod25_eq_zero_iff C).mpr hC
  rcases mod25_case_five_dvd_C (C : ZMod 25) (u : ZMod 25) (v : ZMod 25) hmod hC' with
    ⟨hC0, ⟨hu0, hvsq⟩ | ⟨hv0, husq⟩⟩
  · exact ⟨(intCast_zmod25_eq_zero_iff C).mp hC0, Or.inl ⟨(intCast_zmod25_eq_zero_iff u).mp hu0, hvsq⟩⟩
  · exact ⟨(intCast_zmod25_eq_zero_iff C).mp hC0, Or.inr ⟨(intCast_zmod25_eq_zero_iff v).mp hv0, husq⟩⟩

/-- **Case `¬ (5 ∣ C)`**: If all 9 entries of `lucasSquare C u v` are integer squares and `¬ (5 ∣ C)`,
then `5 ∣ u`, `5 ∣ v`, `5 ∣ u + v`, and `5 ∣ u - v`. -/
theorem lucas_mod25_of_not_five_dvd_C {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) (hC : ¬ (5 : ℤ) ∣ C) :
    (5 : ℤ) ∣ u ∧ (5 : ℤ) ∣ v ∧ (5 : ℤ) ∣ (u + v) ∧ (5 : ℤ) ∣ (u - v) := by
  have hmod := allLucasSquaresMod25_of_allSquaresInt h
  have hC' : (5 : ZMod 25) * (C : ZMod 25) ≠ 0 := by
    intro h0
    exact hC ((five_mul_intCast_zmod25_eq_zero_iff C).mp h0)
  rcases mod25_case_not_five_dvd_C (C : ZMod 25) (u : ZMod 25) (v : ZMod 25) hmod hC' with
    ⟨_, _, hu0, hv0⟩
  have hu : (5 : ℤ) ∣ u := (five_mul_intCast_zmod25_eq_zero_iff u).mp hu0
  have hv : (5 : ℤ) ∣ v := (five_mul_intCast_zmod25_eq_zero_iff v).mp hv0
  exact ⟨hu, hv, dvd_add hu hv, dvd_sub hu hv⟩

/-- When `¬ (5 ∣ C)`, all four Lucas steps are divisible by `5`, so their product is divisible by
`625 = 5^4`. -/
theorem lucas_625_dvd_four_steps_of_not_five_dvd_C {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) (hC : ¬ (5 : ℤ) ∣ C) :
    (625 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases lucas_mod25_of_not_five_dvd_C h hC with ⟨⟨a, rfl⟩, ⟨b, rfl⟩, _, _⟩
  exact ⟨a * b * (a + b) * (a - b), by ring⟩

/-- Exact mod-25 dichotomy for integer Lucas squares of squares: either `25 ∣ C` and one of
`u, v` is divisible by `25`, or `¬ (5 ∣ C)` and both `u, v` are divisible by `5`. -/
theorem lucas_mod25_dichotomy {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    ((25 : ℤ) ∣ C ∧ ((25 : ℤ) ∣ u ∨ (25 : ℤ) ∣ v)) ∨
      (¬ (5 : ℤ) ∣ C ∧ (5 : ℤ) ∣ u ∧ (5 : ℤ) ∣ v) := by
  by_cases hC : (5 : ℤ) ∣ C
  · rcases lucas_mod25_of_five_dvd_C h hC with ⟨h25C, ⟨h25u, _⟩ | ⟨h25v, _⟩⟩
    · exact Or.inl ⟨h25C, Or.inl h25u⟩
    · exact Or.inl ⟨h25C, Or.inr h25v⟩
  · rcases lucas_mod25_of_not_five_dvd_C h hC with ⟨hu, hv, _, _⟩
    exact Or.inr ⟨hC, hu, hv⟩

/-- Unconditionally, if all 9 entries of `lucasSquare C u v` are integer squares, then
`25 ∣ u * v`. -/
theorem lucas_twentyfive_dvd_uv {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (25 : ℤ) ∣ u * v := by
  have hmod := mod25_uv_eq_zero (C : ZMod 25) (u : ZMod 25) (v : ZMod 25)
    (allLucasSquaresMod25_of_allSquaresInt h)
  rw [← intCast_zmod25_eq_zero_iff]
  push_cast
  exact hmod

/-- Unconditionally, if all 9 entries of `lucasSquare C u v` are integer squares, then
`25 ∣ u * v * (u + v) * (u - v)`. -/
theorem lucas_twentyfive_dvd_four_steps_prod {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (25 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hmod := mod25_four_steps_prod_eq_zero (C : ZMod 25) (u : ZMod 25) (v : ZMod 25)
    (allLucasSquaresMod25_of_allSquaresInt h)
  rw [← intCast_zmod25_eq_zero_iff]
  push_cast
  exact hmod

/-- If `5 ∣ C`, `5 ∣ u`, and `5 ∣ v` in a Lucas square of integer squares, then `25` divides
`C`, `u`, `v`, and all 9 entries of the square (enabling descent by `25`). -/
theorem lucas_twentyfive_dvd_all_of_five_dvd {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x)
    (hC : (5 : ℤ) ∣ C) (hu : (5 : ℤ) ∣ u) (hv : (5 : ℤ) ∣ v) :
    (25 : ℤ) ∣ C ∧ (25 : ℤ) ∣ u ∧ (25 : ℤ) ∣ v := by
  have hu' : (5 : ZMod 25) * (u : ZMod 25) = 0 := (five_mul_intCast_zmod25_eq_zero_iff u).mpr hu
  have hv' : (5 : ZMod 25) * (v : ZMod 25) = 0 := (five_mul_intCast_zmod25_eq_zero_iff v).mpr hv
  rcases lucas_mod25_of_five_dvd_C h hC with ⟨h25C, ⟨h25u, hvsq⟩ | ⟨h25v, husq⟩⟩
  · exact ⟨h25C, h25u,
      (intCast_zmod25_eq_zero_iff v).mp (isSquare_eq_zero_of_five_mul_eq_zero hvsq hv')⟩
  · exact ⟨h25C,
      (intCast_zmod25_eq_zero_iff u).mp (isSquare_eq_zero_of_five_mul_eq_zero husq hu'), h25v⟩

/-! ### Corollaries for `IsMagicSquareOfSquares` -/

/-- For any 3×3 magic square of squares `S`, `25 ∣ (S.a22 - S.a11) * (S.a20 - S.a11)`. -/
theorem magicSquare_twentyfive_dvd_uv {S : Square3x3} (h : IsMagicSquareOfSquares S) :
    (25 : ℤ) ∣ (S.a22 - S.a11) * (S.a20 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  apply lucas_twentyfive_dvd_uv (C := S.a11)
  intro x hx
  rw [← hS] at hx
  exact (hpos x hx).2

/-- Mod-25 dichotomy directly on `IsMagicSquareOfSquares S` with Lucas parameters
`C = S.a11`, `u = S.a22 - S.a11`, `v = S.a20 - S.a11`. -/
theorem magicSquare_mod25_dichotomy {S : Square3x3} (h : IsMagicSquareOfSquares S) :
    ((25 : ℤ) ∣ S.a11 ∧ ((25 : ℤ) ∣ (S.a22 - S.a11) ∨ (25 : ℤ) ∣ (S.a20 - S.a11))) ∨
      (¬ (5 : ℤ) ∣ S.a11 ∧ (5 : ℤ) ∣ (S.a22 - S.a11) ∧ (5 : ℤ) ∣ (S.a20 - S.a11)) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  apply lucas_mod25_dichotomy
  intro x hx
  rw [← hS] at hx
  exact (hpos x hx).2

end MagicSquared.Modular.Mod25
