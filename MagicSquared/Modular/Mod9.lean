import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis Modulo 9 for 3×3 Magic Squares of Squares

This file analyzes the Lucas parametrization `lucasSquare C u v` over `ZMod 9`, where the
quadratic residues are `{0, 1, 4, 7}`, and lifts the resulting congruence and non-divisibility
constraints to `ℤ` and `IsMagicSquareOfSquares`.

## Main Results

Exhaustive verification over `(ZMod 9)^3` (729 tuples) shows that **exactly 28 tuples** have
all 9 Lucas entries equal to squares in `ZMod 9`:
- 1 tuple with `C = 0`: `(0, 0, 0)`.
- 27 tuples with `C ≠ 0`: every `C ∈ {1, 4, 7}` paired with every `(u, v) ∈ {0, 3, 6} × {0, 3, 6}`.

In particular:
1. **Non-vanishing mod 9 (`lucasAllSquaresMod9_none_zero`)**:
   If `C ≠ 0` in `ZMod 9` and all 9 Lucas entries are squares in `ZMod 9`, then none of the 9
   entries is `0` in `ZMod 9` (in fact every entry lies in `{1, 4, 7}`).
2. **Exact `(u, v)` constraint mod 9 (`lucasAllSquaresMod9_uv_iff_of_center_ne_zero`)**:
   For `C ∈ {1, 4, 7}`, all 9 entries are squares in `ZMod 9` if and only if
   `u ∈ {0, 3, 6}` and `v ∈ {0, 3, 6}` (equivalently `(3 : ZMod 9) ∣ u ∧ (3 : ZMod 9) ∣ v`).
   Neither `u` nor `v` is individually forced to be `0` mod 9 when `C ≠ 0`, since all 9 pairs
   in `{0, 3, 6}²` occur; however, at least one of the four steps `u, v, u + v, u - v` must
   vanish in `ZMod 9` (`lucasAllSquaresMod9_one_step_zero`), and `u * v = 0` in `ZMod 9`.
3. **Center divisible by 3 (`lucasAllSquaresMod9_center_zero`)**:
   If `C = 0` in `ZMod 9`, then `u = 0` and `v = 0` in `ZMod 9`.
4. **Integer lifts**:
   For any Lucas square of positive squares (and hence any `IsMagicSquareOfSquares S`):
   - `(3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v`,
   - `(9 : ℤ) ∣ u ∨ (9 : ℤ) ∣ v ∨ (9 : ℤ) ∣ (u + v) ∨ (9 : ℤ) ∣ (u - v)`,
   - `(243 : ℤ) ∣ u * v * (u + v) * (u - v)`,
   - if `¬ ((3 : ℤ) ∣ C)`, then none of the 9 entries is divisible by `3`
     (`not_three_dvd_entries_of_not_three_dvd_center`, `not_three_dvd_entries_of_magic`).
-/

namespace MagicSquared.Modular.Mod9

/-- An element `x : ZMod 9` is a quadratic residue (including `0`) in `ZMod 9`. -/
def IsSquareMod9 (x : ZMod 9) : Prop :=
  ∃ r : ZMod 9, x = r ^ 2

instance instDecidableIsSquareMod9 (x : ZMod 9) : Decidable (IsSquareMod9 x) :=
  inferInstanceAs (Decidable (∃ r : ZMod 9, x = r ^ 2))

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 9`. -/
def LucasAllSquaresMod9 (C u v : ZMod 9) : Prop :=
  IsSquareMod9 (C - u) ∧
  IsSquareMod9 (C + u + v) ∧
  IsSquareMod9 (C - v) ∧
  IsSquareMod9 (C + u - v) ∧
  IsSquareMod9 C ∧
  IsSquareMod9 (C - u + v) ∧
  IsSquareMod9 (C + v) ∧
  IsSquareMod9 (C - u - v) ∧
  IsSquareMod9 (C + u)

instance instDecidableLucasAllSquaresMod9 (C u v : ZMod 9) :
    Decidable (LucasAllSquaresMod9 C u v) :=
  inferInstanceAs (Decidable (
    IsSquareMod9 (C - u) ∧
    IsSquareMod9 (C + u + v) ∧
    IsSquareMod9 (C - v) ∧
    IsSquareMod9 (C + u - v) ∧
    IsSquareMod9 C ∧
    IsSquareMod9 (C - u + v) ∧
    IsSquareMod9 (C + v) ∧
    IsSquareMod9 (C - u - v) ∧
    IsSquareMod9 (C + u)))

/-- The squares in `ZMod 9` are precisely `{0, 1, 4, 7}`. -/
theorem isSquareMod9_iff (x : ZMod 9) :
    IsSquareMod9 x ↔ x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 7 := by
  revert x
  decide

/-- Divisibility by `3` in `ZMod 9` is equivalent to membership in `{0, 3, 6}`. -/
theorem three_dvd_zmod9_iff (x : ZMod 9) :
    (3 : ZMod 9) ∣ x ↔ x = 0 ∨ x = 3 ∨ x = 6 := by
  change (∃ k : ZMod 9, x = 3 * k) ↔ x = 0 ∨ x = 3 ∨ x = 6
  revert x
  decide

/-- Complete characterization of `(C, u, v) ∈ (ZMod 9)^3` for which all 9 Lucas entries
are squares in `ZMod 9`: either `(C, u, v) = (0, 0, 0)`, or `C ∈ {1, 4, 7}` and
`u, v ∈ {0, 3, 6}`. -/
theorem lucasAllSquaresMod9_iff (C u v : ZMod 9) :
    LucasAllSquaresMod9 C u v ↔
      (C = 0 ∧ u = 0 ∧ v = 0) ∨
      ((C = 1 ∨ C = 4 ∨ C = 7) ∧
        (u = 0 ∨ u = 3 ∨ u = 6) ∧
        (v = 0 ∨ v = 3 ∨ v = 6)) := by
  revert C u v
  decide

/-- Exact constraint on `(u, v)` in `ZMod 9` when `C` is a nonzero square (`C ∈ {1, 4, 7}`):
all 9 Lucas entries are squares in `ZMod 9` if and only if `(3 : ZMod 9) ∣ u` and
`(3 : ZMod 9) ∣ v` (i.e., `u, v ∈ {0, 3, 6}`). -/
theorem lucasAllSquaresMod9_uv_iff_of_center_ne_zero (C u v : ZMod 9)
    (hC : C = 1 ∨ C = 4 ∨ C = 7) :
    LucasAllSquaresMod9 C u v ↔ (3 : ZMod 9) ∣ u ∧ (3 : ZMod 9) ∣ v := by
  rw [lucasAllSquaresMod9_iff, three_dvd_zmod9_iff, three_dvd_zmod9_iff]
  constructor
  · rintro (⟨hC0, hu0, hv0⟩ | ⟨_, hu, hv⟩)
    · rcases hC with rfl | rfl | rfl <;> exact absurd hC0 (by decide)
    · exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    exact Or.inr ⟨hC, hu, hv⟩

/-- If `C ≠ 0` in `ZMod 9` and all 9 Lucas entries are squares in `ZMod 9`, then none of the 9
entries is `0` in `ZMod 9`. -/
theorem lucasAllSquaresMod9_none_zero (C u v : ZMod 9)
    (h : LucasAllSquaresMod9 C u v) (hC : C ≠ 0) :
    C - u ≠ 0 ∧
    C + u + v ≠ 0 ∧
    C - v ≠ 0 ∧
    C + u - v ≠ 0 ∧
    C ≠ 0 ∧
    C - u + v ≠ 0 ∧
    C + v ≠ 0 ∧
    C - u - v ≠ 0 ∧
    C + u ≠ 0 := by
  revert C u v h hC
  decide

/-- If `C = 0` in `ZMod 9` and all 9 Lucas entries are squares in `ZMod 9`, then `u = 0` and
`v = 0` in `ZMod 9`. -/
theorem lucasAllSquaresMod9_center_zero (C u v : ZMod 9)
    (h : LucasAllSquaresMod9 C u v) (hC : C = 0) :
    u = 0 ∧ v = 0 := by
  revert C u v h hC
  decide

/-- For any `(C, u, v)` over `ZMod 9` with all 9 Lucas entries squares, both `u` and `v` are
multiples of `3` in `ZMod 9`. -/
theorem lucasAllSquaresMod9_three_dvd_uv (C u v : ZMod 9)
    (h : LucasAllSquaresMod9 C u v) :
    (3 : ZMod 9) ∣ u ∧ (3 : ZMod 9) ∣ v := by
  rw [three_dvd_zmod9_iff, three_dvd_zmod9_iff]
  revert C u v h
  decide

/-- For any `(C, u, v)` over `ZMod 9` with all 9 Lucas entries squares, at least one of the four
steps `u, v, u + v, u - v` vanishes in `ZMod 9`. -/
theorem lucasAllSquaresMod9_one_step_zero (C u v : ZMod 9)
    (h : LucasAllSquaresMod9 C u v) :
    u = 0 ∨ v = 0 ∨ u + v = 0 ∨ u - v = 0 := by
  revert C u v h
  decide

/-- For any `(C, u, v)` over `ZMod 9` with all 9 Lucas entries squares, `u * v = 0` in `ZMod 9`. -/
theorem lucasAllSquaresMod9_uv_mul_zero (C u v : ZMod 9)
    (h : LucasAllSquaresMod9 C u v) :
    u * v = 0 := by
  revert C u v h
  decide

private theorem isSquareInt_cast_zmod9 {n : ℤ} (h : IsSquareInt n) :
    IsSquareMod9 (n : ZMod 9) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨(r : ZMod 9), by push_cast; rfl⟩

private theorem isPosSquare_cast_zmod9 {n : ℤ} (h : IsPosSquare n) :
    IsSquareMod9 (n : ZMod 9) :=
  isSquareInt_cast_zmod9 h.2

/-- If all 9 entries of `lucasSquare C u v` are positive squares in `ℤ`, then their reductions
modulo 9 satisfy `LucasAllSquaresMod9`. -/
theorem lucasAllSquaresMod9_of_allPositiveSquares (C u v : ℤ)
    (hall : AllPositiveSquares (lucasSquare C u v)) :
    LucasAllSquaresMod9 (C : ZMod 9) (u : ZMod 9) (v : ZMod 9) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, IsSquareMod9 (x : ZMod 9) :=
    fun x hx => isPosSquare_cast_zmod9 (hall x hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C - u) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C + u + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C + u - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem C (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C - u + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C - u - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using
      hmem (C + u) (by simp [lucasSquare, Square3x3.toList])

/-- An integer `n` is divisible by `3` if and only if `(3 : ZMod 9) ∣ (n : ZMod 9)`. -/
private theorem three_dvd_int_iff_zmod9 (n : ℤ) :
    (3 : ℤ) ∣ n ↔ (3 : ZMod 9) ∣ (n : ZMod 9) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ZMod 9), by push_cast; rfl⟩
  · intro h
    have hmul : ((3 * n : ℤ) : ZMod 9) = 0 := by
      rcases h with ⟨k, hk⟩
      push_cast
      rw [hk]
      have h9 : (3 : ZMod 9) * 3 = 0 := by decide
      calc
        (3 : ZMod 9) * (3 * k) = (3 * 3) * k := by ring
        _ = 0 * k := by rw [h9]
        _ = 0 := by ring
    have hdvd9 : (9 : ℤ) ∣ 3 * n := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * n) 9).mp hmul
    rcases hdvd9 with ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- For an integer square `x`, divisibility by `3` is equivalent to vanishing in `ZMod 9`. -/
theorem three_dvd_iff_zmod9_eq_zero_of_isSquareInt {x : ℤ} (hx : IsSquareInt x) :
    (3 : ℤ) ∣ x ↔ (x : ZMod 9) = 0 := by
  constructor
  · intro h3
    rcases hx with ⟨r, rfl⟩
    have hmod : (r : ZMod 9) ^ 2 = 0 := by
      have hdvd : (3 : ZMod 9) ∣ (r : ZMod 9) ^ 2 := by
        have := (three_dvd_int_iff_zmod9 (r ^ 2)).mp h3
        simpa using this
      have haux : ∀ a : ZMod 9, (3 : ZMod 9) ∣ a ^ 2 → a ^ 2 = 0 := by
        intro a ha
        rw [three_dvd_zmod9_iff] at ha
        revert a ha
        decide
      exact haux (r : ZMod 9) hdvd
    simpa using hmod
  · intro h0
    have hdvd9 : (9 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 9).mp h0
    rcases hdvd9 with ⟨k, rfl⟩
    exact ⟨3 * k, by ring⟩

/-- For any integer Lucas square whose 9 entries are positive squares, both parameters `u` and
`v` are divisible by `3`. -/
theorem three_dvd_uv_of_lucas (C u v : ℤ)
    (hall : AllPositiveSquares (lucasSquare C u v)) :
    (3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v := by
  have h9 := lucasAllSquaresMod9_of_allPositiveSquares C u v hall
  have huv := lucasAllSquaresMod9_three_dvd_uv (C : ZMod 9) (u : ZMod 9) (v : ZMod 9) h9
  exact ⟨(three_dvd_int_iff_zmod9 u).mpr huv.1, (three_dvd_int_iff_zmod9 v).mpr huv.2⟩

/-- For any integer Lucas square whose 9 entries are positive squares, at least one of the four
steps `u, v, u + v, u - v` is divisible by `9`. -/
theorem nine_dvd_some_step_of_lucas (C u v : ℤ)
    (hall : AllPositiveSquares (lucasSquare C u v)) :
    (9 : ℤ) ∣ u ∨ (9 : ℤ) ∣ v ∨ (9 : ℤ) ∣ (u + v) ∨ (9 : ℤ) ∣ (u - v) := by
  have h9 := lucasAllSquaresMod9_of_allPositiveSquares C u v hall
  have hstep := lucasAllSquaresMod9_one_step_zero (C : ZMod 9) (u : ZMod 9) (v : ZMod 9) h9
  rcases hstep with hu | hv | huv | humv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 9).mp hu)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 9).mp hv))
  · refine Or.inr (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 9).mp ?_)))
    push_cast
    exact huv
  · refine Or.inr (Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 9).mp ?_)))
    push_cast
    exact humv

/-- For any integer Lucas square whose 9 entries are positive squares, `9 ∣ u * v`. -/
theorem nine_dvd_uv_mul_of_lucas (C u v : ℤ)
    (hall : AllPositiveSquares (lucasSquare C u v)) :
    (9 : ℤ) ∣ u * v := by
  rcases three_dvd_uv_of_lucas C u v hall with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  exact ⟨a * b, by ring⟩

/-- For any integer Lucas square whose 9 entries are positive squares,
`243 ∣ u * v * (u + v) * (u - v)` (since all four steps are multiples of `3` and at least one
is a multiple of `9`). -/
theorem two_hundred_forty_three_dvd_step_prod_of_lucas (C u v : ℤ)
    (hall : AllPositiveSquares (lucasSquare C u v)) :
    (243 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases three_dvd_uv_of_lucas C u v hall with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hsum : (3 : ℤ) ∣ u + v := ⟨a + b, by omega⟩
  have hdiff : (3 : ℤ) ∣ u - v := ⟨a - b, by omega⟩
  rcases hsum with ⟨s, hs⟩
  rcases hdiff with ⟨d, hd⟩
  rcases nine_dvd_some_step_of_lucas C u v hall with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * b * s * d, by rw [hs, hd, hk, hb]; ring⟩
  · exact ⟨a * k * s * d, by rw [hs, hd, ha, hk]; ring⟩
  · exact ⟨a * b * k * d, by rw [hk, hd, ha, hb]; ring⟩
  · exact ⟨a * b * s * k, by rw [hs, hk, ha, hb]; ring⟩

/-- If `3 ∣ C` in a Lucas square of positive squares, then `9 ∣ C`, `9 ∣ u`, and `9 ∣ v`. -/
theorem nine_dvd_center_uv_of_three_dvd_center (C u v : ℤ)
    (hall : AllPositiveSquares (lucasSquare C u v)) (hC : (3 : ℤ) ∣ C) :
    (9 : ℤ) ∣ C ∧ (9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v := by
  have hCsq : IsSquareInt C :=
    (hall C (by simp [lucasSquare, Square3x3.toList])).2
  have hC0 : (C : ZMod 9) = 0 :=
    (three_dvd_iff_zmod9_eq_zero_of_isSquareInt hCsq).mp hC
  have h9 := lucasAllSquaresMod9_of_allPositiveSquares C u v hall
  have huv := lucasAllSquaresMod9_center_zero (C : ZMod 9) (u : ZMod 9) (v : ZMod 9) h9 hC0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd C 9).mp hC0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd u 9).mp huv.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v 9).mp huv.2⟩

/-- Lifting non-vanishing mod 9 to `ℤ`: whenever `¬ (3 ∣ C)` and all 9 entries of
`lucasSquare C u v` are positive squares, none of the 9 entries is divisible by `3`. -/
theorem not_three_dvd_entries_of_not_three_dvd_center (C u v : ℤ)
    (hall : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ ((3 : ℤ) ∣ C)) :
    ∀ x ∈ (lucasSquare C u v).toList, ¬ ((3 : ℤ) ∣ x) := by
  have hCsq : IsSquareInt C :=
    (hall C (by simp [lucasSquare, Square3x3.toList])).2
  have hCne : (C : ZMod 9) ≠ 0 := by
    intro h0
    exact hC ((three_dvd_iff_zmod9_eq_zero_of_isSquareInt hCsq).mpr h0)
  have h9 := lucasAllSquaresMod9_of_allPositiveSquares C u v hall
  rcases lucasAllSquaresMod9_none_zero (C : ZMod 9) (u : ZMod 9) (v : ZMod 9) h9 hCne with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx h3x
  have hx0 : (x : ZMod 9) = 0 :=
    (three_dvd_iff_zmod9_eq_zero_of_isSquareInt (hall x hx).2).mp h3x
  simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h00 (by simpa using hx0)
  · exact h01 (by simpa using hx0)
  · exact h02 (by simpa using hx0)
  · exact h10 (by simpa using hx0)
  · exact h11 (by simpa using hx0)
  · exact h12 (by simpa using hx0)
  · exact h20 (by simpa using hx0)
  · exact h21 (by simpa using hx0)
  · exact h22 (by simpa using hx0)

/-- For any 3×3 magic square of distinct positive squares `S`, if `¬ (3 ∣ S.a11)`, then none
of the 9 entries of `S` is divisible by `3`. -/
theorem not_three_dvd_entries_of_magic (S : Square3x3)
    (hmagic : IsMagicSquareOfSquares S) (hC : ¬ ((3 : ℤ) ∣ S.a11)) :
    ∀ x ∈ S.toList, ¬ ((3 : ℤ) ∣ x) := by
  rcases hmagic with ⟨⟨M, hM⟩, _hdist, hall⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hall ⊢
  exact not_three_dvd_entries_of_not_three_dvd_center S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hall hC

/-- Entry-indexed form of `not_three_dvd_entries_of_magic`: if `¬ (3 ∣ S.a11)`, then
`¬ (3 ∣ S.entry i j)` for all `i, j : Fin 3`. -/
theorem not_three_dvd_entry_of_magic (S : Square3x3)
    (hmagic : IsMagicSquareOfSquares S) (hC : ¬ ((3 : ℤ) ∣ S.a11)) :
    ∀ i j : Fin 3, ¬ ((3 : ℤ) ∣ S.entry i j) := by
  have hall := not_three_dvd_entries_of_magic S hmagic hC
  intro i j
  apply hall
  fin_cases i <;> fin_cases j <;> simp [Square3x3.entry, Square3x3.toList]

end MagicSquared.Modular.Mod9
