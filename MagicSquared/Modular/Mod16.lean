import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic

/-!
# Local `ZMod 16` Analysis of 3×3 Magic Squares of Squares

This file analyzes the Lucas parametrization `lucasSquare C u v` modulo `16`, establishes exact
`decide`-verified classifications over `ZMod 16`, and lifts them to `ℤ`.

## Main results

* `allLucasSquaresMod16_iff`: Over `ZMod 16`, all 9 entries of `lucasSquare C u v` are squares
  if and only if either
  - `C ∈ {0, 4}` and `(u, v) = (0, 0)`, or
  - `C ∈ {1, 9}` and `u, v ∈ {0, 8}`.
* `allLucasOddSquaresMod16_iff`: All 9 entries are odd squares in `ZMod 16` (`∈ {1, 9}`) if and
  only if `C ∈ {1, 9}`, `u ∈ {0, 8}`, and `v ∈ {0, 8}`. In particular, neither `C = 1` nor `C = 9`
  alone forces `16 ∣ u` or `16 ∣ v` in `ZMod 16`.
* `lucas_eight_dvd_params`: Over `ℤ`, whenever all 9 entries of `lucasSquare C u v` are squares,
  `8 ∣ u` and `8 ∣ v`.
* `lucas_sixteen_dvd_one_step`: Whenever all 9 entries are squares, at least one of
  `16 ∣ u`, `16 ∣ v`, or `(16 ∣ u + v ∧ 16 ∣ u - v)` holds.
* `lucas_even_center_sixteen_dvd_params`: If `2 ∣ C`, then `16 ∣ u`, `16 ∣ v`, and every entry
  is divisible by `4`.
* `lucas_odd_center_all_entries_mod16` and `lucas_any_odd_entry_imp_all_odd_mod16`: If `C` is odd
  (or even just one entry is odd), then all 9 entries are odd squares congruent to `1` or `9`
  modulo `16` (hence `≡ 1 (mod 8)`).
* `magic_square_of_squares_mod16`: Direct corollary for any `S : Square3x3` satisfying
  `IsMagicSquareOfSquares S`.
-/

namespace MagicSquared.Modular.Mod16

/-! ### Part 1: Exact `ZMod 16` predicates and `decide`-verified laws -/

/-- The squares in `ZMod 16` are `{0, 1, 4, 9}`. -/
def isSquareMod16 (x : ZMod 16) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 9

/-- The odd squares in `ZMod 16` are `{1, 9}`. -/
def isOddSquareMod16 (x : ZMod 16) : Prop :=
  x = 1 ∨ x = 9

instance (x : ZMod 16) : Decidable (isSquareMod16 x) := by
  unfold isSquareMod16
  infer_instance

instance (x : ZMod 16) : Decidable (isOddSquareMod16 x) := by
  unfold isOddSquareMod16
  infer_instance

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 16`. -/
def allLucasSquaresMod16 (C u v : ZMod 16) : Prop :=
  isSquareMod16 (C - u) ∧
  isSquareMod16 (C + u + v) ∧
  isSquareMod16 (C - v) ∧
  isSquareMod16 (C + u - v) ∧
  isSquareMod16 C ∧
  isSquareMod16 (C - u + v) ∧
  isSquareMod16 (C + v) ∧
  isSquareMod16 (C - u - v) ∧
  isSquareMod16 (C + u)

/-- All 9 entries of the Lucas square `(C, u, v)` are odd squares in `ZMod 16` (`∈ {1, 9}`). -/
def allLucasOddSquaresMod16 (C u v : ZMod 16) : Prop :=
  isOddSquareMod16 (C - u) ∧
  isOddSquareMod16 (C + u + v) ∧
  isOddSquareMod16 (C - v) ∧
  isOddSquareMod16 (C + u - v) ∧
  isOddSquareMod16 C ∧
  isOddSquareMod16 (C - u + v) ∧
  isOddSquareMod16 (C + v) ∧
  isOddSquareMod16 (C - u - v) ∧
  isOddSquareMod16 (C + u)

instance (C u v : ZMod 16) : Decidable (allLucasSquaresMod16 C u v) := by
  unfold allLucasSquaresMod16
  infer_instance

instance (C u v : ZMod 16) : Decidable (allLucasOddSquaresMod16 C u v) := by
  unfold allLucasOddSquaresMod16
  infer_instance

/-- Every square in `ZMod 16` belongs to `{0, 1, 4, 9}`. -/
theorem sq_mem_isSquareMod16 (r : ZMod 16) : isSquareMod16 (r ^ 2) := by
  revert r
  decide

/-- Characterization of `isSquareMod16` as existence of a square root in `ZMod 16`. -/
theorem exists_sq_iff_isSquareMod16 (x : ZMod 16) :
    (∃ r : ZMod 16, x = r ^ 2) ↔ isSquareMod16 x := by
  revert x
  decide

/-- Complete classification of `(C, u, v) ∈ (ZMod 16)³` whose 9 Lucas entries are all squares. -/
theorem allLucasSquaresMod16_iff (C u v : ZMod 16) :
    allLucasSquaresMod16 C u v ↔
      ((C = 0 ∨ C = 4) ∧ u = 0 ∧ v = 0) ∨
      ((C = 1 ∨ C = 9) ∧ (u = 0 ∨ u = 8) ∧ (v = 0 ∨ v = 8)) := by
  revert C u v
  decide

private theorem zmod16_even_ne_odd (C : ZMod 16) :
    (C = 0 ∨ C = 4) → (C = 1 ∨ C = 9) → False := by
  revert C
  decide

/-- Complete classification of `(C, u, v) ∈ (ZMod 16)³` whose 9 Lucas entries are all odd squares. -/
theorem allLucasOddSquaresMod16_iff (C u v : ZMod 16) :
    allLucasOddSquaresMod16 C u v ↔
      (C = 1 ∨ C = 9) ∧ (u = 0 ∨ u = 8) ∧ (v = 0 ∨ v = 8) := by
  constructor
  · intro h
    have hsq : allLucasSquaresMod16 C u v := by
      have imp : ∀ x : ZMod 16, isOddSquareMod16 x → isSquareMod16 x := by decide
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨imp _ h1, imp _ h2, imp _ h3, imp _ h4, imp _ h5, imp _ h6, imp _ h7, imp _ h8, imp _ h9⟩
    rcases (allLucasSquaresMod16_iff C u v).mp hsq with ⟨hCeven, _, _⟩ | hodd
    · exact False.elim (zmod16_even_ne_odd C hCeven h.2.2.2.2.1)
    · exact hodd
  · rintro ⟨hC, hu, hv⟩
    rcases hC with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Universal parameter law in `ZMod 16`: whenever all 9 Lucas entries are squares,
both `u` and `v` lie in `{0, 8}` mod 16. -/
theorem mod16_params_zero_or_eight (C u v : ZMod 16)
    (h : allLucasSquaresMod16 C u v) :
    (u = 0 ∨ u = 8) ∧ (v = 0 ∨ v = 8) := by
  rcases (allLucasSquaresMod16_iff C u v).mp h with ⟨_, rfl, rfl⟩ | ⟨_, hu, hv⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · exact ⟨hu, hv⟩

/-- When the center `C` is an even square in `ZMod 16` (`C ∈ {0, 4}`), both `u` and `v`
vanish in `ZMod 16`, so all 9 entries equal `C` mod 16. -/
theorem mod16_even_center_forces_zero_params (C u v : ZMod 16)
    (h : allLucasSquaresMod16 C u v) (hC : C = 0 ∨ C = 4) :
    u = 0 ∧ v = 0 := by
  rcases (allLucasSquaresMod16_iff C u v).mp h with ⟨_, hu, hv⟩ | ⟨hCodd, _, _⟩
  · exact ⟨hu, hv⟩
  · exact False.elim (zmod16_even_ne_odd C hC hCodd)

/-- When all 9 Lucas entries are squares in `ZMod 16`, the center `C` is odd (`∈ {1, 9}`)
if and only if all 9 entries are odd squares (`∈ {1, 9}`). -/
theorem mod16_odd_center_iff_all_odd (C u v : ZMod 16)
    (h : allLucasSquaresMod16 C u v) :
    isOddSquareMod16 C ↔ allLucasOddSquaresMod16 C u v := by
  rw [allLucasOddSquaresMod16_iff]
  rcases (allLucasSquaresMod16_iff C u v).mp h with ⟨hCeven, _, _⟩ | ⟨hCodd, hu, hv⟩
  · exact ⟨fun hCodd => False.elim (zmod16_even_ne_odd C hCeven hCodd), fun ⟨hCodd, _, _⟩ => hCodd⟩
  · exact ⟨fun _ => ⟨hCodd, hu, hv⟩, fun _ => hCodd⟩

/-- If all 9 Lucas entries are squares in `ZMod 16` and at least one entry is odd,
then all 9 entries are odd squares in `ZMod 16`. -/
theorem mod16_any_odd_imp_all_odd (C u v : ZMod 16)
    (h : allLucasSquaresMod16 C u v)
    (hodd : isOddSquareMod16 (C - u) ∨ isOddSquareMod16 (C + u + v) ∨ isOddSquareMod16 (C - v) ∨
      isOddSquareMod16 (C + u - v) ∨ isOddSquareMod16 C ∨ isOddSquareMod16 (C - u + v) ∨
      isOddSquareMod16 (C + v) ∨ isOddSquareMod16 (C - u - v) ∨ isOddSquareMod16 (C + u)) :
    allLucasOddSquaresMod16 C u v := by
  rcases (allLucasSquaresMod16_iff C u v).mp h with ⟨hCeven, rfl, rfl⟩ | ⟨hCodd, hu, hv⟩
  · exfalso
    simp only [sub_zero, add_zero] at hodd
    rcases hodd with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      exact zmod16_even_ne_odd C hCeven h1
  · exact (allLucasOddSquaresMod16_iff C u v).mpr ⟨hCodd, hu, hv⟩

/-- Pigeonhole law in `ZMod 16`: whenever all 9 Lucas entries are squares, at least one of
`u`, `v`, or `(u + v, u - v)` vanishes in `ZMod 16`. -/
theorem mod16_step_zero_disj (C u v : ZMod 16)
    (h : allLucasSquaresMod16 C u v) :
    u = 0 ∨ v = 0 ∨ (u + v = 0 ∧ u - v = 0) := by
  rcases mod16_params_zero_or_eight C u v h with ⟨hu, hv⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Entry-congruence law in `ZMod 16`: opposite corners are equal mod 16 and all four
edge midpoints are mutually equal mod 16. -/
theorem mod16_entry_symmetries (C u v : ZMod 16)
    (h : allLucasSquaresMod16 C u v) :
    C - u = C + u ∧
    C - v = C + v ∧
    C + u + v = C + u - v ∧
    C + u - v = C - u + v ∧
    C - u + v = C - u - v := by
  rcases mod16_params_zero_or_eight C u v h with ⟨hu, hv⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert C <;> decide

/-- Neither `C = 1` nor `C = 9` forces `u = 0` or `v = 0` in `ZMod 16`: all 4 combinations
`(u, v) ∈ {0, 8} × {0, 8}` realize `allLucasOddSquaresMod16` for both `C = 1` and `C = 9`. -/
theorem mod16_odd_center_all_four_param_pairs_realizable :
    allLucasOddSquaresMod16 1 0 0 ∧
    allLucasOddSquaresMod16 1 0 8 ∧
    allLucasOddSquaresMod16 1 8 0 ∧
    allLucasOddSquaresMod16 1 8 8 ∧
    allLucasOddSquaresMod16 9 0 0 ∧
    allLucasOddSquaresMod16 9 0 8 ∧
    allLucasOddSquaresMod16 9 8 0 ∧
    allLucasOddSquaresMod16 9 8 8 := by
  decide

/-! ### Part 2: Lifting `ZMod 16` laws to `ℤ` -/

/-- An integer square reduces to a square in `ZMod 16`. -/
theorem isSquareMod16_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    isSquareMod16 (n : ZMod 16) := by
  rcases h with ⟨r, rfl⟩
  push_cast
  exact sq_mem_isSquareMod16 (r : ZMod 16)

/-- An integer whose residue mod 16 is `0` is divisible by `16`. -/
theorem sixteen_dvd_of_zmod16_eq_zero {x : ℤ} (h : (x : ZMod 16) = 0) : (16 : ℤ) ∣ x := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 16).mp h

/-- An integer whose residue mod 16 is `0` or `8` is divisible by `8`. -/
theorem eight_dvd_of_zmod16_eq_zero_or_eight {x : ℤ}
    (h : (x : ZMod 16) = 0 ∨ (x : ZMod 16) = 8) : (8 : ℤ) ∣ x := by
  rcases h with h0 | h8
  · have h16 : (16 : ℤ) ∣ x := sixteen_dvd_of_zmod16_eq_zero h0
    rcases h16 with ⟨k, rfl⟩
    exact ⟨2 * k, by omega⟩
  · have hsub : ((x - 8 : ℤ) : ZMod 16) = 0 := by
      push_cast
      rw [h8]
      decide
    have h16 : (16 : ℤ) ∣ (x - 8) := sixteen_dvd_of_zmod16_eq_zero hsub
    rcases h16 with ⟨k, hk⟩
    exact ⟨2 * k + 1, by omega⟩

/-- An integer whose residue mod 16 is `1` or `9` is odd and satisfies `x % 8 = 1`. -/
theorem mod_eight_eq_one_of_isOddSquareMod16 {x : ℤ} (h : isOddSquareMod16 (x : ZMod 16)) :
    x % 8 = 1 := by
  have hsub : ((x - 1 : ℤ) : ZMod 16) = 0 ∨ ((x - 1 : ℤ) : ZMod 16) = 8 := by
    rcases h with h1 | h9
    · left
      push_cast
      rw [h1]
      decide
    · right
      push_cast
      rw [h9]
      decide
  have h8 : (8 : ℤ) ∣ (x - 1) := eight_dvd_of_zmod16_eq_zero_or_eight hsub
  rcases h8 with ⟨k, hk⟩
  omega

/-- An integer whose residue mod 16 is `1` or `9` is odd. -/
theorem odd_of_isOddSquareMod16 {x : ℤ} (h : isOddSquareMod16 (x : ZMod 16)) : Odd x := by
  have h8 : x % 8 = 1 := mod_eight_eq_one_of_isOddSquareMod16 h
  refine ⟨x / 2, ?_⟩
  omega

/-- An integer square that is odd reduces to `1` or `9` in `ZMod 16`. -/
theorem isOddSquareMod16_of_odd_isSquareInt {n : ℤ} (hsq : IsSquareInt n) (hodd : Odd n) :
    isOddSquareMod16 (n : ZMod 16) := by
  have h := isSquareMod16_of_isSquareInt hsq
  rcases h with h0 | h1 | h4 | h9
  · exfalso
    have h16 : (16 : ℤ) ∣ n := sixteen_dvd_of_zmod16_eq_zero h0
    rcases h16 with ⟨k, rfl⟩
    rcases hodd with ⟨m, hm⟩
    omega
  · exact Or.inl h1
  · exfalso
    have hsub : ((n - 4 : ℤ) : ZMod 16) = 0 := by
      push_cast
      rw [h4]
      decide
    have h16 : (16 : ℤ) ∣ (n - 4) := sixteen_dvd_of_zmod16_eq_zero hsub
    rcases h16 with ⟨k, hk⟩
    rcases hodd with ⟨m, hm⟩
    omega
  · exact Or.inr h9

/-- An integer square that is even reduces to `0` or `4` in `ZMod 16`. -/
theorem zmod16_zero_or_four_of_even_isSquareInt {n : ℤ} (hsq : IsSquareInt n) (heven : Even n) :
    (n : ZMod 16) = 0 ∨ (n : ZMod 16) = 4 := by
  have h := isSquareMod16_of_isSquareInt hsq
  rcases h with h0 | h1 | h4 | h9
  · exact Or.inl h0
  · exfalso
    have h8 : n % 8 = 1 := mod_eight_eq_one_of_isOddSquareMod16 (Or.inl h1)
    rcases heven with ⟨m, hm⟩
    omega
  · exact Or.inr h4
  · exfalso
    have h8 : n % 8 = 1 := mod_eight_eq_one_of_isOddSquareMod16 (Or.inr h9)
    rcases heven with ⟨m, hm⟩
    omega

/-- An integer whose residue mod 16 is `0` or `4` is divisible by `4`. -/
theorem four_dvd_of_zmod16_eq_zero_or_four {x : ℤ}
    (h : (x : ZMod 16) = 0 ∨ (x : ZMod 16) = 4) : (4 : ℤ) ∣ x := by
  rcases h with h0 | h4
  · rcases sixteen_dvd_of_zmod16_eq_zero h0 with ⟨k, rfl⟩
    exact ⟨4 * k, by omega⟩
  · have hsub : ((x - 4 : ℤ) : ZMod 16) = 0 := by
      push_cast
      rw [h4]
      decide
    rcases sixteen_dvd_of_zmod16_eq_zero hsub with ⟨k, hk⟩
    exact ⟨4 * k + 1, by omega⟩

/-- If all 9 entries of `lucasSquare C u v` are integer squares, then `(C, u, v)` satisfies
`allLucasSquaresMod16` in `ZMod 16`. -/
theorem allLucasSquaresMod16_of_allSquares {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    allLucasSquaresMod16 (C : ZMod 16) (u : ZMod 16) (v : ZMod 16) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, isSquareMod16 (x : ZMod 16) :=
    fun x hx => isSquareMod16_of_isSquareInt (h x hx)
  unfold allLucasSquaresMod16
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

/-- If `AllPositiveSquares (lucasSquare C u v)` holds, then `(C, u, v)` satisfies
`allLucasSquaresMod16` in `ZMod 16`. -/
theorem allLucasSquaresMod16_of_allPositiveSquares {C u v : ℤ}
    (h : AllPositiveSquares (lucasSquare C u v)) :
    allLucasSquaresMod16 (C : ZMod 16) (u : ZMod 16) (v : ZMod 16) :=
  allLucasSquaresMod16_of_allSquares (fun x hx => (h x hx).2)

/-- Universal integer divisibility law: whenever all 9 entries of `lucasSquare C u v` are
integer squares, `8 ∣ u` and `8 ∣ v`. -/
theorem lucas_eight_dvd_params {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (8 : ℤ) ∣ u ∧ (8 : ℤ) ∣ v := by
  have h16 := mod16_params_zero_or_eight _ _ _ (allLucasSquaresMod16_of_allSquares h)
  exact ⟨eight_dvd_of_zmod16_eq_zero_or_eight h16.1,
    eight_dvd_of_zmod16_eq_zero_or_eight h16.2⟩

/-- Pigeonhole divisibility by `16`: whenever all 9 entries of `lucasSquare C u v` are
integer squares, at least one of `16 ∣ u`, `16 ∣ v`, or `(16 ∣ u + v ∧ 16 ∣ u - v)` holds. -/
theorem lucas_sixteen_dvd_one_step {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    (16 : ℤ) ∣ u ∨ (16 : ℤ) ∣ v ∨ ((16 : ℤ) ∣ (u + v) ∧ (16 : ℤ) ∣ (u - v)) := by
  rcases mod16_step_zero_disj _ _ _ (allLucasSquaresMod16_of_allSquares h) with
    hu | hv | ⟨hadd, hsub⟩
  · exact Or.inl (sixteen_dvd_of_zmod16_eq_zero hu)
  · exact Or.inr (Or.inl (sixteen_dvd_of_zmod16_eq_zero hv))
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · exact sixteen_dvd_of_zmod16_eq_zero (by push_cast; exact hadd)
    · exact sixteen_dvd_of_zmod16_eq_zero (by push_cast; exact hsub)

/-- If all 9 entries of `lucasSquare C u v` are integer squares and `C` is even, then
`16 ∣ u`, `16 ∣ v`, every entry equals `C` modulo `16`, and every entry is divisible by `4`. -/
theorem lucas_even_center_sixteen_dvd_params {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) (hC : Even C) :
    (16 : ℤ) ∣ u ∧ (16 : ℤ) ∣ v ∧
      ∀ x ∈ (lucasSquare C u v).toList, (x : ZMod 16) = (C : ZMod 16) ∧ (4 : ℤ) ∣ x := by
  have h16 := allLucasSquaresMod16_of_allSquares h
  have hCsq : IsSquareInt C := h C (by simp [lucasSquare, Square3x3.toList])
  have hC04 : (C : ZMod 16) = 0 ∨ (C : ZMod 16) = 4 :=
    zmod16_zero_or_four_of_even_isSquareInt hCsq hC
  have ⟨hu0, hv0⟩ := mod16_even_center_forces_zero_params _ _ _ h16 hC04
  refine ⟨sixteen_dvd_of_zmod16_eq_zero hu0, sixteen_dvd_of_zmod16_eq_zero hv0, ?_⟩
  intro x hx
  have hxC : (x : ZMod 16) = (C : ZMod 16) := by
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · push_cast
        simp [hu0, hv0]
  refine ⟨hxC, four_dvd_of_zmod16_eq_zero_or_four ?_⟩
  rw [hxC]
  exact hC04

/-- If all 9 entries of `lucasSquare C u v` are integer squares and `C` is odd, then
`(C : ZMod 16) ∈ {1, 9}`, `(u : ZMod 16), (v : ZMod 16) ∈ {0, 8}`, `8 ∣ u`, `8 ∣ v`,
and every entry `x` satisfies `(x : ZMod 16) ∈ {1, 9}` (hence `Odd x` and `x % 8 = 1`). -/
theorem lucas_odd_center_all_entries_mod16 {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) (hC : Odd C) :
    isOddSquareMod16 (C : ZMod 16) ∧
    ((u : ZMod 16) = 0 ∨ (u : ZMod 16) = 8) ∧
    ((v : ZMod 16) = 0 ∨ (v : ZMod 16) = 8) ∧
    (8 : ℤ) ∣ u ∧ (8 : ℤ) ∣ v ∧
    ∀ x ∈ (lucasSquare C u v).toList,
      isOddSquareMod16 (x : ZMod 16) ∧ Odd x ∧ x % 8 = 1 := by
  have h16 := allLucasSquaresMod16_of_allSquares h
  have hCsq : IsSquareInt C := h C (by simp [lucasSquare, Square3x3.toList])
  have hCodd : isOddSquareMod16 (C : ZMod 16) := isOddSquareMod16_of_odd_isSquareInt hCsq hC
  have hodd16 : allLucasOddSquaresMod16 (C : ZMod 16) (u : ZMod 16) (v : ZMod 16) :=
    (mod16_odd_center_iff_all_odd _ _ _ h16).mp hCodd
  have ⟨hC19, hu08, hv08⟩ := (allLucasOddSquaresMod16_iff _ _ _).mp hodd16
  refine ⟨hC19, hu08, hv08, eight_dvd_of_zmod16_eq_zero_or_eight hu08,
    eight_dvd_of_zmod16_eq_zero_or_eight hv08, ?_⟩
  rcases hodd16 with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx
  have hx16 : isOddSquareMod16 (x : ZMod 16) := by
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · push_cast
        assumption
  exact ⟨hx16, odd_of_isOddSquareMod16 hx16, mod_eight_eq_one_of_isOddSquareMod16 hx16⟩

/-- If all 9 entries of `lucasSquare C u v` are integer squares and at least one entry is odd,
then `C` is odd and every entry is an odd square congruent to `1` or `9` modulo `16`. -/
theorem lucas_any_odd_entry_imp_all_odd_mod16 {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x)
    (hodd : ∃ x ∈ (lucasSquare C u v).toList, Odd x) :
    Odd C ∧ ∀ x ∈ (lucasSquare C u v).toList,
      isOddSquareMod16 (x : ZMod 16) ∧ Odd x ∧ x % 8 = 1 := by
  have hCodd : Odd C := by
    rcases Int.even_or_odd C with hCeven | hCodd
    · exfalso
      rcases hodd with ⟨x, hx, hxodd⟩
      have h4 : (4 : ℤ) ∣ x := ((lucas_even_center_sixteen_dvd_params h hCeven).2.2 x hx).2
      rcases h4 with ⟨k, rfl⟩
      rcases hxodd with ⟨m, hm⟩
      omega
    · exact hCodd
  exact ⟨hCodd, (lucas_odd_center_all_entries_mod16 h hCodd).2.2.2.2.2⟩

/-- Opposite corners and all four edge midpoints of `lucasSquare C u v` are congruent mod 16
whenever all 9 entries are integer squares. -/
theorem lucas_entry_congruences_mod16 {C u v : ℤ}
    (h : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x) :
    let S := lucasSquare C u v
    (16 : ℤ) ∣ (S.a22 - S.a00) ∧
    (16 : ℤ) ∣ (S.a20 - S.a02) ∧
    (16 : ℤ) ∣ (S.a01 - S.a10) ∧
    (16 : ℤ) ∣ (S.a10 - S.a12) ∧
    (16 : ℤ) ∣ (S.a12 - S.a21) := by
  have ⟨hu, hv⟩ := lucas_eight_dvd_params h
  rcases hu with ⟨ku, rfl⟩
  rcases hv with ⟨kv, rfl⟩
  dsimp [lucasSquare]
  refine ⟨⟨ku, by omega⟩, ⟨kv, by omega⟩, ⟨kv, by omega⟩, ⟨ku - kv, by omega⟩, ⟨kv, by omega⟩⟩

/-- Direct `ZMod 16` corollary for any 3×3 magic square of distinct positive squares `S`. -/
theorem magic_square_of_squares_mod16 (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (8 : ℤ) ∣ (S.a22 - S.a11) ∧
    (8 : ℤ) ∣ (S.a20 - S.a11) ∧
    ((16 : ℤ) ∣ (S.a22 - S.a11) ∨ (16 : ℤ) ∣ (S.a20 - S.a11) ∨
      ((16 : ℤ) ∣ ((S.a22 - S.a11) + (S.a20 - S.a11)) ∧
       (16 : ℤ) ∣ ((S.a22 - S.a11) - (S.a20 - S.a11)))) ∧
    (Odd S.a11 → ∀ x ∈ S.toList, isOddSquareMod16 (x : ZMod 16) ∧ Odd x ∧ x % 8 = 1) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  have hsq : ∀ x ∈ (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)).toList, IsSquareInt x := by
    intro x hx
    rw [← hS] at hx
    exact (hpos x hx).2
  have ⟨hu, hv⟩ := lucas_eight_dvd_params hsq
  have hstep := lucas_sixteen_dvd_one_step hsq
  refine ⟨hu, hv, hstep, ?_⟩
  intro hodd x hx
  rw [hS] at hx
  exact (lucas_odd_center_all_entries_mod16 hsq hodd).2.2.2.2.2 x hx

end MagicSquared.Modular.Mod16
