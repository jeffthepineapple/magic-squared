import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 29

This file establishes the exact local survivor law in `ZMod 29` for the Lucas parametrization
`lucasSquare C u v` of a 3×3 magic square of squares.

The key arithmetic phenomenon modulo 29 is that there are **no** solutions with `C ≠ 0`, `u ≠ 0`,
and `v ≠ 0`:
- Whenever `C ≠ 0`, all 9 Lucas entries are squares in `ZMod 29` if and only if `C` is a nonzero
  square and either `u = 0` with `C ± v` squares (equivalently `v / C ∈ {0, ±5, ±6, ±8}`), or
  `v = 0` with `C ± u` squares (equivalently `u / C ∈ {0, ±5, ±6, ±8}`).
- Whenever `C = 0`, all 9 Lucas entries are squares in `ZMod 29` if and only if `u`, `v`,
  `u + v`, and `u - v` are all squares in `ZMod 29` (since `-1 = 12²` in `ZMod 29`).

Consequently, for any 3×3 magic square of squares `lucasSquare C u v` over `ℤ`, at least one of
`C`, `u`, or `v` is divisible by `29` (hence `29 ∣ C * u * v`).
-/

namespace MagicSquared.Modular.Mod29

/-- An element of `ZMod 29` is a quadratic residue (including `0`). -/
def IsSquareMod29 (x : ZMod 29) : Prop :=
  ∃ r : ZMod 29, x = r ^ 2

/-- Fast computable test for quadratic residues in `ZMod 29`. -/
def isSquareMod29Bool (x : ZMod 29) : Bool :=
  match x.val with
  | 0 | 1 | 4 | 5 | 6 | 7 | 9 | 13 | 16 | 20 | 22 | 23 | 24 | 25 | 28 => true
  | _ => false

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 29`. -/
def LucasAllSquaresMod29 (C u v : ZMod 29) : Prop :=
  IsSquareMod29 (C - u) ∧
  IsSquareMod29 (C + u + v) ∧
  IsSquareMod29 (C - v) ∧
  IsSquareMod29 (C + u - v) ∧
  IsSquareMod29 C ∧
  IsSquareMod29 (C - u + v) ∧
  IsSquareMod29 (C + v) ∧
  IsSquareMod29 (C - u - v) ∧
  IsSquareMod29 (C + u)

/-- Computable boolean version of `LucasAllSquaresMod29` for fast kernel `decide` checks. -/
def lucasAllSquaresMod29Bool (C u v : ZMod 29) : Bool :=
  isSquareMod29Bool (C - u) &&
  isSquareMod29Bool (C + u + v) &&
  isSquareMod29Bool (C - v) &&
  isSquareMod29Bool (C + u - v) &&
  isSquareMod29Bool C &&
  isSquareMod29Bool (C - u + v) &&
  isSquareMod29Bool (C + v) &&
  isSquareMod29Bool (C - u - v) &&
  isSquareMod29Bool (C + u)

/-- Allowed step ratios `t = u / C` or `v / C` in `ZMod 29` when `C = 1`: `{0, ±5, ±6, ±8}`. -/
def isAllowedStepMod29 (t : ZMod 29) : Bool :=
  match t.val with
  | 0 | 5 | 6 | 8 | 21 | 23 | 24 => true
  | _ => false

/-- Allowed ratios `v / u` in `ZMod 29` when `C = 0` and `u ≠ 0`: `{0, ±5, ±6}`. -/
def isAllowedZeroCenterRatioMod29 (t : ZMod 29) : Bool :=
  match t.val with
  | 0 | 5 | 6 | 23 | 24 => true
  | _ => false

theorem isSquareMod29Bool_eq_true_iff (x : ZMod 29) :
    isSquareMod29Bool x = true ↔ IsSquareMod29 x := by
  unfold IsSquareMod29
  revert x
  decide

instance instDecidablePredIsSquareMod29 : DecidablePred IsSquareMod29 :=
  fun x => decidable_of_iff (isSquareMod29Bool x = true) (isSquareMod29Bool_eq_true_iff x)

theorem lucasAllSquaresMod29Bool_eq_true_iff (C u v : ZMod 29) :
    lucasAllSquaresMod29Bool C u v = true ↔ LucasAllSquaresMod29 C u v := by
  simp only [lucasAllSquaresMod29Bool, LucasAllSquaresMod29, Bool.and_eq_true,
    isSquareMod29Bool_eq_true_iff, and_assoc]

instance instDecidableLucasAllSquaresMod29 (C u v : ZMod 29) :
    Decidable (LucasAllSquaresMod29 C u v) :=
  decidable_of_iff (lucasAllSquaresMod29Bool C u v = true)
    (lucasAllSquaresMod29Bool_eq_true_iff C u v)

theorem isAllowedStepMod29_eq_true_iff (t : ZMod 29) :
    isAllowedStepMod29 t = true ↔ IsSquareMod29 (1 + t) ∧ IsSquareMod29 (1 - t) := by
  have h : ∀ x : ZMod 29,
      isAllowedStepMod29 x = true ↔
        isSquareMod29Bool (1 + x) = true ∧ isSquareMod29Bool (1 - x) = true := by
    decide
  simpa only [isSquareMod29Bool_eq_true_iff] using h t

theorem isAllowedStepMod29_iff_mem (t : ZMod 29) :
    isAllowedStepMod29 t = true ↔
      t = 0 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 21 ∨ t = 23 ∨ t = 24 := by
  revert t
  decide

theorem isAllowedZeroCenterRatioMod29_iff (t : ZMod 29) :
    isAllowedZeroCenterRatioMod29 t = true ↔
      IsSquareMod29 t ∧ IsSquareMod29 (1 + t) ∧ IsSquareMod29 (1 - t) := by
  have h : ∀ x : ZMod 29,
      isAllowedZeroCenterRatioMod29 x = true ↔
        isSquareMod29Bool x = true ∧
        isSquareMod29Bool (1 + x) = true ∧
        isSquareMod29Bool (1 - x) = true := by
    decide
  simpa only [isSquareMod29Bool_eq_true_iff] using h t

theorem isAllowedZeroCenterRatioMod29_iff_mem (t : ZMod 29) :
    isAllowedZeroCenterRatioMod29 t = true ↔
      t = 0 ∨ t = 5 ∨ t = 6 ∨ t = 23 ∨ t = 24 := by
  revert t
  decide

private theorem exists_inv_mod29 : ∀ c : ZMod 29, c ≠ 0 → ∃ d : ZMod 29, c * d = 1 := by
  decide

theorem isSquareMod29_neg {x : ZMod 29} (h : IsSquareMod29 x) : IsSquareMod29 (-x) := by
  rcases h with ⟨r, rfl⟩
  refine ⟨12 * r, ?_⟩
  have h12 : (12 : ZMod 29) ^ 2 = -1 := by decide
  calc
    -(r ^ 2) = (-1) * r ^ 2 := by ring
    _ = (12 : ZMod 29) ^ 2 * r ^ 2 := by rw [h12]
    _ = (12 * r) ^ 2 := by ring

theorem isSquareMod29_mul_sq {x : ZMod 29} (k : ZMod 29) (h : IsSquareMod29 x) :
    IsSquareMod29 (k ^ 2 * x) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨k * r, by ring⟩

theorem lucasAllSquaresMod29_mul_sq {C u v : ZMod 29} (k : ZMod 29)
    (h : LucasAllSquaresMod29 C u v) :
    LucasAllSquaresMod29 (k ^ 2 * C) (k ^ 2 * u) (k ^ 2 * v) := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mul_sub] using isSquareMod29_mul_sq k h00
  · have : k ^ 2 * C + k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C + u + v) := by ring
    rw [this]; exact isSquareMod29_mul_sq k h01
  · simpa [mul_sub] using isSquareMod29_mul_sq k h02
  · have : k ^ 2 * C + k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C + u - v) := by ring
    rw [this]; exact isSquareMod29_mul_sq k h10
  · exact isSquareMod29_mul_sq k h11
  · have : k ^ 2 * C - k ^ 2 * u + k ^ 2 * v = k ^ 2 * (C - u + v) := by ring
    rw [this]; exact isSquareMod29_mul_sq k h12
  · simpa [mul_add] using isSquareMod29_mul_sq k h20
  · have : k ^ 2 * C - k ^ 2 * u - k ^ 2 * v = k ^ 2 * (C - u - v) := by ring
    rw [this]; exact isSquareMod29_mul_sq k h21
  · simpa [mul_add] using isSquareMod29_mul_sq k h22

/-- Core finite verification for `C = 1` in `ZMod 29` (841 pairs `(u, v)` checked by `decide`). -/
private theorem lucas_mod29_center_one_bool :
    ∀ u v : ZMod 29,
      lucasAllSquaresMod29Bool 1 u v = true ↔
        (u = 0 ∧ isAllowedStepMod29 v = true) ∨ (v = 0 ∧ isAllowedStepMod29 u = true) := by
  decide

/-- Exact survivor law for center `C = 1` in `ZMod 29`: one of `u` or `v` must vanish, and the
other must lie in `{0, 5, 6, 8, 21, 23, 24}` (equivalently `1 ± t` are both squares). -/
theorem lucas_mod29_center_one_iff (u v : ZMod 29) :
    LucasAllSquaresMod29 1 u v ↔
      (u = 0 ∧ isAllowedStepMod29 v = true) ∨ (v = 0 ∧ isAllowedStepMod29 u = true) := by
  rw [← lucasAllSquaresMod29Bool_eq_true_iff]
  exact lucas_mod29_center_one_bool u v

/-- Exact survivor law for center `C = 0` in `ZMod 29`: since `-1 = 12²` is a square in `ZMod 29`,
all 9 Lucas entries are squares iff `u`, `v`, `u + v`, and `u - v` are squares. -/
theorem lucas_mod29_center_zero_iff (u v : ZMod 29) :
    LucasAllSquaresMod29 0 u v ↔
      IsSquareMod29 u ∧ IsSquareMod29 v ∧ IsSquareMod29 (u + v) ∧ IsSquareMod29 (u - v) := by
  constructor
  · rintro ⟨_, h01, _, h10, _, _, h20, _, h22⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h22
    · simpa using h20
    · simpa using h01
    · simpa using h10
  · rintro ⟨hu, hv, huv, hmuv⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using isSquareMod29_neg hu
    · simpa using huv
    · simpa using isSquareMod29_neg hv
    · simpa using hmuv
    · exact ⟨0, by ring⟩
    · have : (0 : ZMod 29) - u + v = -(u - v) := by ring
      rw [this]; exact isSquareMod29_neg hmuv
    · simpa using hv
    · have : (0 : ZMod 29) - u - v = -(u + v) := by ring
      rw [this]; exact isSquareMod29_neg huv
    · simpa using hu

/-- Exact survivor law for `(C, u) = (0, 1)` in `ZMod 29`: `v ∈ {0, 5, 6, 23, 24}`. -/
theorem lucas_mod29_center_zero_u_one_iff (v : ZMod 29) :
    LucasAllSquaresMod29 0 1 v ↔ isAllowedZeroCenterRatioMod29 v = true := by
  rw [lucas_mod29_center_zero_iff, isAllowedZeroCenterRatioMod29_iff]
  have h1 : IsSquareMod29 (1 : ZMod 29) := ⟨1, by ring⟩
  simp [h1]

/-- Exact survivor law for any nonzero center `C ≠ 0` in `ZMod 29`. -/
theorem lucas_mod29_center_ne_zero_iff {C : ZMod 29} (hC : C ≠ 0) (u v : ZMod 29) :
    LucasAllSquaresMod29 C u v ↔
      IsSquareMod29 C ∧
        ((u = 0 ∧ IsSquareMod29 (C + v) ∧ IsSquareMod29 (C - v)) ∨
         (v = 0 ∧ IsSquareMod29 (C + u) ∧ IsSquareMod29 (C - u))) := by
  constructor
  · intro h
    have hCsq : IsSquareMod29 C := h.2.2.2.2.1
    rcases hCsq with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by
      intro h0
      subst h0
      exact hC (by ring)
    rcases exists_inv_mod29 c hc0 with ⟨d, hcd⟩
    have hscaled := lucasAllSquaresMod29_mul_sq d h
    have h1 : d ^ 2 * c ^ 2 = 1 := by
      calc
        d ^ 2 * c ^ 2 = (c * d) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hcd]
        _ = 1 := by ring
    rw [h1] at hscaled
    have hcases := (lucas_mod29_center_one_iff (d ^ 2 * u) (d ^ 2 * v)).mp hscaled
    have hd_cancel : ∀ x : ZMod 29, d ^ 2 * x = 0 → x = 0 := by
      intro x hx
      calc
        x = 1 * x := by ring
        _ = (c * d) ^ 2 * x := by rw [hcd]; ring
        _ = c ^ 2 * (d ^ 2 * x) := by ring
        _ = c ^ 2 * 0 := by rw [hx]
        _ = 0 := by ring
    refine ⟨⟨c, rfl⟩, ?_⟩
    rcases hcases with ⟨hu0, _⟩ | ⟨hv0, _⟩
    · left
      exact ⟨hd_cancel u hu0, h.2.2.2.2.2.2.1, h.2.2.1⟩
    · right
      exact ⟨hd_cancel v hv0, h.2.2.2.2.2.2.2.2, h.1⟩
  · rintro ⟨hCsq, ⟨rfl, hCv, hCmv⟩ | ⟨rfl, hCu, hCmu⟩⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hCsq
      · simpa using hCv
      · exact hCmv
      · simpa using hCmv
      · exact hCsq
      · simpa using hCv
      · exact hCv
      · simpa using hCmv
      · simpa using hCsq
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hCmu
      · simpa using hCu
      · simpa using hCsq
      · simpa using hCu
      · exact hCsq
      · simpa using hCmu
      · simpa using hCsq
      · simpa using hCmu
      · exact hCu

/-- Exact universal mod-29 survivor law for all `(C, u, v) : (ZMod 29)³`. -/
theorem lucas_mod29_survivor_iff (C u v : ZMod 29) :
    LucasAllSquaresMod29 C u v ↔
      (C = 0 ∧ IsSquareMod29 u ∧ IsSquareMod29 v ∧
        IsSquareMod29 (u + v) ∧ IsSquareMod29 (u - v)) ∨
      (C ≠ 0 ∧ IsSquareMod29 C ∧
        ((u = 0 ∧ IsSquareMod29 (C + v) ∧ IsSquareMod29 (C - v)) ∨
         (v = 0 ∧ IsSquareMod29 (C + u) ∧ IsSquareMod29 (C - u)))) := by
  by_cases hC : C = 0
  · subst hC
    simp [lucas_mod29_center_zero_iff]
  · simp [hC, lucas_mod29_center_ne_zero_iff hC]

/-- The fundamental mod-29 dichotomy: if all 9 Lucas entries of `(C, u, v)` are squares in
`ZMod 29`, then at least one of `C`, `u`, or `v` is `0` in `ZMod 29`. -/
theorem lucas_mod29_dichotomy (C u v : ZMod 29) (h : LucasAllSquaresMod29 C u v) :
    C = 0 ∨ u = 0 ∨ v = 0 := by
  rcases (lucas_mod29_survivor_iff C u v).mp h with
    ⟨hC, _, _, _, _⟩ | ⟨_, _, ⟨hu, _, _⟩ | ⟨hv, _, _⟩⟩
  · exact Or.inl hC
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr hv)

/-- No `(C, u, v) ∈ (ZMod 29)³` with all three coordinates nonzero can have all 9 Lucas entries
squares in `ZMod 29`. -/
theorem lucas_mod29_not_all_nonzero {C u v : ZMod 29} (hC : C ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ LucasAllSquaresMod29 C u v := by
  intro h
  rcases lucas_mod29_dichotomy C u v h with rfl | rfl | rfl
  · exact hC rfl
  · exact hu rfl
  · exact hv rfl

/-- Equivalently, in `ZMod 29`, the product `C * u * v` always vanishes for any survivor. -/
theorem lucas_mod29_mul_eq_zero (C u v : ZMod 29) (h : LucasAllSquaresMod29 C u v) :
    C * u * v = 0 := by
  rcases lucas_mod29_dichotomy C u v h with rfl | rfl | rfl <;> ring

/-- Every integer square reduces to a square in `ZMod 29`. -/
theorem isSquareMod29_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    IsSquareMod29 (n : ZMod 29) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨(r : ZMod 29), by push_cast; rfl⟩

/-- If all 9 entries of `lucasSquare C u v` are positive integer squares, then their reductions
satisfy `LucasAllSquaresMod29`. -/
theorem lucasAllSquaresMod29_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    LucasAllSquaresMod29 (C : ZMod 29) (u : ZMod 29) (v : ZMod 29) := by
  have hent := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp h
  have h00 := isSquareMod29_of_isSquareInt (hent 0 0).2
  have h01 := isSquareMod29_of_isSquareInt (hent 0 1).2
  have h02 := isSquareMod29_of_isSquareInt (hent 0 2).2
  have h10 := isSquareMod29_of_isSquareInt (hent 1 0).2
  have h11 := isSquareMod29_of_isSquareInt (hent 1 1).2
  have h12 := isSquareMod29_of_isSquareInt (hent 1 2).2
  have h20 := isSquareMod29_of_isSquareInt (hent 2 0).2
  have h21 := isSquareMod29_of_isSquareInt (hent 2 1).2
  have h22 := isSquareMod29_of_isSquareInt (hent 2 2).2
  dsimp [Square3x3.entry, lucasSquare] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  push_cast at h00 h01 h02 h10 h11 h12 h20 h21 h22
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

/-- For any Lucas square with all 9 entries positive integer squares, `29` divides at least one of
`C`, `u`, or `v`. -/
theorem lucas_dvd_29_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (29 : ℤ) ∣ C ∨ (29 : ℤ) ∣ u ∨ (29 : ℤ) ∣ v := by
  have hmod := lucas_mod29_dichotomy (C : ZMod 29) (u : ZMod 29) (v : ZMod 29)
    (lucasAllSquaresMod29_of_allPositiveSquares C u v h)
  rcases hmod with hC | hu | hv
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd C 29).mp hC)
  · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 29).mp hu))
  · exact Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd v 29).mp hv))

/-- For any 3×3 magic square of squares in Lucas form `lucasSquare C u v`, `29` divides at least
one of `C`, `u`, or `v`. -/
theorem lucas_dvd_29_of_magic (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (29 : ℤ) ∣ C ∨ (29 : ℤ) ∣ u ∨ (29 : ℤ) ∣ v :=
  lucas_dvd_29_of_allPositiveSquares C u v h.2.2

/-- For any 3×3 magic square of squares in Lucas form `lucasSquare C u v`, `29 ∣ C * u * v`. -/
theorem lucas_dvd_29_product_of_magic (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (29 : ℤ) ∣ C * u * v := by
  have hmod := lucas_mod29_mul_eq_zero (C : ZMod 29) (u : ZMod 29) (v : ZMod 29)
    (lucasAllSquaresMod29_of_allPositiveSquares C u v h.2.2)
  have hcast : ((C * u * v : ℤ) : ZMod 29) = 0 := by
    push_cast
    exact hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (C * u * v) 29).mp hcast

/-- For any 3×3 magic square of squares `S`, `29` divides either the center `S.a11` or one of the
two diagonal steps `S.a22 - S.a11` or `S.a20 - S.a11`. -/
theorem magic_square_dvd_29 (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (29 : ℤ) ∣ S.a11 ∨ (29 : ℤ) ∣ (S.a22 - S.a11) ∨ (29 : ℤ) ∣ (S.a20 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hpos
  exact lucas_dvd_29_of_allPositiveSquares S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

end MagicSquared.Modular.Mod29
