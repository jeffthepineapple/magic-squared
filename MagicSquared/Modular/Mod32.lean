import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local `ZMod 32` Analysis for 3×3 Magic Squares of Squares

This file performs an exhaustive local analysis of the Lucas parametrization `lucasSquare C u v`
over `ZMod 32` and lifts the resulting congruence laws to `ℤ`.

## Key Results

1. **Squares and odd squares in `ZMod 32`**:
   - The squares in `ZMod 32` are `{0, 1, 4, 9, 16, 17, 25}`.
   - The odd squares in `ZMod 32` are `{1, 9, 17, 25}`, which is the entire residue class
     `1 (mod 8)` inside `ZMod 32`.

2. **Exact surviving congruence law over `ZMod 32` (for odd center `C`)**:
   - When `C` is an odd square in `ZMod 32`, all 9 Lucas entries are squares in `ZMod 32`
     (equivalently, all 9 are odd squares in `ZMod 32`) **if and only if**
     `4 * u = 0 ∧ 4 * v = 0` in `ZMod 32` (i.e., `u, v ∈ {0, 8, 16, 24}`).
   - All `4 × 4 × 4 = 64` triples `(C, u, v)` with `C ∈ {1, 9, 17, 25}` and
     `u, v ∈ {0, 8, 16, 24}` survive modulo 32; thus `ZMod 32` imposes no local obstruction on
     `(u, v)` beyond `8 ∣ u` and `8 ∣ v` in the primitive (odd-center) case.

3. **Additional `ZMod 32` laws and lifts to `ℤ`**:
   - For *any* center `C` (odd or even), `AllPositiveSquares (lucasSquare C u v)` forces
     `8 ∣ u` and `8 ∣ v`, and consequently the mod-16 step dichotomy:
     `16 ∣ u ∨ 16 ∣ v ∨ (16 ∣ (u + v) ∧ 16 ∣ (u - v))` (so at least one of the four Lucas
     step sizes is divisible by 16).
   - If `C` is odd, all 9 entries of `lucasSquare C u v` satisfy `x % 8 = 1` (and cast to odd
     squares in `ZMod 32`).
   - If `C` is even, `AllPositiveSquares (lucasSquare C u v)` forces `16 ∣ u` and `16 ∣ v`;
     moreover, if `C % 32 = 4`, it forces `32 ∣ u` and `32 ∣ v`.
-/

namespace MagicSquared.Modular.Mod32

/-- Decidable Boolean check for squares in `ZMod 32`: `{0, 1, 4, 9, 16, 17, 25}`. -/
def isSq32 (x : ZMod 32) : Bool :=
  x == 0 || x == 1 || x == 4 || x == 9 || x == 16 || x == 17 || x == 25

/-- Decidable Boolean check for odd squares in `ZMod 32`: `{1, 9, 17, 25}`. -/
def isOddSq32 (x : ZMod 32) : Bool :=
  x == 1 || x == 9 || x == 17 || x == 25

/-- Decidable Boolean check that all 9 entries of the Lucas square `(C, u, v)` are squares
in `ZMod 32`. -/
def allLucasSq32 (C u v : ZMod 32) : Bool :=
  isSq32 (C - u) &&
  isSq32 (C + u + v) &&
  isSq32 (C - v) &&
  isSq32 (C + u - v) &&
  isSq32 C &&
  isSq32 (C - u + v) &&
  isSq32 (C + v) &&
  isSq32 (C - u - v) &&
  isSq32 (C + u)

/-- Decidable Boolean check that all 9 entries of the Lucas square `(C, u, v)` are odd squares
in `ZMod 32`. -/
def allLucasOddSq32 (C u v : ZMod 32) : Bool :=
  isOddSq32 (C - u) &&
  isOddSq32 (C + u + v) &&
  isOddSq32 (C - v) &&
  isOddSq32 (C + u - v) &&
  isOddSq32 C &&
  isOddSq32 (C - u + v) &&
  isOddSq32 (C + v) &&
  isOddSq32 (C - u - v) &&
  isOddSq32 (C + u)

/-! ### Finite-domain characterization over `ZMod 32` -/

/-- `isSq32 x = true` iff `x` is a square in `ZMod 32`. -/
theorem isSq32_iff_exists_sq (x : ZMod 32) :
    isSq32 x = true ↔ ∃ r : ZMod 32, x = r ^ 2 := by
  decide +revert

/-- Every square in `ZMod 32` satisfies `isSq32`. -/
theorem isSq32_sq (r : ZMod 32) : isSq32 (r ^ 2) = true := by
  decide +revert

/-- `isOddSq32 x = true` iff `x ∈ {1, 9, 17, 25}` in `ZMod 32`. -/
theorem isOddSq32_iff_mem (x : ZMod 32) :
    isOddSq32 x = true ↔ x = 1 ∨ x = 9 ∨ x = 17 ∨ x = 25 := by
  decide +revert

/-- An element of `ZMod 32` is an odd square iff it is a square and `16 * x ≠ 0` (i.e. odd). -/
theorem isOddSq32_iff_sq_and_odd (x : ZMod 32) :
    isOddSq32 x = true ↔ isSq32 x = true ∧ 16 * x ≠ 0 := by
  decide +revert

/-- Every odd square in `ZMod 32` is a square in `ZMod 32`. -/
theorem isSq32_of_isOddSq32 (x : ZMod 32) :
    isOddSq32 x = true → isSq32 x = true := by
  decide +revert

/-- 3-term AP lemma over `ZMod 32`: if `C - x`, `C`, `C + x` are all squares in `ZMod 32`,
then `4 * x = 0` (i.e. `x ∈ {0, 8, 16, 24}`). -/
theorem ap3_isSq32_forces_mod8 :
    ∀ C x : ZMod 32, isSq32 (C - x) = true → isSq32 C = true → isSq32 (C + x) = true →
      4 * x = 0 := by
  decide

/-- 3-term AP lemma for even-square centers in `ZMod 32`: if `C ∈ {0, 4, 16}` and `C ± x`
are squares in `ZMod 32`, then `2 * x = 0` (i.e. `x ∈ {0, 16}`). -/
theorem ap3_evenCenter_isSq32_forces_mod16 :
    ∀ C x : ZMod 32, isSq32 C = true → isOddSq32 C = false →
      isSq32 (C - x) = true → isSq32 (C + x) = true → 2 * x = 0 := by
  decide

/-- 3-term AP lemma for center `C = 4` in `ZMod 32`: if `4 - x` and `4 + x` are squares in
`ZMod 32`, then `x = 0`. -/
theorem ap3_center4_isSq32_forces_mod32 :
    ∀ x : ZMod 32, isSq32 (4 - x) = true → isSq32 (4 + x) = true → x = 0 := by
  decide

/-- The set of odd squares `{1, 9, 17, 25}` in `ZMod 32` is closed under addition of any
element `x` with `4 * x = 0`. -/
theorem isOddSq32_add_of_four_mul_eq_zero :
    ∀ C x : ZMod 32, isOddSq32 C = true → 4 * x = 0 → isOddSq32 (C + x) = true := by
  decide

/-- The set of odd squares `{1, 9, 17, 25}` in `ZMod 32` is closed under subtraction of any
element `x` with `4 * x = 0`. -/
theorem isOddSq32_sub_of_four_mul_eq_zero :
    ∀ C x : ZMod 32, isOddSq32 C = true → 4 * x = 0 → isOddSq32 (C - x) = true := by
  decide

/-- Two-variable mod-16 dichotomy over `ZMod 32`: if `4 * u = 0` and `4 * v = 0`, then
`2 * u = 0`, or `2 * v = 0`, or both `2 * (u + v) = 0` and `2 * (u - v) = 0`. -/
theorem mod16_dichotomy_of_four_mul_eq_zero :
    ∀ u v : ZMod 32, 4 * u = 0 → 4 * v = 0 →
      2 * u = 0 ∨ 2 * v = 0 ∨ (2 * (u + v) = 0 ∧ 2 * (u - v) = 0) := by
  decide

/-- Unconditionally (for any center `C : ZMod 32`, odd or even), all 9 Lucas entries being
squares in `ZMod 32` forces `4 * u = 0` and `4 * v = 0` (equivalently `8 ∣ u` and `8 ∣ v`). -/
theorem lucas_allSq32_forces_mod8 (C u v : ZMod 32) (h : allLucasSq32 C u v = true) :
    4 * u = 0 ∧ 4 * v = 0 := by
  simp only [allLucasSq32, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, _h01⟩, h02⟩, _h10⟩, h11⟩, _h12⟩, h20⟩, _h21⟩, h22⟩
  exact ⟨ap3_isSq32_forces_mod8 C u h00 h11 h22, ap3_isSq32_forces_mod8 C v h02 h11 h20⟩

/-- Exact surviving congruence law over `ZMod 32` for odd-square centers and odd-square entries:
when `C ∈ {1, 9, 17, 25}`, all 9 Lucas entries are odd squares in `ZMod 32` if and only if
`4 * u = 0 ∧ 4 * v = 0` (i.e. `u, v ∈ {0, 8, 16, 24}`). -/
theorem lucas_oddCenter_allOddSq32_iff (C u v : ZMod 32) (hC : isOddSq32 C = true) :
    allLucasOddSq32 C u v = true ↔ 4 * u = 0 ∧ 4 * v = 0 := by
  constructor
  · intro h
    simp only [allLucasOddSq32, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, _h01⟩, h02⟩, _h10⟩, h11⟩, _h12⟩, h20⟩, _h21⟩, h22⟩
    exact ⟨ap3_isSq32_forces_mod8 C u (isSq32_of_isOddSq32 _ h00) (isSq32_of_isOddSq32 _ h11)
        (isSq32_of_isOddSq32 _ h22),
      ap3_isSq32_forces_mod8 C v (isSq32_of_isOddSq32 _ h02) (isSq32_of_isOddSq32 _ h11)
        (isSq32_of_isOddSq32 _ h20)⟩
  · rintro ⟨hu, hv⟩
    have huv : 4 * (u + v) = 0 := by
      calc 4 * (u + v) = 4 * u + 4 * v := by ring
      _ = 0 + 0 := by rw [hu, hv]
      _ = 0 := by ring
    have hsub : 4 * (u - v) = 0 := by
      calc 4 * (u - v) = 4 * u - 4 * v := by ring
      _ = 0 - 0 := by rw [hu, hv]
      _ = 0 := by ring
    have h00 : isOddSq32 (C - u) = true := isOddSq32_sub_of_four_mul_eq_zero C u hC hu
    have h01 : isOddSq32 (C + u + v) = true := by
      rw [add_assoc]
      exact isOddSq32_add_of_four_mul_eq_zero C (u + v) hC huv
    have h02 : isOddSq32 (C - v) = true := isOddSq32_sub_of_four_mul_eq_zero C v hC hv
    have h10 : isOddSq32 (C + u - v) = true := by
      rw [add_sub_assoc]
      exact isOddSq32_add_of_four_mul_eq_zero C (u - v) hC hsub
    have h12 : isOddSq32 (C - u + v) = true := by
      have heq : C - u + v = C - (u - v) := by ring
      rw [heq]
      exact isOddSq32_sub_of_four_mul_eq_zero C (u - v) hC hsub
    have h20 : isOddSq32 (C + v) = true := isOddSq32_add_of_four_mul_eq_zero C v hC hv
    have h21 : isOddSq32 (C - u - v) = true := by
      rw [sub_sub]
      exact isOddSq32_sub_of_four_mul_eq_zero C (u + v) hC huv
    have h22 : isOddSq32 (C + u) = true := isOddSq32_add_of_four_mul_eq_zero C u hC hu
    simp [allLucasOddSq32, h00, h01, h02, h10, hC, h12, h20, h21, h22]

/-- Exact surviving congruence law over `ZMod 32` for odd-square centers:
when `C ∈ {1, 9, 17, 25}`, all 9 Lucas entries are squares in `ZMod 32` if and only if
`4 * u = 0 ∧ 4 * v = 0` (i.e. `u, v ∈ {0, 8, 16, 24}`). -/
theorem lucas_oddCenter_allSq32_iff (C u v : ZMod 32) (hC : isOddSq32 C = true) :
    allLucasSq32 C u v = true ↔ 4 * u = 0 ∧ 4 * v = 0 := by
  constructor
  · exact lucas_allSq32_forces_mod8 C u v
  · intro h
    have hodd := (lucas_oddCenter_allOddSq32_iff C u v hC).mpr h
    simp only [allLucasOddSq32, Bool.and_eq_true] at hodd
    rcases hodd with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩
    simp [allLucasSq32,
      isSq32_of_isOddSq32 _ h00, isSq32_of_isOddSq32 _ h01, isSq32_of_isOddSq32 _ h02,
      isSq32_of_isOddSq32 _ h10, isSq32_of_isOddSq32 _ h11, isSq32_of_isOddSq32 _ h12,
      isSq32_of_isOddSq32 _ h20, isSq32_of_isOddSq32 _ h21, isSq32_of_isOddSq32 _ h22]

/-- For an odd-square center `C` in `ZMod 32`, requiring all 9 Lucas entries to be squares
automatically forces all 9 entries to be odd squares. -/
theorem lucas_oddCenter_allSq32_iff_allOddSq32 (C u v : ZMod 32) (hC : isOddSq32 C = true) :
    allLucasSq32 C u v = true ↔ allLucasOddSq32 C u v = true := by
  rw [lucas_oddCenter_allSq32_iff C u v hC, lucas_oddCenter_allOddSq32_iff C u v hC]

/-- Mod-16 step dichotomy over `ZMod 32`: whenever all 9 Lucas entries are squares in `ZMod 32`,
at least one of `u`, `v`, or both `u + v` and `u - v` satisfies `2 * x = 0` in `ZMod 32`
(corresponding to divisibility by `16` in `ℤ`). -/
theorem lucas_allSq32_step_mod16_dichotomy (C u v : ZMod 32) (h : allLucasSq32 C u v = true) :
    2 * u = 0 ∨ 2 * v = 0 ∨ (2 * (u + v) = 0 ∧ 2 * (u - v) = 0) := by
  have ⟨hu, hv⟩ := lucas_allSq32_forces_mod8 C u v h
  exact mod16_dichotomy_of_four_mul_eq_zero u v hu hv

/-- For an even-square center `C ∈ {0, 4, 16}` in `ZMod 32`, all 9 Lucas entries being squares
in `ZMod 32` forces `2 * u = 0` and `2 * v = 0` (corresponding to `16 ∣ u` and `16 ∣ v`). -/
theorem lucas_evenCenter_allSq32_forces_mod16 (C u v : ZMod 32)
    (hC : isSq32 C = true) (hCnotOdd : isOddSq32 C = false)
    (h : allLucasSq32 C u v = true) :
    2 * u = 0 ∧ 2 * v = 0 := by
  simp only [allLucasSq32, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, _h01⟩, h02⟩, _h10⟩, _h11⟩, _h12⟩, h20⟩, _h21⟩, h22⟩
  exact ⟨ap3_evenCenter_isSq32_forces_mod16 C u hC hCnotOdd h00 h22,
    ap3_evenCenter_isSq32_forces_mod16 C v hC hCnotOdd h02 h20⟩

/-- For `C = 4` in `ZMod 32`, all 9 Lucas entries being squares in `ZMod 32` forces
`u = 0` and `v = 0` in `ZMod 32` (corresponding to `32 ∣ u` and `32 ∣ v`). -/
theorem lucas_center4_allSq32_forces_mod32 (u v : ZMod 32) (h : allLucasSq32 4 u v = true) :
    u = 0 ∧ v = 0 := by
  simp only [allLucasSq32, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00, _h01⟩, h02⟩, _h10⟩, _h11⟩, _h12⟩, h20⟩, _h21⟩, h22⟩
  exact ⟨ap3_center4_isSq32_forces_mod32 u h00 h22, ap3_center4_isSq32_forces_mod32 v h02 h20⟩

/-! ### Lifting lemmas from `ZMod 32` to `ℤ` -/

/-- Any integer square casts to a `ZMod 32` square satisfying `isSq32`. -/
theorem intCast_isSq32_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    isSq32 (n : ZMod 32) = true := by
  rcases h with ⟨r, rfl⟩
  push_cast
  exact isSq32_sq (r : ZMod 32)

/-- Any positive integer square casts to a `ZMod 32` square satisfying `isSq32`. -/
theorem intCast_isSq32_of_isPosSquare {n : ℤ} (h : IsPosSquare n) :
    isSq32 (n : ZMod 32) = true :=
  intCast_isSq32_of_isSquareInt h.2

/-- An integer `x` with `4 * (x : ZMod 32) = 0` is divisible by `8`. -/
theorem dvd_eight_of_four_mul_eq_zero {x : ℤ} (h : (4 : ZMod 32) * (x : ZMod 32) = 0) :
    (8 : ℤ) ∣ x := by
  have hcast : ((4 * x : ℤ) : ZMod 32) = 0 := by
    push_cast
    exact h
  have hdvd : (32 : ℤ) ∣ 4 * x := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * x) 32).mp hcast
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-- An integer `x` with `2 * (x : ZMod 32) = 0` is divisible by `16`. -/
theorem dvd_sixteen_of_two_mul_eq_zero {x : ℤ} (h : (2 : ZMod 32) * (x : ZMod 32) = 0) :
    (16 : ℤ) ∣ x := by
  have hcast : ((2 * x : ℤ) : ZMod 32) = 0 := by
    push_cast
    exact h
  have hdvd : (32 : ℤ) ∣ 2 * x := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x) 32).mp hcast
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-- An integer `x` with `(x : ZMod 32) = 0` is divisible by `32`. -/
theorem dvd_thirtytwo_of_cast_eq_zero {x : ℤ} (h : (x : ZMod 32) = 0) :
    (32 : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 32).mp h

/-- An integer `x` divisible by `8` satisfies `4 * (x : ZMod 32) = 0`. -/
theorem four_mul_cast_eq_zero_of_dvd_eight {x : ℤ} (h : (8 : ℤ) ∣ x) :
    (4 : ZMod 32) * (x : ZMod 32) = 0 := by
  rcases h with ⟨k, rfl⟩
  have hcast : ((4 * (8 * k) : ℤ) : ZMod 32) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * (8 * k)) 32).mpr ⟨k, by ring⟩
  simpa [Int.cast_mul, Int.cast_ofNat] using hcast

/-- An integer `x` with `16 * (x : ZMod 32) = 0` is even. -/
theorem dvd_two_of_sixteen_mul_eq_zero {x : ℤ} (h : (16 : ZMod 32) * (x : ZMod 32) = 0) :
    (2 : ℤ) ∣ x := by
  have hcast : ((16 * x : ℤ) : ZMod 32) = 0 := by
    push_cast
    exact h
  have hdvd : (32 : ℤ) ∣ 16 * x := (ZMod.intCast_zmod_eq_zero_iff_dvd (16 * x) 32).mp hcast
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-- An even integer `x` satisfies `16 * (x : ZMod 32) = 0`. -/
theorem sixteen_mul_cast_eq_zero_of_dvd_two {x : ℤ} (h : (2 : ℤ) ∣ x) :
    (16 : ZMod 32) * (x : ZMod 32) = 0 := by
  rcases h with ⟨k, rfl⟩
  have hcast : ((16 * (2 * k) : ℤ) : ZMod 32) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (16 * (2 * k)) 32).mpr ⟨k, by ring⟩
  simpa [Int.cast_mul, Int.cast_ofNat] using hcast

/-- An odd integer square casts to an odd square in `ZMod 32`. -/
theorem intCast_isOddSq32_of_odd_isSquareInt {n : ℤ} (hsq : IsSquareInt n) (hodd : ¬ (2 : ℤ) ∣ n) :
    isOddSq32 (n : ZMod 32) = true := by
  rw [isOddSq32_iff_sq_and_odd]
  refine ⟨intCast_isSq32_of_isSquareInt hsq, ?_⟩
  intro h0
  exact hodd (dvd_two_of_sixteen_mul_eq_zero h0)

/-- An even integer square casts to a non-odd square in `ZMod 32`. -/
theorem intCast_isOddSq32_false_of_even {n : ℤ} (heven : (2 : ℤ) ∣ n) :
    isOddSq32 (n : ZMod 32) = false := by
  cases h : isOddSq32 (n : ZMod 32)
  · rfl
  · exfalso
    have hodd : (16 : ZMod 32) * (n : ZMod 32) ≠ 0 := ((isOddSq32_iff_sq_and_odd _).mp h).2
    exact hodd (sixteen_mul_cast_eq_zero_of_dvd_two heven)

/-- If `(n : ZMod 32)` satisfies `isOddSq32`, then `n % 8 = 1`. -/
theorem mod_eight_eq_one_of_isOddSq32 {n : ℤ} (h : isOddSq32 (n : ZMod 32) = true) :
    n % 8 = 1 := by
  have hmem := (isOddSq32_iff_mem (n : ZMod 32)).mp h
  rcases hmem with h1 | h9 | h17 | h25
  · have hd : (32 : ℤ) ∣ (n - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 1) 32).mp
      push_cast
      rw [h1, sub_self]
    rcases hd with ⟨k, hk⟩
    omega
  · have hd : (32 : ℤ) ∣ (n - 9) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 9) 32).mp
      push_cast
      rw [h9, sub_self]
    rcases hd with ⟨k, hk⟩
    omega
  · have hd : (32 : ℤ) ∣ (n - 17) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 17) 32).mp
      push_cast
      rw [h17, sub_self]
    rcases hd with ⟨k, hk⟩
    omega
  · have hd : (32 : ℤ) ∣ (n - 25) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (n - 25) 32).mp
      push_cast
      rw [h25, sub_self]
    rcases hd with ⟨k, hk⟩
    omega

/-- Conversely, any integer `n` with `n % 8 = 1` casts to an odd square in `ZMod 32`. -/
theorem isOddSq32_of_mod_eight_eq_one {n : ℤ} (h : n % 8 = 1) :
    isOddSq32 (n : ZMod 32) = true := by
  have hmod32 : n % 32 = 1 ∨ n % 32 = 9 ∨ n % 32 = 17 ∨ n % 32 = 25 := by omega
  rw [isOddSq32_iff_mem]
  rcases hmod32 with h1 | h9 | h17 | h25
  · left
    have hd : (32 : ℤ) ∣ (n - 1) := ⟨n / 32, by omega⟩
    have hz : ((n - 1 : ℤ) : ZMod 32) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mpr hd
    push_cast at hz
    exact sub_eq_zero.mp hz
  · right; left
    have hd : (32 : ℤ) ∣ (n - 9) := ⟨n / 32, by omega⟩
    have hz : ((n - 9 : ℤ) : ZMod 32) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mpr hd
    push_cast at hz
    exact sub_eq_zero.mp hz
  · right; right; left
    have hd : (32 : ℤ) ∣ (n - 17) := ⟨n / 32, by omega⟩
    have hz : ((n - 17 : ℤ) : ZMod 32) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mpr hd
    push_cast at hz
    exact sub_eq_zero.mp hz
  · right; right; right
    have hd : (32 : ℤ) ∣ (n - 25) := ⟨n / 32, by omega⟩
    have hz : ((n - 25 : ℤ) : ZMod 32) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mpr hd
    push_cast at hz
    exact sub_eq_zero.mp hz

/-- If all 9 entries of `lucasSquare C u v` are positive squares, then `(C, u, v)` cast to
`ZMod 32` satisfies `allLucasSq32`. -/
theorem allLucasSq32_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    allLucasSq32 (C : ZMod 32) (u : ZMod 32) (v : ZMod 32) = true := by
  have h00 : isSq32 ((C - u : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h01 : isSq32 ((C + u + v : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h02 : isSq32 ((C - v : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h10 : isSq32 ((C + u - v : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h11 : isSq32 ((C : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h12 : isSq32 ((C - u + v : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h20 : isSq32 ((C + v : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h21 : isSq32 ((C - u - v : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  have h22 : isSq32 ((C + u : ℤ) : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h _ (by simp [lucasSquare, Square3x3.toList]))
  push_cast at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp [allLucasSq32, h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-! ### Main integer congruence theorems lifted from `ZMod 32` -/

/-- In any Lucas square of positive squares, `8 ∣ u` and `8 ∣ v`. -/
theorem lucas_allPositiveSquares_div8 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (8 : ℤ) ∣ u ∧ (8 : ℤ) ∣ v := by
  have h32 := allLucasSq32_of_allPositiveSquares C u v h
  have ⟨hu, hv⟩ := lucas_allSq32_forces_mod8 (C : ZMod 32) (u : ZMod 32) (v : ZMod 32) h32
  exact ⟨dvd_eight_of_four_mul_eq_zero hu, dvd_eight_of_four_mul_eq_zero hv⟩

/-- Mod-16 step dichotomy over `ℤ`: in any Lucas square of positive squares, either
`16 ∣ u`, or `16 ∣ v`, or both `16 ∣ (u + v)` and `16 ∣ (u - v)` (i.e. `u ≡ v (mod 16)`). -/
theorem lucas_allPositiveSquares_step_div16 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (16 : ℤ) ∣ u ∨ (16 : ℤ) ∣ v ∨ ((16 : ℤ) ∣ (u + v) ∧ (16 : ℤ) ∣ (u - v)) := by
  have h32 := allLucasSq32_of_allPositiveSquares C u v h
  have hdic := lucas_allSq32_step_mod16_dichotomy (C : ZMod 32) (u : ZMod 32) (v : ZMod 32) h32
  rcases hdic with hu | hv | ⟨hsum, hdiff⟩
  · exact Or.inl (dvd_sixteen_of_two_mul_eq_zero hu)
  · exact Or.inr (Or.inl (dvd_sixteen_of_two_mul_eq_zero hv))
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · apply dvd_sixteen_of_two_mul_eq_zero
      push_cast
      exact hsum
    · apply dvd_sixteen_of_two_mul_eq_zero
      push_cast
      exact hdiff

/-- If `lucasSquare C u v` has all positive squares and an odd center `C`, then all 9 entries
satisfy `x % 8 = 1` (and cast to odd squares `{1, 9, 17, 25}` in `ZMod 32`). -/
theorem lucas_allPositiveSquares_oddCenter_entries_mod8 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hodd : ¬ (2 : ℤ) ∣ C) :
    ∀ x ∈ (lucasSquare C u v).toList, x % 8 = 1 := by
  have h32 := allLucasSq32_of_allPositiveSquares C u v h
  have hCsq : IsSquareInt C := (h C (by simp [lucasSquare, Square3x3.toList])).2
  have hCodd : isOddSq32 (C : ZMod 32) = true := intCast_isOddSq32_of_odd_isSquareInt hCsq hodd
  have hallOdd : allLucasOddSq32 (C : ZMod 32) (u : ZMod 32) (v : ZMod 32) = true :=
    (lucas_oddCenter_allSq32_iff_allOddSq32 _ _ _ hCodd).mp h32
  simp only [allLucasOddSq32, Bool.and_eq_true] at hallOdd
  rcases hallOdd with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩
  intro x hx
  simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h00)
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h01)
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h02)
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h10)
  · exact mod_eight_eq_one_of_isOddSq32 h11
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h12)
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h20)
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h21)
  · exact mod_eight_eq_one_of_isOddSq32 (by push_cast; exact h22)

/-- If `lucasSquare C u v` has all positive squares and an even center `C`, then
`16 ∣ u` and `16 ∣ v`. -/
theorem lucas_allPositiveSquares_evenCenter_div16 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (heven : (2 : ℤ) ∣ C) :
    (16 : ℤ) ∣ u ∧ (16 : ℤ) ∣ v := by
  have h32 := allLucasSq32_of_allPositiveSquares C u v h
  have hCsq : isSq32 (C : ZMod 32) = true :=
    intCast_isSq32_of_isPosSquare (h C (by simp [lucasSquare, Square3x3.toList]))
  have hCnotOdd : isOddSq32 (C : ZMod 32) = false := intCast_isOddSq32_false_of_even heven
  have ⟨hu, hv⟩ :=
    lucas_evenCenter_allSq32_forces_mod16 (C : ZMod 32) (u : ZMod 32) (v : ZMod 32)
      hCsq hCnotOdd h32
  exact ⟨dvd_sixteen_of_two_mul_eq_zero hu, dvd_sixteen_of_two_mul_eq_zero hv⟩

/-- If `lucasSquare C u v` has all positive squares and `C % 32 = 4`, then
`32 ∣ u` and `32 ∣ v`. -/
theorem lucas_allPositiveSquares_center4_mod32_div32 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : C % 32 = 4) :
    (32 : ℤ) ∣ u ∧ (32 : ℤ) ∣ v := by
  have h32 := allLucasSq32_of_allPositiveSquares C u v h
  have hC4 : (C : ZMod 32) = 4 := by
    have hd : (32 : ℤ) ∣ (C - 4) := ⟨C / 32, by omega⟩
    have hz : ((C - 4 : ℤ) : ZMod 32) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mpr hd
    push_cast at hz
    exact sub_eq_zero.mp hz
  rw [hC4] at h32
  have ⟨hu, hv⟩ := lucas_center4_allSq32_forces_mod32 (u : ZMod 32) (v : ZMod 32) h32
  exact ⟨dvd_thirtytwo_of_cast_eq_zero hu, dvd_thirtytwo_of_cast_eq_zero hv⟩

/-- Sharpness / completeness of the `ZMod 32` local law for odd centers:
for ANY integers `C, u, v` with `C % 8 = 1`, `8 ∣ u`, and `8 ∣ v`, all 9 Lucas entries
are odd squares modulo 32. Hence `ZMod 32` yields no further local obstruction on `(u, v)`. -/
theorem lucas_mod32_sharpness (C u v : ℤ)
    (hC : C % 8 = 1) (hu : (8 : ℤ) ∣ u) (hv : (8 : ℤ) ∣ v) :
    allLucasOddSq32 (C : ZMod 32) (u : ZMod 32) (v : ZMod 32) = true := by
  have hCodd : isOddSq32 (C : ZMod 32) = true := isOddSq32_of_mod_eight_eq_one hC
  exact (lucas_oddCenter_allOddSq32_iff _ _ _ hCodd).mpr
    ⟨four_mul_cast_eq_zero_of_dvd_eight hu, four_mul_cast_eq_zero_of_dvd_eight hv⟩

/-- Convenience wrapper for `IsMagicSquareOfSquares (lucasSquare C u v)`:
`8 ∣ u`, `8 ∣ v`, and the mod-16 step dichotomy holds. -/
theorem isMagicSquareOfSquares_lucas_mod32 (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (8 : ℤ) ∣ u ∧ (8 : ℤ) ∣ v ∧
      ((16 : ℤ) ∣ u ∨ (16 : ℤ) ∣ v ∨ ((16 : ℤ) ∣ (u + v) ∧ (16 : ℤ) ∣ (u - v))) := by
  have hdiv8 := lucas_allPositiveSquares_div8 C u v h.2.2
  have hdiv16 := lucas_allPositiveSquares_step_div16 C u v h.2.2
  exact ⟨hdiv8.1, hdiv8.2, hdiv16⟩

end MagicSquared.Modular.Mod32
