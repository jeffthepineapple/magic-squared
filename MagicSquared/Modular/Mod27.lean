import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 27

This file performs a complete local analysis of the Lucas parametrization `lucasSquare C u v`
over `ZMod 27` and lifts the resulting universal congruence laws to `ℤ` and `IsMagicSquareOfSquares`.

## Main results

1. **Exact square characterization (`isSquare27_iff`, `isUnitSquare27_iff`)**:
   An element `x : ZMod 27` is a square iff `x.val % 3 = 1 ∨ x = 0 ∨ x = 9`, and a unit square
   iff `x.val % 3 = 1`.
2. **Complete Lucas classification over `ZMod 27` (`allLucasSquares27_iff`)**:
   All 9 Lucas entries are squares in `ZMod 27` iff either:
   - `C` is a unit square (`C.val % 3 = 1`) and `3 ∣ u`, `3 ∣ v` in `ZMod 27`, or
   - `C ∈ {0, 9}` and `u = v = 0` in `ZMod 27`.
3. **Universal `ZMod 27` congruence laws**:
   Whenever all 9 Lucas entries are squares mod 27:
   - `(3 : ZMod 27) ∣ u ∧ (3 : ZMod 27) ∣ v`,
   - `u * v * (u + v) * (u - v) = 0`, `u * v * (u + v) = 0`, `u * v * (u - v) = 0`,
   - `u ^ 3 = 0 ∧ v ^ 3 = 0`,
   - `(9 : ZMod 27) ∣ u ∨ (9 : ZMod 27) ∣ v ∨ (9 : ZMod 27) ∣ (u + v) ∨ (9 : ZMod 27) ∣ (u - v)`.
4. **Integer lifts and `IsMagicSquareOfSquares` consequences**:
   For any integer Lucas square of squares:
   - `(3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v`,
   - `(9 : ℤ) ∣ u ∨ (9 : ℤ) ∣ v ∨ (9 : ℤ) ∣ (u + v) ∨ (9 : ℤ) ∣ (u - v)`,
   - `(243 : ℤ) ∣ u * v * (u + v) * (u - v)` (in particular `27 ∣` and `9 ∣`),
   - if `(3 : ℤ) ∣ C`, then `(9 : ℤ) ∣ C ∧ (27 : ℤ) ∣ u ∧ (27 : ℤ) ∣ v`.
-/

namespace MagicSquared.Modular.Mod27

/-- An element `x : ZMod 27` is a square mod 27. -/
def IsSquare27 (x : ZMod 27) : Prop :=
  ∃ r : ZMod 27, x = r ^ 2

instance (x : ZMod 27) : Decidable (IsSquare27 x) := by
  unfold IsSquare27
  infer_instance

/-- An element `x : ZMod 27` is a unit square mod 27 (square of a unit mod 27). -/
def IsUnitSquare27 (x : ZMod 27) : Prop :=
  ∃ r : ZMod 27, r.val % 3 ≠ 0 ∧ x = r ^ 2

instance (x : ZMod 27) : Decidable (IsUnitSquare27 x) := by
  unfold IsUnitSquare27
  infer_instance

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 27`. -/
def AllLucasSquares27 (C u v : ZMod 27) : Prop :=
  IsSquare27 (C - u) ∧
  IsSquare27 (C + u + v) ∧
  IsSquare27 (C - v) ∧
  IsSquare27 (C + u - v) ∧
  IsSquare27 C ∧
  IsSquare27 (C - u + v) ∧
  IsSquare27 (C + v) ∧
  IsSquare27 (C - u - v) ∧
  IsSquare27 (C + u)

/-- Exact characterization of squares in `ZMod 27`: `x` is a square iff `x ≡ 1 (mod 3)`, `x = 0`,
or `x = 9`. -/
theorem isSquare27_iff (x : ZMod 27) :
    IsSquare27 x ↔ x.val % 3 = 1 ∨ x = 0 ∨ x = 9 := by
  revert x
  decide

/-- Exact characterization of unit squares in `ZMod 27`: `x` is a unit square iff `x ≡ 1 (mod 3)`. -/
theorem isUnitSquare27_iff (x : ZMod 27) :
    IsUnitSquare27 x ↔ x.val % 3 = 1 := by
  revert x
  decide

/-- Divisibility by `3` in `ZMod 27` is equivalent to `x.val % 3 = 0`. -/
theorem three_dvd_mod27_iff (x : ZMod 27) :
    (3 : ZMod 27) ∣ x ↔ x.val % 3 = 0 := by
  change (∃ k : ZMod 27, x = 3 * k) ↔ x.val % 3 = 0
  revert x
  decide

/-- Divisibility by `9` in `ZMod 27` is equivalent to `x.val % 9 = 0`. -/
theorem nine_dvd_mod27_iff (x : ZMod 27) :
    (9 : ZMod 27) ∣ x ↔ x.val % 9 = 0 := by
  change (∃ k : ZMod 27, x = 9 * k) ↔ x.val % 9 = 0
  revert x
  decide

/-- A single 3-term arithmetic progression `(C - u, C, C + u)` consists of squares in `ZMod 27`
iff either `C` is a unit square (`C.val % 3 = 1`) and `3 ∣ u`, or `C ∈ {0, 9}` and `u = 0`. -/
theorem lucas_pair_mod27_iff (C u : ZMod 27) :
    (IsSquare27 C ∧ IsSquare27 (C - u) ∧ IsSquare27 (C + u)) ↔
      (C.val % 3 = 1 ∧ u.val % 3 = 0) ∨ ((C = 0 ∨ C = 9) ∧ u = 0) := by
  simp only [isSquare27_iff]
  revert C u
  decide

private theorem add_sub_mod3_of_div3 (C u : ZMod 27) :
    C.val % 3 = 1 → u.val % 3 = 0 → (C - u).val % 3 = 1 ∧ (C + u).val % 3 = 1 := by
  revert C u
  decide

private theorem sum_diff_div3 (u v : ZMod 27) :
    u.val % 3 = 0 → v.val % 3 = 0 → (u + v).val % 3 = 0 ∧ (u - v).val % 3 = 0 := by
  revert u v
  decide

/-- Complete exact classification of `(C, u, v) ∈ (ZMod 27)^3` for which all 9 Lucas entries
are squares mod 27. -/
theorem allLucasSquares27_iff (C u v : ZMod 27) :
    AllLucasSquares27 C u v ↔
      (C.val % 3 = 1 ∧ u.val % 3 = 0 ∧ v.val % 3 = 0) ∨
      ((C = 0 ∨ C = 9) ∧ u = 0 ∧ v = 0) := by
  constructor
  · intro h
    rcases h with ⟨h00, _h01, h02, _h10, h11, _h12, h20, _h21, h22⟩
    have hu := (lucas_pair_mod27_iff C u).mp ⟨h11, h00, h22⟩
    have hv := (lucas_pair_mod27_iff C v).mp ⟨h11, h02, h20⟩
    rcases hu with ⟨hC1, hu0⟩ | ⟨hC09, hu0⟩
    · rcases hv with ⟨_, hv0⟩ | ⟨hC09, _⟩
      · exact Or.inl ⟨hC1, hu0, hv0⟩
      · rcases hC09 with rfl | rfl <;> exact absurd hC1 (by decide)
    · rcases hv with ⟨hC1, _⟩ | ⟨_, hv0⟩
      · rcases hC09 with rfl | rfl <;> exact absurd hC1 (by decide)
      · exact Or.inr ⟨hC09, hu0, hv0⟩
  · rintro (⟨hC1, hu0, hv0⟩ | ⟨hC09, rfl, rfl⟩)
    · have ⟨huv0, humv0⟩ := sum_diff_div3 u v hu0 hv0
      have ⟨hCmu, hCpu⟩ := add_sub_mod3_of_div3 C u hC1 hu0
      have ⟨hCmv, hCpv⟩ := add_sub_mod3_of_div3 C v hC1 hv0
      have ⟨hCm_uv, hCp_uv⟩ := add_sub_mod3_of_div3 C (u + v) hC1 huv0
      have ⟨hCm_umv, hCp_umv⟩ := add_sub_mod3_of_div3 C (u - v) hC1 humv0
      have h1 : C + u + v = C + (u + v) := by ring
      have h2 : C + u - v = C + (u - v) := by ring
      have h3 : C - u + v = C - (u - v) := by ring
      have h4 : C - u - v = C - (u + v) := by ring
      refine ⟨(isSquare27_iff _).mpr (Or.inl hCmu),
              ?_,
              (isSquare27_iff _).mpr (Or.inl hCmv),
              ?_,
              (isSquare27_iff _).mpr (Or.inl hC1),
              ?_,
              (isSquare27_iff _).mpr (Or.inl hCpv),
              ?_,
              (isSquare27_iff _).mpr (Or.inl hCpu)⟩
      · rw [h1]; exact (isSquare27_iff _).mpr (Or.inl hCp_uv)
      · rw [h2]; exact (isSquare27_iff _).mpr (Or.inl hCp_umv)
      · rw [h3]; exact (isSquare27_iff _).mpr (Or.inl hCm_umv)
      · rw [h4]; exact (isSquare27_iff _).mpr (Or.inl hCm_uv)
    · have hCsq : IsSquare27 C := (isSquare27_iff C).mpr (Or.inr hC09)
      unfold AllLucasSquares27
      simp only [sub_zero, add_zero]
      exact ⟨hCsq, hCsq, hCsq, hCsq, hCsq, hCsq, hCsq, hCsq, hCsq⟩

/-- When `C` is a unit square mod 27, all 9 Lucas entries are squares mod 27 iff `3 ∣ u` and
`3 ∣ v` in `ZMod 27`. -/
theorem allLucasSquares27_unit_iff (C u v : ZMod 27) (hC : IsUnitSquare27 C) :
    AllLucasSquares27 C u v ↔ (3 : ZMod 27) ∣ u ∧ (3 : ZMod 27) ∣ v := by
  have hC1 : C.val % 3 = 1 := (isUnitSquare27_iff C).mp hC
  rw [allLucasSquares27_iff, three_dvd_mod27_iff, three_dvd_mod27_iff]
  constructor
  · rintro (⟨_, hu, hv⟩ | ⟨hC09, _, _⟩)
    · exact ⟨hu, hv⟩
    · rcases hC09 with rfl | rfl <;> exact absurd hC1 (by decide)
  · rintro ⟨hu, hv⟩
    exact Or.inl ⟨hC1, hu, hv⟩

/-- Universal divisibility by `3` in `ZMod 27`: if all 9 Lucas entries are squares mod 27, then
`3 ∣ u` and `3 ∣ v` in `ZMod 27`. -/
theorem allLucasSquares27_three_dvd (C u v : ZMod 27) (h : AllLucasSquares27 C u v) :
    (3 : ZMod 27) ∣ u ∧ (3 : ZMod 27) ∣ v := by
  rw [three_dvd_mod27_iff, three_dvd_mod27_iff]
  rcases (allLucasSquares27_iff C u v).mp h with ⟨_, hu, hv⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨hu, hv⟩
  · decide

/-- If `3 ∣ C` in `ZMod 27` and all 9 Lucas entries are squares mod 27, then `C ∈ {0, 9}` and
`u = v = 0` in `ZMod 27`. -/
theorem allLucasSquares27_center_div3 (C u v : ZMod 27)
    (h : AllLucasSquares27 C u v) (hC : (3 : ZMod 27) ∣ C) :
    (C = 0 ∨ C = 9) ∧ u = 0 ∧ v = 0 := by
  have hC0 : C.val % 3 = 0 := (three_dvd_mod27_iff C).mp hC
  rcases (allLucasSquares27_iff C u v).mp h with ⟨hC1, _, _⟩ | hres
  · omega
  · exact hres

private theorem mod27_div3_universal_laws (u v : ZMod 27) :
    u.val % 3 = 0 → v.val % 3 = 0 →
      u * v * (u + v) * (u - v) = 0 ∧
      u * v * (u + v) = 0 ∧
      u * v * (u - v) = 0 ∧
      u ^ 3 = 0 ∧
      v ^ 3 = 0 ∧
      (u * v).val % 9 = 0 ∧
      (u.val % 9 = 0 ∨ v.val % 9 = 0 ∨ (u + v).val % 9 = 0 ∨ (u - v).val % 9 = 0) := by
  revert u v
  decide

/-- Exact universal congruence laws over `ZMod 27`: whenever all 9 Lucas entries are squares
mod 27, `u * v * (u + v) * (u - v) = 0`, `u * v * (u + v) = 0`, `u * v * (u - v) = 0`,
`u ^ 3 = 0`, `v ^ 3 = 0`, `9 ∣ u * v`, and at least one of `u, v, u + v, u - v` is divisible
by `9` in `ZMod 27`. -/
theorem allLucasSquares27_congruence_laws (C u v : ZMod 27) (h : AllLucasSquares27 C u v) :
    u * v * (u + v) * (u - v) = 0 ∧
    u * v * (u + v) = 0 ∧
    u * v * (u - v) = 0 ∧
    u ^ 3 = 0 ∧
    v ^ 3 = 0 ∧
    (9 : ZMod 27) ∣ (u * v) ∧
    ((9 : ZMod 27) ∣ u ∨ (9 : ZMod 27) ∣ v ∨ (9 : ZMod 27) ∣ (u + v) ∨ (9 : ZMod 27) ∣ (u - v)) := by
  have ⟨hu3, hv3⟩ := allLucasSquares27_three_dvd C u v h
  have hu : u.val % 3 = 0 := (three_dvd_mod27_iff u).mp hu3
  have hv : v.val % 3 = 0 := (three_dvd_mod27_iff v).mp hv3
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mod27_div3_universal_laws u v hu hv
  refine ⟨h1, h2, h3, h4, h5, (nine_dvd_mod27_iff _).mpr h6, ?_⟩
  rcases h7 with h7 | h7 | h7 | h7
  · exact Or.inl ((nine_dvd_mod27_iff _).mpr h7)
  · exact Or.inr (Or.inl ((nine_dvd_mod27_iff _).mpr h7))
  · exact Or.inr (Or.inr (Or.inl ((nine_dvd_mod27_iff _).mpr h7)))
  · exact Or.inr (Or.inr (Or.inr ((nine_dvd_mod27_iff _).mpr h7)))

/-- Universal product vanishing in `ZMod 27`: `u * v * (u + v) * (u - v) = 0`. -/
theorem allLucasSquares27_prod_eq_zero (C u v : ZMod 27) (h : AllLucasSquares27 C u v) :
    u * v * (u + v) * (u - v) = 0 :=
  (allLucasSquares27_congruence_laws C u v h).1

/-! ### Lifting to `ℤ` and `IsMagicSquareOfSquares` -/

private theorem isSquareInt_to_isSquare27 (n : ℤ) (h : IsSquareInt n) :
    IsSquare27 (n : ZMod 27) := by
  rcases h with ⟨r, rfl⟩
  exact ⟨(r : ZMod 27), by push_cast; rfl⟩

private theorem int_three_dvd_of_mod27 (n : ℤ) (h : (3 : ZMod 27) ∣ (n : ZMod 27)) :
    (3 : ℤ) ∣ n := by
  rcases h with ⟨k, hk⟩
  have h0 : ((n - 3 * (k.val : ℤ) : ℤ) : ZMod 27) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, hk]
    ring
  have h27 : (27 : ℤ) ∣ (n - 3 * (k.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp h0
  rcases h27 with ⟨m, hm⟩
  refine ⟨9 * m + (k.val : ℤ), ?_⟩
  linarith

private theorem int_nine_dvd_of_mod27 (n : ℤ) (h : (9 : ZMod 27) ∣ (n : ZMod 27)) :
    (9 : ℤ) ∣ n := by
  rcases h with ⟨k, hk⟩
  have h0 : ((n - 9 * (k.val : ℤ) : ℤ) : ZMod 27) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, hk]
    ring
  have h27 : (27 : ℤ) ∣ (n - 9 * (k.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp h0
  rcases h27 with ⟨m, hm⟩
  refine ⟨3 * m + (k.val : ℤ), ?_⟩
  linarith

/-- Reduction of an integer Lucas square of positive squares to `ZMod 27`. -/
theorem allPositiveSquares_lucas_mod27 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquares27 (C : ZMod 27) (u : ZMod 27) (v : ZMod 27) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := fun x hx => (h x hx).2
  unfold Square3x3.toList lucasSquare at hmem
  have h00 : IsSquareInt (C - u) := hmem _ (by simp)
  have h01 : IsSquareInt (C + u + v) := hmem _ (by simp)
  have h02 : IsSquareInt (C - v) := hmem _ (by simp)
  have h10 : IsSquareInt (C + u - v) := hmem _ (by simp)
  have h11 : IsSquareInt C := hmem _ (by simp)
  have h12 : IsSquareInt (C - u + v) := hmem _ (by simp)
  have h20 : IsSquareInt (C + v) := hmem _ (by simp)
  have h21 : IsSquareInt (C - u - v) := hmem _ (by simp)
  have h22 : IsSquareInt (C + u) := hmem _ (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isSquareInt_to_isSquare27 _ h00
  · simpa using isSquareInt_to_isSquare27 _ h01
  · simpa using isSquareInt_to_isSquare27 _ h02
  · simpa using isSquareInt_to_isSquare27 _ h10
  · simpa using isSquareInt_to_isSquare27 _ h11
  · simpa using isSquareInt_to_isSquare27 _ h12
  · simpa using isSquareInt_to_isSquare27 _ h20
  · simpa using isSquareInt_to_isSquare27 _ h21
  · simpa using isSquareInt_to_isSquare27 _ h22

/-- For any integer Lucas square of positive squares, `3 ∣ u` and `3 ∣ v`. -/
theorem lucas_squares_three_dvd_uv (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v := by
  have h27 := allPositiveSquares_lucas_mod27 C u v h
  have ⟨hu, hv⟩ := allLucasSquares27_three_dvd _ _ _ h27
  exact ⟨int_three_dvd_of_mod27 u hu, int_three_dvd_of_mod27 v hv⟩

/-- For any integer Lucas square of positive squares, at least one of the four Lucas step sizes
`u, v, u + v, u - v` is divisible by `9`. -/
theorem lucas_squares_nine_dvd_step (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (9 : ℤ) ∣ u ∨ (9 : ℤ) ∣ v ∨ (9 : ℤ) ∣ (u + v) ∨ (9 : ℤ) ∣ (u - v) := by
  have h27 := allPositiveSquares_lucas_mod27 C u v h
  have hstep := (allLucasSquares27_congruence_laws _ _ _ h27).2.2.2.2.2.2
  rcases hstep with hu | hv | huv | humv
  · exact Or.inl (int_nine_dvd_of_mod27 u hu)
  · exact Or.inr (Or.inl (int_nine_dvd_of_mod27 v hv))
  · refine Or.inr (Or.inr (Or.inl (int_nine_dvd_of_mod27 (u + v) ?_)))
    push_cast
    exact huv
  · refine Or.inr (Or.inr (Or.inr (int_nine_dvd_of_mod27 (u - v) ?_)))
    push_cast
    exact humv

/-- Strong integer divisibility law: for any integer Lucas square of positive squares,
`243 ∣ u * v * (u + v) * (u - v)` (strengthening `9 ∣` and `27 ∣`). -/
theorem lucas_squares_243_dvd_prod (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (243 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases lucas_squares_three_dvd_uv C u v h with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  have h3 : (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
    have hmod : a * b * (a + b) * (a - b) % 3 = 0 := by
      have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
        simp [Int.mul_emod, Int.add_emod, Int.sub_emod, ha, hb]
    exact Int.dvd_of_emod_eq_zero hmod
  rcases h3 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc
    3 * a * (3 * b) * (3 * a + 3 * b) * (3 * a - 3 * b)
        = 81 * (a * b * (a + b) * (a - b)) := by ring
    _ = 81 * (3 * k) := by rw [hk]
    _ = 243 * k := by ring

/-- Corollary: `27 ∣ u * v * (u + v) * (u - v)`. -/
theorem lucas_squares_27_dvd_prod (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (27 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  dvd_trans (by norm_num : (27 : ℤ) ∣ 243) (lucas_squares_243_dvd_prod C u v h)

/-- Corollary: `9 ∣ u * v * (u + v) * (u - v)`. -/
theorem lucas_squares_9_dvd_prod (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (9 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  dvd_trans (by norm_num : (9 : ℤ) ∣ 243) (lucas_squares_243_dvd_prod C u v h)

/-- Mod-27 strengthening for centers divisible by `3`: if `3 ∣ C`, then `9 ∣ C`, `27 ∣ u`,
and `27 ∣ v`. -/
theorem lucas_squares_center_div3_forces_27_dvd_uv (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : (3 : ℤ) ∣ C) :
    (9 : ℤ) ∣ C ∧ (27 : ℤ) ∣ u ∧ (27 : ℤ) ∣ v := by
  have h27 := allPositiveSquares_lucas_mod27 C u v h
  have hC3 : (3 : ZMod 27) ∣ (C : ZMod 27) := by
    rcases hC with ⟨k, rfl⟩
    exact ⟨(k : ZMod 27), by push_cast; rfl⟩
  have ⟨hC09, hu0, hv0⟩ := allLucasSquares27_center_div3 _ _ _ h27 hC3
  have hC9 : (9 : ℤ) ∣ C := by
    refine int_nine_dvd_of_mod27 C ?_
    rcases hC09 with h0 | h9
    · rw [h0]; exact dvd_zero 9
    · rw [h9]
  have hu27 : (27 : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 27).mp hu0
  have hv27 : (27 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 27).mp hv0
  exact ⟨hC9, hu27, hv27⟩

/-- Combined mod-27 local laws for any `IsMagicSquareOfSquares S` in terms of its center
`C = S.a11` and Lucas steps `u = S.a22 - S.a11`, `v = S.a20 - S.a11`. -/
theorem magic_square_mod27_laws (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    let C := S.a11
    let u := S.a22 - S.a11
    let v := S.a20 - S.a11
    (3 : ℤ) ∣ u ∧
    (3 : ℤ) ∣ v ∧
    ((9 : ℤ) ∣ u ∨ (9 : ℤ) ∣ v ∨ (9 : ℤ) ∣ (u + v) ∨ (9 : ℤ) ∣ (u - v)) ∧
    (243 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    ((3 : ℤ) ∣ C → (9 : ℤ) ∣ C ∧ (27 : ℤ) ∣ u ∧ (27 : ℤ) ∣ v) := by
  rcases h with ⟨⟨M, hM⟩, _hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  have hpos' : AllPositiveSquares (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) := by
    rwa [← hS]
  have ⟨hu3, hv3⟩ := lucas_squares_three_dvd_uv _ _ _ hpos'
  exact ⟨hu3, hv3,
    lucas_squares_nine_dvd_step _ _ _ hpos',
    lucas_squares_243_dvd_prod _ _ _ hpos',
    lucas_squares_center_div3_forces_27_dvd_uv _ _ _ hpos'⟩

end MagicSquared.Modular.Mod27
