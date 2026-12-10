import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Modulo 9 Obstructions and Divisibility Laws for 3×3 Magic Squares of Cubes

Every integer cube lies in `{0, 1, 8}` modulo `9` (`r ^ 3 ≡ 0, ±1 (mod 9)`). Because `{8, 0, 1}`
consists of three consecutive residues in `ZMod 9`, any 3-term arithmetic progression
`(C - s, C, C + s)` of cubes in `ZMod 9` with `C ∈ {1, 8}` forces `s = 0`, while `C = 0`
restricts `u, v, u + v, u - v` to `{0, 1, 8}` and therefore forces `u = 0 ∨ v = 0`.

## Main Results
- `isCubeMod9_iff`, `lucasAllCubesMod9_iff`: Exact classification of all 7 surviving triples in
  `(ZMod 9) ^ 3` (`(0, 0, 0)`, `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)`).
- `lucas_cubes_mod9_classification`: Exact 4-branch integer classification for any
  `S = lucasSquare C u v` whose 9 entries are integer cubes, upgrading `0 mod 9` coordinates to
  `27 ∣` whenever `3 ∣ C`.
- `lucas_cubes_of_not_three_dvd_center`, `lucas_cubes_of_three_dvd_center`,
  `lucas_cubes_universal_divisibility`: Unconditional divisibility laws (`9 ∣ C * u`, `9 ∣ C * v`,
  `27 ∣ u * v`, `27 ∣ u * v * (u + v) * (u - v)`, and `19683 ∣ u * v * (u + v) * (u - v)` when
  `¬ 3 ∣ C`).
- `magic_cubes_sum_dvd_iff`, `magic_cubes_summary`: Exact laws on `M = 3 * C`, including
  `M % 27 ∈ {0, 3, 24}`, `27 ∣ M * u`, `27 ∣ M * v`, and `(9 : ℤ) ∣ M ↔ (81 : ℤ) ∣ M`.
-/

namespace MagicSquared.Modular.ModCubesObstruction

/-! ### Part 1: Exact `ZMod 9` Cube Classification -/

/-- An element `x : ZMod 9` is a cube in `ZMod 9`. -/
def IsCubeMod9 (x : ZMod 9) : Prop :=
  ∃ r : ZMod 9, x = r ^ 3

instance instDecidableIsCubeMod9 (x : ZMod 9) : Decidable (IsCubeMod9 x) :=
  inferInstanceAs (Decidable (∃ r : ZMod 9, x = r ^ 3))

/-- All 9 entries of the Lucas square `(C, u, v)` are cubes in `ZMod 9`. -/
def LucasAllCubesMod9 (C u v : ZMod 9) : Prop :=
  IsCubeMod9 (C - u) ∧ IsCubeMod9 (C + u + v) ∧ IsCubeMod9 (C - v) ∧
  IsCubeMod9 (C + u - v) ∧ IsCubeMod9 C ∧ IsCubeMod9 (C - u + v) ∧
  IsCubeMod9 (C + v) ∧ IsCubeMod9 (C - u - v) ∧ IsCubeMod9 (C + u)

instance instDecidableLucasAllCubesMod9 (C u v : ZMod 9) :
    Decidable (LucasAllCubesMod9 C u v) :=
  inferInstanceAs (Decidable (
    IsCubeMod9 (C - u) ∧ IsCubeMod9 (C + u + v) ∧ IsCubeMod9 (C - v) ∧
    IsCubeMod9 (C + u - v) ∧ IsCubeMod9 C ∧ IsCubeMod9 (C - u + v) ∧
    IsCubeMod9 (C + v) ∧ IsCubeMod9 (C - u - v) ∧ IsCubeMod9 (C + u)))

/-- The cubic residues in `ZMod 9` are precisely `{0, 1, 8}` (`0, 1, -1`). -/
theorem isCubeMod9_iff (x : ZMod 9) :
    IsCubeMod9 x ↔ x = 0 ∨ x = 1 ∨ x = 8 := by
  revert x; decide

/-- Classification of a single 3-term AP `(C - s, C, C + s)` of cubes in `ZMod 9`. -/
theorem three_ap_cubes_mod9_iff (C s : ZMod 9) :
    (IsCubeMod9 (C - s) ∧ IsCubeMod9 C ∧ IsCubeMod9 (C + s)) ↔
      ((C = 1 ∨ C = 8) ∧ s = 0) ∨ (C = 0 ∧ (s = 0 ∨ s = 1 ∨ s = 8)) := by
  revert C s; decide

/-- Complete classification of `(C, u, v) ∈ (ZMod 9) ^ 3` for which all 9 Lucas entries are cubes
in `ZMod 9` (the exact 7 surviving triples out of 729). -/
theorem lucasAllCubesMod9_iff (C u v : ZMod 9) :
    LucasAllCubesMod9 C u v ↔
      (C = 0 ∧ u = 0 ∧ v = 0) ∨
      ((C = 1 ∨ C = 8) ∧ u = 0 ∧ v = 0) ∨
      (C = 0 ∧ (u = 1 ∨ u = 8) ∧ v = 0) ∨
      (C = 0 ∧ u = 0 ∧ (v = 1 ∨ v = 8)) := by
  revert C u v; decide

/-- Compact structural form: at least two of `C, u, v` vanish and the third is a cube in `ZMod 9`. -/
theorem lucasAllCubesMod9_iff_two_zero (C u v : ZMod 9) :
    LucasAllCubesMod9 C u v ↔
      (u = 0 ∧ v = 0 ∧ IsCubeMod9 C) ∨
      (C = 0 ∧ v = 0 ∧ IsCubeMod9 u) ∨
      (C = 0 ∧ u = 0 ∧ IsCubeMod9 v) := by
  revert C u v; decide

/-- If `C ≠ 0` in `ZMod 9` and all 9 Lucas entries are cubes in `ZMod 9`, then `C ∈ {1, 8}` and
`u = v = 0` in `ZMod 9`. -/
theorem lucasAllCubesMod9_center_ne_zero (C u v : ZMod 9)
    (h : LucasAllCubesMod9 C u v) (hC : C ≠ 0) :
    (C = 1 ∨ C = 8) ∧ u = 0 ∧ v = 0 := by
  revert C u v h hC; decide

/-- If `C = 0` in `ZMod 9` and all 9 Lucas entries are cubes in `ZMod 9`, then at least one of
`u, v` vanishes and the other lies in `{0, 1, 8}`. -/
theorem lucasAllCubesMod9_center_zero (C u v : ZMod 9)
    (h : LucasAllCubesMod9 C u v) (hC : C = 0) :
    (u = 0 ∧ (v = 0 ∨ v = 1 ∨ v = 8)) ∨ (v = 0 ∧ (u = 1 ∨ u = 8)) := by
  revert C u v h hC; decide

/-- Universal pairwise annihilation in `ZMod 9`: `C * u = 0`, `C * v = 0`, `u * v = 0`, and
`u = 0 ∨ v = 0`. -/
theorem lucasAllCubesMod9_pairwise_mul_zero (C u v : ZMod 9)
    (h : LucasAllCubesMod9 C u v) :
    C * u = 0 ∧ C * v = 0 ∧ u * v = 0 ∧ (u = 0 ∨ v = 0) := by
  revert C u v h; decide

/-! ### Part 2: Integer Cubes, Mod-9 Remainders, and Cubic 3-Adic Jump -/

/-- Predicate that all 9 entries of `S : Square3x3` are integer cubes. -/
def AllCubes (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, ∃ r : ℤ, x = r ^ 3

private theorem int_emod_nine_eq_of_zmod9 {n k : ℤ} (hk0 : 0 ≤ k) (hk9 : k < 9)
    (h : (n : ZMod 9) = (k : ZMod 9)) : n % 9 = k := by
  have h0 : ((n - k : ℤ) : ZMod 9) = 0 := by push_cast; rw [h]; ring
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (n - k) 9).mp h0 with ⟨q, hq⟩
  omega

/-- Every integer cube satisfies `r ^ 3 % 9 ∈ {0, 1, 8}`. -/
theorem int_cube_emod_nine (r : ℤ) :
    r ^ 3 % 9 = 0 ∨ r ^ 3 % 9 = 1 ∨ r ^ 3 % 9 = 8 := by
  have hcube : IsCubeMod9 ((r ^ 3 : ℤ) : ZMod 9) := ⟨(r : ZMod 9), by push_cast; rfl⟩
  rcases (isCubeMod9_iff _).mp hcube with h0 | h1 | h8
  · exact Or.inl (int_emod_nine_eq_of_zmod9 (k := 0) (by omega) (by omega) (by simpa using h0))
  · exact Or.inr (Or.inl (int_emod_nine_eq_of_zmod9 (k := 1) (by omega) (by omega) (by simpa using h1)))
  · exact Or.inr (Or.inr (int_emod_nine_eq_of_zmod9 (k := 8) (by omega) (by omega) (by simpa using h8)))

private theorem zmod3_eq_zero_of_cube_eq_zero (a : ZMod 3) (h : a ^ 3 = 0) : a = 0 := by
  revert a h; decide

/-- If `3` divides an integer cube `r ^ 3`, then `3` divides `r`. -/
theorem three_dvd_of_three_dvd_cube {r : ℤ} (h : (3 : ℤ) ∣ r ^ 3) : (3 : ℤ) ∣ r := by
  have h0 : ((r ^ 3 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 3) 3).mpr h
  have hr0 : (r : ZMod 3) = 0 := zmod3_eq_zero_of_cube_eq_zero (r : ZMod 3) (by simpa using h0)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hr0

/-- Cubic 3-adic valuation jump: any integer cube divisible by `3` is divisible by `27`. -/
theorem twenty_seven_dvd_of_three_dvd_cube {x : ℤ} (hx : ∃ r : ℤ, x = r ^ 3)
    (h3 : (3 : ℤ) ∣ x) : (27 : ℤ) ∣ x := by
  rcases hx with ⟨r, rfl⟩
  rcases three_dvd_of_three_dvd_cube h3 with ⟨k, rfl⟩
  exact ⟨k ^ 3, by ring⟩

/-- For an integer cube `x`, vanishing in `ZMod 9`, `3 ∣ x`, `9 ∣ x`, and `27 ∣ x` coincide. -/
theorem cube_three_nine_twenty_seven_dvd_iff {x : ℤ} (hx : ∃ r : ℤ, x = r ^ 3) :
    ((x : ZMod 9) = 0 ↔ (27 : ℤ) ∣ x) ∧
    ((3 : ℤ) ∣ x ↔ (27 : ℤ) ∣ x) ∧
    ((9 : ℤ) ∣ x ↔ (27 : ℤ) ∣ x) := by
  have h3_27 : (3 : ℤ) ∣ x ↔ (27 : ℤ) ∣ x :=
    ⟨twenty_seven_dvd_of_three_dvd_cube hx, fun ⟨k, hk⟩ => ⟨9 * k, by omega⟩⟩
  have h9_27 : (9 : ℤ) ∣ x ↔ (27 : ℤ) ∣ x :=
    ⟨fun ⟨k, hk⟩ => twenty_seven_dvd_of_three_dvd_cube hx ⟨3 * k, by omega⟩,
     fun ⟨k, hk⟩ => ⟨3 * k, by omega⟩⟩
  refine ⟨?_, h3_27, h9_27⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd x 9]
  exact h9_27

private theorem isCubeMod9_of_exists_cube {x : ℤ} (h : ∃ r : ℤ, x = r ^ 3) :
    IsCubeMod9 (x : ZMod 9) := by
  rcases h with ⟨r, rfl⟩; exact ⟨(r : ZMod 9), by push_cast; rfl⟩

/-- Reduction of an integer Lucas square of cubes to `LucasAllCubesMod9` over `ZMod 9`. -/
theorem lucasAllCubesMod9_of_allCubes (C u v : ℤ)
    (hcubes : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ℤ, x = r ^ 3) :
    LucasAllCubesMod9 (C : ZMod 9) (u : ZMod 9) (v : ZMod 9) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, IsCubeMod9 (x : ZMod 9) :=
    fun x hx => isCubeMod9_of_exists_cube (hcubes x hx)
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

/-! ### Part 3: Integer Divisibility Laws on `(C, u, v)` and Magic Sum `M = 3 * C` -/

private theorem zmod3_step_prod_eq_zero (a b : ZMod 3) :
    a * b * (a + b) * (a - b) = 0 := by
  revert a b; decide

private theorem three_dvd_step_prod_int (a b : ℤ) :
    (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
  push_cast; exact zmod3_step_prod_eq_zero (a : ZMod 3) (b : ZMod 3)

private theorem step_dvd_27_of_center_dvd_27_and_zmod9_zero {C s : ℤ}
    (hC27 : (27 : ℤ) ∣ C) (hcube_sum : ∃ r : ℤ, C + s = r ^ 3)
    (hs0 : (s : ZMod 9) = 0) : (27 : ℤ) ∣ s := by
  rcases hC27 with ⟨a, ha⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd s 9).mp hs0 with ⟨b, hb⟩
  rcases twenty_seven_dvd_of_three_dvd_cube hcube_sum ⟨9 * a + 3 * b, by omega⟩ with ⟨c, hc⟩
  exact ⟨c - a, by omega⟩

/-- Exact 4-branch integer classification of `(C, u, v)` for any `S = lucasSquare C u v` whose
9 entries are integer cubes, upgrading `0 mod 9` coordinates to `27 ∣` whenever `3 ∣ C`. -/
theorem lucas_cubes_mod9_classification (C u v : ℤ)
    (hcubes : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ℤ, x = r ^ 3) :
    ((27 : ℤ) ∣ C ∧ (27 : ℤ) ∣ u ∧ (27 : ℤ) ∣ v) ∨
    ((C % 9 = 1 ∨ C % 9 = 8) ∧ (9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v) ∨
    ((27 : ℤ) ∣ C ∧ (u % 9 = 1 ∨ u % 9 = 8) ∧ (27 : ℤ) ∣ v) ∨
    ((27 : ℤ) ∣ C ∧ (27 : ℤ) ∣ u ∧ (v % 9 = 1 ∨ v % 9 = 8)) := by
  have h9 := lucasAllCubesMod9_of_allCubes C u v hcubes
  have hcC : ∃ r : ℤ, C = r ^ 3 := hcubes C (by simp [lucasSquare, Square3x3.toList])
  have hcCu : ∃ r : ℤ, C + u = r ^ 3 := hcubes (C + u) (by simp [lucasSquare, Square3x3.toList])
  have hcCv : ∃ r : ℤ, C + v = r ^ 3 := hcubes (C + v) (by simp [lucasSquare, Square3x3.toList])
  rcases (lucasAllCubesMod9_iff (C : ZMod 9) (u : ZMod 9) (v : ZMod 9)).mp h9 with
    ⟨hC0, hu0, hv0⟩ | ⟨hC18, hu0, hv0⟩ | ⟨hC0, hu18, hv0⟩ | ⟨hC0, hu0, hv18⟩
  · have hC27 : (27 : ℤ) ∣ C := ((cube_three_nine_twenty_seven_dvd_iff hcC).1).mp hC0
    exact Or.inl ⟨hC27,
      step_dvd_27_of_center_dvd_27_and_zmod9_zero hC27 hcCu hu0,
      step_dvd_27_of_center_dvd_27_and_zmod9_zero hC27 hcCv hv0⟩
  · refine Or.inr (Or.inl ⟨?_,
      (ZMod.intCast_zmod_eq_zero_iff_dvd u 9).mp hu0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd v 9).mp hv0⟩)
    rcases hC18 with h1 | h8
    · exact Or.inl (int_emod_nine_eq_of_zmod9 (k := 1) (by omega) (by omega) (by simpa using h1))
    · exact Or.inr (int_emod_nine_eq_of_zmod9 (k := 8) (by omega) (by omega) (by simpa using h8))
  · have hC27 : (27 : ℤ) ∣ C := ((cube_three_nine_twenty_seven_dvd_iff hcC).1).mp hC0
    refine Or.inr (Or.inr (Or.inl ⟨hC27, ?_,
      step_dvd_27_of_center_dvd_27_and_zmod9_zero hC27 hcCv hv0⟩))
    rcases hu18 with h1 | h8
    · exact Or.inl (int_emod_nine_eq_of_zmod9 (k := 1) (by omega) (by omega) (by simpa using h1))
    · exact Or.inr (int_emod_nine_eq_of_zmod9 (k := 8) (by omega) (by omega) (by simpa using h8))
  · have hC27 : (27 : ℤ) ∣ C := ((cube_three_nine_twenty_seven_dvd_iff hcC).1).mp hC0
    refine Or.inr (Or.inr (Or.inr ⟨hC27,
      step_dvd_27_of_center_dvd_27_and_zmod9_zero hC27 hcCu hu0, ?_⟩))
    rcases hv18 with h1 | h8
    · exact Or.inl (int_emod_nine_eq_of_zmod9 (k := 1) (by omega) (by omega) (by simpa using h1))
    · exact Or.inr (int_emod_nine_eq_of_zmod9 (k := 8) (by omega) (by omega) (by simpa using h8))

/-- Laws when `¬ (3 ∣ C)`: `C % 9 ∈ {1, 8}`, `9 ∣ u`, `9 ∣ v`, `19683 ∣ u * v * (u + v) * (u - v)`,
`(3 * C) % 27 ∈ {3, 24}`, and every entry equals `C % 9` mod `9` (so none is divisible by `3`). -/
theorem lucas_cubes_of_not_three_dvd_center (C u v : ℤ)
    (hcubes : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ℤ, x = r ^ 3)
    (hC : ¬ ((3 : ℤ) ∣ C)) :
    (C % 9 = 1 ∨ C % 9 = 8) ∧
    (9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v ∧ (81 : ℤ) ∣ u * v ∧
    (19683 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    ((3 * C) % 27 = 3 ∨ (3 * C) % 27 = 24) ∧
    (∀ x ∈ (lucasSquare C u v).toList, x % 9 = C % 9 ∧ ¬ ((3 : ℤ) ∣ x)) := by
  have hnot27 : ¬ ((27 : ℤ) ∣ C) := fun ⟨k, hk⟩ => hC ⟨9 * k, by omega⟩
  rcases lucas_cubes_mod9_classification C u v hcubes with
    ⟨h27, _, _⟩ | ⟨hCmod, ⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨h27, _, _⟩ | ⟨h27, _, _⟩
  · exact absurd h27 hnot27
  · rcases three_dvd_step_prod_int a b with ⟨k, hk⟩
    have hprod : (19683 : ℤ) ∣ u * v * (u + v) * (u - v) := by
      refine ⟨k, ?_⟩
      calc
        u * v * (u + v) * (u - v)
            = 6561 * (a * b * (a + b) * (a - b)) := by rw [ha, hb]; ring
        _ = 6561 * (3 * k) := by rw [hk]
        _ = 19683 * k := by ring
    have hM27 : (3 * C) % 27 = 3 ∨ (3 * C) % 27 = 24 := by
      rcases hCmod with h1 | h8
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    refine ⟨hCmod, ⟨a, ha⟩, ⟨b, hb⟩, ⟨a * b, by rw [ha, hb]; ring⟩, hprod, hM27, ?_⟩
    intro x hx
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hxmod : x % 9 = C % 9 := by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨hxmod, fun ⟨t, ht⟩ => ?_⟩
    rcases hCmod with h1 | h8 <;> omega
  · exact absurd h27 hnot27
  · exact absurd h27 hnot27

/-- Laws when `3 ∣ C`: `27 ∣ C`, `81 ∣ 3 * C`, and `27 ∣ u ∨ 27 ∣ v` (and if `3 ∣ u ∧ 3 ∣ v`,
`27` divides `C`, `u`, `v`, and all 9 entries). -/
theorem lucas_cubes_of_three_dvd_center (C u v : ℤ)
    (hcubes : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ℤ, x = r ^ 3)
    (hC : (3 : ℤ) ∣ C) :
    (27 : ℤ) ∣ C ∧ (81 : ℤ) ∣ 3 * C ∧ ((27 : ℤ) ∣ u ∨ (27 : ℤ) ∣ v) ∧
    (((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v) →
      (27 : ℤ) ∣ u ∧ (27 : ℤ) ∣ v ∧ ∀ x ∈ (lucasSquare C u v).toList, (27 : ℤ) ∣ x) := by
  rcases lucas_cubes_mod9_classification C u v hcubes with
    ⟨⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨hCmod, _, _⟩ | ⟨⟨c, hc⟩, hu18, hv27⟩ | ⟨⟨c, hc⟩, hu27, hv18⟩
  · refine ⟨⟨c, hc⟩, ⟨c, by omega⟩, Or.inl ⟨a, ha⟩, fun _ => ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩⟩
    intro x hx
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨c - a, by omega⟩
    · exact ⟨c + a + b, by omega⟩
    · exact ⟨c - b, by omega⟩
    · exact ⟨c + a - b, by omega⟩
    · exact ⟨c, hc⟩
    · exact ⟨c - a + b, by omega⟩
    · exact ⟨c + b, by omega⟩
    · exact ⟨c - a - b, by omega⟩
    · exact ⟨c + a, by omega⟩
  · rcases hC with ⟨t, ht⟩; rcases hCmod with h1 | h8 <;> omega
  · refine ⟨⟨c, hc⟩, ⟨c, by omega⟩, Or.inr hv27, fun ⟨⟨t, ht⟩, _⟩ => ?_⟩
    rcases hu18 with h1 | h8 <;> omega
  · refine ⟨⟨c, hc⟩, ⟨c, by omega⟩, Or.inl hu27, fun ⟨_, ⟨t, ht⟩⟩ => ?_⟩
    rcases hv18 with h1 | h8 <;> omega

/-- Universal unconditional divisibility laws holding across ALL four branches for any
`lucasSquare C u v` whose 9 entries are integer cubes. -/
theorem lucas_cubes_universal_divisibility (C u v : ℤ)
    (hcubes : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ℤ, x = r ^ 3) :
    ((9 : ℤ) ∣ u ∨ (9 : ℤ) ∣ v) ∧
    (9 : ℤ) ∣ C * u ∧ (9 : ℤ) ∣ C * v ∧
    (27 : ℤ) ∣ u * v ∧ (27 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (27 : ℤ) ∣ (3 * C) * u ∧ (27 : ℤ) ∣ (3 * C) * v := by
  rcases lucas_cubes_mod9_classification C u v hcubes with
    ⟨⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ |
    ⟨⟨c, hc⟩, _, ⟨b, hb⟩⟩ | ⟨⟨c, hc⟩, ⟨a, ha⟩, _⟩
  · exact ⟨Or.inl ⟨3 * a, by omega⟩, ⟨81 * c * a, by rw [hc, ha]; ring⟩,
      ⟨81 * c * b, by rw [hc, hb]; ring⟩, ⟨27 * a * b, by rw [ha, hb]; ring⟩,
      ⟨27 * a * b * (u + v) * (u - v), by rw [ha, hb]; ring⟩,
      ⟨81 * c * a, by rw [hc, ha]; ring⟩, ⟨81 * c * b, by rw [hc, hb]; ring⟩⟩
  · exact ⟨Or.inl ⟨a, ha⟩, ⟨C * a, by rw [ha]; ring⟩, ⟨C * b, by rw [hb]; ring⟩,
      ⟨3 * a * b, by rw [ha, hb]; ring⟩, ⟨3 * a * b * (u + v) * (u - v), by rw [ha, hb]; ring⟩,
      ⟨C * a, by rw [ha]; ring⟩, ⟨C * b, by rw [hb]; ring⟩⟩
  · exact ⟨Or.inr ⟨3 * b, by omega⟩, ⟨3 * c * u, by rw [hc]; ring⟩,
      ⟨81 * c * b, by rw [hc, hb]; ring⟩, ⟨u * b, by rw [hb]; ring⟩,
      ⟨u * b * (u + v) * (u - v), by rw [hb]; ring⟩,
      ⟨3 * c * u, by rw [hc]; ring⟩, ⟨81 * c * b, by rw [hc, hb]; ring⟩⟩
  · exact ⟨Or.inl ⟨3 * a, by omega⟩, ⟨81 * c * a, by rw [hc, ha]; ring⟩,
      ⟨3 * c * v, by rw [hc]; ring⟩, ⟨a * v, by rw [ha]; ring⟩,
      ⟨a * v * (u + v) * (u - v), by rw [ha]; ring⟩,
      ⟨81 * c * a, by rw [hc, ha]; ring⟩, ⟨3 * c * v, by rw [hc]; ring⟩⟩

/-- Exact congruence and valuation-jump equivalences for the magic sum `M` of any 3×3 magic
square `S` whose 9 entries are integer cubes. -/
theorem magic_cubes_sum_dvd_iff (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hcubes : ∀ x ∈ S.toList, ∃ r : ℤ, x = r ^ 3) :
    M = 3 * S.a11 ∧
    (3 : ℤ) ∣ M ∧
    (M % 27 = 0 ∨ M % 27 = 3 ∨ M % 27 = 24) ∧
    ((9 : ℤ) ∣ M ↔ (81 : ℤ) ∣ M) ∧
    ((27 : ℤ) ∣ M ↔ (81 : ℤ) ∣ M) ∧
    ((9 : ℤ) ∣ M ↔ (27 : ℤ) ∣ S.a11) := by
  have hMeq : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  have hcC : ∃ r : ℤ, S.a11 = r ^ 3 := hcubes S.a11 (by simp [Square3x3.toList])
  rcases hcC with ⟨r, hr⟩
  have hmod27 : M % 27 = 0 ∨ M % 27 = 3 ∨ M % 27 = 24 := by
    have hCmod : S.a11 % 9 = 0 ∨ S.a11 % 9 = 1 ∨ S.a11 % 9 = 8 := by
      rw [hr]; exact int_cube_emod_nine r
    rcases hCmod with h0 | h1 | h8
    · have h3C : (3 : ℤ) ∣ S.a11 := ⟨3 * (S.a11 / 9), by omega⟩
      rcases twenty_seven_dvd_of_three_dvd_cube ⟨r, hr⟩ h3C with ⟨k, hk⟩
      exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have h9_C27 : (9 : ℤ) ∣ M ↔ (27 : ℤ) ∣ S.a11 := by
    constructor
    · rintro ⟨k, hk⟩
      exact twenty_seven_dvd_of_three_dvd_cube ⟨r, hr⟩ ⟨k, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨9 * k, by omega⟩
  have h9_81 : (9 : ℤ) ∣ M ↔ (81 : ℤ) ∣ M := by
    rw [h9_C27]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩
  have h27_81 : (27 : ℤ) ∣ M ↔ (81 : ℤ) ∣ M :=
    ⟨fun ⟨k, hk⟩ => h9_81.mp ⟨3 * k, by omega⟩, fun ⟨k, hk⟩ => ⟨3 * k, by omega⟩⟩
  exact ⟨hMeq, ⟨S.a11, hMeq⟩, hmod27, h9_81, h27_81, h9_C27⟩

/-- Master mod-9 obstruction summary for any 3×3 magic square `S` of integer cubes with magic
sum `M`. -/
theorem magic_cubes_summary (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hcubes : ∀ x ∈ S.toList, ∃ r : ℤ, x = r ^ 3) :
    let C := S.a11
    let u := S.a22 - S.a11
    let v := S.a20 - S.a11
    M = 3 * C ∧
    (M % 27 = 0 ∨ M % 27 = 3 ∨ M % 27 = 24) ∧
    ((9 : ℤ) ∣ M ↔ (81 : ℤ) ∣ M) ∧
    (9 : ℤ) ∣ C * u ∧ (9 : ℤ) ∣ C * v ∧
    (27 : ℤ) ∣ u * v ∧ (27 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (27 : ℤ) ∣ M * u ∧ (27 : ℤ) ∣ M * v := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  have hcubesL : ∀ x ∈ (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)).toList,
      ∃ r : ℤ, x = r ^ 3 := by rwa [← hS]
  obtain ⟨_, hCu, hCv, huv, hprod, h3Cu, h3Cv⟩ :=
    lucas_cubes_universal_divisibility S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hcubesL
  obtain ⟨hMeq, _, hM27, h9_81, _, _⟩ := magic_cubes_sum_dvd_iff S M hM hcubes
  refine ⟨hMeq, hM27, h9_81, hCu, hCv, huv, hprod, ?_, ?_⟩
  · rwa [hMeq]
  · rwa [hMeq]

end MagicSquared.Modular.ModCubesObstruction
