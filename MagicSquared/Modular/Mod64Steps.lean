import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.Mod32
import MagicSquared.Modular.TwoAdicValuations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Deeper 2-adic (Mod 8 / 16 / 32 / 64) Step and Entry Congruences

This module establishes deeper 2-adic consequences for 3×3 magic squares of squares and
primitive root grids `R : RootSquare3x3` (`R.toSquare = lucasSquare C u v`), combining
`MagicSquared.Modular.Mod24`, `MagicSquared.Modular.Mod32`, and `TwoAdicValuations`:

1. **Odd squares modulo 8, 16, 32, and 64 (Hensel completeness)**:
   Every odd square `(2 * m + 1) ^ 2` satisfies `% 8 = 1`, `((2 * m + 1) ^ 2 - 1) % 8 = 0`,
   `% 16 ∈ {1, 9}`, `% 32 ∈ {1, 9, 17, 25}`, and `% 64 ∈ {1, 9, 17, 25, 33, 41, 49, 57}`.
   Conversely (`mod_eight_eq_one_iff_odd_sq_mod64`), `n % 8 = 1` iff `n` is congruent modulo `64`
   to `(2 * m + 1) ^ 2` for some `m : ℤ`, lifting `Mod32.lucas_mod32_sharpness` to modulo `64`.
2. **Mod-16 / Mod-32 / Mod-64 step and entry laws**:
   - When `8 ∣ u` and `8 ∣ v`, `64` divides `u ^ 2`, `v ^ 2`, `u * v`, `(u ± v) ^ 2`, `(x - C) ^ 2`
     for every entry `x`, and `S.a_opp1 * S.a_opp2 - C ^ 2` for all four opposite pairs.
   - Refined mod-32 step dichotomy: either `16 ∣ u`, or `16 ∣ v`, or both `16 ∣ (u ± v)` with
     `(32 ∣ u + v ∨ 32 ∣ u - v)` and `32768 = 2 ^ 15 ∣ u * v * (u + v) * (u - v)`.
   - When `C % 8 = 1`, opposite entry pairs sum to `2 (mod 16)`, corners and edge midpoints each
     sum to `4 (mod 32)`, and the 8 perimeter entries sum to `8 (mod 64)`.
3. **Even-center 2-adic descent**:
   In `AllPositiveSquares (lucasSquare C u v)`, `2 ∣ C` forces `32 ∣ u`, `32 ∣ v`, and the mod-64
   step dichotomy; `8 ∣ C` forces `16 ∣ C`, `128 ∣ u`, and `128 ∣ v` (hence `64 ∣ u` and `64 ∣ v`).
4. **Primitive synthesis**:
   For primitive `R` (`R.toSquare = lucasSquare C u v`), `C = (2 * m + 1) ^ 2`, `C % 8 = 1`,
   `(C - 1) % 8 = 0`, `8 ∣ u`, `8 ∣ v`, every entry of `R.toSquare` is `≡ 1 (mod 8)`, the mod-48
   step dichotomy holds, and `1990656 = 2 ^ 13 * 3 ^ 5 ∣ u * v * (u + v) * (u - v)`.
-/

namespace MagicSquared.Modular.Mod64Steps

/-! ### Part 1: Odd squares modulo 8, 16, 32, and 64 -/

/-- Every odd square `(2 * m + 1) ^ 2` has remainder `1` modulo `8`. -/
theorem odd_sq_mod_eight (m : ℤ) : ((2 * m + 1) ^ 2) % 8 = 1 := by
  rcases Int.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hsq : (2 * (2 * q) + 1) ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by ring
    omega
  · have hsq : (2 * (2 * q + 1) + 1) ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by ring
    omega

/-- Subtracting `1` from `(2 * m + 1) ^ 2` leaves remainder `0` modulo `8`. -/
theorem odd_sq_sub_one_mod_eight (m : ℤ) : ((2 * m + 1) ^ 2 - 1) % 8 = 0 := by
  have h := odd_sq_mod_eight m
  omega

/-- `8` divides `(2 * m + 1) ^ 2 - 1` for every `m : ℤ`. -/
theorem eight_dvd_odd_sq_sub_one (m : ℤ) : (8 : ℤ) ∣ ((2 * m + 1) ^ 2 - 1) :=
  Int.dvd_of_emod_eq_zero (odd_sq_sub_one_mod_eight m)

/-- Modulo `16`, every odd square `(2 * m + 1) ^ 2` has remainder `1` or `9`. -/
theorem odd_sq_mod_sixteen (m : ℤ) :
    ((2 * m + 1) ^ 2) % 16 = 1 ∨ ((2 * m + 1) ^ 2) % 16 = 9 := by
  have h8 := odd_sq_mod_eight m
  omega

/-- Modulo `32`, every odd square `(2 * m + 1) ^ 2` lies in `{1, 9, 17, 25}`. -/
theorem odd_sq_mod_thirtytwo (m : ℤ) :
    ((2 * m + 1) ^ 2) % 32 = 1 ∨ ((2 * m + 1) ^ 2) % 32 = 9 ∨
    ((2 * m + 1) ^ 2) % 32 = 17 ∨ ((2 * m + 1) ^ 2) % 32 = 25 := by
  have h8 := odd_sq_mod_eight m
  omega

/-- Modulo `64`, every odd square `(2 * m + 1) ^ 2` lies in `{1, 9, 17, 25, 33, 41, 49, 57}`. -/
theorem odd_sq_mod_sixtyfour (m : ℤ) :
    ((2 * m + 1) ^ 2) % 64 = 1 ∨ ((2 * m + 1) ^ 2) % 64 = 9 ∨
    ((2 * m + 1) ^ 2) % 64 = 17 ∨ ((2 * m + 1) ^ 2) % 64 = 25 ∨
    ((2 * m + 1) ^ 2) % 64 = 33 ∨ ((2 * m + 1) ^ 2) % 64 = 41 ∨
    ((2 * m + 1) ^ 2) % 64 = 49 ∨ ((2 * m + 1) ^ 2) % 64 = 57 := by
  have h8 := odd_sq_mod_eight m
  omega

/-- 2-adic Hensel completeness at `2 ^ 6 = 64`: an integer satisfies `n % 8 = 1` if and only if
it is congruent modulo `64` to an odd square `(2 * m + 1) ^ 2`. -/
theorem mod_eight_eq_one_iff_odd_sq_mod64 (n : ℤ) :
    n % 8 = 1 ↔ ∃ m : ℤ, (64 : ℤ) ∣ (n - (2 * m + 1) ^ 2) := by
  constructor
  · intro h8
    have h64 : n % 64 = 1 ∨ n % 64 = 9 ∨ n % 64 = 17 ∨ n % 64 = 25 ∨
        n % 64 = 33 ∨ n % 64 = 41 ∨ n % 64 = 49 ∨ n % 64 = 57 := by omega
    rcases h64 with h | h | h | h | h | h | h | h
    · exact ⟨0, n / 64, by omega⟩
    · exact ⟨1, n / 64, by omega⟩
    · exact ⟨4, n / 64 - 1, by omega⟩
    · exact ⟨2, n / 64, by omega⟩
    · exact ⟨7, n / 64 - 3, by omega⟩
    · exact ⟨6, n / 64 - 2, by omega⟩
    · exact ⟨3, n / 64, by omega⟩
    · exact ⟨5, n / 64 - 1, by omega⟩
  · rintro ⟨m, k, hk⟩
    have hm := odd_sq_mod_eight m
    omega

/-! ### Part 2: Mod-16, Mod-32, and Mod-64 Step and Entry Laws -/

/-- Whenever `8 ∣ u` and `8 ∣ v`, `64` divides `u ^ 2`, `v ^ 2`, `u * v`, `(u + v) ^ 2`,
`(u - v) ^ 2`, and `u ^ 2 - v ^ 2`. -/
theorem steps_mod64_quadratic_dvd {u v : ℤ} (hu : (8 : ℤ) ∣ u) (hv : (8 : ℤ) ∣ v) :
    (64 : ℤ) ∣ u ^ 2 ∧ (64 : ℤ) ∣ v ^ 2 ∧ (64 : ℤ) ∣ u * v ∧
    (64 : ℤ) ∣ (u + v) ^ 2 ∧ (64 : ℤ) ∣ (u - v) ^ 2 ∧ (64 : ℤ) ∣ (u ^ 2 - v ^ 2) := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  exact ⟨⟨a ^ 2, by ring⟩, ⟨b ^ 2, by ring⟩, ⟨a * b, by ring⟩,
    ⟨(a + b) ^ 2, by ring⟩, ⟨(a - b) ^ 2, by ring⟩, ⟨a ^ 2 - b ^ 2, by ring⟩⟩

/-- Refined mod-16 / mod-32 step & product dichotomy: if `8 ∣ u` and `8 ∣ v`, then either
`16 ∣ u`, or `16 ∣ v`, or both `16 ∣ (u + v)` and `16 ∣ (u - v)` together with
`(32 ∣ (u + v) ∨ 32 ∣ (u - v))`, `512 ∣ (u ^ 2 - v ^ 2)`, and `32768 ∣ u * v * (u + v) * (u - v)`. -/
theorem steps_mod32_and_prod_dichotomy {u v : ℤ} (hu : (8 : ℤ) ∣ u) (hv : (8 : ℤ) ∣ v) :
    (16 : ℤ) ∣ u ∨ (16 : ℤ) ∣ v ∨
      ((16 : ℤ) ∣ (u + v) ∧ (16 : ℤ) ∣ (u - v) ∧
       ((32 : ℤ) ∣ (u + v) ∨ (32 : ℤ) ∣ (u - v)) ∧
       (512 : ℤ) ∣ (u ^ 2 - v ^ 2) ∧
       (32768 : ℤ) ∣ u * v * (u + v) * (u - v)) := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  rcases Int.even_or_odd' a with ⟨ka, rfl | rfl⟩
  · exact Or.inl ⟨ka, by ring⟩
  · rcases Int.even_or_odd' b with ⟨kb, rfl | rfl⟩
    · exact Or.inr (Or.inl ⟨kb, by ring⟩)
    · right; right
      obtain ⟨t, ht⟩ :=
        TwoAdicValuations.eight_dvd_sq_sub_sq_of_odd (2 * ka + 1) (2 * kb + 1) (by omega) (by omega)
      have h32 : (32 : ℤ) ∣ (8 * (2 * ka + 1) + 8 * (2 * kb + 1)) ∨
          (32 : ℤ) ∣ (8 * (2 * ka + 1) - 8 * (2 * kb + 1)) := by
        rcases Int.even_or_odd' (ka - kb) with ⟨d, hd | hd⟩
        · exact Or.inr ⟨d, by omega⟩
        · exact Or.inl ⟨ka - d, by omega⟩
      refine ⟨⟨ka + kb + 1, by ring⟩, ⟨ka - kb, by ring⟩, h32, ⟨t, ?_⟩,
        ⟨(2 * ka + 1) * (2 * kb + 1) * t, ?_⟩⟩
      · calc (8 * (2 * ka + 1)) ^ 2 - (8 * (2 * kb + 1)) ^ 2
            = 64 * ((2 * ka + 1) ^ 2 - (2 * kb + 1) ^ 2) := by ring
          _ = 64 * (8 * t) := by rw [ht]
          _ = 512 * t := by ring
      · calc 8 * (2 * ka + 1) * (8 * (2 * kb + 1)) *
              (8 * (2 * ka + 1) + 8 * (2 * kb + 1)) * (8 * (2 * ka + 1) - 8 * (2 * kb + 1))
            = 4096 * (2 * ka + 1) * (2 * kb + 1) * ((2 * ka + 1) ^ 2 - (2 * kb + 1) ^ 2) := by ring
          _ = 4096 * (2 * ka + 1) * (2 * kb + 1) * (8 * t) := by rw [ht]
          _ = 32768 * ((2 * ka + 1) * (2 * kb + 1) * t) := by ring

/-- Opposite entries and all four edge midpoints of `lucasSquare C u v` are congruent mod `16`
whenever `8 ∣ u` and `8 ∣ v`. -/
theorem lucas_entry_congruences_mod16 (C u v : ℤ) (hu : (8 : ℤ) ∣ u) (hv : (8 : ℤ) ∣ v) :
    let S := lucasSquare C u v
    (16 : ℤ) ∣ (S.a22 - S.a00) ∧ (16 : ℤ) ∣ (S.a20 - S.a02) ∧
    (16 : ℤ) ∣ (S.a01 - S.a21) ∧ (16 : ℤ) ∣ (S.a10 - S.a12) ∧
    (16 : ℤ) ∣ (S.a01 - S.a10) ∧ (16 : ℤ) ∣ (S.a12 - S.a21) := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  dsimp [lucasSquare]
  exact ⟨⟨a, by ring⟩, ⟨b, by ring⟩, ⟨a + b, by ring⟩, ⟨a - b, by ring⟩, ⟨b, by ring⟩, ⟨b, by ring⟩⟩

/-- Mod-64 quadratic entry and opposite-pair product laws: whenever `8 ∣ u` and `8 ∣ v`,
`S = lucasSquare C u v` satisfies `64 ∣ (x - C) ^ 2` for every entry `x` and
`64 ∣ (a_opp1 * a_opp2 - C ^ 2)` for all four opposite pairs through the center. -/
theorem lucas_opposite_products_mod64 (C u v : ℤ) (hu : (8 : ℤ) ∣ u) (hv : (8 : ℤ) ∣ v) :
    let S := lucasSquare C u v
    (∀ x ∈ S.toList, (64 : ℤ) ∣ (x - C) ^ 2) ∧
    (64 : ℤ) ∣ (S.a00 * S.a22 - C ^ 2) ∧ (64 : ℤ) ∣ (S.a02 * S.a20 - C ^ 2) ∧
    (64 : ℤ) ∣ (S.a21 * S.a01 - C ^ 2) ∧ (64 : ℤ) ∣ (S.a12 * S.a10 - C ^ 2) := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  refine ⟨?_, ⟨-(a ^ 2), by dsimp [lucasSquare]; ring⟩, ⟨-(b ^ 2), by dsimp [lucasSquare]; ring⟩,
    ⟨-((a + b) ^ 2), by dsimp [lucasSquare]; ring⟩, ⟨-((a - b) ^ 2), by dsimp [lucasSquare]; ring⟩⟩
  intro x hx
  simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨a ^ 2, by ring⟩
  · exact ⟨(a + b) ^ 2, by ring⟩
  · exact ⟨b ^ 2, by ring⟩
  · exact ⟨(a - b) ^ 2, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨(a - b) ^ 2, by ring⟩
  · exact ⟨b ^ 2, by ring⟩
  · exact ⟨(a + b) ^ 2, by ring⟩
  · exact ⟨a ^ 2, by ring⟩

/-- Mod-16, Mod-32, and Mod-64 linear entry-sum laws when `C % 8 = 1`: opposite pairs sum to
`2 (mod 16)`, the 4 corners and 4 edge midpoints each sum to `4 (mod 32)`, and the 8 perimeter
entries sum to `8 (mod 64)`. -/
theorem lucas_odd_center_sums_mod16_32_64 (C u v : ℤ) (hC : C % 8 = 1) :
    let S := lucasSquare C u v
    (S.a00 + S.a22) % 16 = 2 ∧ (S.a02 + S.a20) % 16 = 2 ∧
    (S.a21 + S.a01) % 16 = 2 ∧ (S.a12 + S.a10) % 16 = 2 ∧
    (S.a00 + S.a02 + S.a20 + S.a22) % 32 = 4 ∧
    (S.a01 + S.a10 + S.a12 + S.a21) % 32 = 4 ∧
    (S.a00 + S.a01 + S.a02 + S.a10 + S.a12 + S.a20 + S.a21 + S.a22) % 64 = 8 := by
  dsimp [lucasSquare]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Mod-64 Hensel sharpness (extending `Mod32.lucas_mod32_sharpness`): for any `C, u, v : ℤ` with
`C % 8 = 1`, `8 ∣ u`, and `8 ∣ v`, every entry of `lucasSquare C u v` satisfies `x % 8 = 1` and is
congruent modulo `64` to an odd square `(2 * m + 1) ^ 2`. -/
theorem lucas_mod64_sharpness (C u v : ℤ) (hC : C % 8 = 1) (hu : (8 : ℤ) ∣ u) (hv : (8 : ℤ) ∣ v) :
    ∀ x ∈ (lucasSquare C u v).toList,
      x % 8 = 1 ∧ ∃ m : ℤ, (64 : ℤ) ∣ (x - (2 * m + 1) ^ 2) := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  intro x hx
  have hx8 : x % 8 = 1 := by
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨hx8, (mod_eight_eq_one_iff_odd_sq_mod64 x).mp hx8⟩

/-! ### Part 3: Even-center 2-adic descent (Mod 32, Mod 64, Mod 128) -/

private theorem even_isPosSquare_div4 {n : ℤ} (hsq : IsPosSquare n) (heven : (2 : ℤ) ∣ n) :
    ∃ n' : ℤ, n = 4 * n' ∧ IsPosSquare n' := by
  rcases hsq with ⟨hpos, r, rfl⟩
  rcases Int.even_or_odd' r with ⟨k, rfl | rfl⟩
  · exact ⟨k ^ 2, by ring, by nlinarith, ⟨k, rfl⟩⟩
  · exfalso
    have h1 := odd_sq_mod_eight k
    rcases heven with ⟨t, ht⟩
    omega

private theorem allPositiveSquares_div4 {C' u' v' : ℤ}
    (h : AllPositiveSquares (lucasSquare (4 * C') (4 * u') (4 * v'))) :
    AllPositiveSquares (lucasSquare C' u' v') := by
  intro x' hx'
  have hmem4 : 4 * x' ∈ (lucasSquare (4 * C') (4 * u') (4 * v')).toList := by
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx' ⊢
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; ring
    · right; left; ring
    · right; right; left; ring
    · right; right; right; left; ring
    · right; right; right; right; left; ring
    · right; right; right; right; right; left; ring
    · right; right; right; right; right; right; left; ring
    · right; right; right; right; right; right; right; left; ring
    · right; right; right; right; right; right; right; right; ring
  obtain ⟨y, hy_eq, hy_sq⟩ := even_isPosSquare_div4 (h (4 * x') hmem4) ⟨2 * x', by ring⟩
  have hxy : x' = y := by omega
  rwa [hxy]

/-- Strengthening `Mod32.lucas_allPositiveSquares_evenCenter_div16`: whenever `lucasSquare C u v`
has all positive squares and `2 ∣ C`, we in fact have `4 ∣ C`, `32 ∣ u`, `32 ∣ v`, and the
mod-64 step dichotomy `64 ∣ u ∨ 64 ∣ v ∨ (64 ∣ (u + v) ∧ 64 ∣ (u - v))`. -/
theorem lucas_allPositiveSquares_evenCenter_div32_and_mod64 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (heven : (2 : ℤ) ∣ C) :
    (4 : ℤ) ∣ C ∧ (32 : ℤ) ∣ u ∧ (32 : ℤ) ∣ v ∧
      ((64 : ℤ) ∣ u ∨ (64 : ℤ) ∣ v ∨ ((64 : ℤ) ∣ (u + v) ∧ (64 : ℤ) ∣ (u - v))) := by
  have hCsq : IsPosSquare C := h C (by simp [lucasSquare, Square3x3.toList])
  obtain ⟨C', rfl, _⟩ := even_isPosSquare_div4 hCsq heven
  obtain ⟨⟨au, rfl⟩, ⟨av, rfl⟩⟩ := Mod32.lucas_allPositiveSquares_evenCenter_div16 (4 * C') u v h heven
  have heq : lucasSquare (4 * C') (4 * (4 * au)) (4 * (4 * av)) =
      lucasSquare (4 * C') (16 * au) (16 * av) := by congr 1 <;> ring
  have h' : AllPositiveSquares (lucasSquare C' (4 * au) (4 * av)) :=
    allPositiveSquares_div4 (heq.symm ▸ h)
  obtain ⟨⟨ku, hku⟩, ⟨kv, hkv⟩⟩ := Mod32.lucas_allPositiveSquares_div8 C' (4 * au) (4 * av) h'
  have hdic16 := Mod32.lucas_allPositiveSquares_step_div16 C' (4 * au) (4 * av) h'
  refine ⟨⟨C', rfl⟩, ⟨ku, by omega⟩, ⟨kv, by omega⟩, ?_⟩
  rcases hdic16 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
  · exact Or.inl ⟨k, by omega⟩
  · exact Or.inr (Or.inl ⟨k, by omega⟩)
  · exact Or.inr (Or.inr ⟨⟨k1, by omega⟩, ⟨k2, by omega⟩⟩)

/-- If `lucasSquare C u v` has all positive squares and `8 ∣ C`, then `16 ∣ C`, `128 ∣ u`,
`128 ∣ v`, and in particular `64 ∣ u` and `64 ∣ v`. -/
theorem lucas_allPositiveSquares_eight_dvd_center_div128 (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC8 : (8 : ℤ) ∣ C) :
    (16 : ℤ) ∣ C ∧ (128 : ℤ) ∣ u ∧ (128 : ℤ) ∣ v ∧ (64 : ℤ) ∣ u ∧ (64 : ℤ) ∣ v := by
  have heven : (2 : ℤ) ∣ C := by rcases hC8 with ⟨k, rfl⟩; exact ⟨4 * k, by ring⟩
  have hCsq : IsPosSquare C := h C (by simp [lucasSquare, Square3x3.toList])
  obtain ⟨C', rfl, _⟩ := even_isPosSquare_div4 hCsq heven
  have hC'even : (2 : ℤ) ∣ C' := by rcases hC8 with ⟨k, hk⟩; exact ⟨k, by omega⟩
  obtain ⟨_, ⟨au, rfl⟩, ⟨av, rfl⟩, _⟩ :=
    lucas_allPositiveSquares_evenCenter_div32_and_mod64 (4 * C') u v h heven
  have heq : lucasSquare (4 * C') (4 * (8 * au)) (4 * (8 * av)) =
      lucasSquare (4 * C') (32 * au) (32 * av) := by congr 1 <;> ring
  have h' : AllPositiveSquares (lucasSquare C' (8 * au) (8 * av)) :=
    allPositiveSquares_div4 (heq.symm ▸ h)
  obtain ⟨⟨c0, rfl⟩, ⟨ku, hku⟩, ⟨kv, hkv⟩, _⟩ :=
    lucas_allPositiveSquares_evenCenter_div32_and_mod64 C' (8 * au) (8 * av) h' hC'even
  exact ⟨⟨c0, by ring⟩, ⟨ku, by omega⟩, ⟨kv, by omega⟩, ⟨2 * ku, by omega⟩, ⟨2 * kv, by omega⟩⟩

/-! ### Part 4: Primitive `RootSquare3x3` Synthesis (`R.toSquare = lucasSquare C u v`) -/

private theorem three_dvd_step_prod (a b : ℤ) : (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  set qa := a / 3
  set qb := b / 3
  rcases ha with ha0 | ha1 | ha2
  · have h : a = 3 * qa := by omega
    exact ⟨qa * b * (3 * qa + b) * (3 * qa - b), by rw [h]; ring⟩
  · rcases hb with hb0 | hb1 | hb2
    · have h : b = 3 * qb := by omega
      exact ⟨a * qb * (a + 3 * qb) * (a - 3 * qb), by rw [h]; ring⟩
    · have h : a - b = 3 * (qa - qb) := by omega
      exact ⟨a * b * (a + b) * (qa - qb), by rw [h]; ring⟩
    · have h : a + b = 3 * (qa + qb + 1) := by omega
      exact ⟨a * b * (qa + qb + 1) * (a - b), by rw [h]; ring⟩
  · rcases hb with hb0 | hb1 | hb2
    · have h : b = 3 * qb := by omega
      exact ⟨a * qb * (a + 3 * qb) * (a - 3 * qb), by rw [h]; ring⟩
    · have h : a + b = 3 * (qa + qb + 1) := by omega
      exact ⟨a * b * (qa + qb + 1) * (a - b), by rw [h]; ring⟩
    · have h : a - b = 3 * (qa - qb) := by omega
      exact ⟨a * b * (a + b) * (qa - qb), by rw [h]; ring⟩

private theorem sq_eq_odd_sq_of_mod_two {r : ℤ} (hr : r % 2 = 1) :
    ∃ m : ℤ, r ^ 2 = (2 * m + 1) ^ 2 :=
  ⟨r / 2, by congr 1; omega⟩

/-- For any primitive `R` with `R.toSquare = lucasSquare C u v`, the center `C` is an odd square
`(2 * m + 1) ^ 2` satisfying `C % 8 = 1`, `(C - 1) % 8 = 0`, and `(8 : ℤ) ∣ (C - 1)`. -/
theorem primitive_center_odd_sq_and_mod_eight (R : RootSquare3x3) (C u v : ℤ)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (∃ m : ℤ, C = (2 * m + 1) ^ 2) ∧ C % 8 = 1 ∧ (C - 1) % 8 = 0 ∧ (8 : ℤ) ∣ (C - 1) := by
  have hr11 : (R.r11 : ℤ) % 2 = 1 :=
    (TwoAdicValuations.roots_odd_of_primitive R hprim hmag).2.2.2.2.1
  have hC : C = (R.r11 : ℤ) ^ 2 := by
    have h := congrArg Square3x3.a11 hluc
    simpa [RootSquare3x3.toSquare, lucasSquare] using h.symm
  obtain ⟨m, hm⟩ := sq_eq_odd_sq_of_mod_two hr11
  have hCm : C = (2 * m + 1) ^ 2 := hC.trans hm
  exact ⟨⟨m, hCm⟩, hCm ▸ odd_sq_mod_eight m, hCm ▸ odd_sq_sub_one_mod_eight m,
    hCm ▸ eight_dvd_odd_sq_sub_one m⟩

/-- For any primitive `R` with `R.toSquare = lucasSquare C u v`, `8 ∣ u`, `8 ∣ v`, `8 ∣ (u + v)`,
`8 ∣ (u - v)`, and every entry `x` of `R.toSquare` is an odd square satisfying `x % 8 = 1` and
`(x - 1) % 8 = 0`. -/
theorem primitive_steps_and_entries_mod_eight (R : RootSquare3x3) (C u v : ℤ)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (8 : ℤ) ∣ u ∧ (8 : ℤ) ∣ v ∧ (8 : ℤ) ∣ (u + v) ∧ (8 : ℤ) ∣ (u - v) ∧
    ∀ x ∈ R.toSquare.toList,
      (∃ m : ℤ, x = (2 * m + 1) ^ 2) ∧ x % 8 = 1 ∧ (x - 1) % 8 = 0 ∧ (8 : ℤ) ∣ (x - 1) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    TwoAdicValuations.roots_odd_of_primitive R hprim hmag
  obtain ⟨hu', hv'⟩ := TwoAdicValuations.eight_dvd_steps_of_primitive R hprim hmag
  have e11 := congrArg Square3x3.a11 hluc
  have e20 := congrArg Square3x3.a20 hluc
  have e22 := congrArg Square3x3.a22 hluc
  simp only [lucasSquare] at e11 e20 e22
  have hu : (8 : ℤ) ∣ u := (show u = R.toSquare.a22 - R.toSquare.a11 by linarith) ▸ hu'
  have hv : (8 : ℤ) ∣ v := (show v = R.toSquare.a20 - R.toSquare.a11 by linarith) ▸ hv'
  refine ⟨hu, hv, dvd_add hu hv, dvd_sub hu hv, ?_⟩
  intro x hx
  have hodd_sq : ∃ m : ℤ, x = (2 * m + 1) ^ 2 := by
    simp only [RootSquare3x3.toSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sq_eq_odd_sq_of_mod_two h00
    · exact sq_eq_odd_sq_of_mod_two h01
    · exact sq_eq_odd_sq_of_mod_two h02
    · exact sq_eq_odd_sq_of_mod_two h10
    · exact sq_eq_odd_sq_of_mod_two h11
    · exact sq_eq_odd_sq_of_mod_two h12
    · exact sq_eq_odd_sq_of_mod_two h20
    · exact sq_eq_odd_sq_of_mod_two h21
    · exact sq_eq_odd_sq_of_mod_two h22
  rcases hodd_sq with ⟨m, rfl⟩
  exact ⟨⟨m, rfl⟩, odd_sq_mod_eight m, odd_sq_sub_one_mod_eight m, eight_dvd_odd_sq_sub_one m⟩

/-- Master mod-16 / mod-32 / mod-48 / mod-64 synthesis for primitive `R : RootSquare3x3`
(`R.toSquare = lucasSquare C u v`), combining `Mod24`, `Mod32`, and `TwoAdicValuations`. -/
theorem primitive_mod16_mod32_mod64_summary (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    C % 8 = 1 ∧ (C - 1) % 8 = 0 ∧
    (24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧
    ((48 : ℤ) ∣ u ∨ (48 : ℤ) ∣ v ∨ ((48 : ℤ) ∣ (u + v) ∧ (48 : ℤ) ∣ (u - v))) ∧
    Mod32.allLucasOddSq32 (C : ZMod 32) (u : ZMod 32) (v : ZMod 32) = true ∧
    (64 : ℤ) ∣ u * v ∧ (576 : ℤ) ∣ u * v ∧
    (8192 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (1990656 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (∀ x ∈ R.toSquare.toList, x % 8 = 1 ∧ (64 : ℤ) ∣ (x - C) ^ 2) ∧
    (R.toSquare.a00 + R.toSquare.a01 + R.toSquare.a02 + R.toSquare.a10 +
     R.toSquare.a12 + R.toSquare.a20 + R.toSquare.a21 + R.toSquare.a22) % 64 = 8 := by
  obtain ⟨_, hC8, hC1, _⟩ := primitive_center_odd_sq_and_mod_eight R C u v hprim hmag hluc
  obtain ⟨hu8, hv8, _, _, hent8⟩ := primitive_steps_and_entries_mod_eight R C u v hprim hmag hluc
  obtain ⟨hu24, hv24, _, _⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hdic16 := Mod32.lucas_allPositiveSquares_step_div16 C u v hmagL.2.2
  have hdic48 : (48 : ℤ) ∣ u ∨ (48 : ℤ) ∣ v ∨ ((48 : ℤ) ∣ (u + v) ∧ (48 : ℤ) ∣ (u - v)) := by
    rcases hu24 with ⟨a, rfl⟩
    rcases hv24 with ⟨b, rfl⟩
    rcases hdic16 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    · exact Or.inl ⟨k - a, by omega⟩
    · exact Or.inr (Or.inl ⟨k - b, by omega⟩)
    · exact Or.inr (Or.inr ⟨⟨k1 - (a + b), by omega⟩, ⟨k2 - (a - b), by omega⟩⟩)
  have h32 := Mod32.lucas_mod32_sharpness C u v hC8 hu8 hv8
  have huv64 : (64 : ℤ) ∣ u * v := (steps_mod64_quadratic_dvd hu8 hv8).2.2.1
  have huv576 : (576 : ℤ) ∣ u * v := by
    rcases hu24 with ⟨a, rfl⟩; rcases hv24 with ⟨b, rfl⟩; exact ⟨a * b, by ring⟩
  have h8192 := TwoAdicValuations.eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas
    R hprim hmag C u v hluc.symm
  have h1990656 : (1990656 : ℤ) ∣ u * v * (u + v) * (u - v) := by
    rcases hu24 with ⟨a, rfl⟩
    rcases hv24 with ⟨b, rfl⟩
    rcases TwoAdicValuations.two_dvd_step_prod a b with ⟨t2, ht2⟩
    rcases three_dvd_step_prod a b with ⟨t3, ht3⟩
    have h6 : a * b * (a + b) * (a - b) = 6 * (t2 - t3) := by linarith
    refine ⟨t2 - t3, ?_⟩
    calc 24 * a * (24 * b) * (24 * a + 24 * b) * (24 * a - 24 * b)
        = 331776 * (a * b * (a + b) * (a - b)) := by ring
      _ = 331776 * (6 * (t2 - t3)) := by rw [h6]
      _ = 1990656 * (t2 - t3) := by ring
  have hopp := lucas_opposite_products_mod64 C u v hu8 hv8
  have hperim : (R.toSquare.a00 + R.toSquare.a01 + R.toSquare.a02 + R.toSquare.a10 +
      R.toSquare.a12 + R.toSquare.a20 + R.toSquare.a21 + R.toSquare.a22) % 64 = 8 := by
    rw [hluc]
    exact (lucas_odd_center_sums_mod16_32_64 C u v hC8).2.2.2.2.2.2
  refine ⟨hC8, hC1, hu24, hv24, hdic48, h32, huv64, huv576, h8192, h1990656, ?_, hperim⟩
  intro x hx
  have hxL : x ∈ (lucasSquare C u v).toList := hluc ▸ hx
  exact ⟨(hent8 x hx).2.1, hopp.1 x hxL⟩

end MagicSquared.Modular.Mod64Steps
