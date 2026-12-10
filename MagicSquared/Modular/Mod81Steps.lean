import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod27
import MagicSquared.Modular.ThreeAdicValuations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Deeper 3-adic (Mod 81 = 3⁴) Entry, Root, and Step Congruences

This module develops the mod-81 (`3 ^ 4`) local theory and refined 3-adic valuation dichotomies
for `lucasSquare C u v` and primitive `RootSquare3x3` grids, extending `Mod27` and
`ThreeAdicValuations`:

1. **Unit squares modulo 3 and 81 (3-adic Hensel completeness)**:
   Every integer `r` not divisible by `3` satisfies `(r ^ 2) % 3 = 1`. Conversely
   (`mod_three_eq_one_iff_sq_mod81`), `n % 3 = 1` iff `n ≡ (3 * m + 1) ^ 2 (mod 81)` for some
   `m : ℤ`, proving mod-81 sharpness whenever `C % 3 = 1`, `3 ∣ u`, and `3 ∣ v`.
2. **Mod-81 entry, moment, and Hensel–Taylor antipodal root congruences**:
   - Whenever `3 ∣ u` and `3 ∣ v`, every entry `x` satisfies `81 ∣ (x - C) ^ 4`, opposite pairs
     satisfy `81 ∣ (a_opp1 * a_opp2 - C ^ 2) ^ 2`, and the 9-entry 3rd and 4th power sums satisfy
     `162 ∣ (∑ x ^ 3 - 9 * C ^ 3)` and `162 ∣ (∑ x ^ 4 - 9 * C ^ 4)` (hence `81 ∣` both).
   - For any signed antipodal roots `R₁, R₂ ≡ c (mod 3)` (`¬ 3 ∣ c`) with `R₁ ^ 2 = c ^ 2 - d`
     and `R₂ ^ 2 = c ^ 2 + d`, we prove `81 ∣ (4 * c ^ 3 * (R₁ + R₂ - 2 * c) + d ^ 2)` and
     `81 ∣ (8 * c ^ 5 * (R₂ - R₁) - 8 * c ^ 4 * d - d ^ 3)`, yielding the 3-adic valuation jump
     `27 ∣ (R₁ + R₂ - 2 * c) ↔ 81 ∣ (R₁ + R₂ - 2 * c) ↔ 9 ∣ d`.
3. **Refined mod-81 step & 3-adic valuation dichotomies**:
   - Exact 5-way mod-9 step partition when `3 ∣ u` and `3 ∣ v` (`steps_mod9_five_way_dichotomy`),
     giving `19683 = 3 ^ 9 ∣ u * v * (u + v) * (u - v)` when `9 ∣ u ∧ 9 ∣ v`.
   - Exact criteria for `729 = 3 ^ 6` and `2187 = 3 ^ 7` dividing `u * v * (u + v) * (u - v)`.
   - Mod-81 center-divisible-by-3 descent: `3 ∣ C` forces one step divisible by `81`, and `27 ∣ C`
     forces `81 ∣ C`, `243 ∣ u`, `243 ∣ v`, and `21 ≤ vp 3 (u * v * (u + v) * (u - v))`.
-/

namespace MagicSquared.Modular.Mod81Steps

open MagicSquared.Ultrametric
open MagicSquared.Modular.ThreeAdicValuations

private theorem three_dvd_of_not_dvd_mul {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hab : (3 : ℤ) ∣ (a * b)) : (3 : ℤ) ∣ b := by
  have ha0 : a % 3 ≠ 0 := fun hm => ha (Int.dvd_of_emod_eq_zero hm)
  have hac : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hbc : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hab with ⟨k, hk⟩
  have hmod : ((a % 3) * (b % 3)) % 3 = 0 := by rw [← Int.mul_emod, hk]; omega
  rcases hac with h1 | h2 <;> rcases hbc with g0 | g1 | g2
  · exact Int.dvd_of_emod_eq_zero g0
  · rw [h1, g1] at hmod; omega
  · rw [h1, g2] at hmod; omega
  · exact Int.dvd_of_emod_eq_zero g0
  · rw [h2, g1] at hmod; omega
  · rw [h2, g2] at hmod; omega

private theorem nine_dvd_of_not_three_dvd_mul {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hab : (9 : ℤ) ∣ (a * b)) : (9 : ℤ) ∣ b := by
  rcases three_dvd_of_not_dvd_mul ha (dvd_trans (by norm_num) hab) with ⟨b1, rfl⟩
  rcases hab with ⟨k, hk⟩
  have hb1 : a * b1 = 3 * k := by
    linarith [show a * (3 * b1) = 3 * (a * b1) by ring]
  rcases three_dvd_of_not_dvd_mul ha ⟨k, hb1⟩ with ⟨b2, rfl⟩
  exact ⟨b2, by ring⟩

private theorem twentyseven_dvd_of_not_three_dvd_mul {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hab : (27 : ℤ) ∣ (a * b)) : (27 : ℤ) ∣ b := by
  rcases nine_dvd_of_not_three_dvd_mul ha (dvd_trans (by norm_num) hab) with ⟨b1, rfl⟩
  rcases hab with ⟨k, hk⟩
  have hb1 : a * b1 = 3 * k := by
    linarith [show a * (9 * b1) = 9 * (a * b1) by ring]
  rcases three_dvd_of_not_dvd_mul ha ⟨k, hb1⟩ with ⟨b2, rfl⟩
  exact ⟨b2, by ring⟩

private theorem eightyone_dvd_of_not_three_dvd_mul {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hab : (81 : ℤ) ∣ (a * b)) : (81 : ℤ) ∣ b := by
  rcases twentyseven_dvd_of_not_three_dvd_mul ha (dvd_trans (by norm_num) hab) with ⟨b1, rfl⟩
  rcases hab with ⟨k, hk⟩
  have hb1 : a * b1 = 3 * k := by
    linarith [show a * (27 * b1) = 27 * (a * b1) by ring]
  rcases three_dvd_of_not_dvd_mul ha ⟨k, hb1⟩ with ⟨b2, rfl⟩
  exact ⟨b2, by ring⟩

/-! ### Part 1: Unit Squares Modulo 3 and 81 (3-adic Hensel Completeness) -/

/-- Every integer not divisible by `3` has square congruent to `1` modulo `3`. -/
theorem unit_sq_mod_three {r : ℤ} (hr : ¬ (3 : ℤ) ∣ r) : (r ^ 2) % 3 = 1 := by
  have h0 : r % 3 ≠ 0 := fun hm => hr (Int.dvd_of_emod_eq_zero hm)
  have hcases : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hq : r ^ 2 = 3 * (3 * (r / 3) ^ 2 + 2 * (r / 3)) + 1 := by
      have hrq : r = 3 * (r / 3) + 1 := by omega
      conv_lhs => rw [hrq]
      ring
    omega
  · have hq : r ^ 2 = 3 * (3 * (r / 3) ^ 2 + 4 * (r / 3) + 1) + 1 := by
      have hrq : r = 3 * (r / 3) + 2 := by omega
      conv_lhs => rw [hrq]
      ring
    omega

/-- In particular, `(3 * m + 1) ^ 2 % 3 = 1` for every `m : ℤ`. -/
theorem three_mul_add_one_sq_mod_three (m : ℤ) : ((3 * m + 1) ^ 2) % 3 = 1 :=
  unit_sq_mod_three (by rintro ⟨k, hk⟩; omega)

/-- 3-adic Hensel completeness at `3 ^ 4 = 81`: `n % 3 = 1` iff `n ≡ (3 * m + 1) ^ 2 (mod 81)`. -/
theorem mod_three_eq_one_iff_sq_mod81 (n : ℤ) :
    n % 3 = 1 ↔ ∃ m : ℤ, (81 : ℤ) ∣ (n - (3 * m + 1) ^ 2) := by
  constructor
  · intro h3
    set r := n % 81
    set q := n / 81
    have hnq : n = 81 * q + r := (Int.ediv_add_emod n 81).symm
    have hr : r = 1 ∨ r = 4 ∨ r = 7 ∨ r = 10 ∨ r = 13 ∨ r = 16 ∨ r = 19 ∨ r = 22 ∨ r = 25 ∨
        r = 28 ∨ r = 31 ∨ r = 34 ∨ r = 37 ∨ r = 40 ∨ r = 43 ∨ r = 46 ∨ r = 49 ∨ r = 52 ∨
        r = 55 ∨ r = 58 ∨ r = 61 ∨ r = 64 ∨ r = 67 ∨ r = 70 ∨ r = 73 ∨ r = 76 ∨ r = 79 := by
      omega
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h
    · exact ⟨0, q, by omega⟩
    · exact ⟨26, q - 77, by omega⟩
    · exact ⟨4, q - 2, by omega⟩
    · exact ⟨15, q - 26, by omega⟩
    · exact ⟨5, q - 3, by omega⟩
    · exact ⟨1, q, by omega⟩
    · exact ⟨3, q - 1, by omega⟩
    · exact ⟨11, q - 14, by omega⟩
    · exact ⟨25, q - 71, by omega⟩
    · exact ⟨18, q - 37, by omega⟩
    · exact ⟨17, q - 33, by omega⟩
    · exact ⟨22, q - 55, by omega⟩
    · exact ⟨6, q - 4, by omega⟩
    · exact ⟨23, q - 60, by omega⟩
    · exact ⟨19, q - 41, by omega⟩
    · exact ⟨21, q - 50, by omega⟩
    · exact ⟨2, q, by omega⟩
    · exact ⟨16, q - 29, by omega⟩
    · exact ⟨9, q - 9, by omega⟩
    · exact ⟨8, q - 7, by omega⟩
    · exact ⟨13, q - 19, by omega⟩
    · exact ⟨24, q - 65, by omega⟩
    · exact ⟨14, q - 22, by omega⟩
    · exact ⟨10, q - 11, by omega⟩
    · exact ⟨12, q - 16, by omega⟩
    · exact ⟨20, q - 45, by omega⟩
    · exact ⟨7, q - 5, by omega⟩
  · rintro ⟨m, k, hk⟩
    have hm := three_mul_add_one_sq_mod_three m
    omega

/-- Mod-81 Hensel sharpness on `lucasSquare C u v`: whenever `C % 3 = 1`, `3 ∣ u`, and `3 ∣ v`,
every entry `x` satisfies `x % 3 = 1`, `81 ∣ (x - 1) ^ 4`, and `x ≡ (3 * m + 1) ^ 2 (mod 81)`. -/
theorem lucas_mod81_sharpness (C u v : ℤ) (hC : C % 3 = 1) (hu : (3 : ℤ) ∣ u) (hv : (3 : ℤ) ∣ v) :
    ∀ x ∈ (lucasSquare C u v).toList,
      x % 3 = 1 ∧ (81 : ℤ) ∣ (x - 1) ^ 4 ∧ ∃ m : ℤ, (81 : ℤ) ∣ (x - (3 * m + 1) ^ 2) := by
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  intro x hx
  have hx3 : x % 3 = 1 := by
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases Int.dvd_of_emod_eq_zero (show (x - 1) % 3 = 0 by omega) with ⟨t, ht⟩
  exact ⟨hx3, ⟨t ^ 4, by rw [ht]; ring⟩, (mod_three_eq_one_iff_sq_mod81 x).mp hx3⟩

/-! ### Part 2: Mod-81 Entry, Moment, and Hensel–Taylor Antipodal Root Congruences -/

/-- Exact mod-81 entry-shift, opposite-product, and 3rd/4th power-moment congruences whenever
`3 ∣ u` and `3 ∣ v` (`u = 3 * u', v = 3 * v'`). -/
theorem lucas_mod81_entry_and_moment_congruences (C u v : ℤ)
    (hu : (3 : ℤ) ∣ u) (hv : (3 : ℤ) ∣ v) :
    let S := lucasSquare C u v
    (∀ x ∈ S.toList, (81 : ℤ) ∣ (x - C) ^ 4 ∧ (27 : ℤ) ∣ (x - C) ^ 3 ∧ (9 : ℤ) ∣ (x - C) ^ 2) ∧
    (81 : ℤ) ∣ (S.a00 * S.a22 - C ^ 2) ^ 2 ∧ (81 : ℤ) ∣ (S.a02 * S.a20 - C ^ 2) ^ 2 ∧
    (81 : ℤ) ∣ (S.a21 * S.a01 - C ^ 2) ^ 2 ∧ (81 : ℤ) ∣ (S.a12 * S.a10 - C ^ 2) ^ 2 ∧
    (162 : ℤ) ∣ (S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 + S.a10 ^ 3 + S.a11 ^ 3 +
      S.a12 ^ 3 + S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3 - 9 * C ^ 3) ∧
    (162 : ℤ) ∣ (S.a00 ^ 4 + S.a01 ^ 4 + S.a02 ^ 4 + S.a10 ^ 4 + S.a11 ^ 4 +
      S.a12 ^ 4 + S.a20 ^ 4 + S.a21 ^ 4 + S.a22 ^ 4 - 9 * C ^ 4) := by
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  refine ⟨?_, ⟨a ^ 4, by dsimp [lucasSquare]; ring⟩, ⟨b ^ 4, by dsimp [lucasSquare]; ring⟩,
    ⟨(a + b) ^ 4, by dsimp [lucasSquare]; ring⟩, ⟨(a - b) ^ 4, by dsimp [lucasSquare]; ring⟩,
    ⟨C * (a ^ 2 + b ^ 2), by dsimp [lucasSquare]; ring⟩,
    ⟨2 * C ^ 2 * (a ^ 2 + b ^ 2) + 3 * a ^ 4 + 12 * a ^ 2 * b ^ 2 + 3 * b ^ 4,
      by dsimp [lucasSquare]; ring⟩⟩
  intro x hx
  have hd3 : (3 : ℤ) ∣ (x - C) := by
    simp only [lucasSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨-a, by ring⟩
    · exact ⟨a + b, by ring⟩
    · exact ⟨-b, by ring⟩
    · exact ⟨a - b, by ring⟩
    · exact ⟨0, by ring⟩
    · exact ⟨-a + b, by ring⟩
    · exact ⟨b, by ring⟩
    · exact ⟨-a - b, by ring⟩
    · exact ⟨a, by ring⟩
  rcases hd3 with ⟨w, hw⟩
  exact ⟨⟨w ^ 4, by rw [hw]; ring⟩, ⟨w ^ 3, by rw [hw]; ring⟩, ⟨w ^ 2, by rw [hw]; ring⟩⟩

/-- 3-adic Hensel–Taylor congruences modulo `81` for signed antipodal roots `R₁, R₂ ≡ c (mod 3)`
satisfying `R₁ ^ 2 = c ^ 2 - d` and `R₂ ^ 2 = c ^ 2 + d` with `¬ 3 ∣ c`, plus the valuation-jump
law `27 ∣ (R₁ + R₂ - 2 * c) ↔ 81 ∣ (R₁ + R₂ - 2 * c) ↔ 9 ∣ d`. -/
theorem antipodal_signed_roots_mod81 {c R₁ R₂ d : ℤ}
    (hc : ¬ (3 : ℤ) ∣ c) (h1 : (3 : ℤ) ∣ (R₁ - c)) (h2 : (3 : ℤ) ∣ (R₂ - c))
    (hr1 : R₁ ^ 2 = c ^ 2 - d) (hr2 : R₂ ^ 2 = c ^ 2 + d) :
    (3 : ℤ) ∣ d ∧ (9 : ℤ) ∣ (R₁ + R₂ - 2 * c) ∧
    (81 : ℤ) ∣ (4 * c ^ 3 * (R₁ + R₂ - 2 * c) + d ^ 2) ∧
    (81 : ℤ) ∣ (8 * c ^ 5 * (R₂ - R₁) - 8 * c ^ 4 * d - d ^ 3) ∧
    ((27 : ℤ) ∣ (R₁ + R₂ - 2 * c) ↔ (9 : ℤ) ∣ d) ∧
    ((81 : ℤ) ∣ (R₁ + R₂ - 2 * c) ↔ (9 : ℤ) ∣ d) := by
  rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
  have hR1 : R₁ = c + 3 * k1 := by linarith
  have hR2 : R₂ = c + 3 * k2 := by linarith
  have hd_eq : d = -(2 * c * (3 * k1) + (3 * k1) ^ 2) := by
    have := hr1; rw [hR1] at this; linarith
  have hd3 : (3 : ℤ) ∣ d := ⟨-(2 * c * k1 + 3 * k1 ^ 2), by rw [hd_eq]; ring⟩
  have hap : (c + 3 * k1) ^ 2 + (c + 3 * k2) ^ 2 - 2 * c ^ 2 = 0 := by
    rw [← hR1, ← hR2, hr1, hr2]; ring
  have hap3 : 2 * c * (k1 + k2) + 3 * (k1 ^ 2 + k2 ^ 2) = 0 := by
    have : 3 * (2 * c * (k1 + k2) + 3 * (k1 ^ 2 + k2 ^ 2)) =
        (c + 3 * k1) ^ 2 + (c + 3 * k2) ^ 2 - 2 * c ^ 2 := by ring
    linarith
  have hn2c : ¬ (3 : ℤ) ∣ (2 * c) := fun h => hc (three_dvd_of_not_dvd_mul (by norm_num) h)
  have hdvd_k : (3 : ℤ) ∣ (2 * c * (k1 + k2)) := ⟨-(k1 ^ 2 + k2 ^ 2), by linarith⟩
  rcases three_dvd_of_not_dvd_mul hn2c hdvd_k with ⟨t, ht⟩
  have hk2_eq : k2 = 3 * t - k1 := by linarith
  have hR2' : R₂ = c + 3 * (3 * t - k1) := by rw [hR2, hk2_eq]
  have hap' : (c + 3 * k1) ^ 2 + (c + 3 * (3 * t - k1)) ^ 2 - 2 * c ^ 2 = 0 := by
    rw [← hk2_eq]; exact hap
  have hsum9 : R₁ + R₂ - 2 * c = 9 * t := by rw [hR1, hR2']; ring
  set K := 9 * c * t ^ 3 - 5 * k1 ^ 4 + 30 * k1 ^ 3 * t - 63 * k1 ^ 2 * t ^ 2 + 54 * k1 * t ^ 3
  have htay1 : 4 * c ^ 3 * (R₁ + R₂ - 2 * c) + d ^ 2 = 81 * K := by
    calc 4 * c ^ 3 * (R₁ + R₂ - 2 * c) + d ^ 2
        = (2 * c ^ 2 + 6 * c * k1 - 9 * c * t + 27 * k1 ^ 2 - 54 * k1 * t) *
            ((c + 3 * k1) ^ 2 + (c + 3 * (3 * t - k1)) ^ 2 - 2 * c ^ 2) + 81 * K := by
          rw [hR1, hR2', hd_eq]; ring
      _ = 81 * K := by rw [hap']; ring
  have htay2 : (81 : ℤ) ∣ (8 * c ^ 5 * (R₂ - R₁) - 8 * c ^ 4 * d - d ^ 3) := by
    refine ⟨-24 * c ^ 3 * k1 * t ^ 2 + 18 * c ^ 3 * t ^ 3 + 30 * c ^ 2 * k1 ^ 3 * t -
      54 * c ^ 2 * k1 ^ 2 * t ^ 2 + 12 * c * k1 ^ 5 + 18 * c * k1 ^ 4 * t -
      27 * c * k1 ^ 3 * t ^ 2 + 9 * k1 ^ 6, ?_⟩
    calc 8 * c ^ 5 * (R₂ - R₁) - 8 * c ^ 4 * d - d ^ 3
        = (4 * c ^ 4 + 12 * c ^ 3 * k1 - 18 * c ^ 3 * t + 54 * c ^ 2 * k1 ^ 2 + 27 * c * k1 ^ 3) *
            ((c + 3 * k1) ^ 2 + (c + 3 * (3 * t - k1)) ^ 2 - 2 * c ^ 2) +
          81 * (-24 * c ^ 3 * k1 * t ^ 2 + 18 * c ^ 3 * t ^ 3 + 30 * c ^ 2 * k1 ^ 3 * t -
            54 * c ^ 2 * k1 ^ 2 * t ^ 2 + 12 * c * k1 ^ 5 + 18 * c * k1 ^ 4 * t -
            27 * c * k1 ^ 3 * t ^ 2 + 9 * k1 ^ 6) := by
          rw [hR1, hR2', hd_eq]; ring
      _ = _ := by rw [hap']; ring
  have hc4 : ¬ (3 : ℤ) ∣ (4 * c ^ 3) := by
    intro h
    have h1 : (3 : ℤ) ∣ (4 * (c * (c * c))) := by
      have heq : 4 * c ^ 3 = 4 * (c * (c * c)) := by ring
      rwa [heq] at h
    have h2 : (3 : ℤ) ∣ (c * (c * c)) := three_dvd_of_not_dvd_mul (by norm_num) h1
    have h3 : (3 : ℤ) ∣ (c * c) := three_dvd_of_not_dvd_mul hc h2
    exact hc (three_dvd_of_not_dvd_mul hc h3)
  have h81_iff : (81 : ℤ) ∣ (R₁ + R₂ - 2 * c) ↔ (9 : ℤ) ∣ d := by
    constructor
    · rintro ⟨q, hq⟩
      rcases hd3 with ⟨w, rfl⟩
      have hw2 : w ^ 2 = 9 * (K - 4 * c ^ 3 * q) := by
        have hsub : 4 * c ^ 3 * (81 * q) + (3 * w) ^ 2 = 81 * K := by rw [← hq]; exact htay1
        linarith [show 4 * c ^ 3 * (81 * q) = 81 * (4 * c ^ 3 * q) by ring,
          show (3 * w) ^ 2 = 9 * w ^ 2 by ring]
      have hw3 : (3 : ℤ) ∣ w := by
        by_contra hnw; have := unit_sq_mod_three hnw; omega
      rcases hw3 with ⟨z, rfl⟩
      exact ⟨z, by ring⟩
    · rintro ⟨z, rfl⟩
      have h9 : 4 * c ^ 3 * t = 9 * (K - z ^ 2) := by
        have hsub : 4 * c ^ 3 * (9 * t) + (9 * z) ^ 2 = 81 * K := by rw [← hsum9]; exact htay1
        linarith [show 4 * c ^ 3 * (9 * t) = 9 * (4 * c ^ 3 * t) by ring,
          show (9 * z) ^ 2 = 81 * z ^ 2 by ring]
      rcases nine_dvd_of_not_three_dvd_mul hc4 ⟨K - z ^ 2, h9⟩ with ⟨t2, rfl⟩
      exact ⟨t2, by rw [hsum9]; ring⟩
  have h27_iff : (27 : ℤ) ∣ (R₁ + R₂ - 2 * c) ↔ (9 : ℤ) ∣ d := by
    constructor
    · rintro ⟨q, hq⟩
      rcases hd3 with ⟨w, rfl⟩
      have hw2 : w ^ 2 = 3 * (3 * K - 4 * c ^ 3 * q) := by
        have hsub : 4 * c ^ 3 * (27 * q) + (3 * w) ^ 2 = 81 * K := by rw [← hq]; exact htay1
        linarith [show 4 * c ^ 3 * (27 * q) = 27 * (4 * c ^ 3 * q) by ring,
          show (3 * w) ^ 2 = 9 * w ^ 2 by ring]
      have hw3 : (3 : ℤ) ∣ w := by
        by_contra hnw; have := unit_sq_mod_three hnw; omega
      rcases hw3 with ⟨z, rfl⟩
      exact ⟨z, by ring⟩
    · exact fun hd9 => dvd_trans (by norm_num : (27 : ℤ) ∣ 81) (h81_iff.mpr hd9)
  exact ⟨hd3, ⟨t, hsum9⟩, ⟨K, htay1⟩, htay2, h27_iff, h81_iff⟩

/-! ### Part 3: Refined Mod-81 Step & 3-adic Valuation Dichotomies -/

private theorem three_dvd_step_prod_int (a b : ℤ) :
    (3 : ℤ) ∣ a * b * (a + b) * (a - b) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  set qa := a / 3; set qb := b / 3
  rcases ha with ha0 | ha1 | ha2 <;> rcases hb with hb0 | hb1 | hb2
  · exact ⟨qa * b * (3 * qa + b) * (3 * qa - b), by rw [show a = 3 * qa by omega]; ring⟩
  · exact ⟨qa * b * (3 * qa + b) * (3 * qa - b), by rw [show a = 3 * qa by omega]; ring⟩
  · exact ⟨qa * b * (3 * qa + b) * (3 * qa - b), by rw [show a = 3 * qa by omega]; ring⟩
  · exact ⟨a * qb * (a + 3 * qb) * (a - 3 * qb), by rw [show b = 3 * qb by omega]; ring⟩
  · exact ⟨a * b * (a + b) * (qa - qb), by rw [show a - b = 3 * (qa - qb) by omega]; ring⟩
  · exact ⟨a * b * (qa + qb + 1) * (a - b), by rw [show a + b = 3 * (qa + qb + 1) by omega]; ring⟩
  · exact ⟨a * qb * (a + 3 * qb) * (a - 3 * qb), by rw [show b = 3 * qb by omega]; ring⟩
  · exact ⟨a * b * (qa + qb + 1) * (a - b), by rw [show a + b = 3 * (qa + qb + 1) by omega]; ring⟩
  · exact ⟨a * b * (a + b) * (qa - qb), by rw [show a - b = 3 * (qa - qb) by omega]; ring⟩

/-- Exact 5-way mod-9 / mod-81 step partition whenever `3 ∣ u` and `3 ∣ v`. -/
theorem steps_mod9_five_way_dichotomy {u v : ℤ} (hu : (3 : ℤ) ∣ u) (hv : (3 : ℤ) ∣ v) :
    ((9 : ℤ) ∣ u ∧ ¬ (9 : ℤ) ∣ v ∧ ¬ (9 : ℤ) ∣ (u + v) ∧ ¬ (9 : ℤ) ∣ (u - v)) ∨
    (¬ (9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v ∧ ¬ (9 : ℤ) ∣ (u + v) ∧ ¬ (9 : ℤ) ∣ (u - v)) ∨
    (¬ (9 : ℤ) ∣ u ∧ ¬ (9 : ℤ) ∣ v ∧ (9 : ℤ) ∣ (u + v) ∧ ¬ (9 : ℤ) ∣ (u - v)) ∨
    (¬ (9 : ℤ) ∣ u ∧ ¬ (9 : ℤ) ∣ v ∧ ¬ (9 : ℤ) ∣ (u + v) ∧ (9 : ℤ) ∣ (u - v)) ∨
    ((9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v ∧ (9 : ℤ) ∣ (u + v) ∧ (9 : ℤ) ∣ (u - v) ∧
      ((27 : ℤ) ∣ u ∨ (27 : ℤ) ∣ v ∨ (27 : ℤ) ∣ (u + v) ∨ (27 : ℤ) ∣ (u - v)) ∧
      (81 : ℤ) ∣ (u * v) ∧ (19683 : ℤ) ∣ u * v * (u + v) * (u - v)) := by
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha0 | ha1 | ha2
  · rcases hb with hb0 | hb1 | hb2
    · right; right; right; right
      rcases Int.dvd_of_emod_eq_zero ha0 with ⟨ka, rfl⟩
      rcases Int.dvd_of_emod_eq_zero hb0 with ⟨kb, rfl⟩
      rcases three_dvd_step_prod_int ka kb with ⟨t, ht⟩
      have h27 : (27 : ℤ) ∣ (3 * (3 * ka)) ∨ (27 : ℤ) ∣ (3 * (3 * kb)) ∨
          (27 : ℤ) ∣ (3 * (3 * ka) + 3 * (3 * kb)) ∨ (27 : ℤ) ∣ (3 * (3 * ka) - 3 * (3 * kb)) := by
        have hka : ka % 3 = 0 ∨ ka % 3 = 1 ∨ ka % 3 = 2 := by omega
        have hkb : kb % 3 = 0 ∨ kb % 3 = 1 ∨ kb % 3 = 2 := by omega
        rcases hka with h1 | h1 | h1 <;> rcases hkb with h2 | h2 | h2
        · exact Or.inl ⟨ka / 3, by omega⟩
        · exact Or.inl ⟨ka / 3, by omega⟩
        · exact Or.inl ⟨ka / 3, by omega⟩
        · exact Or.inr (Or.inl ⟨kb / 3, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨ka / 3 - kb / 3, by omega⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨ka / 3 + kb / 3 + 1, by omega⟩))
        · exact Or.inr (Or.inl ⟨kb / 3, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨ka / 3 + kb / 3 + 1, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨ka / 3 - kb / 3, by omega⟩))
      refine ⟨⟨ka, by ring⟩, ⟨kb, by ring⟩, ⟨ka + kb, by ring⟩, ⟨ka - kb, by ring⟩,
        h27, ⟨ka * kb, by ring⟩, ⟨t, ?_⟩⟩
      calc 3 * (3 * ka) * (3 * (3 * kb)) * (3 * (3 * ka) + 3 * (3 * kb)) *
              (3 * (3 * ka) - 3 * (3 * kb))
          = 6561 * (ka * kb * (ka + kb) * (ka - kb)) := by ring
        _ = 19683 * t := by rw [ht]; ring
    · exact Or.inl ⟨⟨a / 3, by omega⟩, by rintro ⟨k, hk⟩; omega,
        by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega⟩
    · exact Or.inl ⟨⟨a / 3, by omega⟩, by rintro ⟨k, hk⟩; omega,
        by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega⟩
  · rcases hb with hb0 | hb1 | hb2
    · exact Or.inr (Or.inl ⟨by rintro ⟨k, hk⟩; omega, ⟨b / 3, by omega⟩,
        by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rintro ⟨k, hk⟩; omega,
        by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega, ⟨a / 3 - b / 3, by omega⟩⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨by rintro ⟨k, hk⟩; omega,
        by rintro ⟨k, hk⟩; omega, ⟨a / 3 + b / 3 + 1, by omega⟩, by rintro ⟨k, hk⟩; omega⟩))
  · rcases hb with hb0 | hb1 | hb2
    · exact Or.inr (Or.inl ⟨by rintro ⟨k, hk⟩; omega, ⟨b / 3, by omega⟩,
        by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rintro ⟨k, hk⟩; omega,
        by rintro ⟨k, hk⟩; omega, ⟨a / 3 + b / 3 + 1, by omega⟩, by rintro ⟨k, hk⟩; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rintro ⟨k, hk⟩; omega,
        by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega, ⟨a / 3 - b / 3, by omega⟩⟩)))

private theorem check_single_step (P s r1 r2 r3 : ℤ) (hprod : P = s * (r1 * r2 * r3))
    (h1 : (3 : ℤ) ∣ r1 ∧ ¬ (9 : ℤ) ∣ r1) (h2 : (3 : ℤ) ∣ r2 ∧ ¬ (9 : ℤ) ∣ r2)
    (h3 : (3 : ℤ) ∣ r3 ∧ ¬ (9 : ℤ) ∣ r3) :
    ((729 : ℤ) ∣ P ↔ (27 : ℤ) ∣ s) ∧ ((2187 : ℤ) ∣ P ↔ (81 : ℤ) ∣ s) := by
  rcases h1 with ⟨⟨a1, rfl⟩, hn1⟩; rcases h2 with ⟨⟨a2, rfl⟩, hn2⟩; rcases h3 with ⟨⟨a3, rfl⟩, hn3⟩
  have hna1 : ¬ (3 : ℤ) ∣ a1 := fun ⟨k, hk⟩ => hn1 ⟨k, by rw [hk]; ring⟩
  have hna2 : ¬ (3 : ℤ) ∣ a2 := fun ⟨k, hk⟩ => hn2 ⟨k, by rw [hk]; ring⟩
  have hna3 : ¬ (3 : ℤ) ∣ a3 := fun ⟨k, hk⟩ => hn3 ⟨k, by rw [hk]; ring⟩
  have hnA : ¬ (3 : ℤ) ∣ (a1 * a2 * a3) := fun h =>
    hna3 (three_dvd_of_not_dvd_mul hna2 (three_dvd_of_not_dvd_mul hna1 (by rwa [mul_assoc] at h)))
  have heq : P = 27 * ((a1 * a2 * a3) * s) := by rw [hprod]; ring
  rw [heq]
  exact ⟨⟨fun ⟨k, hk⟩ => twentyseven_dvd_of_not_three_dvd_mul hnA ⟨k, by linarith⟩,
      fun ⟨k, hk⟩ => ⟨a1 * a2 * a3 * k, by rw [hk]; ring⟩⟩,
    ⟨fun ⟨k, hk⟩ => eightyone_dvd_of_not_three_dvd_mul hnA ⟨k, by linarith⟩,
      fun ⟨k, hk⟩ => ⟨a1 * a2 * a3 * k, by rw [hk]; ring⟩⟩⟩

/-- Exact `729 = 3 ^ 6` and `2187 = 3 ^ 7` step-product divisibility criteria extending
`ThreeAdicValuations.eighty_one_and_243_dvd_step_prod_of_lucas`. -/
theorem step_prod_dvd_729_and_2187_iff {u v : ℤ}
    (hu3 : (3 : ℤ) ∣ u) (hv3 : (3 : ℤ) ∣ v) :
    ((729 : ℤ) ∣ u * v * (u + v) * (u - v) ↔
      ((9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v) ∨
      (27 : ℤ) ∣ u ∨ (27 : ℤ) ∣ v ∨ (27 : ℤ) ∣ (u + v) ∨ (27 : ℤ) ∣ (u - v)) ∧
    ((2187 : ℤ) ∣ u * v * (u + v) * (u - v) ↔
      ((9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v) ∨
      (81 : ℤ) ∣ u ∨ (81 : ℤ) ∣ v ∨ (81 : ℤ) ∣ (u + v) ∨ (81 : ℤ) ∣ (u - v)) := by
  have huv3 : (3 : ℤ) ∣ (u + v) := dvd_add hu3 hv3
  have humv3 : (3 : ℤ) ∣ (u - v) := dvd_sub hu3 hv3
  have not27 : ∀ {x : ℤ}, ¬ (9 : ℤ) ∣ x → ¬ (27 : ℤ) ∣ x :=
    fun hn hd => hn (dvd_trans (by norm_num) hd)
  have not81 : ∀ {x : ℤ}, ¬ (9 : ℤ) ∣ x → ¬ (81 : ℤ) ∣ x :=
    fun hn hd => hn (dvd_trans (by norm_num) hd)
  rcases steps_mod9_five_way_dichotomy hu3 hv3 with
      ⟨_, hnv9, hnuv9, hnumv9⟩ | ⟨hnu9, _, hnuv9, hnumv9⟩ |
      ⟨hnu9, hnv9, _, hnumv9⟩ | ⟨hnu9, hnv9, hnuv9, _⟩ |
      ⟨hu9, hv9, _, _, _, _, h19683⟩
  · obtain ⟨c1, c2⟩ := check_single_step (u * v * (u + v) * (u - v)) u v (u + v) (u - v) (by ring)
      ⟨hv3, hnv9⟩ ⟨huv3, hnuv9⟩ ⟨humv3, hnumv9⟩
    simp [c1, c2, hnv9, not27 hnv9, not27 hnuv9, not27 hnumv9,
      not81 hnv9, not81 hnuv9, not81 hnumv9]
  · obtain ⟨c1, c2⟩ := check_single_step (u * v * (u + v) * (u - v)) v u (u + v) (u - v) (by ring)
      ⟨hu3, hnu9⟩ ⟨huv3, hnuv9⟩ ⟨humv3, hnumv9⟩
    simp [c1, c2, hnu9, not27 hnu9, not27 hnuv9, not27 hnumv9,
      not81 hnu9, not81 hnuv9, not81 hnumv9]
  · obtain ⟨c1, c2⟩ := check_single_step (u * v * (u + v) * (u - v)) (u + v) u v (u - v) (by ring)
      ⟨hu3, hnu9⟩ ⟨hv3, hnv9⟩ ⟨humv3, hnumv9⟩
    simp [c1, c2, hnu9, not27 hnu9, not27 hnv9, not27 hnumv9,
      not81 hnu9, not81 hnv9, not81 hnumv9]
  · obtain ⟨c1, c2⟩ := check_single_step (u * v * (u + v) * (u - v)) (u - v) u v (u + v) (by ring)
      ⟨hu3, hnu9⟩ ⟨hv3, hnv9⟩ ⟨huv3, hnuv9⟩
    simp [c1, c2, hnu9, not27 hnu9, not27 hnv9, not27 hnuv9,
      not81 hnu9, not81 hnv9, not81 hnuv9]
  · exact ⟨⟨fun _ => Or.inl ⟨hu9, hv9⟩,
      fun _ => dvd_trans (by norm_num : (729 : ℤ) ∣ 19683) h19683⟩,
      ⟨fun _ => Or.inl ⟨hu9, hv9⟩,
      fun _ => dvd_trans (by norm_num : (2187 : ℤ) ∣ 19683) h19683⟩⟩

/-- Refined 3-adic valuation dichotomy extending `ThreeAdicValuations`: on any magic Lucas square
of squares, either `min (vp 3 u) (vp 3 v) = 1` (with three steps of valuation `1` and one step `s`
of valuation `≥ 2` satisfying `vp 3 (prod) = 3 + vp 3 s`), or `2 ≤ min (vp 3 u) (vp 3 v)` (forcing
`9 ≤ vp 3 (prod)` and `(19683 : ℤ) ∣ u * v * (u + v) * (u - v)`). -/
theorem three_adic_valuation_dichotomy_of_magic (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (min (vp 3 u) (vp 3 v) = 1 ∧
      [vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count 1 = 3 ∧
      ∃ s ∈ [u, v, u + v, u - v], 2 ≤ vp 3 s ∧
        vp 3 (u * v * (u + v) * (u - v)) = 3 + vp 3 s) ∨
    (2 ≤ min (vp 3 u) (vp 3 v) ∧ (9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v ∧
      9 ≤ vp 3 (u * v * (u + v) * (u - v)) ∧
      (19683 : ℤ) ∣ u * v * (u + v) * (u - v)) := by
  have hmin1 := three_adic_steps_min_ge_one_of_lucas C u v hmag
  obtain ⟨hu0, hv0, hadd0, hsub0⟩ := lucas_steps_ne_zero_of_magic hmag
  have hprod0 : u * v * (u + v) * (u - v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) hadd0) hsub0
  by_cases hmin2 : 2 ≤ min (vp 3 u) (vp 3 v)
  · right
    have hu9 : (9 : ℤ) ∣ u := by
      simpa using (pow_dvd_iff_le_vp Nat.prime_three hu0 2).mpr (le_trans hmin2 (min_le_left _ _))
    have hv9 : (9 : ℤ) ∣ v := by
      simpa using (pow_dvd_iff_le_vp Nat.prime_three hv0 2).mpr (le_trans hmin2 (min_le_right _ _))
    have hge := three_adic_step_prod_vp_ge hu0 hv0 hadd0 hsub0
    have hvp9 : 9 ≤ vp 3 (u * v * (u + v) * (u - v)) := by omega
    have hdvd9 : (3 : ℤ) ^ 9 ∣ u * v * (u + v) * (u - v) :=
      (pow_dvd_iff_le_vp Nat.prime_three hprod0 9).mpr hvp9
    exact ⟨hmin2, hu9, hv9, hvp9, by simpa using hdvd9⟩
  · left
    have hmin_eq : min (vp 3 u) (vp 3 v) = 1 := by omega
    have hcnt : [vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count 1 = 3 := by
      have hc := (three_adic_valuation_count_eq_three hu0 hv0 hadd0 hsub0).1
      rwa [hmin_eq] at hc
    have hall_ge := (three_adic_valuation_three_min hu0 hv0 hadd0 hsub0).2
    rw [hmin_eq] at hall_ge
    have hsum := vp_three_step_prod hu0 hv0 hadd0 hsub0
    have hge_u : 1 ≤ vp 3 u := hall_ge _ (by simp)
    have hge_v : 1 ≤ vp 3 v := hall_ge _ (by simp)
    have hge_add : 1 ≤ vp 3 (u + v) := hall_ge _ (by simp)
    have hge_sub : 1 ≤ vp 3 (u - v) := hall_ge _ (by simp)
    obtain ⟨hu3, hv3⟩ := Mod27.lucas_squares_three_dvd_uv C u v hmag.2.2
    have vp_eq_one_of_not9 : ∀ {x : ℤ}, x ≠ 0 → 1 ≤ vp 3 x → ¬ (9 : ℤ) ∣ x → vp 3 x = 1 := by
      intro x hx0 h1 hn9
      have hlt2 : ¬ 2 ≤ vp 3 x := fun h2 =>
        hn9 (by simpa using (pow_dvd_iff_le_vp Nat.prime_three hx0 2).mpr h2)
      omega
    rcases steps_mod9_five_way_dichotomy hu3 hv3 with
        ⟨hu9, hnv9, hnuv9, hnumv9⟩ | ⟨hnu9, hv9, hnuv9, hnumv9⟩ |
        ⟨hnu9, hnv9, huv9, hnumv9⟩ | ⟨hnu9, hnv9, hnuv9, humv9⟩ | ⟨hu9, hv9, _⟩
    · have hs2 : 2 ≤ vp 3 u := (pow_dvd_iff_le_vp Nat.prime_three hu0 2).mp (by simpa using hu9)
      have e1 := vp_eq_one_of_not9 hv0 hge_v hnv9
      have e2 := vp_eq_one_of_not9 hadd0 hge_add hnuv9
      have e3 := vp_eq_one_of_not9 hsub0 hge_sub hnumv9
      exact ⟨hmin_eq, hcnt, u, by simp, hs2, by omega⟩
    · have hs2 : 2 ≤ vp 3 v := (pow_dvd_iff_le_vp Nat.prime_three hv0 2).mp (by simpa using hv9)
      have e1 := vp_eq_one_of_not9 hu0 hge_u hnu9
      have e2 := vp_eq_one_of_not9 hadd0 hge_add hnuv9
      have e3 := vp_eq_one_of_not9 hsub0 hge_sub hnumv9
      exact ⟨hmin_eq, hcnt, v, by simp, hs2, by omega⟩
    · have hs2 : 2 ≤ vp 3 (u + v) :=
        (pow_dvd_iff_le_vp Nat.prime_three hadd0 2).mp (by simpa using huv9)
      have e1 := vp_eq_one_of_not9 hu0 hge_u hnu9
      have e2 := vp_eq_one_of_not9 hv0 hge_v hnv9
      have e3 := vp_eq_one_of_not9 hsub0 hge_sub hnumv9
      exact ⟨hmin_eq, hcnt, u + v, by simp, hs2, by omega⟩
    · have hs2 : 2 ≤ vp 3 (u - v) :=
        (pow_dvd_iff_le_vp Nat.prime_three hsub0 2).mp (by simpa using humv9)
      have e1 := vp_eq_one_of_not9 hu0 hge_u hnu9
      have e2 := vp_eq_one_of_not9 hv0 hge_v hnv9
      have e3 := vp_eq_one_of_not9 hadd0 hge_add hnuv9
      exact ⟨hmin_eq, hcnt, u - v, by simp, hs2, by omega⟩
    · exfalso
      have h2u : 2 ≤ vp 3 u := (pow_dvd_iff_le_vp Nat.prime_three hu0 2).mp (by simpa using hu9)
      have h2v : 2 ≤ vp 3 v := (pow_dvd_iff_le_vp Nat.prime_three hv0 2).mp (by simpa using hv9)
      exact hmin2 (le_min h2u h2v)

private theorem div9_allPositiveSquares {C' u' v' : ℤ}
    (h : AllPositiveSquares (lucasSquare (9 * C') (9 * u') (9 * v'))) :
    AllPositiveSquares (lucasSquare C' u' v') := by
  intro x' hx'
  have hmem9 : 9 * x' ∈ (lucasSquare (9 * C') (9 * u') (9 * v')).toList := by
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
  rcases h (9 * x') hmem9 with ⟨hpos, r, hr⟩
  have hr3 : (3 : ℤ) ∣ r := by
    by_contra hnr; have := unit_sq_mod_three hnr; omega
  rcases hr3 with ⟨k, rfl⟩
  exact ⟨by nlinarith, ⟨k, by linarith⟩⟩

/-- Mod-81 descent when `3 ∣ C` (extending `Mod27` and `ThreeAdicValuations`): one step is
divisible by `81`, and `27 ∣ C` forces `81 ∣ C`, `243 ∣ u, v`, and `21 ≤ vp 3 (prod)`. -/
theorem center_div3_and_div27_mod81_laws (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) (hC3 : (3 : ℤ) ∣ C) :
    (9 : ℤ) ∣ C ∧ (27 : ℤ) ∣ u ∧ (27 : ℤ) ∣ v ∧
    ((81 : ℤ) ∣ u ∨ (81 : ℤ) ∣ v ∨ (81 : ℤ) ∣ (u + v) ∨ (81 : ℤ) ∣ (u - v)) ∧
    ((27 : ℤ) ∣ C →
      (81 : ℤ) ∣ C ∧ (243 : ℤ) ∣ u ∧ (243 : ℤ) ∣ v ∧
      4 ≤ vp 3 C ∧ 5 ≤ min (vp 3 u) (vp 3 v) ∧
      21 ≤ vp 3 (u * v * (u + v) * (u - v))) := by
  obtain ⟨⟨C', rfl⟩, ⟨u0, rfl⟩, ⟨v0, rfl⟩⟩ :=
    Mod27.lucas_squares_center_div3_forces_27_dvd_uv C u v hmag.2.2 hC3
  have heq : lucasSquare (9 * C') (9 * (3 * u0)) (9 * (3 * v0)) =
      lucasSquare (9 * C') (27 * u0) (27 * v0) := by congr 1 <;> ring
  have h' : AllPositiveSquares (lucasSquare C' (3 * u0) (3 * v0)) :=
    div9_allPositiveSquares (heq.symm ▸ hmag.2.2)
  have hstep81 : (81 : ℤ) ∣ (27 * u0) ∨ (81 : ℤ) ∣ (27 * v0) ∨
      (81 : ℤ) ∣ (27 * u0 + 27 * v0) ∨ (81 : ℤ) ∣ (27 * u0 - 27 * v0) := by
    rcases Mod27.lucas_squares_nine_dvd_step C' (3 * u0) (3 * v0) h' with
        ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k, by linarith⟩
    · exact Or.inr (Or.inl ⟨k, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, by linarith⟩))
  refine ⟨⟨C', rfl⟩, ⟨u0, rfl⟩, ⟨v0, rfl⟩, hstep81, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨⟨c2, hc2⟩, ⟨ku, hku⟩, ⟨kv, hkv⟩⟩ :=
    Mod27.lucas_squares_center_div3_forces_27_dvd_uv C' (3 * u0) (3 * v0) h' ⟨k, by linarith⟩
  obtain ⟨hu0, hv0, hadd0, hsub0⟩ := lucas_steps_ne_zero_of_magic hmag
  have hCpos : 0 < 9 * C' := (hmag.2.2 (9 * C') (by simp [lucasSquare, Square3x3.toList])).1
  have hC81 : (81 : ℤ) ∣ (9 * C') := ⟨c2, by linarith⟩
  have hu243 : (243 : ℤ) ∣ (27 * u0) := ⟨ku, by linarith⟩
  have hv243 : (243 : ℤ) ∣ (27 * v0) := ⟨kv, by linarith⟩
  have hvpC : 4 ≤ vp 3 (9 * C') :=
    (pow_dvd_iff_le_vp Nat.prime_three (by linarith) 4).mp (by simpa using hC81)
  have hmin : 5 ≤ min (vp 3 (27 * u0)) (vp 3 (27 * v0)) := le_min
    ((pow_dvd_iff_le_vp Nat.prime_three hu0 5).mp (by simpa using hu243))
    ((pow_dvd_iff_le_vp Nat.prime_three hv0 5).mp (by simpa using hv243))
  have hge := three_adic_step_prod_vp_ge hu0 hv0 hadd0 hsub0
  exact ⟨hC81, hu243, hv243, hvpC, hmin, by omega⟩

/-- Master mod-81 and refined 3-adic summary for primitive `R : RootSquare3x3`
(`R.toSquare = lucasSquare C u v`). -/
theorem primitive_mod81_summary (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    C % 3 = 1 ∧
    (∀ x ∈ R.toSquare.toList,
      x % 3 = 1 ∧ (81 : ℤ) ∣ (x - C) ^ 4 ∧ ∃ m : ℤ, (81 : ℤ) ∣ (x - (3 * m + 1) ^ 2)) ∧
    (81 : ℤ) ∣ (R.toSquare.a00 ^ 3 + R.toSquare.a01 ^ 3 + R.toSquare.a02 ^ 3 +
      R.toSquare.a10 ^ 3 + R.toSquare.a11 ^ 3 + R.toSquare.a12 ^ 3 +
      R.toSquare.a20 ^ 3 + R.toSquare.a21 ^ 3 + R.toSquare.a22 ^ 3 - 9 * C ^ 3) ∧
    (81 : ℤ) ∣ (R.toSquare.a00 ^ 4 + R.toSquare.a01 ^ 4 + R.toSquare.a02 ^ 4 +
      R.toSquare.a10 ^ 4 + R.toSquare.a11 ^ 4 + R.toSquare.a12 ^ 4 +
      R.toSquare.a20 ^ 4 + R.toSquare.a21 ^ 4 + R.toSquare.a22 ^ 4 - 9 * C ^ 4) ∧
    ((729 : ℤ) ∣ u * v * (u + v) * (u - v) ↔
      ((9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v) ∨
      (27 : ℤ) ∣ u ∨ (27 : ℤ) ∣ v ∨ (27 : ℤ) ∣ (u + v) ∨ (27 : ℤ) ∣ (u - v)) ∧
    ((2187 : ℤ) ∣ u * v * (u + v) * (u - v) ↔
      ((9 : ℤ) ∣ u ∧ (9 : ℤ) ∣ v) ∨
      (81 : ℤ) ∣ u ∨ (81 : ℤ) ∣ v ∨ (81 : ℤ) ∣ (u + v) ∨ (81 : ℤ) ∣ (u - v)) := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨hu3, hv3⟩ := Mod27.lucas_squares_three_dvd_uv C u v hmagL.2.2
  have ha11_not3 : ¬ (3 : ℤ) ∣ C := by
    have h0 := (primitive_entries_vp_three_eq_zero R hpos hprim hmag).1
    rwa [show R.toSquare.a11 = C by rw [hluc]; rfl] at h0
  rcases (hmagL.2.2 C (by simp [lucasSquare, Square3x3.toList])).2 with ⟨rc, hrc⟩
  have hrc3 : ¬ (3 : ℤ) ∣ rc := fun ⟨k, hk⟩ => ha11_not3 ⟨3 * k ^ 2, by rw [hrc, hk]; ring⟩
  have hC1 : C % 3 = 1 := hrc ▸ unit_sq_mod_three hrc3
  have hsharp := lucas_mod81_sharpness C u v hC1 hu3 hv3
  have hmom := lucas_mod81_entry_and_moment_congruences C u v hu3 hv3
  have hdvd_iff := step_prod_dvd_729_and_2187_iff hu3 hv3
  refine ⟨hC1, fun x hx => ?_, ?_, ?_, hdvd_iff.1, hdvd_iff.2⟩
  · have hxL : x ∈ (lucasSquare C u v).toList := hluc ▸ hx
    exact ⟨(hsharp x hxL).1, (hmom.1 x hxL).1, (hsharp x hxL).2.2⟩
  · rw [hluc]; exact dvd_trans (by norm_num : (81 : ℤ) ∣ 162) hmom.2.2.2.2.2.1
  · rw [hluc]; exact dvd_trans (by norm_num : (81 : ℤ) ∣ 162) hmom.2.2.2.2.2.2

end MagicSquared.Modular.Mod81Steps
