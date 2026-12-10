import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod7
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Ultrametric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# 7-adic Valuations and Mod-7 Obstructions for Primitive Magic Squares of Squares

This file combines the mod-`7` local classification (`MagicSquared.Modular.Mod7`), the `3 mod 4`
prime obstruction (`MagicSquared.Modular.PrimeMod4`), and the `p`-adic ultrametric valuation
toolkit (`MagicSquared.Modular.Ultrametric`) at `p = 7`:

1. Since `7` is prime and `7 ≡ 3 (mod 4)`, `7` cannot divide the center root `R.r11` of any
   primitive magic square of squares `R`, nor can `(7 : ℤ)` divide the Lucas center `C`
   (`vp 7 C = 0`).
2. For any Lucas magic square of squares `lucasSquare C u v`, all four steps `u, v, u + v, u - v`
   are nonzero, `[vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)]` satisfies the 7-adic ultrametric
   three-minimum theorem (never `Nodup`, at most two distinct values), and `(7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v`
   so `(7 : ℤ) ∣ u * v` and `(7 : ℤ) ∣ u * v * (u + v) * (u - v)`.
3. Combining `(7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v` with strict ultrametricity yields a sharp 7-adic
   step dichotomy: either `1 ≤ min (vp 7 u) (vp 7 v)` (so `7` divides all four steps and
   `2401 ∣ u * v * (u + v) * (u - v)`), or `min (vp 7 u) (vp 7 v) = 0` with `0` appearing
   exactly three times (`vp 7 (u + v) = 0`, `vp 7 (u - v) = 0`, and `(7 : ℤ)` dividing neither
   `u + v` nor `u - v`).
-/

namespace MagicSquared.Modular.SevenAdicValuations

open MagicSquared.Ultrametric
open MagicSquared.Mod7

/-- `7` is a prime natural number. -/
theorem seven_prime : Nat.Prime 7 := by decide

/-- `7 ≠ 2` (so `7` is an odd prime). -/
theorem seven_ne_two : (7 : ℕ) ≠ 2 := by norm_num

/-- `7 ≡ 3 (mod 4)`. -/
theorem seven_mod_four : 7 % 4 = 3 := by norm_num

/-! ## Center Root and Center Entry 7-Coprimality -/

/-- If `7` divides the center root `R.r11` of a magic square of squares, then `7` divides all
9 roots of `R`. -/
theorem seven_dvd_all_roots_of_dvd_center_root (R : RootSquare3x3)
    (hmagic : IsMagicSquareOfSquares R.toSquare) (hc : 7 ∣ R.r11) :
    RootSquare3x3.DvdAll 7 R :=
  prime_three_mod_four_dvd_all_roots seven_prime seven_mod_four R hmagic hc

/-- For any primitive magic square of squares `R`, `7` does not divide the center root `R.r11`. -/
theorem not_seven_dvd_center_root (R : RootSquare3x3)
    (_hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ (7 ∣ R.r11) := fun hc =>
  hprim 7 seven_prime (seven_dvd_all_roots_of_dvd_center_root R hmagic hc)

/-- For any primitive magic square of squares `R`, `(7 : ℤ)` does not divide `R.toSquare.a11`. -/
theorem not_seven_dvd_a11 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ ((7 : ℤ) ∣ R.toSquare.a11) := by
  intro hdvd
  simp only [RootSquare3x3.toSquare] at hdvd
  have hpZ : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp seven_prime
  have hr : (7 : ℤ) ∣ (R.r11 : ℤ) := hpZ.dvd_of_dvd_pow hdvd
  exact not_seven_dvd_center_root R hpos hprim hmagic (Int.natCast_dvd_natCast.mp hr)

/-- For any primitive magic square of squares `R` written as `R.toSquare = lucasSquare C u v`,
`(7 : ℤ)` does not divide `C`. -/
theorem not_seven_dvd_center_lucas (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hL : R.toSquare = lucasSquare C u v) :
    ¬ ((7 : ℤ) ∣ C) := by
  have hC : R.toSquare.a11 = C := by
    simpa [lucasSquare] using congrArg Square3x3.a11 hL
  rw [← hC]
  exact not_seven_dvd_a11 R hpos hprim hmagic

/-- For any primitive magic square of squares `R` written as `R.toSquare = lucasSquare C u v`,
the 7-adic valuation of the center `C` is `0`. -/
theorem vp_seven_center_eq_zero (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hL : R.toSquare = lucasSquare C u v) :
    vp 7 C = 0 := by
  have hnotdvd := not_seven_dvd_center_lucas R hpos hprim hmagic hL
  have hC_eq : (R.r11 : ℤ) ^ 2 = C := by
    simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a11 hL
  have hr11_pos : (0 : ℤ) < (R.r11 : ℤ) := Int.natCast_pos.mpr hpos.2.2.2.2.1
  have hC_ne : C ≠ 0 := by
    rw [← hC_eq]
    positivity
  by_contra hvp
  have hle : 1 ≤ vp 7 C := by omega
  have hdvd : (7 : ℤ) ^ 1 ∣ C := (pow_dvd_iff_le_vp seven_prime hC_ne 1).mpr hle
  rw [pow_one] at hdvd
  exact hnotdvd hdvd

/-! ## 7-adic Ultrametric and Step Valuation Properties for Lucas Magic Squares -/

/-- In any magic square of squares `lucasSquare C u v`, the 7-adic valuations of the four steps
`[vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)]` attain `min (vp 7 u) (vp 7 v)` at least three
times, and `min (vp 7 u) (vp 7 v)` is a lower bound for all four. -/
theorem seven_adic_steps_three_min {C u v : ℤ}
    (hmagic : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ([vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].count (min (vp 7 u) (vp 7 v)) ≥ 3) ∧
      (∀ x ∈ [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)],
        min (vp 7 u) (vp 7 v) ≤ x) := by
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v hmagic.2.1
  exact odd_prime_valuation_three_min seven_prime seven_ne_two hu hv hadd hsub

/-- In any magic square of squares `lucasSquare C u v`, the four 7-adic step valuations
`[vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)]` are never pairwise distinct. -/
theorem seven_adic_steps_not_nodup {C u v : ℤ}
    (hmagic : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].Nodup := by
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v hmagic.2.1
  exact odd_prime_valuation_not_all_distinct seven_prime seven_ne_two hu hv hadd hsub

/-- In any magic square of squares `lucasSquare C u v`, the four 7-adic step valuations take at
most two distinct values. -/
theorem seven_adic_steps_at_most_two_values {C u v : ℤ}
    (hmagic : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∃ b : ℕ, ∀ x ∈ [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)],
      x = min (vp 7 u) (vp 7 v) ∨ x = b := by
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v hmagic.2.1
  exact odd_prime_valuation_at_most_two_values seven_prime seven_ne_two hu hv hadd hsub

/-- In any magic square of squares `lucasSquare C u v`, at least one of `vp 7 u` or `vp 7 v` is
at least `1` (since `(7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v`). -/
theorem one_le_vp_seven_u_or_v {C u v : ℤ}
    (hmagic : IsMagicSquareOfSquares (lucasSquare C u v)) :
    1 ≤ vp 7 u ∨ 1 ≤ vp 7 v := by
  obtain ⟨_, hu, hv, _, _⟩ := lucas_four_steps_distinct C u v hmagic.2.1
  rcases seven_dvd_u_or_v hmagic.2.2 with hdu | hdv
  · left
    exact (pow_dvd_iff_le_vp seven_prime hu 1).mp (by simpa using hdu)
  · right
    exact (pow_dvd_iff_le_vp seven_prime hv 1).mp (by simpa using hdv)

/-- In any magic square of squares `lucasSquare C u v`, the sum of the four 7-adic step valuations
is at least `1`. -/
theorem one_le_sum_vp_seven_steps {C u v : ℤ}
    (hmagic : IsMagicSquareOfSquares (lucasSquare C u v)) :
    1 ≤ vp 7 u + vp 7 v + vp 7 (u + v) + vp 7 (u - v) := by
  rcases one_le_vp_seven_u_or_v hmagic with h | h <;> omega

/-- **Sharp 7-adic step valuation dichotomy**: in any magic square of squares `lucasSquare C u v`,
either:
1. `1 ≤ min (vp 7 u) (vp 7 v)`, so `(7 : ℤ)` divides all four steps `u, v, u + v, u - v` and
   `7 ^ 4 = 2401` divides `u * v * (u + v) * (u - v)`, or
2. `min (vp 7 u) (vp 7 v) = 0`, in which case strict ultrametricity forces `vp 7 (u + v) = 0`
   and `vp 7 (u - v) = 0`, `[vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].count 0 = 3`, and
   `(7 : ℤ)` divides neither `u + v` nor `u - v`. -/
theorem seven_adic_steps_dichotomy {C u v : ℤ}
    (hmagic : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (1 ≤ min (vp 7 u) (vp 7 v) ∧
      (7 : ℤ) ∣ u ∧ (7 : ℤ) ∣ v ∧ (7 : ℤ) ∣ (u + v) ∧ (7 : ℤ) ∣ (u - v) ∧
      (2401 : ℤ) ∣ u * v * (u + v) * (u - v)) ∨
    (min (vp 7 u) (vp 7 v) = 0 ∧
      vp 7 (u + v) = 0 ∧ vp 7 (u - v) = 0 ∧
      [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].count 0 = 3 ∧
      ¬ ((7 : ℤ) ∣ (u + v)) ∧ ¬ ((7 : ℤ) ∣ (u - v))) := by
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v hmagic.2.1
  have hor := one_le_vp_seven_u_or_v hmagic
  by_cases hmin : 1 ≤ min (vp 7 u) (vp 7 v)
  · left
    have hdu : (7 : ℤ) ∣ u := by
      have := (pow_dvd_iff_le_vp seven_prime hu 1).mpr (by omega)
      simpa using this
    have hdv : (7 : ℤ) ∣ v := by
      have := (pow_dvd_iff_le_vp seven_prime hv 1).mpr (by omega)
      simpa using this
    have hdadd : (7 : ℤ) ∣ u + v := dvd_add hdu hdv
    have hdsub : (7 : ℤ) ∣ u - v := dvd_sub hdu hdv
    have hdprod : (2401 : ℤ) ∣ u * v * (u + v) * (u - v) := by
      rcases hdu with ⟨a, rfl⟩
      rcases hdv with ⟨b, rfl⟩
      refine ⟨a * b * (a + b) * (a - b), ?_⟩
      ring
    exact ⟨hmin, hdu, hdv, hdadd, hdsub, hdprod⟩
  · right
    have hmin0 : min (vp 7 u) (vp 7 v) = 0 := by omega
    have hne : vp 7 u ≠ vp 7 v := by
      rcases hor with h | h <;> omega
    have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
    have hsub' : u + -v ≠ 0 := by rwa [← sub_eq_add_neg]
    have hvadd : vp 7 (u + v) = 0 := by
      rw [vp_add_eq_min_of_ne seven_prime hu hv hadd hne, hmin0]
    have hvsub : vp 7 (u - v) = 0 := by
      have e := vp_add_eq_min_of_ne seven_prime hu hnv hsub' (by rwa [vp_neg])
      rwa [vp_neg, ← sub_eq_add_neg, hmin0] at e
    have hcnt : [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].count 0 = 3 := by
      rw [hvadd, hvsub]
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      rcases hor with h | h <;> split_ifs <;> omega
    have hndadd : ¬ ((7 : ℤ) ∣ (u + v)) := by
      intro hd
      have hle := (pow_dvd_iff_le_vp seven_prime hadd 1).mp (by simpa using hd)
      omega
    have hndsub : ¬ ((7 : ℤ) ∣ (u - v)) := by
      intro hd
      have hle := (pow_dvd_iff_le_vp seven_prime hsub 1).mp (by simpa using hd)
      omega
    exact ⟨hmin0, hvadd, hvsub, hcnt, hndadd, hndsub⟩

/-! ## Combined Theorem for Primitive Magic Squares of Squares -/

/-- **Main 7-adic theorem for primitive magic squares of squares**:
For any primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
`IsMagicSquareOfSquares R.toSquare`) with `R.toSquare = lucasSquare C u v`:
- `¬ (7 ∣ R.r11)` and `¬ ((7 : ℤ) ∣ C)` (equivalently `vp 7 C = 0`),
- `[vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)]` satisfies the 7-adic ultrametric three-minimum
  theorem (`count ≥ 3`, lower bound `min (vp 7 u) (vp 7 v)`, and `¬ Nodup`),
- mod-7 step divisibility holds: `(7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v`, `(7 : ℤ) ∣ u * v`, and
  `(7 : ℤ) ∣ u * v * (u + v) * (u - v)`. -/
theorem primitive_seven_adic_valuations (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hL : R.toSquare = lucasSquare C u v) :
    ¬ (7 ∣ R.r11) ∧
    ¬ ((7 : ℤ) ∣ C) ∧
    vp 7 C = 0 ∧
    ([vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].count (min (vp 7 u) (vp 7 v)) ≥ 3) ∧
    (∀ x ∈ [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)], min (vp 7 u) (vp 7 v) ≤ x) ∧
    ¬ [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].Nodup ∧
    ((7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v) ∧
    (7 : ℤ) ∣ u * v ∧
    (7 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hmagicL : IsMagicSquareOfSquares (lucasSquare C u v) := hL ▸ hmagic
  obtain ⟨hcnt, hmin⟩ := seven_adic_steps_three_min hmagicL
  exact ⟨not_seven_dvd_center_root R hpos hprim hmagic,
    not_seven_dvd_center_lucas R hpos hprim hmagic hL,
    vp_seven_center_eq_zero R hpos hprim hmagic hL,
    hcnt, hmin, seven_adic_steps_not_nodup hmagicL,
    seven_dvd_u_or_v hmagicL.2.2, seven_dvd_mul_uv hmagicL.2.2,
    seven_dvd_four_steps_prod hmagicL.2.2⟩

/-- Also stated directly on `R.toSquare` without auxiliary Lucas parameters: setting
`u = R.toSquare.a22 - R.toSquare.a11` and `v = R.toSquare.a20 - R.toSquare.a11`, all 7-adic
center, ultrametric, and mod-7 step divisibility conclusions hold. -/
theorem primitive_seven_adic_valuations_toSquare (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    let u := R.toSquare.a22 - R.toSquare.a11
    let v := R.toSquare.a20 - R.toSquare.a11
    ¬ (7 ∣ R.r11) ∧
    ¬ ((7 : ℤ) ∣ R.toSquare.a11) ∧
    vp 7 R.toSquare.a11 = 0 ∧
    ([vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].count (min (vp 7 u) (vp 7 v)) ≥ 3) ∧
    (∀ x ∈ [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)], min (vp 7 u) (vp 7 v) ≤ x) ∧
    ¬ [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].Nodup ∧
    ((7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v) ∧
    (7 : ℤ) ∣ u * v ∧
    (7 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨M, hM⟩ := hmagic.1
  have hL : R.toSquare = lucasSquare R.toSquare.a11
      (R.toSquare.a22 - R.toSquare.a11) (R.toSquare.a20 - R.toSquare.a11) :=
    ((isMagic_iff_lucas R.toSquare M).mp hM).2
  exact primitive_seven_adic_valuations R hpos hprim hmagic hL

/-- Modulo-7 residue constraint on Lucas steps for primitive magic squares of squares:
since `(7 : ℤ) ∤ C`, each of `u` and `v` is congruent to `0`, `C`, or `-C` modulo `7`, with at
least one of `u, v` divisible by `7`. -/
theorem primitive_lucas_steps_mod_seven (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hL : R.toSquare = lucasSquare C u v) :
    ((7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ v) ∧
    ((7 : ℤ) ∣ u ∨ (7 : ℤ) ∣ (u - C) ∨ (7 : ℤ) ∣ (u + C)) ∧
    ((7 : ℤ) ∣ v ∨ (7 : ℤ) ∣ (v - C) ∨ (7 : ℤ) ∣ (v + C)) := by
  have hmagicL : IsMagicSquareOfSquares (lucasSquare C u v) := hL ▸ hmagic
  have hnotC := not_seven_dvd_center_lucas R hpos hprim hmagic hL
  have hCnz : (C : ZMod 7) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmod := lucasAllSquaresMod7_of_allPositiveSquares hmagicL.2.2
  obtain ⟨_, _, hu7, hv7⟩ :=
    lucasAllSquaresMod7_nonzero_center (C : ZMod 7) (u : ZMod 7) (v : ZMod 7) hmod hCnz
  refine ⟨seven_dvd_u_or_v hmagicL.2.2, ?_, ?_⟩
  · rcases hu7 with h0 | hposC | hnegC
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp h0)
    · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - C) 7).mp
        (by push_cast; exact sub_eq_zero.mpr hposC)))
    · exact Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + C) 7).mp
        (by push_cast; rw [hnegC, neg_add_cancel])))
  · rcases hv7 with h0 | hposC | hnegC
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp h0)
    · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (v - C) 7).mp
        (by push_cast; exact sub_eq_zero.mpr hposC)))
    · exact Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (v + C) 7).mp
        (by push_cast; rw [hnegC, neg_add_cancel])))

/-- Any positive square integer divisible by `7` is divisible by `49`. -/
theorem forty_nine_dvd_of_seven_dvd_isPosSquare {x : ℤ}
    (hx : IsPosSquare x) (hd : (7 : ℤ) ∣ x) : (49 : ℤ) ∣ x := by
  rcases hx.2 with ⟨r, rfl⟩
  have hpZ : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp seven_prime
  rcases hpZ.dvd_of_dvd_pow hd with ⟨k, rfl⟩
  exact ⟨k ^ 2, by ring⟩

/-- For any primitive magic square of squares `R` with `R.toSquare = lucasSquare C u v`, either
`7` divides all four steps (so `2401 ∣ u * v * (u + v) * (u - v)`), or `49` divides one of the
corner entries `C - u, C + u, C - v, C + v` (while `7 ∤ C` and `[vp 7 u, vp 7 v, vp 7 (u + v),
vp 7 (u - v)].count 0 = 3`). -/
theorem primitive_dichotomy_steps_or_corner_div49 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hL : R.toSquare = lucasSquare C u v) :
    (1 ≤ min (vp 7 u) (vp 7 v) ∧ (2401 : ℤ) ∣ u * v * (u + v) * (u - v)) ∨
    (min (vp 7 u) (vp 7 v) = 0 ∧
      [vp 7 u, vp 7 v, vp 7 (u + v), vp 7 (u - v)].count 0 = 3 ∧
      ∃ x ∈ [C - u, C + u, C - v, C + v], (49 : ℤ) ∣ x) := by
  have hmagicL : IsMagicSquareOfSquares (lucasSquare C u v) := hL ▸ hmagic
  obtain ⟨_, hu, hv, _, _⟩ := lucas_four_steps_distinct C u v hmagicL.2.1
  obtain ⟨_, huC, hvC⟩ := primitive_lucas_steps_mod_seven R hpos hprim hmagic hL
  rcases seven_adic_steps_dichotomy hmagicL with
    ⟨hmin, _, _, _, _, h2401⟩ | ⟨hmin0, _, _, hcnt, _, _⟩
  · exact Or.inl ⟨hmin, h2401⟩
  · refine Or.inr ⟨hmin0, hcnt, ?_⟩
    have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsPosSquare x := hmagicL.2.2
    have huv0 : vp 7 u = 0 ∨ vp 7 v = 0 := by omega
    rcases huv0 with hu0 | hv0
    · have hndu : ¬ ((7 : ℤ) ∣ u) := fun hd => by
        have := (pow_dvd_iff_le_vp seven_prime hu 1).mp (by simpa using hd)
        omega
      rcases huC with hdu | hsubC | haddC
      · exact absurd hdu hndu
      · have hd1 : (7 : ℤ) ∣ C - u := by
          have := dvd_neg.mpr hsubC
          simpa [neg_sub] using this
        exact ⟨C - u, by simp, forty_nine_dvd_of_seven_dvd_isPosSquare
          (hsq (C - u) (by simp [lucasSquare, Square3x3.toList])) hd1⟩
      · have hd2 : (7 : ℤ) ∣ C + u := by rwa [add_comm]
        exact ⟨C + u, by simp, forty_nine_dvd_of_seven_dvd_isPosSquare
          (hsq (C + u) (by simp [lucasSquare, Square3x3.toList])) hd2⟩
    · have hndv : ¬ ((7 : ℤ) ∣ v) := fun hd => by
        have := (pow_dvd_iff_le_vp seven_prime hv 1).mp (by simpa using hd)
        omega
      rcases hvC with hdv | hsubC | haddC
      · exact absurd hdv hndv
      · have hd1 : (7 : ℤ) ∣ C - v := by
          have := dvd_neg.mpr hsubC
          simpa [neg_sub] using this
        exact ⟨C - v, by simp, forty_nine_dvd_of_seven_dvd_isPosSquare
          (hsq (C - v) (by simp [lucasSquare, Square3x3.toList])) hd1⟩
      · have hd2 : (7 : ℤ) ∣ C + v := by rwa [add_comm]
        exact ⟨C + v, by simp, forty_nine_dvd_of_seven_dvd_isPosSquare
          (hsq (C + v) (by simp [lucasSquare, Square3x3.toList])) hd2⟩

end MagicSquared.Modular.SevenAdicValuations
