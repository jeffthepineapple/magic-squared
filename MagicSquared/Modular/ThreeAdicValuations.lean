import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.Mod9
import MagicSquared.Modular.Mod27
import MagicSquared.Modular.Ultrametric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 3-adic Valuations of Lucas Steps and Primitive Roots

This module combines the mod-24 / mod-9 / mod-27 local obstructions with the `p`-adic ultrametric
valuation laws (`MagicSquared.Ultrametric`) at `p = 3` (`Nat.Prime 3`, `3 ≠ 2`) to characterize
the 3-adic structure of 3×3 magic squares of distinct positive squares:

1. **Exact 3-adic ultrametric profile (`three_adic_valuation_three_min`,
   `three_adic_valuation_count_eq_three`, `three_adic_step_prod_vp_ge`)**:
   For any nonzero `u, v, u + v, u - v : ℤ`, let `m = min (vp 3 u) (vp 3 v)`. Not only do at least
   three of `[vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)]` equal `m` (by
   `odd_prime_valuation_three_min`), in fact **all three** equal `m` and the fourth is strictly
   larger (`≥ m + 1`), so `4 * m + 1 ≤ vp 3 (u * v * (u + v) * (u - v))`.
2. **Primitive 3-adic root & step bounds (`primitive_three_not_dvd_r11`,
   `three_adic_steps_min_ge_one`, `three_adic_steps_three_min`, `eighty_one_dvd_step_prod`,
   `two_hundred_forty_three_dvd_step_prod`)**:
   On any primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
   `IsMagicSquareOfSquares R.toSquare`) with `R.toSquare = lucasSquare C u v`:
   - `¬ 3 ∣ R.r11` (and none of the 9 roots or entries is divisible by `3`, so `vp 3 C = 0`),
   - `1 ≤ min (vp 3 u) (vp 3 v)` (via `twenty_four_dvd_steps`),
   - at least 3 (in fact exactly 3) of `[vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)]` equal
     `min (vp 3 u) (vp 3 v)`,
   - `5 ≤ vp 3 (u * v * (u + v) * (u - v))`, hence `(243 : ℤ) ∣ u * v * (u + v) * (u - v)` and
     `(81 : ℤ) ∣ u * v * (u + v) * (u - v)` (with sharpness witness `u = 24, v = 48`).
3. **General Lucas & center-divisible-by-3 valuation shift (`three_adic_steps_min_ge_one_of_lucas`,
   `three_dvd_center_shifts_step_valuations`)**:
   Using `Mod9` and `Mod27`, `1 ≤ min (vp 3 u) (vp 3 v)` holds for every
   `IsMagicSquareOfSquares (lucasSquare C u v)`, and if `(3 : ℤ) ∣ C` then `2 ≤ vp 3 C`,
   `3 ≤ min (vp 3 u) (vp 3 v)`, and `13 ≤ vp 3 (u * v * (u + v) * (u - v))`.
-/

namespace MagicSquared.Modular.ThreeAdicValuations

open MagicSquared.Ultrametric

theorem three_prime : Nat.Prime 3 := Nat.prime_three

theorem three_ne_two : (3 : ℕ) ≠ 2 := by decide

/-- Multiplicativity of `vp 3` on nonzero integers. -/
theorem vp_three_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp 3 (a * b) = vp 3 a + vp 3 b := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simp only [vp_eq_padicValInt]
  exact padicValInt.mul ha hb

/-- `vp 3` of the four-step product equals the sum of the four 3-adic valuations. -/
theorem vp_three_step_prod {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    vp 3 (u * v * (u + v) * (u - v)) =
      vp 3 u + vp 3 v + vp 3 (u + v) + vp 3 (u - v) := by
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  have huvs : u * v * (u + v) ≠ 0 := mul_ne_zero huv hadd
  rw [vp_three_mul huvs hsub, vp_three_mul huv hadd, vp_three_mul hu hv]

/-- Specialization of `MagicSquared.Ultrametric.odd_prime_valuation_three_min` to `p = 3`:
at least 3 of `[vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)]` equal `min (vp 3 u) (vp 3 v)`,
and `min (vp 3 u) (vp 3 v)` is a lower bound for all four. -/
theorem three_adic_valuation_three_min {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    ([vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count (min (vp 3 u) (vp 3 v)) ≥ 3) ∧
      (∀ x ∈ [vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)],
        min (vp 3 u) (vp 3 v) ≤ x) :=
  odd_prime_valuation_three_min Nat.prime_three three_ne_two hu hv hadd hsub

/-- Specific to `p = 3`: when `vp 3 u = vp 3 v`, the two unit parts mod 3 lie in `{1, 2}`, so
either their sum or their difference is divisible by `3`, raising one of `vp 3 (u ± v)` strictly
above `vp 3 u`. -/
theorem vp_three_add_or_sub_gt_of_eq {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0)
    (heq : vp 3 u = vp 3 v) :
    vp 3 u + 1 ≤ vp 3 (u + v) ∨ vp 3 u + 1 ≤ vp 3 (u - v) := by
  set m := vp 3 u
  obtain ⟨a, ha⟩ : (3 : ℤ) ^ m ∣ u := pow_vp_dvd Nat.prime_three u
  obtain ⟨b, hb⟩ : (3 : ℤ) ^ m ∣ v := by
    have := pow_vp_dvd Nat.prime_three v
    rwa [← heq] at this
  have ha3 : ¬ (3 : ℤ) ∣ a := by
    rintro ⟨k, rfl⟩
    have hd : (3 : ℤ) ^ (m + 1) ∣ u := ⟨k, by rw [ha]; ring⟩
    have hle := (pow_dvd_iff_le_vp Nat.prime_three hu (m + 1)).mp hd
    omega
  have hb3 : ¬ (3 : ℤ) ∣ b := by
    rintro ⟨k, rfl⟩
    have hd : (3 : ℤ) ^ (m + 1) ∣ v := ⟨k, by rw [hb]; ring⟩
    have hle := (pow_dvd_iff_le_vp Nat.prime_three hv (m + 1)).mp hd
    omega
  have ha_mod : a % 3 = 1 ∨ a % 3 = 2 := by
    have h0 : a % 3 ≠ 0 := fun hm => ha3 (Int.dvd_of_emod_eq_zero hm)
    omega
  have hb_mod : b % 3 = 1 ∨ b % 3 = 2 := by
    have h0 : b % 3 ≠ 0 := fun hm => hb3 (Int.dvd_of_emod_eq_zero hm)
    omega
  have hsum_or_diff : (3 : ℤ) ∣ (a + b) ∨ (3 : ℤ) ∣ (a - b) := by
    rcases ha_mod with ha1 | ha2 <;> rcases hb_mod with hb1 | hb2
    · exact Or.inr (Int.dvd_of_emod_eq_zero (by omega))
    · exact Or.inl (Int.dvd_of_emod_eq_zero (by omega))
    · exact Or.inl (Int.dvd_of_emod_eq_zero (by omega))
    · exact Or.inr (Int.dvd_of_emod_eq_zero (by omega))
  rcases hsum_or_diff with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    rw [← pow_dvd_iff_le_vp Nat.prime_three hadd (m + 1)]
    refine ⟨c, ?_⟩
    calc
      u + v = (3 : ℤ) ^ m * (a + b) := by rw [ha, hb]; ring
      _ = (3 : ℤ) ^ m * (3 * c) := by rw [hc]
      _ = (3 : ℤ) ^ (m + 1) * c := by ring
  · right
    rw [← pow_dvd_iff_le_vp Nat.prime_three hsub (m + 1)]
    refine ⟨c, ?_⟩
    calc
      u - v = (3 : ℤ) ^ m * (a - b) := by rw [ha, hb]; ring
      _ = (3 : ℤ) ^ m * (3 * c) := by rw [hc]
      _ = (3 : ℤ) ^ (m + 1) * c := by ring

/-- Exact 3-adic profile: for any nonzero `u, v, u + v, u - v`, **exactly 3** of
`[vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)]` equal `min (vp 3 u) (vp 3 v)`, and the sum of all
four valuations is at least `4 * min (vp 3 u) (vp 3 v) + 1`. -/
theorem three_adic_valuation_count_eq_three {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    [vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count (min (vp 3 u) (vp 3 v)) = 3 ∧
      4 * min (vp 3 u) (vp 3 v) + 1 ≤
        vp 3 u + vp 3 v + vp 3 (u + v) + vp 3 (u - v) := by
  have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
  have hsub' : u + -v ≠ 0 := by rwa [← sub_eq_add_neg]
  by_cases heq : vp 3 u = vp 3 v
  · obtain ⟨hor_eq, hle1, hle2⟩ :=
      vp_add_or_sub_eq_of_eq Nat.prime_three three_ne_two hu hv hadd hsub heq
    have hor_gt := vp_three_add_or_sub_gt_of_eq hu hv hadd hsub heq
    rw [← heq, min_self]
    refine ⟨?_, ?_⟩
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      rcases hor_eq with h1 | h2 <;> rcases hor_gt with g1 | g2 <;> split_ifs <;> omega
    · rcases hor_eq with h1 | h2 <;> rcases hor_gt with g1 | g2 <;> omega
  · have e1 := vp_add_eq_min_of_ne Nat.prime_three hu hv hadd heq
    have e2 := vp_add_eq_min_of_ne Nat.prime_three hu hnv hsub' (by rwa [vp_neg])
    rw [vp_neg, ← sub_eq_add_neg] at e2
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    · omega

/-- Lower bound on `vp 3 (u * v * (u + v) * (u - v))` for any nonzero `u, v, u + v, u - v`. -/
theorem three_adic_step_prod_vp_ge {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    4 * min (vp 3 u) (vp 3 v) + 1 ≤ vp 3 (u * v * (u + v) * (u - v)) := by
  rw [vp_three_step_prod hu hv hadd hsub]
  exact (three_adic_valuation_count_eq_three hu hv hadd hsub).2

/-! ### Primitive Magic Squares of Squares (`RootSquare3x3`) -/

/-- On any primitive 3×3 magic square of squares `R`, `3` does not divide the center root `R.r11`. -/
theorem primitive_three_not_dvd_r11 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ¬ 3 ∣ R.r11 :=
  (primitive_all_roots_coprime_six R hpos hprim hmag).2.2.2.2.1.2

/-- On any primitive 3×3 magic square of squares `R`, none of the 9 entries is divisible by `3`,
and every entry has 3-adic valuation `0`. -/
theorem primitive_entries_vp_three_eq_zero (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (¬ (3 : ℤ) ∣ R.toSquare.a11) ∧
    (∀ x ∈ R.toSquare.toList, ¬ (3 : ℤ) ∣ x ∧ vp 3 x = 0) := by
  have hr11 : ¬ 3 ∣ R.r11 := primitive_three_not_dvd_r11 R hpos hprim hmag
  have ha11 : ¬ (3 : ℤ) ∣ R.toSquare.a11 := by
    dsimp [RootSquare3x3.toSquare]
    intro h3
    rw [← Nat.cast_pow] at h3
    exact hr11 (Nat.prime_three.dvd_of_dvd_pow (Int.ofNat_dvd.mp h3))
  have hnone := Mod9.not_three_dvd_entries_of_magic R.toSquare hmag ha11
  refine ⟨ha11, fun x hx => ⟨hnone x hx, ?_⟩⟩
  have hxpos : 0 < x := (hmag.2.2 x hx).1
  have hxne : x ≠ 0 := by linarith
  by_contra hvp
  have hge1 : 1 ≤ vp 3 x := by omega
  have hdvd : (3 : ℤ) ^ 1 ∣ x := (pow_dvd_iff_le_vp Nat.prime_three hxne 1).mpr hge1
  exact hnone x hx (by simpa using hdvd)

/-- Helper extracting `u ≠ 0, v ≠ 0, u + v ≠ 0, u - v ≠ 0` from a magic Lucas square. -/
theorem lucas_steps_ne_zero_of_magic {C u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 :=
  (lucas_four_steps_distinct C u v hmag.2.1).2

/-- Combining `twenty_four_dvd_steps` (`3 ∣ u, v, u + v, u - v`) with `pow_dvd_iff_le_vp` at `p = 3`
gives `1 ≤ min (vp 3 u) (vp 3 v)` on any primitive `R` in Lucas form. -/
theorem three_adic_steps_min_ge_one (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    1 ≤ min (vp 3 u) (vp 3 v) := by
  obtain ⟨hu24, hv24, _, _⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨hu0, hv0, _, _⟩ := lucas_steps_ne_zero_of_magic hmagL
  have hu3 : (3 : ℤ) ^ 1 ∣ u := by
    simpa using dvd_trans (by norm_num : (3 : ℤ) ∣ 24) hu24
  have hv3 : (3 : ℤ) ^ 1 ∣ v := by
    simpa using dvd_trans (by norm_num : (3 : ℤ) ∣ 24) hv24
  have h1u : 1 ≤ vp 3 u := (pow_dvd_iff_le_vp Nat.prime_three hu0 1).mp hu3
  have h1v : 1 ≤ vp 3 v := (pow_dvd_iff_le_vp Nat.prime_three hv0 1).mp hv3
  exact le_min h1u h1v

/-- At least 3 (and in fact all 3 minimal occurrences) of `[vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)]`
equal `min (vp 3 u) (vp 3 v)` on any primitive `R` in Lucas form. -/
theorem three_adic_steps_three_min (R : RootSquare3x3) (C u v : ℤ)
    (_hpos : R.AllPos) (_hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    ([vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count (min (vp 3 u) (vp 3 v)) ≥ 3) ∧
      (∀ x ∈ [vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)],
        min (vp 3 u) (vp 3 v) ≤ x) := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨hu0, hv0, hadd0, hsub0⟩ := lucas_steps_ne_zero_of_magic hmagL
  exact three_adic_valuation_three_min hu0 hv0 hadd0 hsub0

/-- Exact count version on primitive `R`: `[vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)]` contains
`min (vp 3 u) (vp 3 v)` with multiplicity `3`. -/
theorem three_adic_steps_count_eq_three (R : RootSquare3x3) (C u v : ℤ)
    (_hpos : R.AllPos) (_hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    [vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count (min (vp 3 u) (vp 3 v)) = 3 := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨hu0, hv0, hadd0, hsub0⟩ := lucas_steps_ne_zero_of_magic hmagL
  exact (three_adic_valuation_count_eq_three hu0 hv0 hadd0 hsub0).1

/-- On any primitive `R` with `R.toSquare = lucasSquare C u v`, `(81 : ℤ) ∣ u * v * (u + v) * (u - v)`
 directly from `3 ∣ u, v, u + v, u - v` (`twenty_four_dvd_steps`). -/
theorem eighty_one_dvd_step_prod (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (81 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨hu24, hv24, hadd24, hsub24⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  obtain ⟨a, ha⟩ : (3 : ℤ) ∣ u := dvd_trans (by norm_num : (3 : ℤ) ∣ 24) hu24
  obtain ⟨b, hb⟩ : (3 : ℤ) ∣ v := dvd_trans (by norm_num : (3 : ℤ) ∣ 24) hv24
  obtain ⟨c, hc⟩ : (3 : ℤ) ∣ u + v := dvd_trans (by norm_num : (3 : ℤ) ∣ 24) hadd24
  obtain ⟨d, hd⟩ : (3 : ℤ) ∣ u - v := dvd_trans (by norm_num : (3 : ℤ) ∣ 24) hsub24
  exact ⟨a * b * c * d, by rw [hc, hd, ha, hb]; ring⟩

/-- Ultrametric strengthening on primitive `R`: since `1 ≤ min (vp 3 u) (vp 3 v)` and the fourth
step has valuation `≥ min + 1`, we have `5 ≤ vp 3 (u * v * (u + v) * (u - v))` and
`(243 : ℤ) ∣ u * v * (u + v) * (u - v)`. -/
theorem two_hundred_forty_three_dvd_step_prod (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    5 ≤ vp 3 (u * v * (u + v) * (u - v)) ∧
      (243 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hmin := three_adic_steps_min_ge_one R C u v hpos hprim hmag hluc
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨hu0, hv0, hadd0, hsub0⟩ := lucas_steps_ne_zero_of_magic hmagL
  have hprod0 : u * v * (u + v) * (u - v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) hadd0) hsub0
  have hvp5 : 5 ≤ vp 3 (u * v * (u + v) * (u - v)) := by
    have hge := three_adic_step_prod_vp_ge hu0 hv0 hadd0 hsub0
    omega
  have hdvd : (3 : ℤ) ^ 5 ∣ u * v * (u + v) * (u - v) :=
    (pow_dvd_iff_le_vp Nat.prime_three hprod0 5).mpr hvp5
  exact ⟨hvp5, by simpa using hdvd⟩

/-- Sharpness of the 3-adic exponent `5` (`3 ^ 5 = 243`) on steps divisible by `24`:
`u = 24, v = 48` has `243 ∣ u * v * (u + v) * (u - v)` but `¬ 729 ∣ u * v * (u + v) * (u - v)`. -/
theorem step_prod_not_dvd_729_example :
    (24 : ℤ) ∣ 24 ∧ (24 : ℤ) ∣ 48 ∧
      (243 : ℤ) ∣ (24 : ℤ) * 48 * (24 + 48) * (24 - 48) ∧
      ¬ (729 : ℤ) ∣ (24 : ℤ) * 48 * (24 + 48) * (24 - 48) := by
  refine ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨-8192, by norm_num⟩, ?_⟩
  rintro ⟨t, ht⟩
  omega

/-- Combined 3-adic obstruction package on any primitive `R` with `R.toSquare = lucasSquare C u v`. -/
theorem primitive_three_adic_summary (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    ¬ 3 ∣ R.r11 ∧
    1 ≤ min (vp 3 u) (vp 3 v) ∧
    ([vp 3 u, vp 3 v, vp 3 (u + v), vp 3 (u - v)].count (min (vp 3 u) (vp 3 v)) ≥ 3) ∧
    (81 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (243 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  ⟨primitive_three_not_dvd_r11 R hpos hprim hmag,
   three_adic_steps_min_ge_one R C u v hpos hprim hmag hluc,
   (three_adic_steps_three_min R C u v hpos hprim hmag hluc).1,
   eighty_one_dvd_step_prod R C u v hpos hprim hmag hluc,
   (two_hundred_forty_three_dvd_step_prod R C u v hpos hprim hmag hluc).2⟩

/-! ### General (Possibly Non-Primitive) Lucas Squares via `Mod9` and `Mod27` -/

/-- Even without primitivity, `Mod9.three_dvd_uv_of_lucas` implies `1 ≤ min (vp 3 u) (vp 3 v)`
for every `IsMagicSquareOfSquares (lucasSquare C u v)`. -/
theorem three_adic_steps_min_ge_one_of_lucas (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    1 ≤ min (vp 3 u) (vp 3 v) := by
  obtain ⟨hu3, hv3⟩ := Mod9.three_dvd_uv_of_lucas C u v hmag.2.2
  obtain ⟨hu0, hv0, _, _⟩ := lucas_steps_ne_zero_of_magic hmag
  have h1u : 1 ≤ vp 3 u := (pow_dvd_iff_le_vp Nat.prime_three hu0 1).mp (by simpa using hu3)
  have h1v : 1 ≤ vp 3 v := (pow_dvd_iff_le_vp Nat.prime_three hv0 1).mp (by simpa using hv3)
  exact le_min h1u h1v

/-- General Lucas step-product divisibility by `81` and `243` (`5 ≤ vp 3`). -/
theorem eighty_one_and_243_dvd_step_prod_of_lucas (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    5 ≤ vp 3 (u * v * (u + v) * (u - v)) ∧
      (81 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
      (243 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hmin := three_adic_steps_min_ge_one_of_lucas C u v hmag
  obtain ⟨hu0, hv0, hadd0, hsub0⟩ := lucas_steps_ne_zero_of_magic hmag
  have hvp5 : 5 ≤ vp 3 (u * v * (u + v) * (u - v)) := by
    have hge := three_adic_step_prod_vp_ge hu0 hv0 hadd0 hsub0
    omega
  have h243 := Mod27.lucas_squares_243_dvd_prod C u v hmag.2.2
  exact ⟨hvp5, dvd_trans (by norm_num : (81 : ℤ) ∣ 243) h243, h243⟩

/-- Mod-27 3-adic shift law: if `(3 : ℤ) ∣ C` in `IsMagicSquareOfSquares (lucasSquare C u v)`,
then `2 ≤ vp 3 C`, `3 ≤ min (vp 3 u) (vp 3 v)`, and `13 ≤ vp 3 (u * v * (u + v) * (u - v))`. -/
theorem three_dvd_center_shifts_step_valuations (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) (hC : (3 : ℤ) ∣ C) :
    2 ≤ vp 3 C ∧
      3 ≤ min (vp 3 u) (vp 3 v) ∧
      13 ≤ vp 3 (u * v * (u + v) * (u - v)) := by
  obtain ⟨hC9, hu27, hv27⟩ := Mod27.lucas_squares_center_div3_forces_27_dvd_uv C u v hmag.2.2 hC
  obtain ⟨hu0, hv0, hadd0, hsub0⟩ := lucas_steps_ne_zero_of_magic hmag
  have hCpos : 0 < C := (hmag.2.2 C (by simp [lucasSquare, Square3x3.toList])).1
  have hC0 : C ≠ 0 := by linarith
  have hvpC : 2 ≤ vp 3 C :=
    (pow_dvd_iff_le_vp Nat.prime_three hC0 2).mp (by simpa using hC9)
  have hvpu : 3 ≤ vp 3 u :=
    (pow_dvd_iff_le_vp Nat.prime_three hu0 3).mp (by simpa using hu27)
  have hvpv : 3 ≤ vp 3 v :=
    (pow_dvd_iff_le_vp Nat.prime_three hv0 3).mp (by simpa using hv27)
  have hmin : 3 ≤ min (vp 3 u) (vp 3 v) := le_min hvpu hvpv
  have hprod : 13 ≤ vp 3 (u * v * (u + v) * (u - v)) := by
    have hge := three_adic_step_prod_vp_ge hu0 hv0 hadd0 hsub0
    omega
  exact ⟨hvpC, hmin, hprod⟩

end MagicSquared.Modular.ThreeAdicValuations
