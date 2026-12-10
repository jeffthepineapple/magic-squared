import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Modular.Mod5
import MagicSquared.Modular.Mod25
import MagicSquared.Modular.Ultrametric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 5-adic Valuations of Lucas Steps in 3×3 Magic Squares of Squares

Combining mod-5 (`five_dvd_step_prod`), mod-25 (`MagicSquared.Modular.Mod25`), and odd-prime
ultrametric step analysis (`MagicSquared.Ultrametric.odd_prime_valuation_three_min` at `p = 5`),
this module classifies the 5-adic valuation tuple
`[vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)]` for any `IsMagicSquareOfSquares (lucasSquare C u v)`:

* `five_adic_step_valuation_sum_ge_one`:
  `1 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v)` (from `five_dvd_step_prod`).
* `five_adic_step_valuation_dichotomy`:
  Either `1 ≤ min (vp 5 u) (vp 5 v)`, or `[vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)].count 0 = 3`
  with some step `d ∈ [u, v, u + v, u - v]` divisible by `5`.
* `five_adic_uv_valuation_sum_ge_two` and `five_adic_step_valuation_sum_ge_two`:
  Mod-25 strengthening `2 ≤ vp 5 u + vp 5 v` and
  `2 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v)`.
* `five_adic_exact_profile_of_min_eq_zero` and `five_adic_mod25_dichotomy`:
  In the `min (vp 5 u) (vp 5 v) = 0` branch, `(25 : ℤ) ∣ C`, `vp 5 (u + v) = 0`,
  `vp 5 (u - v) = 0`, and one of `vp 5 u, vp 5 v` is `0` while the other is `≥ 2`.
-/

namespace MagicSquared.Modular.FiveAdicValuations

open MagicSquared.Ultrametric
open MagicSquared.Modular.Mod25

private theorem prime_five : Nat.Prime 5 := by decide

private theorem five_ne_two : (5 : ℕ) ≠ 2 := by decide

/-- For nonzero `a : ℤ`, `(5 : ℤ) ∣ a` iff `1 ≤ vp 5 a`. -/
theorem five_dvd_iff_one_le_vp {a : ℤ} (ha : a ≠ 0) :
    (5 : ℤ) ∣ a ↔ 1 ≤ vp 5 a := by
  simpa using pow_dvd_iff_le_vp prime_five ha 1

/-- For nonzero `a : ℤ`, `(25 : ℤ) ∣ a` iff `2 ≤ vp 5 a`. -/
theorem twentyfive_dvd_iff_two_le_vp {a : ℤ} (ha : a ≠ 0) :
    (25 : ℤ) ∣ a ↔ 2 ≤ vp 5 a := by
  have h25 : ((5 : ℕ) : ℤ) ^ 2 = (25 : ℤ) := by norm_num
  rw [← h25]
  exact pow_dvd_iff_le_vp prime_five ha 2

/-- Multiplicativity of `vp 5` on nonzero integers. -/
theorem vp_five_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp 5 (a * b) = vp 5 a + vp 5 b := by
  haveI : Fact (Nat.Prime 5) := ⟨prime_five⟩
  simp only [vp_eq_padicValInt]
  exact padicValInt.mul ha hb

/-- Additivity of `vp 5` across the four nonzero Lucas steps. -/
theorem vp_five_step_prod {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    vp 5 (u * v * (u + v) * (u - v)) =
      vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v) := by
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  have huv_add : u * v * (u + v) ≠ 0 := mul_ne_zero huv hadd
  rw [vp_five_mul huv_add hsub, vp_five_mul huv hadd, vp_five_mul hu hv]

private theorem lucas_steps_ne_zero {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 :=
  (lucas_four_steps_distinct C u v h.2.1).2

private theorem lucas_allSquaresInt {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x :=
  fun x hx => (h.2.2 x hx).2

/-- Specializing `odd_prime_valuation_three_min` to `p = 5` on a magic Lucas square:
the minimum `min (vp 5 u) (vp 5 v)` appears at least three times among the four step valuations
and bounds all four from below. -/
theorem five_adic_steps_three_min {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ([vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)].count (min (vp 5 u) (vp 5 v)) ≥ 3) ∧
      (∀ x ∈ [vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)],
        min (vp 5 u) (vp 5 v) ≤ x) := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  exact odd_prime_valuation_three_min prime_five five_ne_two hu hv hadd hsub

/-- **5-adic valuation sum lower bound (`≥ 1`)**: on any `IsMagicSquareOfSquares (lucasSquare C u v)`,
`five_dvd_step_prod` forces `1 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v)`. -/
theorem five_adic_step_valuation_sum_ge_one {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    1 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v) := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hdvd : (5 : ℤ) ∣ u * v * (u + v) * (u - v) :=
    five_dvd_step_prod (lucasSquare C u v) C u v h rfl
  have hprod_ne : u * v * (u + v) * (u - v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hadd) hsub
  have hle : 1 ≤ vp 5 (u * v * (u + v) * (u - v)) :=
    (five_dvd_iff_one_le_vp hprod_ne).mp hdvd
  rwa [vp_five_step_prod hu hv hadd hsub] at hle

/-- **5-adic step valuation dichotomy**: for any `IsMagicSquareOfSquares (lucasSquare C u v)`,
either `1 ≤ min (vp 5 u) (vp 5 v)` (so `5` divides all four steps), or `0` occurs with
multiplicity `3` in `[vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)]` and at least one step
`d ∈ [u, v, u + v, u - v]` is divisible by `5`. -/
theorem five_adic_step_valuation_dichotomy {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    1 ≤ min (vp 5 u) (vp 5 v) ∨
      ([vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)].count 0 = 3 ∧
        ∃ d ∈ [u, v, u + v, u - v], (5 : ℤ) ∣ d) := by
  by_cases hm : 1 ≤ min (vp 5 u) (vp 5 v)
  · exact Or.inl hm
  · right
    have hm0 : min (vp 5 u) (vp 5 v) = 0 := by omega
    obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
    have hcnt := (five_adic_steps_three_min h).1
    rw [hm0] at hcnt
    have hsum := five_adic_step_valuation_sum_ge_one h
    refine ⟨?_, ?_⟩
    · generalize vp 5 u = a at hcnt hsum ⊢
      generalize vp 5 v = b at hcnt hsum ⊢
      generalize vp 5 (u + v) = c at hcnt hsum ⊢
      generalize vp 5 (u - v) = e at hcnt hsum ⊢
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcnt ⊢
      split_ifs at hcnt ⊢ <;> omega
    · have hor : 1 ≤ vp 5 u ∨ 1 ≤ vp 5 v ∨ 1 ≤ vp 5 (u + v) ∨ 1 ≤ vp 5 (u - v) := by omega
      rcases hor with h1 | h2 | h3 | h4
      · exact ⟨u, by simp, (five_dvd_iff_one_le_vp hu).mpr h1⟩
      · exact ⟨v, by simp, (five_dvd_iff_one_le_vp hv).mpr h2⟩
      · exact ⟨u + v, by simp, (five_dvd_iff_one_le_vp hadd).mpr h3⟩
      · exact ⟨u - v, by simp, (five_dvd_iff_one_le_vp hsub).mpr h4⟩

/-- **Mod-25 valuation bound on `u, v`**: on any `IsMagicSquareOfSquares (lucasSquare C u v)`,
`25 ∣ u * v` forces `2 ≤ vp 5 u + vp 5 v`. -/
theorem five_adic_uv_valuation_sum_ge_two {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    2 ≤ vp 5 u + vp 5 v := by
  obtain ⟨hu, hv, _, _⟩ := lucas_steps_ne_zero h
  have hdvd : (25 : ℤ) ∣ u * v := lucas_twentyfive_dvd_uv (lucas_allSquaresInt h)
  have hle : 2 ≤ vp 5 (u * v) := (twentyfive_dvd_iff_two_le_vp (mul_ne_zero hu hv)).mp hdvd
  rwa [vp_five_mul hu hv] at hle

/-- **Mod-25 valuation sum bound (`≥ 2`)**: on any `IsMagicSquareOfSquares (lucasSquare C u v)`,
`2 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v)`. -/
theorem five_adic_step_valuation_sum_ge_two {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    2 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v) := by
  have huv := five_adic_uv_valuation_sum_ge_two h
  omega

/-- When `¬ (5 : ℤ) ∣ C`, both `u` and `v` have positive 5-adic valuation (`1 ≤ min (vp 5 u) (vp 5 v)`)
and the four step valuations sum to at least `4`. -/
theorem five_adic_steps_of_not_five_dvd_center {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hC : ¬ (5 : ℤ) ∣ C) :
    1 ≤ min (vp 5 u) (vp 5 v) ∧
      4 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v) := by
  obtain ⟨hu, hv, _, _⟩ := lucas_steps_ne_zero h
  obtain ⟨hu5, hv5, _, _⟩ := lucas_mod25_of_not_five_dvd_C (lucas_allSquaresInt h) hC
  have h1 : 1 ≤ vp 5 u := (five_dvd_iff_one_le_vp hu).mp hu5
  have h2 : 1 ≤ vp 5 v := (five_dvd_iff_one_le_vp hv).mp hv5
  have hmin : 1 ≤ min (vp 5 u) (vp 5 v) := le_min h1 h2
  have hall := (five_adic_steps_three_min h).2
  have h3 : min (vp 5 u) (vp 5 v) ≤ vp 5 (u + v) := hall (vp 5 (u + v)) (by simp)
  have h4 : min (vp 5 u) (vp 5 v) ≤ vp 5 (u - v) := hall (vp 5 (u - v)) (by simp)
  exact ⟨hmin, by omega⟩

/-- Exact 5-adic profile when `min (vp 5 u) (vp 5 v) = 0`: the center satisfies `25 ∣ C`,
both `u + v` and `u - v` are coprime to `5` (`vp 5 (u ± v) = 0`), and one of `u, v` has
`vp 5 = 0` while the other has `vp 5 ≥ 2` (`25` divides that step). -/
theorem five_adic_exact_profile_of_min_eq_zero {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v))
    (hm0 : min (vp 5 u) (vp 5 v) = 0) :
    (25 : ℤ) ∣ C ∧
      vp 5 (u + v) = 0 ∧
      vp 5 (u - v) = 0 ∧
      ((vp 5 u = 0 ∧ 2 ≤ vp 5 v) ∨ (2 ≤ vp 5 u ∧ vp 5 v = 0)) := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hC5 : (5 : ℤ) ∣ C := by
    by_contra hnot
    have hge1 := (five_adic_steps_of_not_five_dvd_center h hnot).1
    omega
  have hC25 : (25 : ℤ) ∣ C := (lucas_mod25_of_five_dvd_C (lucas_allSquaresInt h) hC5).1
  have huv2 := five_adic_uv_valuation_sum_ge_two h
  have hcases : (vp 5 u = 0 ∧ 2 ≤ vp 5 v) ∨ (2 ≤ vp 5 u ∧ vp 5 v = 0) := by
    have hmin_def : vp 5 u = 0 ∨ vp 5 v = 0 := min_eq_iff.mp hm0 |>.imp And.left And.left
    rcases hmin_def with hu0 | hv0
    · exact Or.inl ⟨hu0, by omega⟩
    · exact Or.inr ⟨by omega, hv0⟩
  have hne : vp 5 u ≠ vp 5 v := by
    rcases hcases with ⟨hu0, hv2⟩ | ⟨hu2, hv0⟩ <;> omega
  have hadd0 : vp 5 (u + v) = 0 := by
    rw [vp_add_eq_min_of_ne prime_five hu hv hadd hne, hm0]
  have hsub0 : vp 5 (u - v) = 0 := by
    have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
    have hsub' : u + -v ≠ 0 := by rwa [← sub_eq_add_neg]
    have hne' : vp 5 u ≠ vp 5 (-v) := by rwa [vp_neg]
    have e := vp_add_eq_min_of_ne prime_five hu hnv hsub' hne'
    rw [vp_neg, ← sub_eq_add_neg, hm0] at e
    exact e
  exact ⟨hC25, hadd0, hsub0, hcases⟩

/-- Refined Mod-25 5-adic dichotomy on `IsMagicSquareOfSquares (lucasSquare C u v)`:
either `1 ≤ min (vp 5 u) (vp 5 v)` (all four steps divisible by `5`, sum of valuations `≥ 4`),
or `(25 : ℤ) ∣ C`, `[vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)].count 0 = 3`,
`vp 5 (u + v) = 0`, `vp 5 (u - v) = 0`, and one of `u, v` is divisible by `25` while the other
is not divisible by `5`. -/
theorem five_adic_mod25_dichotomy {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (1 ≤ min (vp 5 u) (vp 5 v) ∧
        4 ≤ vp 5 u + vp 5 v + vp 5 (u + v) + vp 5 (u - v)) ∨
      ((25 : ℤ) ∣ C ∧
        [vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)].count 0 = 3 ∧
        vp 5 (u + v) = 0 ∧
        vp 5 (u - v) = 0 ∧
        ((vp 5 u = 0 ∧ 2 ≤ vp 5 v) ∨ (2 ≤ vp 5 u ∧ vp 5 v = 0))) := by
  by_cases hm : 1 ≤ min (vp 5 u) (vp 5 v)
  · left
    have hall := (five_adic_steps_three_min h).2
    have h1 : min (vp 5 u) (vp 5 v) ≤ vp 5 u := hall (vp 5 u) (by simp)
    have h2 : min (vp 5 u) (vp 5 v) ≤ vp 5 v := hall (vp 5 v) (by simp)
    have h3 : min (vp 5 u) (vp 5 v) ≤ vp 5 (u + v) := hall (vp 5 (u + v)) (by simp)
    have h4 : min (vp 5 u) (vp 5 v) ≤ vp 5 (u - v) := hall (vp 5 (u - v)) (by simp)
    exact ⟨hm, by omega⟩
  · right
    have hm0 : min (vp 5 u) (vp 5 v) = 0 := by omega
    obtain ⟨hC25, hadd0, hsub0, hcases⟩ := five_adic_exact_profile_of_min_eq_zero h hm0
    have hcnt : [vp 5 u, vp 5 v, vp 5 (u + v), vp 5 (u - v)].count 0 = 3 := by
      rcases five_adic_step_valuation_dichotomy h with hge1 | ⟨hc, _⟩
      · omega
      · exact hc
    exact ⟨hC25, hcnt, hadd0, hsub0, hcases⟩

end MagicSquared.Modular.FiveAdicValuations
