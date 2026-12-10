import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Mod24
import MagicSquared.Descent.NoSquareStep
import MagicSquared.Descent.NoDoubleSquareStep
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squarefree Core & Primitive Step Bounds for 3×3 Magic Squares of Squares

Combining `NoSquareStep` (`d ≠ w²`), `NoDoubleSquareStep` (`d ≠ 2 w²`), and `Mod24`
(`twenty_four_dvd_steps`), this file proves squarefree-core and lower-bound obstructions
on every Lucas step magnitude `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]`
of a `3 × 3` magic square of distinct positive squares:

1. **General step obstructions**: `d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2`, `3 ≤ d`, squarefree core `3 ≤ a`
   with an odd prime factor `p ≥ 3` in `d = a * b ^ 2`, and `d ∉ {24, 48, 72, 96, 144, 288, 576}`.
2. **Primitive step bounds**: `24 ∣ d`, unconditional `24 ≤ d`, `d ≠ 72, 144, 288, 576`,
   quotient exclusions `m ≠ 3 * k ^ 2` and `m ≠ 6 * k ^ 2` for `d = 24 * m` (`1 ≤ m`),
   plus `5 ≤ m` and the strengthened lower bound `120 ≤ d`.
-/

namespace MagicSquared.Descent.SquarefreeCoreBounds

open MagicSquared.Descent.NoSquareStep
open MagicSquared.Descent.NoDoubleSquareStep

/-! ## 1. General Step Positivity & Combined Square / Double-Square Exclusions -/

/-- Every step magnitude `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` of a
Lucas magic square of distinct positive squares is strictly positive. -/
theorem lucas_step_pos (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    0 < d := by
  obtain ⟨_, hdist, _⟩ := hS
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hdist
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact Int.natAbs_pos.mpr hu0
  · exact Int.natAbs_pos.mpr hv0
  · exact Int.natAbs_pos.mpr huv0
  · exact Int.natAbs_pos.mpr hsub0

/-- Every step magnitude `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` of a
`3 × 3` magic square of squares `S = lucasSquare C u v` is strictly positive. -/
theorem step_pos (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    0 < d := by
  rw [hL] at hS
  exact lucas_step_pos C u v hS d hd

/-- Combined Fermat descent obstruction on Lucas steps: no step magnitude `d` of a `3 × 3`
magic square of squares equals `w ^ 2` or `2 * w ^ 2`. -/
theorem step_ne_sq_and_ne_double_sq (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 :=
  ⟨no_step_is_square S C u v hS hL d hd w,
   no_step_is_double_square S C u v hS hL d hd w⟩

/-- Direct `lucasSquare` version of `step_ne_sq_and_ne_double_sq`. -/
theorem lucas_step_ne_sq_and_ne_double_sq (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 :=
  step_ne_sq_and_ne_double_sq (lucasSquare C u v) C u v hS rfl d hd w

/-- Every step magnitude of any `3 × 3` magic square of squares satisfies `3 ≤ d`. -/
theorem step_ge_three (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    3 ≤ d := by
  have hd0 := step_pos S C u v hS hL d hd
  have hd1 := no_step_is_square S C u v hS hL d hd 1
  have hd2 := no_step_is_double_square S C u v hS hL d hd 1
  omega

/-! ## 2. Squarefree Core `≥ 3` and Odd Prime Factor Existence -/

/-- Any natural number `a ≥ 3` that is `Squarefree` has an odd prime factor `p ≥ 3`. -/
theorem squarefree_ge_three_has_odd_prime {a : ℕ} (hsq : Squarefree a) (ha : 3 ≤ a) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ a := by
  by_cases h2 : 2 ∣ a
  · obtain ⟨m, rfl⟩ := h2
    have hm_ne_one : m ≠ 1 := by omega
    refine ⟨m.minFac, Nat.minFac_prime hm_ne_one, ?_, dvd_trans (Nat.minFac_dvd m) ⟨2, mul_comm 2 m⟩⟩
    have hp2 : 2 ≤ m.minFac := (Nat.minFac_prime hm_ne_one).two_le
    have hp_ne_two : m.minFac ≠ 2 := by
      intro heq
      obtain ⟨k, rfl⟩ : 2 ∣ m := heq ▸ Nat.minFac_dvd m
      exact Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two ⟨k, by ring⟩
    omega
  · have ha_ne_one : a ≠ 1 := by omega
    refine ⟨a.minFac, Nat.minFac_prime ha_ne_one, ?_, Nat.minFac_dvd a⟩
    have hp2 : 2 ≤ a.minFac := (Nat.minFac_prime ha_ne_one).two_le
    have hp_ne_two : a.minFac ≠ 2 := fun heq => h2 (heq ▸ Nat.minFac_dvd a)
    omega

/-- Whenever a step magnitude `d` is factored as `d = a * b ^ 2`, the cofactor satisfies `3 ≤ a`. -/
theorem step_core_ge_three (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs])
    (a b : ℕ) (hfac : d = a * b ^ 2) :
    3 ≤ a := by
  have hd0 : 0 < d := step_pos S C u v hS hL d hd
  rcases a with _ | _ | _ | _
  · simp at hfac; omega
  · exact False.elim (no_step_is_square S C u v hS hL d hd b (by linarith))
  · exact False.elim (no_step_is_double_square S C u v hS hL d hd b (by linarith))
  · omega

/-- **Squarefree Core Theorem for Steps.**
Every step magnitude `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` of a `3 × 3`
magic square of squares decomposes as `d = a * b ^ 2` with `Squarefree a`, `3 ≤ a`, `1 ≤ b`,
and an odd prime `p ≥ 3` dividing `a`. -/
theorem exists_step_squarefree_core (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    ∃ a b : ℕ, Squarefree a ∧ 3 ≤ a ∧ 1 ≤ b ∧ d = a * b ^ 2 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ a := by
  obtain ⟨a, b, _, hb_pos, hba, hsq⟩ := Nat.sq_mul_squarefree_of_pos (step_pos S C u v hS hL d hd)
  have hfac : d = a * b ^ 2 := by linarith
  have ha3 : 3 ≤ a := step_core_ge_three S C u v hS hL d hd a b hfac
  exact ⟨a, b, hsq, ha3, hb_pos, hfac, squarefree_ge_three_has_odd_prime hsq ha3⟩

/-! ## 3. General Exclusions of `72, 144, 288, 576` and Quotient Forms `3 k², 6 k²` -/

/-- On ANY `3 × 3` magic square of squares, no step magnitude equals `72`, `144`, `288`, or `576`. -/
theorem step_ne_72_144_288_576 (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    d ≠ 72 ∧ d ≠ 144 ∧ d ≠ 288 ∧ d ≠ 576 :=
  ⟨fun h => no_step_is_double_square S C u v hS hL d hd 6 (by omega),
   fun h => no_step_is_square S C u v hS hL d hd 12 (by omega),
   fun h => no_step_is_double_square S C u v hS hL d hd 12 (by omega),
   fun h => no_step_is_square S C u v hS hL d hd 24 (by omega)⟩

/-- Whenever a step magnitude satisfies `d = 24 * m`, one has `1 ≤ m`, `m ≠ 3 * k ^ 2`, and
`m ≠ 6 * k ^ 2` for every `k : ℕ`. -/
theorem step_quotient_24_exclusions (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs])
    (m : ℕ) (hm : d = 24 * m) :
    1 ≤ m ∧ ∀ k : ℕ, m ≠ 3 * k ^ 2 ∧ m ≠ 6 * k ^ 2 := by
  have hd0 : 0 < d := step_pos S C u v hS hL d hd
  refine ⟨by omega, fun k => ⟨?_, ?_⟩⟩
  · exact fun hk => no_step_is_double_square S C u v hS hL d hd (6 * k) (by rw [hm, hk]; ring)
  · exact fun hk => no_step_is_square S C u v hS hL d hd (12 * k) (by rw [hm, hk]; ring)

/-! ## 4. Primitive Magic Squares: `24 ∣ d`, `d ≥ 24`, Quotient & Value Exclusions -/

/-- Natural-number form of `twenty_four_dvd_steps`: on any primitive `3 × 3` magic square of
squares `R.toSquare = lucasSquare C u v`, `24` divides all four step magnitudes. -/
theorem primitive_twenty_four_dvd_steps_nat (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    24 ∣ u.natAbs ∧ 24 ∣ v.natAbs ∧ 24 ∣ (u + v).natAbs ∧ 24 ∣ (u - v).natAbs := by
  obtain ⟨hu, hv, huv, hsub⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  exact ⟨Int.natAbs_dvd_natAbs.mpr hu, Int.natAbs_dvd_natAbs.mpr hv,
         Int.natAbs_dvd_natAbs.mpr huv, Int.natAbs_dvd_natAbs.mpr hsub⟩

/-- On any primitive `3 × 3` magic square of squares, `24 ∣ d` for every step magnitude `d`. -/
theorem primitive_twenty_four_dvd_step (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    24 ∣ d := by
  obtain ⟨hu, hv, huv, hsub⟩ := primitive_twenty_four_dvd_steps_nat R C u v hpos hprim hmag hluc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> assumption

/-- On any primitive `3 × 3` magic square of squares, every step magnitude satisfies `24 ≤ d`. -/
theorem primitive_step_ge_24 (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    24 ≤ d :=
  Nat.le_of_dvd (step_pos R.toSquare C u v hmag hluc d hd)
    (primitive_twenty_four_dvd_step R C u v hpos hprim hmag hluc d hd)

/-- On any primitive `3 × 3` magic square of squares, `d ≠ 72, 144, 288, 576`. -/
theorem primitive_step_ne_72_144_288_576 (R : RootSquare3x3) (C u v : ℤ)
    (_hpos : R.AllPos) (_hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    d ≠ 72 ∧ d ≠ 144 ∧ d ≠ 288 ∧ d ≠ 576 :=
  step_ne_72_144_288_576 R.toSquare C u v hmag hluc d hd

/-- On any primitive `3 × 3` magic square of squares, writing `d = 24 * m` gives `1 ≤ m`,
`m ≠ 3 * k ^ 2`, and `m ≠ 6 * k ^ 2` for all `k : ℕ`. -/
theorem primitive_step_quotient_exclusions (R : RootSquare3x3) (C u v : ℤ)
    (_hpos : R.AllPos) (_hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs])
    (m : ℕ) (hm : d = 24 * m) :
    1 ≤ m ∧ ∀ k : ℕ, m ≠ 3 * k ^ 2 ∧ m ≠ 6 * k ^ 2 :=
  step_quotient_24_exclusions R.toSquare C u v hmag hluc d hd m hm

/-- Existential quotient formulation on primitives: every step `d` has the form `d = 24 * m`
with `1 ≤ m`, `m ≠ 3 * k ^ 2`, and `m ≠ 6 * k ^ 2`. -/
theorem primitive_exists_step_quotient_24 (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    ∃ m : ℕ, d = 24 * m ∧ 1 ≤ m ∧ ∀ k : ℕ, m ≠ 3 * k ^ 2 ∧ m ≠ 6 * k ^ 2 := by
  obtain ⟨m, hm⟩ := primitive_twenty_four_dvd_step R C u v hpos hprim hmag hluc d hd
  obtain ⟨hm1, hk⟩ := primitive_step_quotient_exclusions R C u v hpos hprim hmag hluc d hd m hm
  exact ⟨m, hm, hm1, hk⟩

/-! ## 5. Exclusion of `24, 48, 96` and Strengthened Primitive Bound `120 ≤ d` -/

private theorem exists_pythagorean_of_step (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    ∃ c p q : ℕ, 0 < c ∧ S.a11 = (c : ℤ) ^ 2 ∧ 0 < p ∧ p < q ∧
      p ^ 2 + q ^ 2 = c ^ 2 ∧ 2 * p * q = d := by
  obtain ⟨_, hdist, hpos⟩ := (hL ▸ hS : IsMagicSquareOfSquares (lucasSquare C u v))
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hdist
  obtain ⟨hC0, r, hr⟩ := hpos C (by simp [Square3x3.toList, lucasSquare])
  set c : ℕ := r.natAbs
  have hc_sq : (c : ℤ) ^ 2 = C := hr.trans (Int.natAbs_sq r).symm |>.symm
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · rw [hc0] at hc_sq; norm_num at hc_sq; linarith
    · exact hc_pos
  have ha11 : S.a11 = (c : ℤ) ^ 2 := by rw [hL, hc_sq]; rfl
  have hpair : ∀ s : ℤ, s ≠ 0 → IsPosSquare (C - s) → IsPosSquare (C + s) →
      ∃ p q : ℕ, 0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = c ^ 2 ∧ 2 * p * q = s.natAbs := by
    intro s hs0 hm hp
    obtain ⟨p, q, hp0, hpq, hpyth, hstep⟩ :=
      pythagorean_of_pair c hc (C - s) (C + s) (by linarith [hc_sq]) hm hp (by omega)
    have hsub : (C - s) - (c : ℤ) ^ 2 = -s := by linarith [hc_sq]
    have habs : |-s| = (s.natAbs : ℤ) := by
      rcases abs_cases (-s) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [hsub, habs] at hstep
    exact ⟨p, q, hp0, hpq, hpyth, by exact_mod_cast hstep⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · obtain ⟨p, q, hp0, hpq, hpyth, hst⟩ := hpair u hu0
      (hpos (C - u) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + u) (by simp [Square3x3.toList, lucasSquare]))
    exact ⟨c, p, q, hc, ha11, hp0, hpq, hpyth, hst⟩
  · obtain ⟨p, q, hp0, hpq, hpyth, hst⟩ := hpair v hv0
      (hpos (C - v) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + v) (by simp [Square3x3.toList, lucasSquare]))
    exact ⟨c, p, q, hc, ha11, hp0, hpq, hpyth, hst⟩
  · have hm : C - (u + v) = (lucasSquare C u v).a21 := by dsimp [lucasSquare]; ring
    have hp : C + (u + v) = (lucasSquare C u v).a01 := by dsimp [lucasSquare]; ring
    obtain ⟨p, q, hp0, hpq, hpyth, hst⟩ := hpair (u + v) huv0
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList]))
    exact ⟨c, p, q, hc, ha11, hp0, hpq, hpyth, hst⟩
  · have hm : C - (u - v) = (lucasSquare C u v).a12 := by dsimp [lucasSquare]; ring
    have hp : C + (u - v) = (lucasSquare C u v).a10 := by dsimp [lucasSquare]; ring
    obtain ⟨p, q, hp0, hpq, hpyth, hst⟩ := hpair (u - v) hsub0
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList]))
    exact ⟨c, p, q, hc, ha11, hp0, hpq, hpyth, hst⟩

/-- No Pythagorean triple `p ^ 2 + q ^ 2 = c ^ 2` (`0 < p < q`) has `2 * p * q = 48`. -/
theorem no_pythagorean_step_48 {p q c : ℕ}
    (hp : 0 < p) (hpq : p < q) (hpyth : p ^ 2 + q ^ 2 = c ^ 2) :
    2 * p * q ≠ 48 := by
  intro h48
  have hp4 : p ≤ 4 := by nlinarith
  interval_cases p
  · obtain rfl : q = 24 := by omega
    exact absurd (show 24 < c ∧ c < 25 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 12 := by omega
    exact absurd (show 12 < c ∧ c < 13 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 8 := by omega
    exact absurd (show 8 < c ∧ c < 9 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 6 := by omega
    exact absurd (show 7 < c ∧ c < 8 from ⟨by nlinarith, by nlinarith⟩) (by omega)

private theorem pythagorean_step_24_hyp_eq_5 {p q c : ℕ}
    (hp : 0 < p) (hpq : p < q) (hpyth : p ^ 2 + q ^ 2 = c ^ 2) (h24 : 2 * p * q = 24) :
    c = 5 := by
  have hp3 : p ≤ 3 := by nlinarith
  interval_cases p
  · obtain rfl : q = 12 := by omega
    exact absurd (show 12 < c ∧ c < 13 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 6 := by omega
    exact absurd (show 6 < c ∧ c < 7 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 4 := by omega
    nlinarith

private theorem pythagorean_step_96_hyp_eq_10 {p q c : ℕ}
    (hp : 0 < p) (hpq : p < q) (hpyth : p ^ 2 + q ^ 2 = c ^ 2) (h96 : 2 * p * q = 96) :
    c = 10 := by
  have hp6 : p ≤ 6 := by nlinarith
  interval_cases p
  · obtain rfl : q = 48 := by omega
    exact absurd (show 48 < c ∧ c < 49 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 24 := by omega
    exact absurd (show 24 < c ∧ c < 25 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 16 := by omega
    exact absurd (show 16 < c ∧ c < 17 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · obtain rfl : q = 12 := by omega
    exact absurd (show 12 < c ∧ c < 13 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · omega
  · obtain rfl : q = 8 := by omega
    nlinarith

private theorem unique_pythagorean_hyp_5 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hpyth : p ^ 2 + q ^ 2 = 5 ^ 2) :
    p = 3 ∧ q = 4 := by
  have hp3 : p ≤ 3 := by nlinarith
  interval_cases p
  · exact absurd (show 4 < q ∧ q < 5 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · exact absurd (show 4 < q ∧ q < 5 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · exact ⟨rfl, by nlinarith⟩

private theorem unique_pythagorean_hyp_10 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hpyth : p ^ 2 + q ^ 2 = 10 ^ 2) :
    p = 6 ∧ q = 8 := by
  have hp7 : p ≤ 7 := by nlinarith
  interval_cases p
  · exact absurd (show 9 < q ∧ q < 10 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · exact absurd (show 9 < q ∧ q < 10 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · exact absurd (show 9 < q ∧ q < 10 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · exact absurd (show 9 < q ∧ q < 10 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · exact absurd (show 8 < q ∧ q < 9 from ⟨by nlinarith, by nlinarith⟩) (by omega)
  · exact ⟨rfl, by nlinarith⟩
  · exact absurd (show 7 < q ∧ q < 8 from ⟨by nlinarith, by nlinarith⟩) (by omega)

/-- In ANY `3 × 3` magic square of squares, none of the four step magnitudes equals
`24`, `48`, `72`, or `96`. -/
theorem step_ne_24_48_72_96 (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    d ≠ 24 ∧ d ≠ 48 ∧ d ≠ 72 ∧ d ≠ 96 := by
  obtain ⟨c, p, q, hc, ha11, hp, hpq, hpyth, hst⟩ := exists_pythagorean_of_step S C u v hS hL d hd
  refine ⟨?_, ?_, (step_ne_72_144_288_576 S C u v hS hL d hd).1, ?_⟩
  · intro h24
    obtain rfl := pythagorean_step_24_hyp_eq_5 hp hpq hpyth (hst.trans h24)
    obtain ⟨p₁, q₁, p₂, q₂, _, _, _, _,
      ⟨hp₁, hpq₁, hc₁⟩, ⟨hp₂, hpq₂, hc₂⟩, _, _, ⟨hne12, _⟩, _⟩ :=
      four_pythagorean_triangles_of_magic S hS 5 hc ha11
    obtain ⟨rfl, rfl⟩ := unique_pythagorean_hyp_5 hp₁ hpq₁ hc₁
    obtain ⟨rfl, rfl⟩ := unique_pythagorean_hyp_5 hp₂ hpq₂ hc₂
    exact hne12 rfl
  · exact fun h48 => no_pythagorean_step_48 hp hpq hpyth (hst.trans h48)
  · intro h96
    obtain rfl := pythagorean_step_96_hyp_eq_10 hp hpq hpyth (hst.trans h96)
    obtain ⟨p₁, q₁, p₂, q₂, _, _, _, _,
      ⟨hp₁, hpq₁, hc₁⟩, ⟨hp₂, hpq₂, hc₂⟩, _, _, ⟨hne12, _⟩, _⟩ :=
      four_pythagorean_triangles_of_magic S hS 10 hc ha11
    obtain ⟨rfl, rfl⟩ := unique_pythagorean_hyp_10 hp₁ hpq₁ hc₁
    obtain ⟨rfl, rfl⟩ := unique_pythagorean_hyp_10 hp₂ hpq₂ hc₂
    exact hne12 rfl

/-- On any primitive `3 × 3` magic square of squares, writing `d = 24 * m` gives `5 ≤ m`
(`m = 1, 2, 3, 4` correspond to `d = 24, 48, 72, 96`, all excluded). -/
theorem primitive_step_quotient_ge_five (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs])
    (m : ℕ) (hm : d = 24 * m) :
    5 ≤ m := by
  obtain ⟨hm1, _⟩ := primitive_step_quotient_exclusions R C u v hpos hprim hmag hluc d hd m hm
  obtain ⟨h24, h48, h72, h96⟩ := step_ne_24_48_72_96 R.toSquare C u v hmag hluc d hd
  omega

/-- **Strengthened Primitive Step Lower Bound (`120 ≤ d`).**
On any primitive `3 × 3` magic square of squares, every step magnitude
`d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` satisfies `120 ≤ d`. -/
theorem primitive_step_ge_120 (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    120 ≤ d := by
  obtain ⟨m, hm⟩ := primitive_twenty_four_dvd_step R C u v hpos hprim hmag hluc d hd
  have hm5 : 5 ≤ m := primitive_step_quotient_ge_five R C u v hpos hprim hmag hluc d hd m hm
  omega

/-- **Consolidated Primitive Step Bounds Summary.**
For any primitive `3 × 3` magic square of squares `R.toSquare = lucasSquare C u v` and any
`d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]`: `24 ∣ d`, `24 ≤ d`, `120 ≤ d`,
`d ∉ {72, 144, 288, 576}`, `d = 24 * m` with `5 ≤ m` and `m ≠ 3 * k ^ 2, 6 * k ^ 2`, and
`d = a * b ^ 2` with `Squarefree a` and `3 ≤ a`. -/
theorem primitive_step_bounds_summary (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    24 ∣ d ∧ 24 ≤ d ∧ 120 ≤ d ∧
    (∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (d ≠ 72 ∧ d ≠ 144 ∧ d ≠ 288 ∧ d ≠ 576) ∧
    (∃ m : ℕ, d = 24 * m ∧ 5 ≤ m ∧ ∀ k : ℕ, m ≠ 3 * k ^ 2 ∧ m ≠ 6 * k ^ 2) ∧
    (∃ a b : ℕ, Squarefree a ∧ 3 ≤ a ∧ 1 ≤ b ∧ d = a * b ^ 2 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ a) := by
  obtain ⟨m, hm, _, hk⟩ := primitive_exists_step_quotient_24 R C u v hpos hprim hmag hluc d hd
  exact ⟨primitive_twenty_four_dvd_step R C u v hpos hprim hmag hluc d hd,
         primitive_step_ge_24 R C u v hpos hprim hmag hluc d hd,
         primitive_step_ge_120 R C u v hpos hprim hmag hluc d hd,
         step_ne_sq_and_ne_double_sq R.toSquare C u v hmag hluc d hd,
         primitive_step_ne_72_144_288_576 R C u v hpos hprim hmag hluc d hd,
         ⟨m, hm, primitive_step_quotient_ge_five R C u v hpos hprim hmag hluc d hd m hm, hk⟩,
         exists_step_squarefree_core R.toSquare C u v hmag hluc d hd⟩

end MagicSquared.Descent.SquarefreeCoreBounds
