import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.FermatDiffFourth
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Step Product and Step Ratio Obstructions for 3×3 Magic Squares of Squares

For any `3×3` magic square of distinct positive squares `S = lucasSquare C u v`, the four step
sizes `u`, `v`, `u + v`, `u - v` govern the arithmetic progressions through the center `C`.
This file establishes three families of obstructions on the ratio and products of these steps:

1. **Eight linear ratio exclusions** (`linear_step_exclusions`, `natAbs_linear_ratio_exclusions`):
   `u ≠ 0`, `v ≠ 0`, `u ≠ v`, `u ≠ -v`, `u ≠ 2 * v`, `u ≠ -2 * v`, `v ≠ 2 * u`, and `v ≠ -2 * u`,
   deduced from `distinct_lucas_iff`.
2. **No simultaneous square step-pair products** (`no_simultaneous_square_step_products`):
   the two step-pair products `u.natAbs * v.natAbs` and `(u + v).natAbs * (u - v).natAbs`
   cannot both be perfect squares. Indeed, `(u + v).natAbs * (u - v).natAbs = (u² - v²).natAbs > 0`;
   dividing `A = u.natAbs` and `B = v.natAbs` by `g = gcd(A, B)` yields coprime `A' = a²` and
   `B' = b²` (`a, b > 0`, `a ≠ b`) with `|a⁴ - b⁴| = z'²` (`z' > 0`), contradicting
   `MagicSquared.Descent.FermatDiffFourth.not_fermat_diff_42_nat`.
3. **Rational square step-ratio obstructions**
   (`no_rational_square_step_ratio`, `not_isSquare_sum_diff_prod_of_square_ratio`,
   `no_square_ratio_of_sum_diff_prod_isSquare`, `no_cross_square_step_ratio`):
   if `u = t * a²` and `v = t * b²` (`t ≠ 0`), then `(u + v).natAbs * (u - v).natAbs` cannot be a
   square and `|a⁴ - b⁴|` cannot be a square (and similarly under `b² * u = a² * v`, `b ≠ 0`).
-/

namespace MagicSquared.Descent.StepRatioObstructions

open MagicSquared.Descent.FermatDiffFourth

/-! ### Part 1: All 8 Linear Step-Ratio Exclusions -/

/-- All 8 linear step-ratio exclusions hold for any Lucas square with pairwise distinct entries. -/
theorem linear_step_exclusions_of_distinct (C u v : ℤ)
    (hd : AllDistinct (lucasSquare C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧ u ≠ 2 * v ∧ u ≠ -2 * v ∧ v ≠ 2 * u ∧ v ≠ -2 * u :=
  (distinct_lucas_iff C u v).mp hd

/-- All 8 linear step-ratio exclusions hold in any `3×3` magic square of distinct positive squares
`lucasSquare C u v`: `u ≠ 0`, `v ≠ 0`, `u ≠ ±v`, `u ≠ ±2 * v`, and `v ≠ ±2 * u`. -/
theorem linear_step_exclusions (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧ u ≠ 2 * v ∧ u ≠ -2 * v ∧ v ≠ 2 * u ∧ v ≠ -2 * u :=
  linear_step_exclusions_of_distinct C u v hS.2.1

theorem u_ne_zero {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) : u ≠ 0 :=
  (linear_step_exclusions C u v hS).1

theorem v_ne_zero {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) : v ≠ 0 :=
  (linear_step_exclusions C u v hS).2.1

theorem u_ne_v {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) : u ≠ v :=
  (linear_step_exclusions C u v hS).2.2.1

theorem u_ne_neg_v {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) : u ≠ -v :=
  (linear_step_exclusions C u v hS).2.2.2.1

theorem u_ne_two_v {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) : u ≠ 2 * v :=
  (linear_step_exclusions C u v hS).2.2.2.2.1

theorem u_ne_neg_two_v {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ -2 * v :=
  (linear_step_exclusions C u v hS).2.2.2.2.2.1

theorem v_ne_two_u {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) : v ≠ 2 * u :=
  (linear_step_exclusions C u v hS).2.2.2.2.2.2.1

theorem v_ne_neg_two_u {C u v : ℤ} (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    v ≠ -2 * u :=
  (linear_step_exclusions C u v hS).2.2.2.2.2.2.2

/-- Unsigned magnitude version of the 8 linear exclusions: `0 < |u|`, `0 < |v|`, `|u| ≠ |v|`,
`|u| ≠ 2|v|`, and `|v| ≠ 2|u|`. -/
theorem natAbs_linear_ratio_exclusions (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    0 < u.natAbs ∧ 0 < v.natAbs ∧
      u.natAbs ≠ v.natAbs ∧ u.natAbs ≠ 2 * v.natAbs ∧ v.natAbs ≠ 2 * u.natAbs := by
  obtain ⟨hu0, hv0, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩ := linear_step_exclusions C u v hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### Part 2: Step-Pair Product Identities and Simultaneous Square Impossibility -/

/-- Algebraic identity `(u + v) * (u - v) = u ^ 2 - v ^ 2`. -/
theorem sum_diff_step_prod_eq_sq_sub_sq (u v : ℤ) :
    (u + v) * (u - v) = u ^ 2 - v ^ 2 := by ring

/-- Magnitude identity `(u + v).natAbs * (u - v).natAbs = (u ^ 2 - v ^ 2).natAbs`. -/
theorem natAbs_sum_diff_prod_eq (u v : ℤ) :
    (u + v).natAbs * (u - v).natAbs = (u ^ 2 - v ^ 2).natAbs := by
  rw [← Int.natAbs_mul, sum_diff_step_prod_eq_sq_sub_sq]

/-- Express `(u + v).natAbs * (u - v).natAbs` purely in terms of `u.natAbs` and `v.natAbs`. -/
theorem natAbs_sum_diff_prod_eq_natAbs_sq_diff (u v : ℤ) :
    (u + v).natAbs * (u - v).natAbs = ((u.natAbs : ℤ) ^ 2 - (v.natAbs : ℤ) ^ 2).natAbs := by
  rw [natAbs_sum_diff_prod_eq, Int.natAbs_sq, Int.natAbs_sq]

/-- Both step-pair products are strictly positive in any magic square of distinct positive squares. -/
theorem step_products_pos (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    0 < u.natAbs * v.natAbs ∧ 0 < (u + v).natAbs * (u - v).natAbs := by
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hS.2.1
  exact ⟨Nat.mul_pos (Int.natAbs_pos.mpr hu0) (Int.natAbs_pos.mpr hv0),
    Nat.mul_pos (Int.natAbs_pos.mpr huv0) (Int.natAbs_pos.mpr hsub0)⟩

/-- For distinct positive natural numbers `a ≠ b`, `|a ^ 4 - b ^ 4|` is never a perfect square. -/
theorem not_natAbs_fourth_diff_eq_sq {a b z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ((a : ℤ) ^ 4 - (b : ℤ) ^ 4).natAbs ≠ z ^ 2 := by
  intro hz
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hpow : a ^ 4 < b ^ 4 := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
    have hsub_int : (a : ℤ) ^ 4 - (b : ℤ) ^ 4 = -(((b ^ 4 - a ^ 4 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (le_of_lt hpow)]; push_cast; ring
    rw [hsub_int, Int.natAbs_neg, Int.natAbs_ofNat] at hz
    have hz0 : z ≠ 0 := by rintro rfl; omega
    exact not_fermat_diff_42_nat b a z hb0 ha0 hz0 hz
  · exact hab rfl
  · have hpow : b ^ 4 < a ^ 4 := Nat.pow_lt_pow_left hgt (by decide : 4 ≠ 0)
    have hsub_int : (a : ℤ) ^ 4 - (b : ℤ) ^ 4 = ((a ^ 4 - b ^ 4 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hpow)]; push_cast; rfl
    rw [hsub_int, Int.natAbs_ofNat] at hz
    have hz0 : z ≠ 0 := by rintro rfl; omega
    exact not_fermat_diff_42_nat a b z ha0 hb0 hz0 hz

/-- Core GCD-reduction lemma: for distinct positive natural numbers `A ≠ B`, `A * B` and
`|A ^ 2 - B ^ 2|` cannot both be perfect squares. -/
theorem no_pos_ne_mul_and_sq_diff_both_sq {A B w z : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) :
    ¬ (A * B = w ^ 2 ∧ ((A : ℤ) ^ 2 - (B : ℤ) ^ 2).natAbs = z ^ 2) := by
  rintro ⟨hw, hz⟩
  have hg0 : 0 < Nat.gcd A B := by
    rcases Nat.eq_zero_or_pos (Nat.gcd A B) with h0 | hpos
    · exact absurd (Nat.eq_zero_of_gcd_eq_zero_left h0) (Nat.ne_of_gt hA)
    · exact hpos
  obtain ⟨g, A', B', hg, hco, rfl, rfl⟩ := Nat.exists_coprime' hg0
  have hA' : 0 < A' := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  have hB' : 0 < B' := Nat.pos_of_ne_zero (by rintro rfl; simp at hB)
  have hne' : A' ≠ B' := fun heq => hne (by rw [heq])
  have hgw : g ∣ w := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hw]
    exact ⟨A' * B', by ring⟩
  obtain ⟨w', rfl⟩ := hgw
  have hg2 : 0 < g ^ 2 := Nat.pow_pos hg
  have hw' : A' * B' = w' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hg2
    calc
      g ^ 2 * (A' * B') = (A' * g) * (B' * g) := by ring
      _ = (g * w') ^ 2 := hw
      _ = g ^ 2 * w' ^ 2 := by ring
  have hu1 : IsUnit (GCDMonoid.gcd A' B') := by
    rw [gcd_eq_nat_gcd, hco.gcd_eq_one]; exact isUnit_one
  have hu2 : IsUnit (GCDMonoid.gcd B' A') := by
    rw [gcd_eq_nat_gcd, hco.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hu1 hw'
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hu2 (by rw [mul_comm, hw'])
  subst ha; subst hb
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hA')
  have hb_pos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hB')
  have hab_ne : a ≠ b := fun heq => hne' (by rw [heq])
  have hdiff_factor :
      (((a ^ 2 * g : ℕ) : ℤ) ^ 2 - ((b ^ 2 * g : ℕ) : ℤ) ^ 2) =
        ((g ^ 2 : ℕ) : ℤ) * ((a : ℤ) ^ 4 - (b : ℤ) ^ 4) := by push_cast; ring
  have hz_mul : g ^ 2 * ((a : ℤ) ^ 4 - (b : ℤ) ^ 4).natAbs = z ^ 2 := by
    rw [← hz, hdiff_factor, Int.natAbs_mul, Int.natAbs_ofNat]
  have hgz : g ∣ z := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hz_mul]
    exact ⟨((a : ℤ) ^ 4 - (b : ℤ) ^ 4).natAbs, rfl⟩
  obtain ⟨z', rfl⟩ := hgz
  have hz' : ((a : ℤ) ^ 4 - (b : ℤ) ^ 4).natAbs = z' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hg2
    calc
      g ^ 2 * ((a : ℤ) ^ 4 - (b : ℤ) ^ 4).natAbs = (g * z') ^ 2 := hz_mul
      _ = g ^ 2 * z' ^ 2 := by ring
  exact not_natAbs_fourth_diff_eq_sq ha_pos hb_pos hab_ne hz'

/-- Distinct-Lucas form: in any `lucasSquare C u v` with pairwise distinct entries,
`u.natAbs * v.natAbs` and `(u + v).natAbs * (u - v).natAbs` cannot both equal squares `w²` and `z²`. -/
theorem no_simultaneous_square_step_products_of_distinct (C u v : ℤ)
    (hd : AllDistinct (lucasSquare C u v)) (w z : ℕ) :
    ¬ (u.natAbs * v.natAbs = w ^ 2 ∧ (u + v).natAbs * (u - v).natAbs = z ^ 2) := by
  obtain ⟨hu0, hv0, huv, hunv, _, _, _, _⟩ := linear_step_exclusions_of_distinct C u v hd
  have hA : 0 < u.natAbs := Int.natAbs_pos.mpr hu0
  have hB : 0 < v.natAbs := Int.natAbs_pos.mpr hv0
  have hne : u.natAbs ≠ v.natAbs := by omega
  rw [natAbs_sum_diff_prod_eq_natAbs_sq_diff]
  exact no_pos_ne_mul_and_sq_diff_both_sq hA hB hne

/-- Explicit square-witness form of `no_simultaneous_square_step_products`. -/
theorem no_simultaneous_square_step_products_eq_sq (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) (w z : ℕ) :
    ¬ (u.natAbs * v.natAbs = w ^ 2 ∧ (u + v).natAbs * (u - v).natAbs = z ^ 2) :=
  no_simultaneous_square_step_products_of_distinct C u v hS.2.1 w z

/-- **No Simultaneous Square Step-Pair Products Theorem.**
In any `3×3` magic square of distinct positive squares `lucasSquare C u v`, the two step-pair
products `u.natAbs * v.natAbs` and `(u + v).natAbs * (u - v).natAbs` cannot both be perfect
squares (`IsSquare`). -/
theorem no_simultaneous_square_step_products (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ (IsSquare (u.natAbs * v.natAbs) ∧ IsSquare ((u + v).natAbs * (u - v).natAbs)) := by
  rintro ⟨⟨w, hw⟩, ⟨z, hz⟩⟩
  refine no_simultaneous_square_step_products_eq_sq C u v hS w z ⟨?_, ?_⟩
  · rw [hw, sq]
  · rw [hz, sq]

/-- General `Square3x3` form of `no_simultaneous_square_step_products`. -/
theorem no_simultaneous_square_step_products_of_magic (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v) :
    ¬ (IsSquare (u.natAbs * v.natAbs) ∧ IsSquare ((u + v).natAbs * (u - v).natAbs)) := by
  rw [hL] at hS
  exact no_simultaneous_square_step_products C u v hS

/-! ### Part 3: Rational Square Step-Ratio Obstructions -/

/-- Whenever `u = t * a ^ 2` and `v = t * b ^ 2` in `IsMagicSquareOfSquares (lucasSquare C u v)`,
`u.natAbs * v.natAbs` is a perfect square, so `(u + v).natAbs * (u - v).natAbs` cannot be a square. -/
theorem not_isSquare_sum_diff_prod_of_square_ratio (C u v t a b : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hu : u = t * a ^ 2) (hv : v = t * b ^ 2) :
    ¬ IsSquare ((u + v).natAbs * (u - v).natAbs) := by
  intro hsq
  have hw : IsSquare (u.natAbs * v.natAbs) := by
    refine ⟨(t * a * b).natAbs, ?_⟩
    have hmul : u * v = (t * a * b) ^ 2 := by rw [hu, hv]; ring
    rw [← Int.natAbs_mul, hmul, Int.natAbs_pow, sq]
  exact no_simultaneous_square_step_products C u v hS ⟨hw, hsq⟩

/-- Contrapositive: if `(u + v).natAbs * (u - v).natAbs` is a square, then `(u, v)` cannot have
scaled-square ratio `u = t * a ^ 2`, `v = t * b ^ 2` for any `t, a, b : ℤ`. -/
theorem no_square_ratio_of_sum_diff_prod_isSquare (C u v t a b : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hsq : IsSquare ((u + v).natAbs * (u - v).natAbs)) :
    ¬ (u = t * a ^ 2 ∧ v = t * b ^ 2) := by
  rintro ⟨hu, hv⟩
  exact not_isSquare_sum_diff_prod_of_square_ratio C u v t a b hS hu hv hsq

/-- In any `IsMagicSquareOfSquares (lucasSquare C u v)`, `(u, v)` cannot have the scaled-square
form `u = t * a ^ 2`, `v = t * b ^ 2` with `|a ^ 4 - b ^ 4| = z ^ 2`. -/
theorem no_scaled_square_steps_eq_sq (C u v t a b z : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hu : u = t * a ^ 2) (hv : v = t * b ^ 2) :
    |a ^ 4 - b ^ 4| ≠ z ^ 2 := by
  intro habz
  apply not_isSquare_sum_diff_prod_of_square_ratio C u v t a b hS hu hv
  have hz_abs : |(u + v) * (u - v)| = (t * z) ^ 2 := by
    have hpoly : (u + v) * (u - v) = t ^ 2 * (a ^ 4 - b ^ 4) := by rw [hu, hv]; ring
    rw [hpoly, abs_mul, abs_of_nonneg (sq_nonneg t), habz]
    ring
  refine ⟨(t * z).natAbs, ?_⟩
  rw [← Int.natAbs_mul, ← sq]
  have hcast : (((u + v) * (u - v)).natAbs : ℤ) = (((t * z).natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, hz_abs, Nat.cast_pow, Int.natAbs_sq]
  exact Int.ofNat.inj hcast

/-- **No Rational Square Step-Ratio Theorem.**
In any `3×3` magic square of distinct positive squares `lucasSquare C u v`, the steps `(u, v)`
cannot have rational square ratio `u = t * a ^ 2`, `v = t * b ^ 2` (`t ≠ 0`) with `|a ^ 4 - b ^ 4|`
an integer square (`IsSquareInt |a ^ 4 - b ^ 4|`). -/
theorem no_rational_square_step_ratio (C u v t a b : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (_ht : t ≠ 0) (hu : u = t * a ^ 2) (hv : v = t * b ^ 2) :
    ¬ IsSquareInt |a ^ 4 - b ^ 4| := by
  rintro ⟨z, hz⟩
  exact no_scaled_square_steps_eq_sq C u v t a b z hS hu hv hz

/-- `natAbs` formulation of `no_rational_square_step_ratio`: if `u = t * a ^ 2` and `v = t * b ^ 2`
in `IsMagicSquareOfSquares (lucasSquare C u v)`, then `(a ^ 4 - b ^ 4).natAbs` is not a square in `ℕ`. -/
theorem no_rational_square_step_ratio_natAbs (C u v t a b : ℤ) (z : ℕ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (_ht : t ≠ 0) (hu : u = t * a ^ 2) (hv : v = t * b ^ 2) :
    (a ^ 4 - b ^ 4).natAbs ≠ z ^ 2 := by
  intro hz
  apply no_scaled_square_steps_eq_sq C u v t a b (z : ℤ) hS hu hv
  rw [← Int.natCast_natAbs, hz]
  push_cast
  rfl

/-- Cross-multiplied rational square-ratio obstruction (`u / v = (a / b) ^ 2` over `ℚ`, cleared of
denominators to `b ^ 2 * u = a ^ 2 * v` without requiring `u / a ^ 2` to be an integer):
if `b ^ 2 * u = a ^ 2 * v` with `b ≠ 0`, then `|a ^ 4 - b ^ 4|` cannot be an integer square. -/
theorem no_cross_square_step_ratio (C u v a b : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hb : b ≠ 0) (hcross : b ^ 2 * u = a ^ 2 * v) :
    ¬ IsSquareInt |a ^ 4 - b ^ 4| := by
  rintro ⟨z, hz⟩
  have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hb2_pos : 0 < b.natAbs ^ 2 := Nat.pow_pos hb_pos
  have hb4_pos : 0 < (b.natAbs ^ 2) ^ 2 := Nat.pow_pos hb2_pos
  have hmul1_nat : b.natAbs ^ 2 * (u.natAbs * v.natAbs) = (a * v).natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs (show (b ^ 2 * u) * v = (a * v) ^ 2 by rw [hcross]; ring)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc] at h1
    exact h1
  have hbw : b.natAbs ∣ (a * v).natAbs := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hmul1_nat]
    exact ⟨u.natAbs * v.natAbs, rfl⟩
  obtain ⟨w, hw_eq⟩ := hbw
  have hw : u.natAbs * v.natAbs = w ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hb2_pos
    calc
      b.natAbs ^ 2 * (u.natAbs * v.natAbs) = (a * v).natAbs ^ 2 := hmul1_nat
      _ = (b.natAbs * w) ^ 2 := by rw [hw_eq]
      _ = b.natAbs ^ 2 * w ^ 2 := by ring
  have hmul2_abs : |(b ^ 2) ^ 2 * ((u + v) * (u - v))| = (v * z) ^ 2 := by
    have hmul2_int : (b ^ 2) ^ 2 * ((u + v) * (u - v)) = v ^ 2 * (a ^ 4 - b ^ 4) := by
      calc
        (b ^ 2) ^ 2 * ((u + v) * (u - v)) = (b ^ 2 * u) ^ 2 - b ^ 4 * v ^ 2 := by ring
        _ = (a ^ 2 * v) ^ 2 - b ^ 4 * v ^ 2 := by rw [hcross]
        _ = v ^ 2 * (a ^ 4 - b ^ 4) := by ring
    rw [hmul2_int, abs_mul, abs_of_nonneg (sq_nonneg v), hz]
    ring
  have hmul2_nat : (b.natAbs ^ 2) ^ 2 * ((u + v).natAbs * (u - v).natAbs) = (v * z).natAbs ^ 2 := by
    have hcast :
        ((((b.natAbs ^ 2) ^ 2 * ((u + v).natAbs * (u - v).natAbs) : ℕ)) : ℤ) =
          (((v * z).natAbs ^ 2 : ℕ) : ℤ) := by
      rw [← Int.natAbs_mul (u + v) (u - v), ← Int.natAbs_pow b 2,
        ← Int.natAbs_pow (b ^ 2) 2, ← Int.natAbs_mul, Int.natCast_natAbs,
        hmul2_abs, Nat.cast_pow, Int.natAbs_sq]
    exact Int.ofNat.inj hcast
  have hb2z : b.natAbs ^ 2 ∣ (v * z).natAbs := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hmul2_nat]
    exact ⟨(u + v).natAbs * (u - v).natAbs, rfl⟩
  obtain ⟨z₂, hz₂_eq⟩ := hb2z
  have hz₂ : (u + v).natAbs * (u - v).natAbs = z₂ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hb4_pos
    calc
      (b.natAbs ^ 2) ^ 2 * ((u + v).natAbs * (u - v).natAbs) = (v * z).natAbs ^ 2 := hmul2_nat
      _ = (b.natAbs ^ 2 * z₂) ^ 2 := by rw [hz₂_eq]
      _ = (b.natAbs ^ 2) ^ 2 * z₂ ^ 2 := by ring
  exact no_simultaneous_square_step_products_eq_sq C u v hS w z₂ ⟨hw, hz₂⟩

end MagicSquared.Descent.StepRatioObstructions
