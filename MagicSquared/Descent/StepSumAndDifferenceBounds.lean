import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.EntryBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Step Sum, Step Difference, and Quartic Step-Product Envelope Bounds

For a `3 × 3` magic square of distinct positive squares in normalized Lucas form
`lucasSquare C u v` (`0 < v < u`, with `u ≠ 2 * v` automatic from `AllDistinct`), this file
proves sharp universal polynomial envelope bounds on `u`, `v`, `u + v`, `u - v`, and their product:

1. **Linear & quadratic bounds**: `u + v < C`, `u + v ≤ C - 1`, `u < C - 1` (`u ≤ C - 2`),
   `3 ≤ u`, `4 ≤ u + v`, `5 ≤ C`, and `u ^ 2 + v ^ 2 < (u + v) ^ 2 ≤ (C - 1) ^ 2 < C ^ 2`.
2. **Quartic step-product bound (`four_mul_step_prod_lt_center_pow_four`)**:
   `4 * (u * v * (u + v) * (u - v)) < (u ^ 2 + v ^ 2) ^ 2 < (u + v) ^ 4 ≤ (C - 1) ^ 4 < C ^ 4`,
   plus unnormalized `4 * |u * v * (u + v) * (u - v)| < C ^ 4`.
3. **Divisor bounds**: whenever `D > 0` divides `u * v * (u + v) * (u - v)`,
   `4 * D < C ^ 4 = c ^ 8` (both normalized and unconditionally on any magic square of squares).
-/

namespace MagicSquared.Descent.StepSumAndDifferenceBounds

private theorem sq_lt_sq_of_nonneg_of_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 2 < b ^ 2 := by
  linarith [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring,
    mul_pos (show 0 < b - a by linarith) (show 0 < b + a by linarith)]

private theorem sq_le_sq_of_nonneg_of_le {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  linarith [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring,
    mul_nonneg (show 0 ≤ b - a by linarith) (show 0 ≤ b + a by linarith)]

private theorem pow_four_lt_pow_four_of_nonneg_of_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 4 < b ^ 4 := by
  have h2 := sq_lt_sq_of_nonneg_of_lt ha hab
  have h4 := sq_lt_sq_of_nonneg_of_lt (sq_nonneg a) h2
  linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring, show (b ^ 2) ^ 2 = b ^ 4 by ring]

private theorem pow_four_le_pow_four_of_nonneg_of_le {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 4 ≤ b ^ 4 := by
  have h2 := sq_le_sq_of_nonneg_of_le ha hab
  have h4 := sq_le_sq_of_nonneg_of_le (sq_nonneg a) h2
  linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring, show (b ^ 2) ^ 2 = b ^ 4 by ring]

private theorem int_le_of_dvd_pos {D P : ℤ} (hD : 0 < D) (hP : 0 < P) (hdvd : D ∣ P) :
    D ≤ P := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by
    by_contra hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD) (show k ≤ 0 by omega)]
  linarith [show D * k - D = D * (k - 1) by ring, mul_nonneg (le_of_lt hD) (show 0 ≤ k - 1 by linarith)]

private theorem abs_sq_eq (x : ℤ) : |x| ^ 2 = x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]; ring

private theorem int_le_abs_of_dvd_ne_zero {D P : ℤ}
    (hD : 0 < D) (hP : P ≠ 0) (hdvd : D ∣ P) : D ≤ |P| := by
  rcases lt_trichotomy P 0 with hneg | rfl | hpos
  · rcases hdvd with ⟨k, hk⟩
    rw [abs_of_neg hneg]
    exact int_le_of_dvd_pos hD (by linarith) ⟨-k, by linarith⟩
  · exact absurd rfl hP
  · rw [abs_of_pos hpos]; exact int_le_of_dvd_pos hD hpos hdvd

private theorem sq_ne_two_mul_sq_nat : ∀ b : ℕ, b ≠ 0 → ∀ a : ℕ, a ^ 2 ≠ 2 * b ^ 2
  | b, hb, a, h => by
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h0 | h1
    · set k := a / 2
      have ha2 : a = 2 * k := by omega
      rw [ha2] at h
      have hb_eq : b ^ 2 = 2 * k ^ 2 := by linarith
      have hk0 : k ≠ 0 := by
        intro hk; rw [hk] at hb_eq
        linarith [mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb), show b ^ 2 = b * b by ring]
      have hkb : k < b := by
        by_contra hge
        have hle : b ≤ k := by omega
        linarith [Nat.mul_le_mul hle hle,
          mul_pos (Nat.pos_of_ne_zero hk0) (Nat.pos_of_ne_zero hk0),
          show b ^ 2 = b * b by ring, show k ^ 2 = k * k by ring]
      exact sq_ne_two_mul_sq_nat k hk0 b hb_eq
    · have ha2 : a = 2 * (a / 2) + 1 := by omega
      rw [ha2] at h
      have hodd : (2 * (a / 2) + 1) ^ 2 = 4 * (a / 2) ^ 2 + 4 * (a / 2) + 1 := by ring
      omega
termination_by b => b

/-! ### Part 1: Algebraic Step Identities and Universal Quartic Polynomial Inequalities -/

/-- Fundamental Pythagorean identity `(2 * u * v) ^ 2 + (u ^ 2 - v ^ 2) ^ 2 = (u ^ 2 + v ^ 2) ^ 2`. -/
theorem two_mul_step_sq_add_sq_diff_sq (u v : ℤ) :
    (2 * u * v) ^ 2 + (u ^ 2 - v ^ 2) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by ring

/-- Factorization `u * v * (u + v) * (u - v) = u * v * (u ^ 2 - v ^ 2)`. -/
theorem step_prod_eq_mul_sq_diff (u v : ℤ) :
    u * v * (u + v) * (u - v) = u * v * (u ^ 2 - v ^ 2) := by ring

/-- Square-completion identity `(u ^ 2 + v ^ 2) ^ 2 - 4 * P = (2 * u * v - (u ^ 2 - v ^ 2)) ^ 2`. -/
theorem sum_sq_pow_two_sub_four_mul_step_prod (u v : ℤ) :
    (u ^ 2 + v ^ 2) ^ 2 - 4 * (u * v * (u + v) * (u - v)) =
      (2 * u * v - (u ^ 2 - v ^ 2)) ^ 2 := by ring

/-- Companion square-completion identity `(u ^ 2 + v ^ 2) ^ 2 + 4 * P = (2 * u * v + (u ^ 2 - v ^ 2)) ^ 2`. -/
theorem sum_sq_pow_two_add_four_mul_step_prod (u v : ℤ) :
    (u ^ 2 + v ^ 2) ^ 2 + 4 * (u * v * (u + v) * (u - v)) =
      (2 * u * v + (u ^ 2 - v ^ 2)) ^ 2 := by ring

/-- Universal inequality `4 * (u * v * (u + v) * (u - v)) ≤ (u ^ 2 + v ^ 2) ^ 2`. -/
theorem four_mul_step_prod_le_sum_sq_pow_two (u v : ℤ) :
    4 * (u * v * (u + v) * (u - v)) ≤ (u ^ 2 + v ^ 2) ^ 2 := by
  linarith [sum_sq_pow_two_sub_four_mul_step_prod u v, sq_nonneg (2 * u * v - (u ^ 2 - v ^ 2))]

/-- Universal magnitude inequality `4 * |u * v * (u + v) * (u - v)| ≤ (u ^ 2 + v ^ 2) ^ 2`. -/
theorem four_mul_abs_step_prod_le_sum_sq_pow_two (u v : ℤ) :
    4 * |u * v * (u + v) * (u - v)| ≤ (u ^ 2 + v ^ 2) ^ 2 := by
  have h1 := four_mul_step_prod_le_sum_sq_pow_two u v
  have h2 : -4 * (u * v * (u + v) * (u - v)) ≤ (u ^ 2 + v ^ 2) ^ 2 := by
    linarith [sum_sq_pow_two_add_four_mul_step_prod u v, sq_nonneg (2 * u * v + (u ^ 2 - v ^ 2))]
  rcases le_or_gt 0 (u * v * (u + v) * (u - v)) with hnn | hneg
  · linarith [abs_of_nonneg hnn]
  · linarith [abs_of_neg hneg]

/-- Strict inequality `4 * (u * v * (u + v) * (u - v)) < (u ^ 2 + v ^ 2) ^ 2` whenever `v ≠ 0`. -/
theorem four_mul_step_prod_lt_sum_sq_pow_two {u v : ℤ} (hv : v ≠ 0) :
    4 * (u * v * (u + v) * (u - v)) < (u ^ 2 + v ^ 2) ^ 2 := by
  have hid := sum_sq_pow_two_sub_four_mul_step_prod u v
  set d := 2 * u * v - (u ^ 2 - v ^ 2)
  have hne : d ≠ 0 := by
    intro heq
    have hsq_int : (u - v) ^ 2 = 2 * v ^ 2 := by
      linarith [show (u - v) ^ 2 - 2 * v ^ 2 = -d by ring]
    have hcast : (((u - v).natAbs ^ 2 : ℕ) : ℤ) = ((2 * v.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [abs_sq_eq, abs_sq_eq, hsq_int]
    exact sq_ne_two_mul_sq_nat v.natAbs (Int.natAbs_ne_zero.mpr hv) (u - v).natAbs
      (Int.ofNat.inj hcast)
  rcases lt_trichotomy d 0 with hlt | hzero | hgt
  · linarith [mul_pos_of_neg_of_neg hlt hlt, show d ^ 2 = d * d by ring]
  · exact absurd hzero hne
  · linarith [mul_pos hgt hgt, show d ^ 2 = d * d by ring]

/-! ### Part 2: Linear & Quadratic Step Sum and Difference Bounds on Normalized Lucas Squares -/

/-- In any Lucas magic square of squares `lucasSquare C u v`, `u + v < C`. -/
theorem step_sum_lt_center (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) : u + v < C :=
  lucas_u_add_v_lt_center C u v h.2.2

/-- Sharpened integer bound `u + v ≤ C - 1` from `1 ≤ C - u - v`. -/
theorem step_sum_le_center_sub_one (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) : u + v ≤ C - 1 := by
  have hlt := step_sum_lt_center C u v h
  omega

/-- On a normalized Lucas magic square of squares (`0 < v < u`), `u ≠ 2 * v` holds automatically
and forces `1 ≤ v`, `3 ≤ u`, `4 ≤ u + v`, and `5 ≤ C`. -/
theorem normalized_step_lower_bounds (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    u ≠ 2 * v ∧ 1 ≤ v ∧ 3 ≤ u ∧ 4 ≤ u + v ∧ 5 ≤ C := by
  have hu2v : u ≠ 2 * v := ((distinct_lucas_iff C u v).mp h.2.1).2.2.2.2.1
  have hle := step_sum_le_center_sub_one C u v h
  refine ⟨hu2v, ?_, ?_, ?_, ?_⟩ <;> omega

/-- On a normalized Lucas magic square of squares (`0 < v < u`), `u < C - 1`. -/
theorem u_lt_center_sub_one (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (_hvu : v < u) :
    u < C - 1 := by
  have hle := step_sum_le_center_sub_one C u v h
  omega

/-- Sharpened integer bound `u ≤ C - 2` on a normalized Lucas magic square of squares. -/
theorem u_le_center_sub_two (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (_hvu : v < u) :
    u ≤ C - 2 := by
  have hle := step_sum_le_center_sub_one C u v h
  omega

/-- Upper bounds `2 * v < C - 1` and `v < C - 3` on a normalized Lucas magic square of squares. -/
theorem v_bounds_of_normalized (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    2 * v < C - 1 ∧ v < C - 3 := by
  obtain ⟨hu2v, _, _, _, _⟩ := normalized_step_lower_bounds C u v h hv hvu
  have hle := step_sum_le_center_sub_one C u v h
  omega

/-- Complete ordering of all four positive steps `v, u - v, u, u + v` on a normalized Lucas square. -/
theorem normalized_four_steps_ordering (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    (0 < u - v ∧ u - v < u ∧ u < u + v ∧ u - v < C - 2) ∧
    ((u < 2 * v ∧ u - v < v ∧ v < u ∧ u < u + v) ∨
     (2 * v < u ∧ v < u - v ∧ u - v < u ∧ u < u + v)) := by
  have hu2v : u ≠ 2 * v := ((distinct_lucas_iff C u v).mp h.2.1).2.2.2.2.1
  have hle := step_sum_le_center_sub_one C u v h
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  by_cases hlt : u < 2 * v
  · exact Or.inl ⟨hlt, by omega, hvu, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩

/-- For any `0 < v < u`, `u ^ 2 + v ^ 2 < (u + v) ^ 2` since `2 * u * v > 0`. -/
theorem sq_add_sq_lt_step_sum_sq_of_pos {u v : ℤ} (hv : 0 < v) (hvu : v < u) :
    u ^ 2 + v ^ 2 < (u + v) ^ 2 := by
  linarith [mul_pos (lt_trans hv hvu) hv, show (u + v) ^ 2 - (u ^ 2 + v ^ 2) = 2 * (u * v) by ring]

/-- On a normalized Lucas magic square of squares (`0 < v < u`),
`u ^ 2 + v ^ 2 < (u + v) ^ 2 ≤ (C - 1) ^ 2 < C ^ 2`. -/
theorem normalized_quadratic_step_bounds (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    u ^ 2 + v ^ 2 < (u + v) ^ 2 ∧
    (u + v) ^ 2 ≤ (C - 1) ^ 2 ∧
    (u + v) ^ 2 < C ^ 2 ∧
    u ^ 2 + v ^ 2 < C ^ 2 := by
  have h1 := sq_add_sq_lt_step_sum_sq_of_pos hv hvu
  have hsum_pos : 0 ≤ u + v := by omega
  have h2 := sq_le_sq_of_nonneg_of_le hsum_pos (step_sum_le_center_sub_one C u v h)
  have h3 := sq_lt_sq_of_nonneg_of_lt hsum_pos (step_sum_lt_center C u v h)
  exact ⟨h1, h2, h3, lt_trans h1 h3⟩

/-- Direct corollary `u ^ 2 + v ^ 2 < (u + v) ^ 2 < C ^ 2` on normalized Lucas squares. -/
theorem sq_add_sq_lt_step_sum_sq_lt_center_sq (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    u ^ 2 + v ^ 2 < (u + v) ^ 2 ∧ (u + v) ^ 2 < C ^ 2 :=
  ⟨(normalized_quadratic_step_bounds C u v h hv hvu).1,
   (normalized_quadratic_step_bounds C u v h hv hvu).2.2.1⟩

/-- Combined bound `(u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) < 2 * C ^ 2`. -/
theorem step_sum_sq_add_step_diff_sq_lt_two_center_sq (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) ∧
    (u + v) ^ 2 + (u - v) ^ 2 < 2 * C ^ 2 := by
  obtain ⟨_, _, _, h4⟩ := normalized_quadratic_step_bounds C u v h hv hvu
  have hid : (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by ring
  exact ⟨hid, by linarith⟩

/-- Unnormalized quadratic step bound: `|u| + |v| ≤ C - 1` and `u ^ 2 + v ^ 2 < (|u| + |v|) ^ 2 < C ^ 2`. -/
theorem unnormalized_quadratic_step_bounds (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    |u| + |v| ≤ C - 1 ∧ u ^ 2 + v ^ 2 < (|u| + |v|) ^ 2 ∧
    (|u| + |v|) ^ 2 < C ^ 2 ∧ u ^ 2 + v ^ 2 < C ^ 2 := by
  obtain ⟨_, hdist, hpos⟩ := h
  obtain ⟨_, hu0, hv0, _, _⟩ := lucas_four_steps_distinct C u v hdist
  have h01 : 0 < C + u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h10 : 0 < C + u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h12 : 0 < C - u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h21 : 0 < C - u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have habs_le : |u| + |v| ≤ C - 1 := by
    rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv]; omega
    · rw [abs_of_nonneg hu, abs_of_neg hv]; omega
    · rw [abs_of_neg hu, abs_of_nonneg hv]; omega
    · rw [abs_of_neg hu, abs_of_neg hv]; omega
  have hmul_pos : 0 < |u| * |v| := mul_pos (abs_pos.mpr hu0) (abs_pos.mpr hv0)
  have h1 : u ^ 2 + v ^ 2 < (|u| + |v|) ^ 2 := by
    have hsq : u ^ 2 + v ^ 2 = |u| ^ 2 + |v| ^ 2 := by rw [abs_sq_eq, abs_sq_eq]
    linarith [show (|u| + |v|) ^ 2 - (|u| ^ 2 + |v| ^ 2) = 2 * (|u| * |v|) by ring]
  have h2 : (|u| + |v|) ^ 2 < C ^ 2 := sq_lt_sq_of_nonneg_of_lt (by positivity) (by omega)
  exact ⟨habs_le, h1, h2, lt_trans h1 h2⟩

/-! ### Part 3: Sharp Quartic Step-Product Envelope Bounds (`4 * u * v * (u + v) * (u - v) < C ^ 4`) -/

/-- Under `0 < v < u`, the four-step product `u * v * (u + v) * (u - v)` is strictly positive. -/
theorem normalized_step_prod_pos {u v : ℤ} (hv : 0 < v) (hvu : v < u) :
    0 < u * v * (u + v) * (u - v) :=
  mul_pos (mul_pos (mul_pos (lt_trans hv hvu) hv) (by linarith)) (by linarith)

/-- Full quartic chain `4 * P < (u ^ 2 + v ^ 2) ^ 2 < (u + v) ^ 4 ≤ (C - 1) ^ 4 < C ^ 4`. -/
theorem normalized_quartic_step_chain (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    4 * (u * v * (u + v) * (u - v)) < (u ^ 2 + v ^ 2) ^ 2 ∧
    (u ^ 2 + v ^ 2) ^ 2 < (u + v) ^ 4 ∧
    (u + v) ^ 4 ≤ (C - 1) ^ 4 ∧
    (C - 1) ^ 4 < C ^ 4 := by
  obtain ⟨hq1, _, _, _⟩ := normalized_quadratic_step_bounds C u v h hv hvu
  have hle := step_sum_le_center_sub_one C u v h
  have hstep2_raw := sq_lt_sq_of_nonneg_of_lt (add_nonneg (sq_nonneg u) (sq_nonneg v)) hq1
  refine ⟨four_mul_step_prod_lt_sum_sq_pow_two (ne_of_gt hv), ?_,
    pow_four_le_pow_four_of_nonneg_of_le (by omega) hle,
    pow_four_lt_pow_four_of_nonneg_of_lt (by omega) (by omega)⟩
  linarith [show ((u + v) ^ 2) ^ 2 = (u + v) ^ 4 by ring]

/-- **Quartic Step-Product Envelope Theorem (`four_mul_step_prod_lt_center_pow_four`).**
In any normalized `3 × 3` magic square of distinct positive squares `lucasSquare C u v`
(`0 < v < u`), `4 * (u * v * (u + v) * (u - v)) < C ^ 4`. -/
theorem four_mul_step_prod_lt_center_pow_four (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    4 * (u * v * (u + v) * (u - v)) < C ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := normalized_quartic_step_chain C u v h hv hvu
  linarith

/-- Sharpened `(C - 1) ^ 4` form of `four_mul_step_prod_lt_center_pow_four`. -/
theorem four_mul_step_prod_lt_center_sub_one_pow_four (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    4 * (u * v * (u + v) * (u - v)) < (C - 1) ^ 4 := by
  obtain ⟨h1, h2, h3, _⟩ := normalized_quartic_step_chain C u v h hv hvu
  linarith

/-- Center-root form (`C = (c : ℤ) ^ 2`): `4 * (u * v * (u + v) * (u - v)) < C ^ 4 = (c : ℤ) ^ 8`. -/
theorem four_mul_step_prod_lt_center_root_pow_eight (C u v : ℤ) (c : ℕ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hc : C = (c : ℤ) ^ 2) :
    4 * (u * v * (u + v) * (u - v)) < C ^ 4 ∧
    C ^ 4 = (c : ℤ) ^ 8 ∧
    4 * (u * v * (u + v) * (u - v)) < (c : ℤ) ^ 8 := by
  have hlt := four_mul_step_prod_lt_center_pow_four C u v h hv hvu
  have hpow : C ^ 4 = (c : ℤ) ^ 8 := by rw [hc]; ring
  exact ⟨hlt, hpow, by linarith⟩

/-- Unnormalized magnitude envelope: `4 * |u * v * (u + v) * (u - v)| < C ^ 4`. -/
theorem four_mul_abs_step_prod_lt_center_pow_four (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    4 * |u * v * (u + v) * (u - v)| < C ^ 4 := by
  obtain ⟨_, _, _, hq⟩ := unnormalized_quadratic_step_bounds C u v h
  have hle := four_mul_abs_step_prod_le_sum_sq_pow_two u v
  have hlt_sq := sq_lt_sq_of_nonneg_of_lt (add_nonneg (sq_nonneg u) (sq_nonneg v)) hq
  linarith [show (C ^ 2) ^ 2 = C ^ 4 by ring]

/-! ### Part 4: Step-Product Divisor Bounds (`D ∣ u * v * (u + v) * (u - v) ⇒ 4 * D < C ^ 4 = c ^ 8`) -/

/-- On a normalized Lucas magic square of squares (`0 < v < u`), every positive divisor `D > 0`
of `u * v * (u + v) * (u - v)` satisfies `4 * D < C ^ 4`. -/
theorem four_mul_dvd_step_prod_lt_center_pow_four (C u v D : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hD_pos : 0 < D) (hD_dvd : D ∣ u * v * (u + v) * (u - v)) :
    4 * D < C ^ 4 := by
  have hle := int_le_of_dvd_pos hD_pos (normalized_step_prod_pos hv hvu) hD_dvd
  have hlt := four_mul_step_prod_lt_center_pow_four C u v h hv hvu
  linarith

/-- Normalized `4 * D < C ^ 4 = (c : ℤ) ^ 8` bound for `C = (c : ℤ) ^ 2` (`c : ℕ`). -/
theorem four_mul_dvd_step_prod_lt_center_root_pow_eight (C u v D : ℤ) (c : ℕ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hc : C = (c : ℤ) ^ 2) (hD_pos : 0 < D) (hD_dvd : D ∣ u * v * (u + v) * (u - v)) :
    4 * D < C ^ 4 ∧ C ^ 4 = (c : ℤ) ^ 8 ∧ 4 * D < (c : ℤ) ^ 8 := by
  have hlt := four_mul_dvd_step_prod_lt_center_pow_four C u v D h hv hvu hD_pos hD_dvd
  have hpow : C ^ 4 = (c : ℤ) ^ 8 := by rw [hc]; ring
  exact ⟨hlt, hpow, by linarith⟩

/-- Integer center-root version (`C = c ^ 2` with `c : ℤ`): `4 * D < C ^ 4 = c ^ 8`. -/
theorem four_mul_dvd_step_prod_lt_int_root_pow_eight (C u v D c : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u)
    (hc : C = c ^ 2) (hD_pos : 0 < D) (hD_dvd : D ∣ u * v * (u + v) * (u - v)) :
    4 * D < C ^ 4 ∧ C ^ 4 = c ^ 8 ∧ 4 * D < c ^ 8 := by
  have hlt := four_mul_dvd_step_prod_lt_center_pow_four C u v D h hv hvu hD_pos hD_dvd
  have hpow : C ^ 4 = c ^ 8 := by rw [hc]; ring
  exact ⟨hlt, hpow, by linarith⟩

/-- Unconditional divisor envelope on any `3 × 3` magic square of squares `S = lucasSquare C u v`:
every positive divisor `D > 0` of `u * v * (u + v) * (u - v)` satisfies `4 * D < C ^ 4`. -/
theorem four_mul_dvd_step_prod_lt_center_pow_four_of_magic (S : Square3x3) (C u v D : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (hD_pos : 0 < D) (hD_dvd : D ∣ u * v * (u + v) * (u - v)) :
    4 * D < C ^ 4 := by
  rw [hL] at hS
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hS.2.1
  have hP_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) huv0) hsub0
  have hle := int_le_abs_of_dvd_ne_zero hD_pos hP_ne hD_dvd
  have hlt := four_mul_abs_step_prod_lt_center_pow_four C u v hS
  linarith

/-- Unconditional `4 * D < C ^ 4 = (c : ℤ) ^ 8` bound on any `IsMagicSquareOfSquares S`
with `S = lucasSquare C u v` and `S.a11 = (c : ℤ) ^ 2`. -/
theorem four_mul_dvd_step_prod_lt_center_root_pow_eight_of_magic
    (S : Square3x3) (C u v D : ℤ) (c : ℕ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (hc : S.a11 = (c : ℤ) ^ 2) (hD_pos : 0 < D)
    (hD_dvd : D ∣ u * v * (u + v) * (u - v)) :
    4 * D < C ^ 4 ∧ C ^ 4 = (c : ℤ) ^ 8 ∧ 4 * D < (c : ℤ) ^ 8 := by
  have hlt := four_mul_dvd_step_prod_lt_center_pow_four_of_magic S C u v D hS hL hD_pos hD_dvd
  have hC : C = (c : ℤ) ^ 2 := by
    have ha11 : S.a11 = C := by rw [hL]; rfl
    linarith
  have hpow : C ^ 4 = (c : ℤ) ^ 8 := by rw [hC]; ring
  exact ⟨hlt, hpow, by linarith⟩

/-- Natural-number divisor form: `(D : ℤ) ∣ u * v * (u + v) * (u - v)` (`0 < D`) implies `4 * D < c ^ 8`. -/
theorem four_mul_nat_dvd_step_prod_lt_center_root_pow_eight
    (S : Square3x3) (C u v : ℤ) (c D : ℕ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (hc : S.a11 = (c : ℤ) ^ 2) (hD_pos : 0 < D)
    (hD_dvd : (D : ℤ) ∣ u * v * (u + v) * (u - v)) :
    4 * D < c ^ 8 := by
  have hD_int : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
  obtain ⟨_, _, hlt⟩ :=
    four_mul_dvd_step_prod_lt_center_root_pow_eight_of_magic S C u v (D : ℤ) c hS hL hc hD_int hD_dvd
  exact_mod_cast hlt

end MagicSquared.Descent.StepSumAndDifferenceBounds
