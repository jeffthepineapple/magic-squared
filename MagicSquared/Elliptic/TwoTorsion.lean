import MagicSquared.Core.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two-Torsion Characterization on Congruent Number Elliptic Curves

On the congruent number elliptic curve `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X` (`d ≠ 0`) over `ℤ` and `ℚ`:
1. The cubic right-hand side factors as `X ^ 3 - d ^ 2 * X = X * (X - d) * (X + d)`, so
   `X ^ 3 - d ^ 2 * X = 0 ↔ X = 0 ∨ X = d ∨ X = -d`, and when `d ≠ 0` the three 2-torsion
   abscissas `0, d, -d` are pairwise distinct (`[0, d, -d].Nodup`).
2. Consequently, any point `(X, Y)` on `E_d` satisfies `Y = 0 ↔ X = 0 ∨ X = d ∨ X = -d`
   (and is non-2-torsion `Y ≠ 0` iff `X ≠ 0 ∧ X ≠ d ∧ X ≠ -d`).
3. When `X = c ^ 2` (`c > 0`) comes from a 3-term arithmetic progression of positive squares
   `(x ^ 2, c ^ 2, z ^ 2)` with `x ^ 2 = c ^ 2 - d > 0` and `z ^ 2 = c ^ 2 + d > 0` (`d ≠ 0`),
   the shared abscissa avoids all three 2-torsion points (`X ≠ 0`, `X ≠ d`, `X ≠ -d`) and
   has strictly positive cubic value `X ^ 3 - d ^ 2 * X = (c * x * z) ^ 2 > 0`.
-/

namespace MagicSquared.Elliptic.TwoTorsion

/-! ## Cubic Factorization and 2-Torsion Abscissas over `ℤ` -/

/-- Factorization of the congruent-curve cubic right-hand side over `ℤ`. -/
theorem cubic_rhs_factor_int (d X : ℤ) :
    X ^ 3 - d ^ 2 * X = X * (X - d) * (X + d) := by
  ring

/-- Over `ℤ`, the cubic `X ^ 3 - d ^ 2 * X` vanishes if and only if `X ∈ {0, d, -d}`. -/
theorem cubic_eq_zero_iff_int (d X : ℤ) :
    X ^ 3 - d ^ 2 * X = 0 ↔ X = 0 ∨ X = d ∨ X = -d := by
  rw [cubic_rhs_factor_int, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (by ring))
    · exact Or.inr (by ring)

/-- Over `ℤ`, `X ^ 3 - d ^ 2 * X ≠ 0` iff `X` avoids `0`, `d`, and `-d`. -/
theorem cubic_ne_zero_iff_int (d X : ℤ) :
    X ^ 3 - d ^ 2 * X ≠ 0 ↔ X ≠ 0 ∧ X ≠ d ∧ X ≠ -d := by
  rw [ne_eq, cubic_eq_zero_iff_int]
  tauto

/-- When `d ≠ 0` over `ℤ`, the three 2-torsion abscissas `0, d, -d` are pairwise distinct. -/
theorem two_torsion_abscissas_nodup_int {d : ℤ} (hd : d ≠ 0) :
    [(0 : ℤ), d, -d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨hd.symm, ?_⟩, ?_⟩ <;> (intro h; apply hd; linarith)

/-- Characterization of `[0, d, -d].Nodup` over `ℤ` by `d ≠ 0`. -/
theorem two_torsion_abscissas_nodup_iff_int (d : ℤ) :
    [(0 : ℤ), d, -d].Nodup ↔ d ≠ 0 := by
  constructor
  · intro h hd
    subst hd
    simp at h
  · exact two_torsion_abscissas_nodup_int

/-- For an integer point `(X, Y)` on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`,
`Y = 0` iff `X` is one of the 2-torsion abscissas `0, d, -d`. -/
theorem two_torsion_iff_int {d X Y : ℤ} (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    Y = 0 ↔ X = 0 ∨ X = d ∨ X = -d := by
  rw [← sq_eq_zero_iff (a := Y), hcurve, cubic_eq_zero_iff_int]

/-- For an integer point `(X, Y)` on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`,
`Y ≠ 0` iff `X ≠ 0 ∧ X ≠ d ∧ X ≠ -d`. -/
theorem non_two_torsion_iff_int {d X Y : ℤ} (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    Y ≠ 0 ↔ X ≠ 0 ∧ X ≠ d ∧ X ≠ -d := by
  rw [ne_eq, two_torsion_iff_int hcurve]
  tauto

/-! ## Cubic Factorization and 2-Torsion Abscissas over `ℚ` -/

/-- Factorization of the congruent-curve cubic right-hand side over `ℚ`. -/
theorem cubic_rhs_factor_rat (d X : ℚ) :
    X ^ 3 - d ^ 2 * X = X * (X - d) * (X + d) := by
  ring

/-- Over `ℚ`, the cubic `X ^ 3 - d ^ 2 * X` vanishes if and only if `X ∈ {0, d, -d}`. -/
theorem cubic_eq_zero_iff_rat (d X : ℚ) :
    X ^ 3 - d ^ 2 * X = 0 ↔ X = 0 ∨ X = d ∨ X = -d := by
  rw [cubic_rhs_factor_rat, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (by ring))
    · exact Or.inr (by ring)

/-- Over `ℚ`, `X ^ 3 - d ^ 2 * X ≠ 0` iff `X` avoids `0`, `d`, and `-d`. -/
theorem cubic_ne_zero_iff_rat (d X : ℚ) :
    X ^ 3 - d ^ 2 * X ≠ 0 ↔ X ≠ 0 ∧ X ≠ d ∧ X ≠ -d := by
  rw [ne_eq, cubic_eq_zero_iff_rat]
  tauto

/-- When `d ≠ 0` over `ℚ`, the three 2-torsion abscissas `0, d, -d` are pairwise distinct. -/
theorem two_torsion_abscissas_nodup_rat {d : ℚ} (hd : d ≠ 0) :
    [(0 : ℚ), d, -d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨hd.symm, ?_⟩, ?_⟩ <;> (intro h; apply hd; linarith)

/-- Characterization of `[0, d, -d].Nodup` over `ℚ` by `d ≠ 0`. -/
theorem two_torsion_abscissas_nodup_iff_rat (d : ℚ) :
    [(0 : ℚ), d, -d].Nodup ↔ d ≠ 0 := by
  constructor
  · intro h hd
    subst hd
    simp at h
  · exact two_torsion_abscissas_nodup_rat

/-- For a rational point `(X, Y)` on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`,
`Y = 0` iff `X` is one of the 2-torsion abscissas `0, d, -d`. -/
theorem two_torsion_iff_rat {d X Y : ℚ} (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    Y = 0 ↔ X = 0 ∨ X = d ∨ X = -d := by
  rw [← sq_eq_zero_iff (a := Y), hcurve, cubic_eq_zero_iff_rat]

/-- For a rational point `(X, Y)` on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`,
`Y ≠ 0` iff `X ≠ 0 ∧ X ≠ d ∧ X ≠ -d`. -/
theorem non_two_torsion_iff_rat {d X Y : ℚ} (hcurve : Y ^ 2 = X ^ 3 - d ^ 2 * X) :
    Y ≠ 0 ↔ X ≠ 0 ∧ X ≠ d ∧ X ≠ -d := by
  rw [ne_eq, two_torsion_iff_rat hcurve]
  tauto

/-! ## 3-AP of Positive Squares Avoids 2-Torsion and Gives Positive Cubic RHS -/

/-- Exact polynomial identity linking a 3-AP `(x ^ 2, c ^ 2, z ^ 2)` with `x ^ 2 = c ^ 2 - d`
and `z ^ 2 = c ^ 2 + d` to the congruent curve ordinate `Y = c * x * z` over `ℤ`. -/
theorem three_ap_cubic_eq_sq_int {x c z d : ℤ}
    (hx : x ^ 2 = c ^ 2 - d) (hz : z ^ 2 = c ^ 2 + d) :
    (c ^ 2) ^ 3 - d ^ 2 * (c ^ 2) = (c * x * z) ^ 2 := by
  calc
    (c ^ 2) ^ 3 - d ^ 2 * (c ^ 2) = c ^ 2 * (c ^ 2 - d) * (c ^ 2 + d) := by ring
    _ = c ^ 2 * x ^ 2 * z ^ 2 := by rw [← hx, ← hz]
    _ = (c * x * z) ^ 2 := by ring

/-- Over `ℤ`, whenever `X = c ^ 2` (`c > 0`) satisfies `c ^ 2 - d > 0` and `c ^ 2 + d > 0`,
we have `X ≠ 0`, `X ≠ d`, `X ≠ -d`, and `X ^ 3 - d ^ 2 * X > 0`. -/
theorem abscissa_avoids_two_torsion_of_bounds_int {c d X : ℤ}
    (hc : 0 < c) (hX : X = c ^ 2) (hminus : 0 < c ^ 2 - d) (hplus : 0 < c ^ 2 + d) :
    X ≠ 0 ∧ X ≠ d ∧ X ≠ -d ∧ 0 < X ^ 3 - d ^ 2 * X := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  subst hX
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [cubic_rhs_factor_int]
  exact mul_pos (mul_pos hc2 hminus) hplus

/-- Card 4B main theorem over `ℤ`: when `X = c ^ 2` (`c > 0`) comes from a 3-AP of positive
squares `(x ^ 2, c ^ 2, z ^ 2)` with `x ^ 2 = c ^ 2 - d > 0` and `z ^ 2 = c ^ 2 + d > 0`
(`d ≠ 0`), `X` avoids all three distinct 2-torsion abscissas (`X ≠ 0`, `X ≠ d`, `X ≠ -d`),
`X ^ 3 - d ^ 2 * X > 0`, and the three squares `(x ^ 2, c ^ 2, z ^ 2)` are pairwise distinct. -/
theorem three_ap_pos_squares_non_two_torsion_int {x c z d X : ℤ}
    (hc : 0 < c) (hd : d ≠ 0) (hX : X = c ^ 2)
    (hx : x ^ 2 = c ^ 2 - d) (hx_pos : 0 < c ^ 2 - d)
    (hz : z ^ 2 = c ^ 2 + d) (hz_pos : 0 < c ^ 2 + d) :
    X ≠ 0 ∧ X ≠ d ∧ X ≠ -d ∧ 0 < X ^ 3 - d ^ 2 * X ∧
      X ^ 3 - d ^ 2 * X = (c * x * z) ^ 2 ∧
      [x ^ 2, c ^ 2, z ^ 2].Nodup := by
  rcases abscissa_avoids_two_torsion_of_bounds_int hc hX hx_pos hz_pos with
    ⟨hne0, hned, hnenegd, hcub⟩
  refine ⟨hne0, hned, hnenegd, hcub, ?_, ?_⟩
  · rw [hX]
    exact three_ap_cubic_eq_sq_int hx hz
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro h; apply hd; linarith)

/-- Variant over `ℤ` taking positivity directly on `x ^ 2` and `z ^ 2` (`0 < x ^ 2`, `0 < z ^ 2`). -/
theorem three_ap_pos_sq_roots_non_two_torsion_int {x c z d X : ℤ}
    (hc : 0 < c) (hX : X = c ^ 2)
    (hx : x ^ 2 = c ^ 2 - d) (hx_pos : 0 < x ^ 2)
    (hz : z ^ 2 = c ^ 2 + d) (hz_pos : 0 < z ^ 2) :
    X ≠ 0 ∧ X ≠ d ∧ X ≠ -d ∧ 0 < X ^ 3 - d ^ 2 * X := by
  have hminus : 0 < c ^ 2 - d := by linarith
  have hplus : 0 < c ^ 2 + d := by linarith
  exact abscissa_avoids_two_torsion_of_bounds_int hc hX hminus hplus

/-- Formulation in terms of `IsPosSquare` from `MagicSquared.Core.Basic`: if `X`, `X - d`, and
`X + d` are positive integer squares, then `X` avoids `0, d, -d` and `X ^ 3 - d ^ 2 * X` is
itself a positive integer square (hence strictly positive). -/
theorem isPosSquare_three_ap_non_two_torsion {X d : ℤ}
    (hX : IsPosSquare X) (hminus : IsPosSquare (X - d)) (hplus : IsPosSquare (X + d)) :
    X ≠ 0 ∧ X ≠ d ∧ X ≠ -d ∧ 0 < X ^ 3 - d ^ 2 * X ∧ IsPosSquare (X ^ 3 - d ^ 2 * X) := by
  rw [isPosSquare_iff_exists_pos_root] at hX
  rcases hX with ⟨c, hc, rfl⟩
  rcases hminus with ⟨hminus_pos, x, hx_eq⟩
  rcases hplus with ⟨hplus_pos, z, hz_eq⟩
  rcases abscissa_avoids_two_torsion_of_bounds_int hc rfl hminus_pos hplus_pos with
    ⟨hne0, hned, hnenegd, hcub_pos⟩
  refine ⟨hne0, hned, hnenegd, hcub_pos, hcub_pos, c * x * z, ?_⟩
  exact three_ap_cubic_eq_sq_int hx_eq.symm hz_eq.symm

/-- Over `ℚ`, whenever `X = c ^ 2` (`c > 0`) comes from a 3-AP of positive rational squares
`(x ^ 2, c ^ 2, z ^ 2)` with `x ^ 2 = c ^ 2 - d > 0` and `z ^ 2 = c ^ 2 + d > 0` (`d ≠ 0`),
`X` avoids all three distinct 2-torsion abscissas (`X ≠ 0`, `X ≠ d`, `X ≠ -d`),
`X ^ 3 - d ^ 2 * X > 0`, and `[x ^ 2, c ^ 2, z ^ 2].Nodup`. -/
theorem three_ap_pos_squares_non_two_torsion_rat {x c z d X : ℚ}
    (hc : 0 < c) (hd : d ≠ 0) (hX : X = c ^ 2)
    (hx : x ^ 2 = c ^ 2 - d) (hx_pos : 0 < c ^ 2 - d)
    (hz : z ^ 2 = c ^ 2 + d) (hz_pos : 0 < c ^ 2 + d) :
    X ≠ 0 ∧ X ≠ d ∧ X ≠ -d ∧ 0 < X ^ 3 - d ^ 2 * X ∧
      X ^ 3 - d ^ 2 * X = (c * x * z) ^ 2 ∧
      [x ^ 2, c ^ 2, z ^ 2].Nodup := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hcub_pos : 0 < (c ^ 2) ^ 3 - d ^ 2 * (c ^ 2) := by
    rw [cubic_rhs_factor_rat]
    exact mul_pos (mul_pos hc2 hx_pos) hz_pos
  have hcub_sq : (c ^ 2) ^ 3 - d ^ 2 * (c ^ 2) = (c * x * z) ^ 2 := by
    calc
      (c ^ 2) ^ 3 - d ^ 2 * (c ^ 2) = c ^ 2 * (c ^ 2 - d) * (c ^ 2 + d) := by ring
      _ = c ^ 2 * x ^ 2 * z ^ 2 := by rw [← hx, ← hz]
      _ = (c * x * z) ^ 2 := by ring
  subst hX
  refine ⟨by linarith, by linarith, by linarith, hcub_pos, hcub_sq, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (intro h; apply hd; linarith)

/-- Over `ℚ`, bounds `0 < c`, `X = c ^ 2`, `0 < c ^ 2 - d`, `0 < c ^ 2 + d` immediately imply
`X ≠ 0`, `X ≠ d`, `X ≠ -d`, and `0 < X ^ 3 - d ^ 2 * X`. -/
theorem abscissa_avoids_two_torsion_of_bounds_rat {c d X : ℚ}
    (hc : 0 < c) (hX : X = c ^ 2) (hminus : 0 < c ^ 2 - d) (hplus : 0 < c ^ 2 + d) :
    X ≠ 0 ∧ X ≠ d ∧ X ≠ -d ∧ 0 < X ^ 3 - d ^ 2 * X := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  subst hX
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [cubic_rhs_factor_rat]
  exact mul_pos (mul_pos hc2 hminus) hplus

end MagicSquared.Elliptic.TwoTorsion
