import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring

/-!
# Determinant and Trace of 3×3 Squares

Defines the determinant `det3` and trace `trace3` of a `Square3x3`, computes them in closed
form on Lucas squares, and records their behavior under the `D₄` generators.

Key facts:
- `trace3 (lucasSquare C u v) = 3 * C`,
- `det3 (lucasSquare C u v) = 9 * C * (v ^ 2 - u ^ 2)`,
- `det3` is invariant under `transpose` and negated by `reflectH`, `reflectV`, and `rot90`.
-/

/-- Determinant of a 3×3 integer grid (cofactor expansion along the first row). -/
def det3 (S : Square3x3) : ℤ :=
  S.a00 * (S.a11 * S.a22 - S.a12 * S.a21)
    - S.a01 * (S.a10 * S.a22 - S.a12 * S.a20)
    + S.a02 * (S.a10 * S.a21 - S.a11 * S.a20)

/-- Trace of a 3×3 integer grid. -/
def trace3 (S : Square3x3) : ℤ := S.a00 + S.a11 + S.a22

/-- The trace of a Lucas square equals its magic sum `3 * C`. -/
theorem trace3_lucas (C u v : ℤ) : trace3 (lucasSquare C u v) = 3 * C := by
  simp only [trace3, lucasSquare]
  ring

/-- Closed form of the determinant of a Lucas square. -/
theorem det3_lucas (C u v : ℤ) :
    det3 (lucasSquare C u v) = 9 * C * (v ^ 2 - u ^ 2) := by
  simp only [det3, lucasSquare]
  ring

/-- Factored form: `det3 (lucasSquare C u v) = -9 * C * (u - v) * (u + v)`. -/
theorem det3_lucas_factored (C u v : ℤ) :
    det3 (lucasSquare C u v) = -9 * C * (u - v) * (u + v) := by
  rw [det3_lucas]
  ring

/-- The determinant is invariant under transpose. -/
theorem det3_transpose (S : Square3x3) : det3 (transpose S) = det3 S := by
  simp only [det3, transpose]
  ring

/-- Horizontal reflection (swapping columns 0 and 2) negates the determinant. -/
theorem det3_reflectH (S : Square3x3) : det3 (reflectH S) = -det3 S := by
  simp only [det3, reflectH]
  ring

/-- Vertical reflection (swapping rows 0 and 2) negates the determinant. -/
theorem det3_reflectV (S : Square3x3) : det3 (reflectV S) = -det3 S := by
  simp only [det3, reflectV]
  ring

/-- 90° rotation negates the determinant. -/
theorem det3_rot90 (S : Square3x3) : det3 (rot90 S) = -det3 S := by
  simp only [det3, rot90]
  ring

/-- 180° rotation preserves the determinant. -/
theorem det3_rot180 (S : Square3x3) : det3 (rot90 (rot90 S)) = det3 S := by
  rw [det3_rot90, det3_rot90, neg_neg]

/-- The trace is invariant under transpose. -/
theorem trace3_transpose (S : Square3x3) : trace3 (transpose S) = trace3 S := by
  simp only [trace3, transpose]

/-- The determinant of a Lucas square vanishes iff `C = 0` or `u = v` or `u = -v`. -/
theorem det3_lucas_eq_zero_iff (C u v : ℤ) :
    det3 (lucasSquare C u v) = 0 ↔ C = 0 ∨ u = v ∨ u = -v := by
  rw [det3_lucas_factored]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · norm_num at h3
        · exact Or.inl h3
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
  · rintro (h | h | h)
    · subst h; ring
    · subst h; ring
    · subst h; ring
