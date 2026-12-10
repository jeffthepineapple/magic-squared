import MagicSquared.Core.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear dependence of the 8 magic lines

The 3 row sums and the 3 column sums of a `Square3x3` both add up to the total of all 9
entries, so they satisfy one linear relation. Consequently:

* `third_col_forced_of_rows_and_two_cols`: 3 rows + 2 columns summing to `M` force the
  third column to sum to `M`.
* `third_row_forced_of_cols_and_two_rows`: the transposed statement.
* `seven_of_eight_lines_omits_diagonal`: if at least 7 of the 8 line sums equal `M` but the
  square is not magic, then every row and column sums to `M` and exactly one diagonal fails.
-/

namespace Square3x3

/-- The 8 line sums of `S`: rows 0–2, columns 0–2, main diagonal, anti-diagonal. -/
def lineSums (S : Square3x3) : List ℤ :=
  [S.a00 + S.a01 + S.a02, S.a10 + S.a11 + S.a12, S.a20 + S.a21 + S.a22,
   S.a00 + S.a10 + S.a20, S.a01 + S.a11 + S.a21, S.a02 + S.a12 + S.a22,
   S.a00 + S.a11 + S.a22, S.a02 + S.a11 + S.a20]

end Square3x3

open Square3x3

/-- Sum of the three row sums equals sum of the three column sums. -/
theorem rows_sum_eq_cols_sum (S : Square3x3) :
    (S.a00 + S.a01 + S.a02) + (S.a10 + S.a11 + S.a12) + (S.a20 + S.a21 + S.a22) =
    (S.a00 + S.a10 + S.a20) + (S.a01 + S.a11 + S.a21) + (S.a02 + S.a12 + S.a22) := by
  ring

/-- If all 3 rows and columns 0 and 1 sum to `M`, then column 2 sums to `M`. -/
theorem third_col_forced_of_rows_and_two_cols (S : Square3x3) (M : ℤ)
    (hr0 : S.a00 + S.a01 + S.a02 = M) (hr1 : S.a10 + S.a11 + S.a12 = M)
    (hr2 : S.a20 + S.a21 + S.a22 = M)
    (hc0 : S.a00 + S.a10 + S.a20 = M) (hc1 : S.a01 + S.a11 + S.a21 = M) :
    S.a02 + S.a12 + S.a22 = M := by
  linarith

/-- If all 3 columns and rows 0 and 1 sum to `M`, then row 2 sums to `M`. -/
theorem third_row_forced_of_cols_and_two_rows (S : Square3x3) (M : ℤ)
    (hc0 : S.a00 + S.a10 + S.a20 = M) (hc1 : S.a01 + S.a11 + S.a21 = M)
    (hc2 : S.a02 + S.a12 + S.a22 = M)
    (hr0 : S.a00 + S.a01 + S.a02 = M) (hr1 : S.a10 + S.a11 + S.a12 = M) :
    S.a20 + S.a21 + S.a22 = M := by
  linarith

/-- Boolean counting core: if at least 7 of 8 booleans are `true` but not all are, then exactly
one of them is `false`. -/
theorem seven_of_eight_bools (b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h : 7 ≤ [b1, b2, b3, b4, b5, b6, b7, b8].countP id)
    (hn : ¬ (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
      b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true)) :
    (b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
      b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) ∨
    (b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧
      b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧
      b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = false ∧
      b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
      b5 = false ∧ b6 = true ∧ b7 = true ∧ b8 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
      b5 = true ∧ b6 = false ∧ b7 = true ∧ b8 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
      b5 = true ∧ b6 = true ∧ b7 = false ∧ b8 = true) ∨
    (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
      b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = false) := by
  revert h hn
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> intro h hn <;>
    simp_all [List.countP_cons]

/-- If at least 7 of the 8 line sums equal `M` but `S` is not magic with sum `M`, then all
rows and columns sum to `M` and exactly one of the two diagonals differs from `M`. -/
theorem seven_of_eight_lines_omits_diagonal (S : Square3x3) (M : ℤ)
    (h7 : 7 ≤ S.lineSums.countP (fun x => x = M)) (hne : ¬ IsMagicSum S M) :
    (S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧ S.a20 + S.a21 + S.a22 = M) ∧
    (S.a00 + S.a10 + S.a20 = M ∧ S.a01 + S.a11 + S.a21 = M ∧ S.a02 + S.a12 + S.a22 = M) ∧
    ((S.a00 + S.a11 + S.a22 = M ∧ S.a02 + S.a11 + S.a20 ≠ M) ∨
     (S.a00 + S.a11 + S.a22 ≠ M ∧ S.a02 + S.a11 + S.a20 = M)) := by
  unfold IsMagicSum at hne
  have hc : 7 ≤ [decide (S.a00 + S.a01 + S.a02 = M), decide (S.a10 + S.a11 + S.a12 = M),
      decide (S.a20 + S.a21 + S.a22 = M), decide (S.a00 + S.a10 + S.a20 = M),
      decide (S.a01 + S.a11 + S.a21 = M), decide (S.a02 + S.a12 + S.a22 = M),
      decide (S.a00 + S.a11 + S.a22 = M), decide (S.a02 + S.a11 + S.a20 = M)].countP id := by
    simpa [lineSums, List.countP_cons] using h7
  have hn : ¬ (decide (S.a00 + S.a01 + S.a02 = M) = true ∧
      decide (S.a10 + S.a11 + S.a12 = M) = true ∧ decide (S.a20 + S.a21 + S.a22 = M) = true ∧
      decide (S.a00 + S.a10 + S.a20 = M) = true ∧ decide (S.a01 + S.a11 + S.a21 = M) = true ∧
      decide (S.a02 + S.a12 + S.a22 = M) = true ∧ decide (S.a00 + S.a11 + S.a22 = M) = true ∧
      decide (S.a02 + S.a11 + S.a20 = M) = true) := by
    simpa only [decide_eq_true_iff] using hne
  rcases seven_of_eight_bools _ _ _ _ _ _ _ _ hc hn with
    h | h | h | h | h | h | h | h <;>
  simp only [decide_eq_true_iff, decide_eq_false_iff_not] at h <;>
  obtain ⟨h1, h2, h3, h4, h5, h6, h7', h8⟩ := h
  · exact absurd (by linarith) h1
  · exact absurd (by linarith) h2
  · exact absurd (by linarith) h3
  · exact absurd (by linarith) h4
  · exact absurd (by linarith) h5
  · exact absurd (by linarith) h6
  · exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, Or.inr ⟨h7', h8⟩⟩
  · exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, Or.inl ⟨h7', h8⟩⟩
