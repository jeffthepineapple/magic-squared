import MagicSquared.Core.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antipodal Pair Characterization of 3×3 Magic Squares

In any `3×3` grid `S : Square3x3`, the four non-central pairs of entries opposite each other across
the center cell `(1, 1)` are the **antipodal pairs**:
- `(a00, a22)` along the main diagonal,
- `(a01, a21)` along the middle column,
- `(a02, a20)` along the anti-diagonal,
- `(a10, a12)` along the middle row.

This file proves the 6-equation linear characterization of `IsMagicSum S (3 * S.a11)`
(`isMagicSum_iff_antipodal_and_row0_col0`): a `3×3` square has magic sum `3 * S.a11` if and only if
all four antipodal pairs sum to `2 * S.a11`, Row 0 sums to `3 * S.a11`, and Column 0 sums to
`3 * S.a11`. It also establishes the `Fin 3` central-inversion form (`S + rot180 S = 2 * S.a11`),
opposite-border reflection laws, `D₄` invariance of the antipodal system, and the parallelogram
identity relating edge antipodal spans to corner antipodal spans.
-/

namespace MagicSquared.Geometry.AntipodalPairs

/-- All four antipodal pairs of entries across the center of `S` sum to `2 * S.a11`. -/
def HasAntipodalSums (S : Square3x3) : Prop :=
  S.a00 + S.a22 = 2 * S.a11 ∧
  S.a01 + S.a21 = 2 * S.a11 ∧
  S.a02 + S.a20 = 2 * S.a11 ∧
  S.a10 + S.a12 = 2 * S.a11

/-- **Antipodal & Border Characterization**: `IsMagicSum S (3 * S.a11)` holds if and only if all
four antipodal pairs sum to `2 * S.a11`, Row 0 sums to `3 * S.a11`, and Column 0 sums to
`3 * S.a11`. -/
theorem isMagicSum_iff_antipodal_and_row0_col0 (S : Square3x3) :
    IsMagicSum S (3 * S.a11) ↔
      S.a00 + S.a22 = 2 * S.a11 ∧
      S.a01 + S.a21 = 2 * S.a11 ∧
      S.a02 + S.a20 = 2 * S.a11 ∧
      S.a10 + S.a12 = 2 * S.a11 ∧
      S.a00 + S.a01 + S.a02 = 3 * S.a11 ∧
      S.a00 + S.a10 + S.a20 = 3 * S.a11 := by
  constructor
  · rintro ⟨hr0, hr1, _hr2, hc0, hc1, _hc2, hd0, hd1⟩
    refine ⟨?_, ?_, ?_, ?_, hr0, hc0⟩ <;> linarith
  · rintro ⟨hap00, hap01, hap02, hap10, hr0, hc0⟩
    refine ⟨hr0, ?_, ?_, hc0, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Bundled form of `isMagicSum_iff_antipodal_and_row0_col0` using `HasAntipodalSums`. -/
theorem isMagicSum_iff_hasAntipodalSums_and_row0_col0 (S : Square3x3) :
    IsMagicSum S (3 * S.a11) ↔
      HasAntipodalSums S ∧
      S.a00 + S.a01 + S.a02 = 3 * S.a11 ∧
      S.a00 + S.a10 + S.a20 = 3 * S.a11 := by
  rw [isMagicSum_iff_antipodal_and_row0_col0, HasAntipodalSums]
  tauto

/-- Existential magic-sum characterization: `S` is magic for some `M` if and only if the four
antipodal-pair equations together with the Row 0 and Column 0 equations hold. -/
theorem exists_isMagicSum_iff_antipodal_and_row0_col0 (S : Square3x3) :
    (∃ M : ℤ, IsMagicSum S M) ↔
      S.a00 + S.a22 = 2 * S.a11 ∧
      S.a01 + S.a21 = 2 * S.a11 ∧
      S.a02 + S.a20 = 2 * S.a11 ∧
      S.a10 + S.a12 = 2 * S.a11 ∧
      S.a00 + S.a01 + S.a02 = 3 * S.a11 ∧
      S.a00 + S.a10 + S.a20 = 3 * S.a11 := by
  constructor
  · rintro ⟨M, hM⟩
    have hMc : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
    rw [hMc] at hM
    exact (isMagicSum_iff_antipodal_and_row0_col0 S).mp hM
  · intro h
    exact ⟨3 * S.a11, (isMagicSum_iff_antipodal_and_row0_col0 S).mpr h⟩

/-- `HasAntipodalSums S` is equivalent to the four central lines (Row 1, Column 1, Main Diagonal,
and Anti-Diagonal) each summing to `3 * S.a11`. -/
theorem hasAntipodalSums_iff_four_center_lines (S : Square3x3) :
    HasAntipodalSums S ↔
      S.a10 + S.a11 + S.a12 = 3 * S.a11 ∧
      S.a01 + S.a11 + S.a21 = 3 * S.a11 ∧
      S.a00 + S.a11 + S.a22 = 3 * S.a11 ∧
      S.a02 + S.a11 + S.a20 = 3 * S.a11 := by
  unfold HasAntipodalSums
  constructor
  · rintro ⟨h00, h01, h02, h10⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hr1, hc1, hd0, hd1⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Entrywise characterization of `HasAntipodalSums` via 180° rotation (`S.rot90.rot90`). -/
theorem hasAntipodalSums_iff_entry_add_rot180 (S : Square3x3) :
    HasAntipodalSums S ↔
      ∀ i j : Fin 3, S.entry i j + (S.rot90.rot90).entry i j = 2 * S.a11 := by
  unfold HasAntipodalSums
  constructor
  · rintro ⟨h00, h01, h02, h10⟩ ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
    | 0, _, 1, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
    | 0, _, 2, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
    | 1, _, 0, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
    | 1, _, 1, _ => dsimp [Square3x3.entry, Square3x3.rot90]; ring
    | 1, _, 2, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
    | 2, _, 0, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
    | 2, _, 1, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
    | 2, _, 2, _ => dsimp [Square3x3.entry, Square3x3.rot90]; linarith
  · intro h
    have e00 := h 0 0
    have e01 := h 0 1
    have e02 := h 0 2
    have e10 := h 1 0
    dsimp [Square3x3.entry, Square3x3.rot90] at e00 e01 e02 e10
    exact ⟨e00, e01, e02, e10⟩

/-- Entrywise characterization of `HasAntipodalSums` via coordinate inversion `(2 - i, 2 - j)`. -/
theorem hasAntipodalSums_iff_entry_antipodal (S : Square3x3) :
    HasAntipodalSums S ↔
      ∀ i j : Fin 3, S.entry i j + S.entry ⟨2 - i.1, by omega⟩ ⟨2 - j.1, by omega⟩ = 2 * S.a11 := by
  rw [hasAntipodalSums_iff_entry_add_rot180]
  constructor <;> intro h ⟨i, hi⟩ ⟨j, hj⟩ <;>
    (have hij := h ⟨i, hi⟩ ⟨j, hj⟩;
     match i, hi, j, hj with
     | 0, _, 0, _ => exact hij
     | 0, _, 1, _ => exact hij
     | 0, _, 2, _ => exact hij
     | 1, _, 0, _ => exact hij
     | 1, _, 1, _ => exact hij
     | 1, _, 2, _ => exact hij
     | 2, _, 0, _ => exact hij
     | 2, _, 1, _ => exact hij
     | 2, _, 2, _ => exact hij)

/-- Antipodal balance alone forces the sum of all 9 entries to equal `9 * S.a11`. -/
theorem total_sum_of_hasAntipodalSums {S : Square3x3} (h : HasAntipodalSums S) :
    S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22 = 9 * S.a11 := by
  rcases h with ⟨h00, h01, h02, h10⟩
  linarith

/-- Under `HasAntipodalSums`, Row 0 and Row 2 have complementary sums adding to `6 * S.a11`. -/
theorem row0_add_row2_of_hasAntipodalSums {S : Square3x3} (h : HasAntipodalSums S) :
    (S.a00 + S.a01 + S.a02) + (S.a20 + S.a21 + S.a22) = 6 * S.a11 := by
  rcases h with ⟨h00, h01, h02, _h10⟩
  linarith

/-- Under `HasAntipodalSums`, Column 0 and Column 2 have complementary sums adding to `6 * S.a11`. -/
theorem col0_add_col2_of_hasAntipodalSums {S : Square3x3} (h : HasAntipodalSums S) :
    (S.a00 + S.a10 + S.a20) + (S.a02 + S.a12 + S.a22) = 6 * S.a11 := by
  rcases h with ⟨h00, _h01, h02, h10⟩
  linarith

/-- Under `HasAntipodalSums`, Row 0 sums to `3 * S.a11` iff Row 2 sums to `3 * S.a11`. -/
theorem row0_eq_three_center_iff_row2 {S : Square3x3} (h : HasAntipodalSums S) :
    S.a00 + S.a01 + S.a02 = 3 * S.a11 ↔ S.a20 + S.a21 + S.a22 = 3 * S.a11 := by
  have hsum := row0_add_row2_of_hasAntipodalSums h
  constructor <;> intro hr <;> linarith

/-- Under `HasAntipodalSums`, Column 0 sums to `3 * S.a11` iff Column 2 sums to `3 * S.a11`. -/
theorem col0_eq_three_center_iff_col2 {S : Square3x3} (h : HasAntipodalSums S) :
    S.a00 + S.a10 + S.a20 = 3 * S.a11 ↔ S.a02 + S.a12 + S.a22 = 3 * S.a11 := by
  have hsum := col0_add_col2_of_hasAntipodalSums h
  constructor <;> intro hc <;> linarith

/-- Horizontal reflection preserves `HasAntipodalSums`. -/
theorem hasAntipodalSums_reflectH_iff (S : Square3x3) :
    HasAntipodalSums S.reflectH ↔ HasAntipodalSums S := by
  unfold HasAntipodalSums Square3x3.reflectH
  dsimp only
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Matrix transpose preserves `HasAntipodalSums`. -/
theorem hasAntipodalSums_transpose_iff (S : Square3x3) :
    HasAntipodalSums S.transpose ↔ HasAntipodalSums S := by
  unfold HasAntipodalSums Square3x3.transpose
  dsimp only
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- 90° clockwise rotation preserves `HasAntipodalSums`. -/
theorem hasAntipodalSums_rot90_iff (S : Square3x3) :
    HasAntipodalSums S.rot90 ↔ HasAntipodalSums S := by
  rw [Square3x3.rot90_eq_reflectH_transpose, hasAntipodalSums_reflectH_iff,
    hasAntipodalSums_transpose_iff]

/-- Vertical reflection preserves `HasAntipodalSums`. -/
theorem hasAntipodalSums_reflectV_iff (S : Square3x3) :
    HasAntipodalSums S.reflectV ↔ HasAntipodalSums S := by
  rw [Square3x3.reflectV_eq_rot90_rot90_reflectH, hasAntipodalSums_rot90_iff,
    hasAntipodalSums_rot90_iff, hasAntipodalSums_reflectH_iff]

/-- Linear coupling of antipodal differences in any magic square: the vertical and horizontal edge
spans are the sum and difference of the two diagonal corner spans. -/
theorem antipodal_span_sum_and_diff {S : Square3x3} {M : ℤ} (h : IsMagicSum S M) :
    S.a01 - S.a21 = (S.a22 - S.a00) + (S.a20 - S.a02) ∧
    S.a10 - S.a12 = (S.a22 - S.a00) - (S.a20 - S.a02) := by
  have hM : M = 3 * S.a11 := magic_sum_eq_three_center S M h
  rw [hM] at h
  have hap := (isMagicSum_iff_antipodal_and_row0_col0 S).mp h
  rcases hap with ⟨hap00, hap01, hap02, hap10, hr0, hc0⟩
  exact ⟨by linarith, by linarith⟩

/-- **Antipodal Parallelogram Identity**: in any `3×3` magic square, the sum of squares of the two
edge antipodal differences equals twice the sum of squares of the two corner antipodal differences. -/
theorem antipodal_span_parallelogram {S : Square3x3} {M : ℤ} (h : IsMagicSum S M) :
    (S.a01 - S.a21) ^ 2 + (S.a10 - S.a12) ^ 2 =
      2 * ((S.a22 - S.a00) ^ 2 + (S.a20 - S.a02) ^ 2) := by
  rcases antipodal_span_sum_and_diff h with ⟨hsum, hdiff⟩
  rw [hsum, hdiff]
  ring

end MagicSquared.Geometry.AntipodalPairs
