import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.NormNum

/-!
# Bremner's 7-of-9 Magic Square of Squares Witness

This file formalizes Andrew Bremner's (1999) `3×3` magic square of nine distinct positive integers
containing seven perfect squares and two non-squares:

```
  42025 (205²)   360721         139129 (373²)
  277729 (527²)  180625 (425²)  83521  (289²)
  222121         529    (23²)   319225 (565²)
```

With center `C = 180625 = 425²` and Lucas step parameters `u = 138600`, `v = 41496`:
- All 3 rows, 3 columns, and 2 main diagonals sum to `M = 541875 = 3 * 425²` (`IsMagicSum`),
- All 9 entries are pairwise distinct (`AllDistinct`) and strictly positive (`0 < x`),
- Exactly 7 entries (`a00, a02, a10, a11, a12, a21, a22`) satisfy `IsPosSquare`,
- The remaining 2 entries (`a01 = 360721` with `600² < 360721 < 601²`, and `a20 = 222121` with
  `471² < 222121 < 472²`) satisfy `¬ IsSquareInt`.

This establishes sharpness of the 9-square requirement in `IsMagicSquareOfSquares` up to at least
7 of 9 entries.
-/

namespace MagicSquared.Literature.BremnerSevenSquares

/-- Bremner's 3×3 magic square of nine distinct positive integers with seven perfect squares
(`205²`, `373²`, `527²`, `425²`, `289²`, `23²`, `565²`) and two non-squares (`360721`, `222121`),
having magic sum `541875`. -/
def bremnerSevenSquares : Square3x3 where
  a00 := 42025
  a01 := 360721
  a02 := 139129
  a10 := 277729
  a11 := 180625
  a12 := 83521
  a20 := 222121
  a21 := 529
  a22 := 319225

/-- `bremnerSevenSquares` is the Lucas magic square with center `C = 180625 = 425²` and steps
`u = 138600`, `v = 41496`. -/
theorem bremnerSevenSquares_eq_lucas :
    bremnerSevenSquares = lucasSquare 180625 138600 41496 := rfl

/-- All 3 rows, 3 columns, and 2 main diagonals of `bremnerSevenSquares` sum to `541875`. -/
theorem bremnerSevenSquares_isMagicSum :
    IsMagicSum bremnerSevenSquares 541875 := by
  unfold IsMagicSum bremnerSevenSquares
  norm_num

/-- All 9 entries of `bremnerSevenSquares` are pairwise distinct. -/
theorem bremnerSevenSquares_allDistinct :
    AllDistinct bremnerSevenSquares := by
  unfold AllDistinct Square3x3.toList bremnerSevenSquares
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]
  norm_num

/-- Explicit positivity of all 9 entries of `bremnerSevenSquares`. -/
theorem bremnerSevenSquares_allEntriesPos :
    0 < bremnerSevenSquares.a00 ∧ 0 < bremnerSevenSquares.a01 ∧ 0 < bremnerSevenSquares.a02 ∧
    0 < bremnerSevenSquares.a10 ∧ 0 < bremnerSevenSquares.a11 ∧ 0 < bremnerSevenSquares.a12 ∧
    0 < bremnerSevenSquares.a20 ∧ 0 < bremnerSevenSquares.a21 ∧ 0 < bremnerSevenSquares.a22 := by
  unfold bremnerSevenSquares
  norm_num

/-- Every entry in `bremnerSevenSquares.toList` is strictly positive. -/
theorem bremnerSevenSquares_entries_pos :
    ∀ x ∈ bremnerSevenSquares.toList, 0 < x := by
  unfold Square3x3.toList bremnerSevenSquares
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Explicit integer square factorizations of the 7 square entries of `bremnerSevenSquares`. -/
theorem bremnerSevenSquares_roots :
    bremnerSevenSquares.a00 = 205 ^ 2 ∧
    bremnerSevenSquares.a02 = 373 ^ 2 ∧
    bremnerSevenSquares.a10 = 527 ^ 2 ∧
    bremnerSevenSquares.a11 = 425 ^ 2 ∧
    bremnerSevenSquares.a12 = 289 ^ 2 ∧
    bremnerSevenSquares.a21 = 23 ^ 2 ∧
    bremnerSevenSquares.a22 = 565 ^ 2 := by
  unfold bremnerSevenSquares
  norm_num

theorem bremnerSevenSquares_a00_isPosSquare : IsPosSquare bremnerSevenSquares.a00 :=
  ⟨by unfold bremnerSevenSquares; norm_num, 205, by unfold bremnerSevenSquares; norm_num⟩

theorem bremnerSevenSquares_a02_isPosSquare : IsPosSquare bremnerSevenSquares.a02 :=
  ⟨by unfold bremnerSevenSquares; norm_num, 373, by unfold bremnerSevenSquares; norm_num⟩

theorem bremnerSevenSquares_a10_isPosSquare : IsPosSquare bremnerSevenSquares.a10 :=
  ⟨by unfold bremnerSevenSquares; norm_num, 527, by unfold bremnerSevenSquares; norm_num⟩

theorem bremnerSevenSquares_a11_isPosSquare : IsPosSquare bremnerSevenSquares.a11 :=
  ⟨by unfold bremnerSevenSquares; norm_num, 425, by unfold bremnerSevenSquares; norm_num⟩

theorem bremnerSevenSquares_a12_isPosSquare : IsPosSquare bremnerSevenSquares.a12 :=
  ⟨by unfold bremnerSevenSquares; norm_num, 289, by unfold bremnerSevenSquares; norm_num⟩

theorem bremnerSevenSquares_a21_isPosSquare : IsPosSquare bremnerSevenSquares.a21 :=
  ⟨by unfold bremnerSevenSquares; norm_num, 23, by unfold bremnerSevenSquares; norm_num⟩

theorem bremnerSevenSquares_a22_isPosSquare : IsPosSquare bremnerSevenSquares.a22 :=
  ⟨by unfold bremnerSevenSquares; norm_num, 565, by unfold bremnerSevenSquares; norm_num⟩

/-- All 7 designated entries (`a00, a02, a10, a11, a12, a21, a22`) of `bremnerSevenSquares`
satisfy `IsPosSquare`. -/
theorem bremnerSevenSquares_seven_posSquares :
    IsPosSquare bremnerSevenSquares.a00 ∧
    IsPosSquare bremnerSevenSquares.a02 ∧
    IsPosSquare bremnerSevenSquares.a10 ∧
    IsPosSquare bremnerSevenSquares.a11 ∧
    IsPosSquare bremnerSevenSquares.a12 ∧
    IsPosSquare bremnerSevenSquares.a21 ∧
    IsPosSquare bremnerSevenSquares.a22 :=
  ⟨bremnerSevenSquares_a00_isPosSquare,
   bremnerSevenSquares_a02_isPosSquare,
   bremnerSevenSquares_a10_isPosSquare,
   bremnerSevenSquares_a11_isPosSquare,
   bremnerSevenSquares_a12_isPosSquare,
   bremnerSevenSquares_a21_isPosSquare,
   bremnerSevenSquares_a22_isPosSquare⟩

/-- Any integer strictly between two consecutive nonnegative squares is not a square. -/
private theorem not_isSquareInt_of_between {n k : ℤ} (hk : 0 ≤ k)
    (hlo : k ^ 2 < n) (hhi : n < (k + 1) ^ 2) : ¬ IsSquareInt n := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt 0 r with hr | hr
  · rcases le_or_gt r k with hle | hgt
    · nlinarith
    · have hge : k + 1 ≤ r := by omega
      nlinarith
  · have hr' : 0 ≤ -r := by omega
    rcases le_or_gt (-r) k with hle | hgt
    · nlinarith
    · have hge : k + 1 ≤ -r := by omega
      nlinarith

/-- Entry `a01 = 360721` is not a square (`600² = 360000 < 360721 < 361201 = 601²`). -/
theorem bremnerSevenSquares_a01_not_square :
    ¬ IsSquareInt bremnerSevenSquares.a01 :=
  not_isSquareInt_of_between (k := 600) (by norm_num)
    (by unfold bremnerSevenSquares; norm_num)
    (by unfold bremnerSevenSquares; norm_num)

/-- Entry `a20 = 222121` is not a square (`471² = 221841 < 222121 < 222784 = 472²`). -/
theorem bremnerSevenSquares_a20_not_square :
    ¬ IsSquareInt bremnerSevenSquares.a20 :=
  not_isSquareInt_of_between (k := 471) (by norm_num)
    (by unfold bremnerSevenSquares; norm_num)
    (by unfold bremnerSevenSquares; norm_num)

/-- Both remaining entries `a01 = 360721` and `a20 = 222121` of `bremnerSevenSquares` are
non-squares. -/
theorem bremnerSevenSquares_two_not_squares :
    ¬ IsSquareInt bremnerSevenSquares.a01 ∧ ¬ IsSquareInt bremnerSevenSquares.a20 :=
  ⟨bremnerSevenSquares_a01_not_square, bremnerSevenSquares_a20_not_square⟩

/-- Exact cell-by-cell classification of positive squares in `bremnerSevenSquares`: an entry
`(i, j)` is a positive square if and only if `(i, j) ∉ {(0, 1), (2, 0)}`. -/
theorem bremnerSevenSquares_entry_isPosSquare_iff (i j : Fin 3) :
    IsPosSquare (bremnerSevenSquares.entry i j) ↔ (i, j) ≠ (0, 1) ∧ (i, j) ≠ (2, 0) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact iff_of_true bremnerSevenSquares_a00_isPosSquare (by decide +revert)
  | ⟨0, _⟩, ⟨1, _⟩ => exact iff_of_false (fun h => bremnerSevenSquares_a01_not_square h.2) (by decide +revert)
  | ⟨0, _⟩, ⟨2, _⟩ => exact iff_of_true bremnerSevenSquares_a02_isPosSquare (by decide +revert)
  | ⟨1, _⟩, ⟨0, _⟩ => exact iff_of_true bremnerSevenSquares_a10_isPosSquare (by decide +revert)
  | ⟨1, _⟩, ⟨1, _⟩ => exact iff_of_true bremnerSevenSquares_a11_isPosSquare (by decide +revert)
  | ⟨1, _⟩, ⟨2, _⟩ => exact iff_of_true bremnerSevenSquares_a12_isPosSquare (by decide +revert)
  | ⟨2, _⟩, ⟨0, _⟩ => exact iff_of_false (fun h => bremnerSevenSquares_a20_not_square h.2) (by decide +revert)
  | ⟨2, _⟩, ⟨1, _⟩ => exact iff_of_true bremnerSevenSquares_a21_isPosSquare (by decide +revert)
  | ⟨2, _⟩, ⟨2, _⟩ => exact iff_of_true bremnerSevenSquares_a22_isPosSquare (by decide +revert)

/-- `bremnerSevenSquares` does not have all 9 entries equal to positive squares. -/
theorem bremnerSevenSquares_not_allPositiveSquares :
    ¬ AllPositiveSquares bremnerSevenSquares := by
  intro h
  have ha01 : bremnerSevenSquares.a01 ∈ bremnerSevenSquares.toList := by
    unfold Square3x3.toList
    simp
  exact bremnerSevenSquares_a01_not_square (h _ ha01).2

/-- `bremnerSevenSquares` is not a full 9-of-9 magic square of squares. -/
theorem bremnerSevenSquares_not_magicSquareOfSquares :
    ¬ IsMagicSquareOfSquares bremnerSevenSquares := by
  intro h
  exact bremnerSevenSquares_not_allPositiveSquares h.2.2

/-- Complete bundled specification of Bremner's 7-of-9 magic square `bremnerSevenSquares`. -/
theorem bremnerSevenSquares_spec :
    IsMagicSum bremnerSevenSquares 541875 ∧
    AllDistinct bremnerSevenSquares ∧
    (∀ x ∈ bremnerSevenSquares.toList, 0 < x) ∧
    (IsPosSquare bremnerSevenSquares.a00 ∧
     IsPosSquare bremnerSevenSquares.a02 ∧
     IsPosSquare bremnerSevenSquares.a10 ∧
     IsPosSquare bremnerSevenSquares.a11 ∧
     IsPosSquare bremnerSevenSquares.a12 ∧
     IsPosSquare bremnerSevenSquares.a21 ∧
     IsPosSquare bremnerSevenSquares.a22) ∧
    ¬ IsSquareInt bremnerSevenSquares.a01 ∧
    ¬ IsSquareInt bremnerSevenSquares.a20 :=
  ⟨bremnerSevenSquares_isMagicSum,
   bremnerSevenSquares_allDistinct,
   bremnerSevenSquares_entries_pos,
   bremnerSevenSquares_seven_posSquares,
   bremnerSevenSquares_a01_not_square,
   bremnerSevenSquares_a20_not_square⟩

/-- Existence of a `3×3` magic square (magic sum `541875`) of nine distinct positive integers in
which seven entries are positive squares and the remaining two entries (`a01` and `a20`) are
non-squares, witnessed by `bremnerSevenSquares`. -/
theorem exists_seven_of_nine_squares_magic :
    ∃ S : Square3x3,
      IsMagicSum S 541875 ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧
      ¬ IsSquareInt S.a20 :=
  ⟨bremnerSevenSquares, bremnerSevenSquares_spec⟩

end MagicSquared.Literature.BremnerSevenSquares
