import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Basic

/-!
# Core Foundations for the 3×3 Magic Square of Squares

This file defines the `3×3` integer grid (`Square3x3`), both the explicit and `Fin 3`-indexed
magic sum predicates (`IsMagicSum` and `IsMagicSumFin`) along with their equivalence,
distinctness and positive-square predicates, the main target predicate `IsMagicSquareOfSquares`,
the fundamental center identity `M = 3 * a11`, and the dihedral `D₄` symmetry operations
preserving `IsMagicSquareOfSquares`.
-/

/-- A 3×3 grid of integers. -/
structure Square3x3 where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
  deriving DecidableEq, Repr

namespace Square3x3

/-- Entry lookup indexed by `(i, j) : Fin 3 × Fin 3`. -/
def entry (S : Square3x3) (i j : Fin 3) : ℤ :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => S.a00
  | ⟨0, _⟩, ⟨1, _⟩ => S.a01
  | ⟨0, _⟩, ⟨2, _⟩ => S.a02
  | ⟨1, _⟩, ⟨0, _⟩ => S.a10
  | ⟨1, _⟩, ⟨1, _⟩ => S.a11
  | ⟨1, _⟩, ⟨2, _⟩ => S.a12
  | ⟨2, _⟩, ⟨0, _⟩ => S.a20
  | ⟨2, _⟩, ⟨1, _⟩ => S.a21
  | ⟨2, _⟩, ⟨2, _⟩ => S.a22

/-- Row-major list of the 9 entries of a `Square3x3`. -/
def toList (S : Square3x3) : List ℤ :=
  [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22]

/-- 90° clockwise rotation. -/
def rot90 (S : Square3x3) : Square3x3 where
  a00 := S.a20
  a01 := S.a10
  a02 := S.a00
  a10 := S.a21
  a11 := S.a11
  a12 := S.a01
  a20 := S.a22
  a21 := S.a12
  a22 := S.a02

/-- Horizontal reflection (reverses each row, `j ↦ 2 - j`). -/
def reflectH (S : Square3x3) : Square3x3 where
  a00 := S.a02
  a01 := S.a01
  a02 := S.a00
  a10 := S.a12
  a11 := S.a11
  a12 := S.a10
  a20 := S.a22
  a21 := S.a21
  a22 := S.a20

/-- Vertical reflection (reverses column order of rows, `i ↦ 2 - i`). -/
def reflectV (S : Square3x3) : Square3x3 where
  a00 := S.a20
  a01 := S.a21
  a02 := S.a22
  a10 := S.a10
  a11 := S.a11
  a12 := S.a12
  a20 := S.a00
  a21 := S.a01
  a22 := S.a02

/-- Matrix transpose (`(i, j) ↦ (j, i)`). -/
def transpose (S : Square3x3) : Square3x3 where
  a00 := S.a00
  a01 := S.a10
  a02 := S.a20
  a10 := S.a01
  a11 := S.a11
  a12 := S.a21
  a20 := S.a02
  a21 := S.a12
  a22 := S.a22

theorem rot90_eq_reflectH_transpose (S : Square3x3) :
    S.rot90 = S.transpose.reflectH := rfl

theorem reflectV_eq_rot90_rot90_reflectH (S : Square3x3) :
    S.reflectV = S.reflectH.rot90.rot90 := rfl

end Square3x3

export Square3x3 (rot90 reflectH reflectV transpose)

/-- Explicit magic sum predicate: all 3 rows, 3 columns, and 2 main diagonals sum to `M`. -/
def IsMagicSum (S : Square3x3) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 = M ∧
  S.a10 + S.a11 + S.a12 = M ∧
  S.a20 + S.a21 + S.a22 = M ∧
  S.a00 + S.a10 + S.a20 = M ∧
  S.a01 + S.a11 + S.a21 = M ∧
  S.a02 + S.a12 + S.a22 = M ∧
  S.a00 + S.a11 + S.a22 = M ∧
  S.a02 + S.a11 + S.a20 = M

/-- Universal `Fin 3`-indexed magic sum predicate. -/
def IsMagicSumFin (S : Square3x3) (M : ℤ) : Prop :=
  (∀ i : Fin 3, ∑ j : Fin 3, S.entry i j = M) ∧
  (∀ j : Fin 3, ∑ i : Fin 3, S.entry i j = M) ∧
  (∑ i : Fin 3, S.entry i i = M) ∧
  (∑ i : Fin 3, S.entry i ⟨2 - i.1, by omega⟩ = M)

private theorem forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2

/-- The explicit and `Fin 3`-indexed definitions of magic sum are equivalent. -/
theorem isMagicSum_iff_isMagicSumFin (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ IsMagicSumFin S M := by
  unfold IsMagicSum IsMagicSumFin
  simp only [forall_fin_three, Fin.sum_univ_three, Square3x3.entry]
  tauto

/-- All 9 entries of `S` are pairwise distinct. -/
def AllDistinct (S : Square3x3) : Prop :=
  S.toList.Nodup

/-- An integer is a perfect square. -/
def IsSquareInt (n : ℤ) : Prop :=
  ∃ r : ℤ, n = r ^ 2

/-- An integer is a positive perfect square. -/
def IsPosSquare (n : ℤ) : Prop :=
  0 < n ∧ IsSquareInt n

/-- Characterization of `IsPosSquare` via existence of a positive integer square root. -/
theorem isPosSquare_iff_exists_pos_root (n : ℤ) :
    IsPosSquare n ↔ ∃ r : ℤ, 0 < r ∧ n = r ^ 2 := by
  constructor
  · rintro ⟨hn, r, rfl⟩
    by_cases hr : 0 < r
    · exact ⟨r, hr, rfl⟩
    · refine ⟨-r, ?_, by ring⟩
      have hne : r ≠ 0 := by
        intro h0
        subst h0
        norm_num at hn
      omega
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by positivity, r, rfl⟩

/-- All 9 entries of `S` are positive perfect squares. -/
def AllPositiveSquares (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, IsPosSquare x

/-- Equivalence between `AllPositiveSquares` and entry-wise `Fin 3` quantification. -/
theorem allPositiveSquares_iff_entry (S : Square3x3) :
    AllPositiveSquares S ↔ ∀ i j : Fin 3, IsPosSquare (S.entry i j) := by
  unfold AllPositiveSquares Square3x3.toList
  simp only [forall_fin_three, Square3x3.entry, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩,
           ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩,
           ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩⟩
  · rintro ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A 3×3 magic square of distinct positive squares. -/
def IsMagicSquareOfSquares (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S

/-- The magic sum of any 3×3 magic square equals three times its center entry. -/
theorem magic_sum_eq_three_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    M = 3 * S.a11 := by
  rcases h with ⟨hr0, hr1, hr2, _hc0, hc1, _hc2, hd0, hd1⟩
  linarith

private theorem perm_three_rev (a b c : ℤ) : [c, b, a].Perm [a, b, c] :=
  (List.Perm.swap b c [a]).trans <|
    (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c])

theorem reflectH_toList_perm (S : Square3x3) :
    S.reflectH.toList.Perm S.toList := by
  change ([S.a02, S.a01, S.a00] ++ ([S.a12, S.a11, S.a10] ++ [S.a22, S.a21, S.a20])).Perm
    ([S.a00, S.a01, S.a02] ++ ([S.a10, S.a11, S.a12] ++ [S.a20, S.a21, S.a22]))
  exact (perm_three_rev _ _ _).append ((perm_three_rev _ _ _).append (perm_three_rev _ _ _))

theorem transpose_toList_perm (S : Square3x3) :
    S.transpose.toList.Perm S.toList := by
  unfold Square3x3.toList Square3x3.transpose
  dsimp only
  refine List.Perm.cons S.a00 ?_
  have h1 : [S.a10, S.a20, S.a01, S.a11, S.a21, S.a02, S.a12, S.a22].Perm
      ([S.a01] ++ [S.a10, S.a20, S.a11, S.a21, S.a02, S.a12, S.a22]) := by
    simpa using (List.perm_middle (a := S.a01) (l₁ := [S.a10, S.a20])
      (l₂ := [S.a11, S.a21, S.a02, S.a12, S.a22]))
  refine h1.trans (List.Perm.cons S.a01 ?_)
  have h2 : [S.a10, S.a20, S.a11, S.a21, S.a02, S.a12, S.a22].Perm
      ([S.a02] ++ [S.a10, S.a20, S.a11, S.a21, S.a12, S.a22]) := by
    simpa using (List.perm_middle (a := S.a02) (l₁ := [S.a10, S.a20, S.a11, S.a21])
      (l₂ := [S.a12, S.a22]))
  refine h2.trans (List.Perm.cons S.a02 ?_)
  refine List.Perm.cons S.a10 ?_
  have h3 : [S.a20, S.a11, S.a21, S.a12, S.a22].Perm
      ([S.a11] ++ [S.a20, S.a21, S.a12, S.a22]) := by
    simpa using (List.perm_middle (a := S.a11) (l₁ := [S.a20]) (l₂ := [S.a21, S.a12, S.a22]))
  refine h3.trans (List.Perm.cons S.a11 ?_)
  have h4 : [S.a20, S.a21, S.a12, S.a22].Perm ([S.a12] ++ [S.a20, S.a21, S.a22]) := by
    simpa using (List.perm_middle (a := S.a12) (l₁ := [S.a20, S.a21]) (l₂ := [S.a22]))
  exact h4.trans (List.Perm.refl _)

theorem reflectH_preserves_magicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    IsMagicSum S.reflectH M := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square3x3.reflectH] <;> linarith

theorem transpose_preserves_magicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    IsMagicSum S.transpose M := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square3x3.transpose] <;> linarith

theorem reflectH_preserves_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    IsMagicSquareOfSquares S.reflectH := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hp := reflectH_toList_perm S
  exact ⟨⟨M, reflectH_preserves_magicSum S M hM⟩,
    hp.nodup_iff.mpr hdist,
    fun x hx => hpos x (hp.subset hx)⟩

theorem transpose_preserves_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    IsMagicSquareOfSquares S.transpose := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hp := transpose_toList_perm S
  exact ⟨⟨M, transpose_preserves_magicSum S M hM⟩,
    hp.nodup_iff.mpr hdist,
    fun x hx => hpos x (hp.subset hx)⟩

theorem rot90_preserves_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    IsMagicSquareOfSquares S.rot90 := by
  rw [Square3x3.rot90_eq_reflectH_transpose]
  exact reflectH_preserves_magic _ (transpose_preserves_magic S h)

theorem reflectV_preserves_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    IsMagicSquareOfSquares S.reflectV := by
  rw [Square3x3.reflectV_eq_rot90_rot90_reflectH]
  exact rot90_preserves_magic _ (rot90_preserves_magic _ (reflectH_preserves_magic S h))
