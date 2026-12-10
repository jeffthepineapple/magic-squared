import MagicSquared.Core.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Christian Boyer's `5 × 5` Magic Square of 25 Distinct Positive Squares (`CB4`, `M = 1375`)

While the `3 × 3` magic square of 9 distinct positive squares (`IsMagicSquareOfSquares`) remains a
famous open problem and `2 × 2` is unconditionally impossible, Leonhard Euler constructed the first
`4 × 4` magic square of 16 distinct positive squares in 1770, and **Christian Boyer** constructed
the first `5 × 5` magic squares of 25 distinct positive squares in 2004 (*Some notes on the magic
squares of squares problem*, Mathematical Intelligencer, 2005).

This module formalizes:
1. **`5 × 5` Grid & Magic Predicates**: `Square5x5` (`a00..a44 : ℤ`), `Square5x5.toList`,
   `Square5x5.entry`, `IsSemiMagicSum5x5`, `IsMagicSum5x5` (all 5 rows, all 5 columns, and both
   main diagonals), its `Fin 5`-indexed equivalence `isMagicSum5x5_iff_isMagicSumFin5x5`,
   `AllDistinct5x5`, `AllPositiveSquares5x5`, and `IsMagic5x5OfSquares`.
2. **Symmetries & Square-Factor Scaling**: `transpose`, `reflectH`, and `scale (k ^ 2)` preserve
   `IsMagic5x5OfSquares`.
3. **Boyer's Smallest Known `5 × 5` Witness (`boyerCB4Square5x5`, `M = 1375`)**:
   ```
      1²   2²  31²   3²  20²         1    4  961    9  400
     22²  16²  13²   5²  21²       484  256  169   25  441
     11²  23²  10²  24²   7²   =   121  529  100  576   49
     12²  15²   9²  27²  14²       144  225   81  729  196
     25²  19²   8²   6²  17²       625  361   64   36  289
   ```
   proving `exists_5x5_magic_square_of_25_distinct_pos_squares` and an injective infinite family,
   together with two structural contrasts against `3 × 3`:
   - `M = 1375 ≠ 5 * a22 = 500` (`5 × 5` magic squares need not satisfy `M = 5 * center`);
   - `1375 = 5³ × 11` is not an integer square (`¬ IsSquareInt 1375`), unlike odd-order scaled
     orthogonal matrices (`A Aᵀ = K I₅ ⟹ det(A)² = K⁵`).
-/

namespace MagicSquared.Literature.BoyerMagicOfSquares5x5

/-! ## 1. `5 × 5` Integer Grid and Magic Predicates -/

/-- A `5 × 5` grid of integers (`a00..a44`). -/
structure Square5x5 where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a03 : ℤ
  a04 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a13 : ℤ
  a14 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
  a23 : ℤ
  a24 : ℤ
  a30 : ℤ
  a31 : ℤ
  a32 : ℤ
  a33 : ℤ
  a34 : ℤ
  a40 : ℤ
  a41 : ℤ
  a42 : ℤ
  a43 : ℤ
  a44 : ℤ

namespace Square5x5

/-- Row-major list of the 25 entries of a `Square5x5`. -/
def toList (S : Square5x5) : List ℤ :=
  [S.a00, S.a01, S.a02, S.a03, S.a04,
   S.a10, S.a11, S.a12, S.a13, S.a14,
   S.a20, S.a21, S.a22, S.a23, S.a24,
   S.a30, S.a31, S.a32, S.a33, S.a34,
   S.a40, S.a41, S.a42, S.a43, S.a44]

/-- Row lookup helper indexed by `j : Fin 5`. -/
def rowEntry (a b c d e : ℤ) (j : Fin 5) : ℤ :=
  match j with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

/-- Entry lookup indexed by `(i, j) : Fin 5 × Fin 5`. -/
def entry (S : Square5x5) (i j : Fin 5) : ℤ :=
  match i with
  | ⟨0, _⟩ => rowEntry S.a00 S.a01 S.a02 S.a03 S.a04 j
  | ⟨1, _⟩ => rowEntry S.a10 S.a11 S.a12 S.a13 S.a14 j
  | ⟨2, _⟩ => rowEntry S.a20 S.a21 S.a22 S.a23 S.a24 j
  | ⟨3, _⟩ => rowEntry S.a30 S.a31 S.a32 S.a33 S.a34 j
  | ⟨4, _⟩ => rowEntry S.a40 S.a41 S.a42 S.a43 S.a44 j

/-- Matrix transpose (`(i, j) ↦ (j, i)`). -/
def transpose (S : Square5x5) : Square5x5 :=
  ⟨S.a00, S.a10, S.a20, S.a30, S.a40,
   S.a01, S.a11, S.a21, S.a31, S.a41,
   S.a02, S.a12, S.a22, S.a32, S.a42,
   S.a03, S.a13, S.a23, S.a33, S.a43,
   S.a04, S.a14, S.a24, S.a34, S.a44⟩

/-- Horizontal reflection (`j ↦ 4 - j`). -/
def reflectH (S : Square5x5) : Square5x5 :=
  ⟨S.a04, S.a03, S.a02, S.a01, S.a00,
   S.a14, S.a13, S.a12, S.a11, S.a10,
   S.a24, S.a23, S.a22, S.a21, S.a20,
   S.a34, S.a33, S.a32, S.a31, S.a30,
   S.a44, S.a43, S.a42, S.a41, S.a40⟩

/-- Entrywise square of a `5 × 5` integer matrix. -/
def entrySq (A : Square5x5) : Square5x5 :=
  ⟨A.a00 ^ 2, A.a01 ^ 2, A.a02 ^ 2, A.a03 ^ 2, A.a04 ^ 2,
   A.a10 ^ 2, A.a11 ^ 2, A.a12 ^ 2, A.a13 ^ 2, A.a14 ^ 2,
   A.a20 ^ 2, A.a21 ^ 2, A.a22 ^ 2, A.a23 ^ 2, A.a24 ^ 2,
   A.a30 ^ 2, A.a31 ^ 2, A.a32 ^ 2, A.a33 ^ 2, A.a34 ^ 2,
   A.a40 ^ 2, A.a41 ^ 2, A.a42 ^ 2, A.a43 ^ 2, A.a44 ^ 2⟩

/-- Scalar multiplication of all 25 entries by `c : ℤ`. -/
def scale (c : ℤ) (S : Square5x5) : Square5x5 :=
  ⟨c * S.a00, c * S.a01, c * S.a02, c * S.a03, c * S.a04,
   c * S.a10, c * S.a11, c * S.a12, c * S.a13, c * S.a14,
   c * S.a20, c * S.a21, c * S.a22, c * S.a23, c * S.a24,
   c * S.a30, c * S.a31, c * S.a32, c * S.a33, c * S.a34,
   c * S.a40, c * S.a41, c * S.a42, c * S.a43, c * S.a44⟩

theorem scale_toList (c : ℤ) (S : Square5x5) :
    (S.scale c).toList = S.toList.map (fun x => c * x) := rfl

end Square5x5

/-- `5 × 5` semi-magic sum predicate: all 5 rows and all 5 columns sum to `M`. -/
def IsSemiMagicSum5x5 (S : Square5x5) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 + S.a03 + S.a04 = M ∧
  S.a10 + S.a11 + S.a12 + S.a13 + S.a14 = M ∧
  S.a20 + S.a21 + S.a22 + S.a23 + S.a24 = M ∧
  S.a30 + S.a31 + S.a32 + S.a33 + S.a34 = M ∧
  S.a40 + S.a41 + S.a42 + S.a43 + S.a44 = M ∧
  S.a00 + S.a10 + S.a20 + S.a30 + S.a40 = M ∧
  S.a01 + S.a11 + S.a21 + S.a31 + S.a41 = M ∧
  S.a02 + S.a12 + S.a22 + S.a32 + S.a42 = M ∧
  S.a03 + S.a13 + S.a23 + S.a33 + S.a43 = M ∧
  S.a04 + S.a14 + S.a24 + S.a34 + S.a44 = M

/-- Explicit `5 × 5` magic sum predicate: all 5 rows, 5 columns, and 2 main diagonals sum to `M`. -/
def IsMagicSum5x5 (S : Square5x5) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 + S.a03 + S.a04 = M ∧
  S.a10 + S.a11 + S.a12 + S.a13 + S.a14 = M ∧
  S.a20 + S.a21 + S.a22 + S.a23 + S.a24 = M ∧
  S.a30 + S.a31 + S.a32 + S.a33 + S.a34 = M ∧
  S.a40 + S.a41 + S.a42 + S.a43 + S.a44 = M ∧
  S.a00 + S.a10 + S.a20 + S.a30 + S.a40 = M ∧
  S.a01 + S.a11 + S.a21 + S.a31 + S.a41 = M ∧
  S.a02 + S.a12 + S.a22 + S.a32 + S.a42 = M ∧
  S.a03 + S.a13 + S.a23 + S.a33 + S.a43 = M ∧
  S.a04 + S.a14 + S.a24 + S.a34 + S.a44 = M ∧
  S.a00 + S.a11 + S.a22 + S.a33 + S.a44 = M ∧
  S.a04 + S.a13 + S.a22 + S.a31 + S.a40 = M

/-- Universal `Fin 5`-indexed `5 × 5` magic sum predicate. -/
def IsMagicSumFin5x5 (S : Square5x5) (M : ℤ) : Prop :=
  (∀ i : Fin 5, S.entry i 0 + S.entry i 1 + S.entry i 2 + S.entry i 3 + S.entry i 4 = M) ∧
  (∀ j : Fin 5, S.entry 0 j + S.entry 1 j + S.entry 2 j + S.entry 3 j + S.entry 4 j = M) ∧
  (S.entry 0 0 + S.entry 1 1 + S.entry 2 2 + S.entry 3 3 + S.entry 4 4 = M) ∧
  (S.entry 0 4 + S.entry 1 3 + S.entry 2 2 + S.entry 3 1 + S.entry 4 0 = M)

private theorem forall_fin_five {P : Fin 5 → Prop} :
    (∀ i : Fin 5, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4

/-- Equivalence between explicit `IsMagicSum5x5` and `Fin 5`-indexed `IsMagicSumFin5x5`. -/
theorem isMagicSum5x5_iff_isMagicSumFin5x5 (S : Square5x5) (M : ℤ) :
    IsMagicSum5x5 S M ↔ IsMagicSumFin5x5 S M := by
  unfold IsMagicSum5x5 IsMagicSumFin5x5
  simp only [forall_fin_five, Square5x5.entry, Square5x5.rowEntry]
  constructor
  · rintro ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4, hd0, hd1⟩
    exact ⟨⟨hr0, hr1, hr2, hr3, hr4⟩, ⟨hc0, hc1, hc2, hc3, hc4⟩, hd0, hd1⟩
  · rintro ⟨⟨hr0, hr1, hr2, hr3, hr4⟩, ⟨hc0, hc1, hc2, hc3, hc4⟩, hd0, hd1⟩
    exact ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4, hd0, hd1⟩

/-- Every `5 × 5` magic square is in particular semi-magic with the same sum `M`. -/
theorem isSemiMagicSum5x5_of_isMagicSum5x5 {S : Square5x5} {M : ℤ} (h : IsMagicSum5x5 S M) :
    IsSemiMagicSum5x5 S M := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4, _, _⟩
  exact ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4⟩

/-- The magic sum `M` of a `Square5x5` is uniquely determined (by Row 0). -/
theorem magicSum5x5_unique {S : Square5x5} {M₁ M₂ : ℤ}
    (h₁ : IsMagicSum5x5 S M₁) (h₂ : IsMagicSum5x5 S M₂) : M₁ = M₂ :=
  h₁.1.symm.trans h₂.1

/-- The total sum of all 25 entries of a `5 × 5` magic square with sum `M` equals `5 * M`. -/
theorem magicSum5x5_total_sum {S : Square5x5} {M : ℤ} (h : IsMagicSum5x5 S M) :
    S.toList.sum = 5 * M := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hr4, _, _, _, _, _, _, _⟩
  simp only [Square5x5.toList, List.sum_cons, List.sum_nil]
  calc S.a00 + (S.a01 + (S.a02 + (S.a03 + (S.a04 +
       (S.a10 + (S.a11 + (S.a12 + (S.a13 + (S.a14 +
       (S.a20 + (S.a21 + (S.a22 + (S.a23 + (S.a24 +
       (S.a30 + (S.a31 + (S.a32 + (S.a33 + (S.a34 +
       (S.a40 + (S.a41 + (S.a42 + (S.a43 + (S.a44 + 0))))))))))))))))))))))))
      = (S.a00 + S.a01 + S.a02 + S.a03 + S.a04) +
        (S.a10 + S.a11 + S.a12 + S.a13 + S.a14) +
        (S.a20 + S.a21 + S.a22 + S.a23 + S.a24) +
        (S.a30 + S.a31 + S.a32 + S.a33 + S.a34) +
        (S.a40 + S.a41 + S.a42 + S.a43 + S.a44) := by ring
    _ = M + M + M + M + M := by rw [hr0, hr1, hr2, hr3, hr4]
    _ = 5 * M := by ring

/-- All 25 entries of `S : Square5x5` are pairwise distinct. -/
def AllDistinct5x5 (S : Square5x5) : Prop :=
  S.toList.Nodup

/-- All 25 entries of `S : Square5x5` are strictly positive perfect squares (`IsPosSquare`). -/
def AllPositiveSquares5x5 (S : Square5x5) : Prop :=
  ∀ x ∈ S.toList, IsPosSquare x

/-- A `5 × 5` magic square of 25 pairwise distinct positive perfect squares. -/
def IsMagic5x5OfSquares (S : Square5x5) : Prop :=
  (∃ M : ℤ, IsMagicSum5x5 S M) ∧ AllDistinct5x5 S ∧ AllPositiveSquares5x5 S

/-! ## 2. Symmetry and Square-Scaling Invariance -/

/-- Matrix transpose preserves `IsMagicSum5x5`. -/
theorem transpose_preserves_magicSum5x5 {S : Square5x5} {M : ℤ} (h : IsMagicSum5x5 S M) :
    IsMagicSum5x5 S.transpose M := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4, hd0, hd1⟩
  refine ⟨hc0, hc1, hc2, hc3, hc4, hr0, hr1, hr2, hr3, hr4, hd0, ?_⟩
  dsimp [Square5x5.transpose]
  rw [← hd1]; ring

/-- Horizontal reflection preserves `IsMagicSum5x5`. -/
theorem reflectH_preserves_magicSum5x5 {S : Square5x5} {M : ℤ} (h : IsMagicSum5x5 S M) :
    IsMagicSum5x5 S.reflectH M := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hc4, hc3, hc2, hc1, hc0, hd1, hd0⟩ <;> dsimp [Square5x5.reflectH]
  · rw [← hr0]; ring
  · rw [← hr1]; ring
  · rw [← hr2]; ring
  · rw [← hr3]; ring
  · rw [← hr4]; ring

/-- Scaling by `c : ℤ` scales `IsMagicSum5x5` from `M` to `c * M`. -/
theorem isMagicSum5x5_scale (c : ℤ) {S : Square5x5} {M : ℤ} (h : IsMagicSum5x5 S M) :
    IsMagicSum5x5 (S.scale c) (c * M) := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square5x5.scale]
  · rw [← hr0]; ring
  · rw [← hr1]; ring
  · rw [← hr2]; ring
  · rw [← hr3]; ring
  · rw [← hr4]; ring
  · rw [← hc0]; ring
  · rw [← hc1]; ring
  · rw [← hc2]; ring
  · rw [← hc3]; ring
  · rw [← hc4]; ring
  · rw [← hd0]; ring
  · rw [← hd1]; ring

/-- Scaling by a nonzero integer `c ≠ 0` preserves `AllDistinct5x5`. -/
theorem allDistinct5x5_scale {c : ℤ} (hc : c ≠ 0) {S : Square5x5} (h : AllDistinct5x5 S) :
    AllDistinct5x5 (S.scale c) := by
  unfold AllDistinct5x5
  rw [Square5x5.scale_toList]
  exact h.map (mul_right_injective₀ hc)

/-- Scaling by `k ^ 2` (`k ≠ 0`) preserves `AllPositiveSquares5x5`. -/
theorem allPositiveSquares5x5_scale_sq {k : ℤ} (hk : k ≠ 0) {S : Square5x5}
    (h : AllPositiveSquares5x5 S) : AllPositiveSquares5x5 (S.scale (k ^ 2)) := by
  intro y hy
  rw [Square5x5.scale_toList, List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  rcases h x hx with ⟨hxpos, r, rfl⟩
  exact ⟨mul_pos (sq_pos_of_ne_zero hk) hxpos, k * r, by ring⟩

/-- Scaling by `k ^ 2` (`k ≠ 0`) preserves `IsMagic5x5OfSquares`. -/
theorem scale_sq_preserves_magic5x5OfSquares {k : ℤ} (hk : k ≠ 0) {S : Square5x5}
    (h : IsMagic5x5OfSquares S) : IsMagic5x5OfSquares (S.scale (k ^ 2)) := by
  rcases h with ⟨⟨M, hM⟩, hdist, hsq⟩
  have hk0 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  exact ⟨⟨k ^ 2 * M, isMagicSum5x5_scale (k ^ 2) hM⟩,
    allDistinct5x5_scale hk0 hdist,
    allPositiveSquares5x5_scale_sq hk hsq⟩

/-! ## 3. Christian Boyer's 2004 Witness (`boyerCB4Square5x5`, `M = 1375`) -/

/-- The 25 positive integer square roots of Christian Boyer's smallest `5 × 5` magic square of
squares (`CB4`, 2004). -/
def boyerCB4Roots5x5 : Square5x5 where
  a00 := 1;  a01 := 2;  a02 := 31; a03 := 3;  a04 := 20
  a10 := 22; a11 := 16; a12 := 13; a13 := 5;  a14 := 21
  a20 := 11; a21 := 23; a22 := 10; a23 := 24; a24 := 7
  a30 := 12; a31 := 15; a32 := 9;  a33 := 27; a34 := 14
  a40 := 25; a41 := 19; a42 := 8;  a43 := 6;  a44 := 17

/-- Christian Boyer's `5 × 5` magic square of 25 distinct positive squares (`CB4`, magic sum
`1375`), defined as the entrywise square `boyerCB4Roots5x5.entrySq`. -/
def boyerCB4Square5x5 : Square5x5 :=
  boyerCB4Roots5x5.entrySq

/-- Explicit integer entries of `boyerCB4Square5x5`. -/
theorem boyerCB4Square5x5_entries :
    boyerCB4Square5x5.toList =
      [1, 4, 961, 9, 400,
       484, 256, 169, 25, 441,
       121, 529, 100, 576, 49,
       144, 225, 81, 729, 196,
       625, 361, 64, 36, 289] := by
  norm_num [boyerCB4Square5x5, boyerCB4Roots5x5, Square5x5.entrySq, Square5x5.toList]

/-- All 5 rows, all 5 columns, and both main diagonals of `boyerCB4Square5x5` sum to `1375`. -/
theorem boyerCB4Square5x5_isMagicSum5x5 : IsMagicSum5x5 boyerCB4Square5x5 1375 := by
  unfold IsMagicSum5x5 boyerCB4Square5x5 boyerCB4Roots5x5 Square5x5.entrySq
  norm_num

private def boyerCB4EntriesNat : List ℕ :=
  [1, 4, 961, 9, 400,
   484, 256, 169, 25, 441,
   121, 529, 100, 576, 49,
   144, 225, 81, 729, 196,
   625, 361, 64, 36, 289]

private theorem boyerCB4EntriesNat_nodup : boyerCB4EntriesNat.Nodup := by
  decide

/-- All 25 entries of `boyerCB4Square5x5` are pairwise distinct. -/
theorem boyerCB4Square5x5_allDistinct : AllDistinct5x5 boyerCB4Square5x5 := by
  rw [AllDistinct5x5, boyerCB4Square5x5_entries]
  have hmap : boyerCB4EntriesNat.map (Nat.cast : ℕ → ℤ) =
      [1, 4, 961, 9, 400,
       484, 256, 169, 25, 441,
       121, 529, 100, 576, 49,
       144, 225, 81, 729, 196,
       625, 361, 64, 36, 289] := by
    simp [boyerCB4EntriesNat]
  rw [← hmap]
  exact boyerCB4EntriesNat_nodup.map Nat.cast_injective

/-- All 25 entries of `boyerCB4Square5x5` are strictly positive perfect squares. -/
theorem boyerCB4Square5x5_allPositiveSquares : AllPositiveSquares5x5 boyerCB4Square5x5 := by
  intro x hx
  rw [boyerCB4Square5x5_entries] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num,  1, by norm_num⟩
  · exact ⟨by norm_num,  2, by norm_num⟩
  · exact ⟨by norm_num, 31, by norm_num⟩
  · exact ⟨by norm_num,  3, by norm_num⟩
  · exact ⟨by norm_num, 20, by norm_num⟩
  · exact ⟨by norm_num, 22, by norm_num⟩
  · exact ⟨by norm_num, 16, by norm_num⟩
  · exact ⟨by norm_num, 13, by norm_num⟩
  · exact ⟨by norm_num,  5, by norm_num⟩
  · exact ⟨by norm_num, 21, by norm_num⟩
  · exact ⟨by norm_num, 11, by norm_num⟩
  · exact ⟨by norm_num, 23, by norm_num⟩
  · exact ⟨by norm_num, 10, by norm_num⟩
  · exact ⟨by norm_num, 24, by norm_num⟩
  · exact ⟨by norm_num,  7, by norm_num⟩
  · exact ⟨by norm_num, 12, by norm_num⟩
  · exact ⟨by norm_num, 15, by norm_num⟩
  · exact ⟨by norm_num,  9, by norm_num⟩
  · exact ⟨by norm_num, 27, by norm_num⟩
  · exact ⟨by norm_num, 14, by norm_num⟩
  · exact ⟨by norm_num, 25, by norm_num⟩
  · exact ⟨by norm_num, 19, by norm_num⟩
  · exact ⟨by norm_num,  8, by norm_num⟩
  · exact ⟨by norm_num,  6, by norm_num⟩
  · exact ⟨by norm_num, 17, by norm_num⟩

/-- `boyerCB4Square5x5` is a valid `5 × 5` magic square of 25 distinct positive squares. -/
theorem boyerCB4Square5x5_isMagic5x5OfSquares : IsMagic5x5OfSquares boyerCB4Square5x5 :=
  ⟨⟨1375, boyerCB4Square5x5_isMagicSum5x5⟩,
   boyerCB4Square5x5_allDistinct, boyerCB4Square5x5_allPositiveSquares⟩

/-- **Headline Theorem**: There exists a `5 × 5` magic square of 25 strictly distinct positive
squares (`M = 1375`). -/
theorem exists_5x5_magic_square_of_25_distinct_pos_squares :
    ∃ S : Square5x5, IsMagic5x5OfSquares S :=
  ⟨boyerCB4Square5x5, boyerCB4Square5x5_isMagic5x5OfSquares⟩

/-- Unpacked existential witness theorem specifying the exact magic sum `M = 1375`. -/
theorem exists_5x5_magic_square_1375 :
    ∃ S : Square5x5, IsMagicSum5x5 S 1375 ∧ AllDistinct5x5 S ∧ AllPositiveSquares5x5 S :=
  ⟨boyerCB4Square5x5, boyerCB4Square5x5_isMagicSum5x5,
   boyerCB4Square5x5_allDistinct, boyerCB4Square5x5_allPositiveSquares⟩

/-- Injective infinite family of `5 × 5` magic squares of 25 distinct positive squares. -/
theorem infinite_family_5x5_magic_squares_of_25_distinct_pos_squares :
    ∃ f : ℕ → Square5x5, Function.Injective f ∧ ∀ n : ℕ, IsMagic5x5OfSquares (f n) := by
  refine ⟨fun n => boyerCB4Square5x5.scale (((n : ℤ) + 1) ^ 2), ?_, ?_⟩
  · intro m n hmn
    have h00 : ((m : ℤ) + 1) ^ 2 * boyerCB4Square5x5.a00 =
        ((n : ℤ) + 1) ^ 2 * boyerCB4Square5x5.a00 :=
      congrArg Square5x5.a00 hmn
    have ha00 : boyerCB4Square5x5.a00 = 1 := by
      norm_num [boyerCB4Square5x5, boyerCB4Roots5x5, Square5x5.entrySq]
    rw [ha00, mul_one, mul_one] at h00
    have hfac : ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ) + 2) =
        ((m : ℤ) + 1) ^ 2 - ((n : ℤ) + 1) ^ 2 := by ring
    have hdiff : ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ) + 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hsub | hsum <;> omega
  · intro n
    exact scale_sq_preserves_magic5x5OfSquares (by omega) boyerCB4Square5x5_isMagic5x5OfSquares

/-! ## 4. Structural Contrasts with `3 × 3` and Scaled Orthogonal Matrices -/

/-- Unlike `3 × 3` magic squares (`M = 3 * S.a11`), a `5 × 5` magic square of squares need NOT
satisfy `M = 5 * S.a22`: in `boyerCB4Square5x5`, `M = 1375` while `5 * a22 = 500`. -/
theorem boyerCB4_magicSum_ne_five_center :
    (1375 : ℤ) ≠ 5 * boyerCB4Square5x5.a22 := by
  norm_num [boyerCB4Square5x5, boyerCB4Roots5x5, Square5x5.entrySq]

/-- Boyer's magic sum `1375 = 5³ × 11` is not an integer square (`37² = 1369 < 1375 < 1444 = 38²`),
demonstrating that `boyerCB4Square5x5` cannot arise as `A.entrySq` for any `5 × 5` rational/integer
scaled-orthogonal matrix `A Aᵀ = M I₅` (which in odd dimension `5` forces `det(A)² = M⁵`). -/
theorem boyerCB4_magicSum_not_square : ¬ IsSquareInt 1375 := by
  rintro ⟨r, hr⟩
  by_cases h0 : 0 ≤ r
  · have hlt : r < 38 := by nlinarith
    have hgt : 37 < r := by nlinarith
    omega
  · have hlt : -r < 38 := by nlinarith
    have hgt : 37 < -r := by nlinarith
    omega

end MagicSquared.Literature.BoyerMagicOfSquares5x5

export MagicSquared.Literature.BoyerMagicOfSquares5x5 (
  Square5x5
  IsSemiMagicSum5x5
  IsMagicSum5x5
  IsMagicSumFin5x5
  AllDistinct5x5
  AllPositiveSquares5x5
  IsMagic5x5OfSquares
  boyerCB4Roots5x5
  boyerCB4Square5x5
  boyerCB4Square5x5_isMagicSum5x5
  boyerCB4Square5x5_allDistinct
  boyerCB4Square5x5_allPositiveSquares
  boyerCB4Square5x5_isMagic5x5OfSquares
  exists_5x5_magic_square_of_25_distinct_pos_squares
  exists_5x5_magic_square_1375
  infinite_family_5x5_magic_squares_of_25_distinct_pos_squares
)
