import MagicSquared.Core.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Euler's 1770 `4 × 4` Magic Square of 16 Distinct Positive Squares and Quaternion Parametrization

While the `3 × 3` magic square of 9 distinct positive squares (`IsMagicSquareOfSquares`) remains
open, Leonhard Euler proved in 1770 (*Problema algebraicum ob affectiones prorsus singulares
memorabile*) that `4 × 4` magic squares of **16 strictly distinct positive squares** exist and arise
systematically from quaternion / four-square orthogonal matrices:

1. **`4 × 4` Grid & Structural Identities**: `Square4x4`, `IsSemiMagicSum4x4`, `IsMagicSum4x4`,
   `AllDistinct4x4`, `AllPositiveSquares4x4`, `IsMagic4x4OfSquares`, plus universal corner and
   central `2 × 2` block sum identities (`= M`).
2. **Scaled-Orthogonal `4 × 4` Matrices & Gram–Frobenius Duality**: exact polynomial identity
   `‖Aᵀ A - K I₄‖_F² = ‖A Aᵀ - K I₄‖_F²` over `ℤ`, proving row-orthogonality implies
   column-orthogonality and hence `IsSemiMagicSum4x4 A.entrySq K`.
3. **Euler's General 8-Parameter Quaternion / Four-Square `4 × 4` Identity**: explicit `SO(4)`
   matrix `eulerQuaternionMatrix4x4 a b c d p q r s` whose entrywise square `eulerParamSquare4x4`
   always has all 4 rows and all 4 columns summing to `(a² + b² + c² + d²)(p² + q² + r² + s²)`,
   and satisfies the full 10-line `IsMagicSum4x4` iff the two bilinear diagonal obstructions vanish.
4. **Euler's 1770 Concrete Witness (`M = 8515 = 65 × 131`)**: specializing `(a, b, c, d) =
   (2, -6, -4, 3)` and `(p, q, r, s) = (0, -5, -5, 9)` gives Euler's famous `4 × 4` magic square
   with positive roots `[[68, 29, 41, 37], [17, 31, 79, 32], [59, 28, 23, 61], [11, 77, 8, 49]]`,
   proving `exists_4x4_magic_square_of_16_distinct_pos_squares` and an infinite scaled family.
-/

namespace MagicSquared.Geometry.FourByFourEulerMagicSquares

/-! ## 1. `4 × 4` Integer Grid and Magic Predicates -/

/-- A `4 × 4` grid of integers (`a00..a33`). -/
structure Square4x4 where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a03 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a13 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
  a23 : ℤ
  a30 : ℤ
  a31 : ℤ
  a32 : ℤ
  a33 : ℤ
  deriving DecidableEq, Repr

namespace Square4x4

/-- Row-major list of the 16 entries of a `Square4x4`. -/
def toList (S : Square4x4) : List ℤ :=
  [S.a00, S.a01, S.a02, S.a03, S.a10, S.a11, S.a12, S.a13,
   S.a20, S.a21, S.a22, S.a23, S.a30, S.a31, S.a32, S.a33]

/-- Entry lookup indexed by `(i, j) : Fin 4 × Fin 4`. -/
def entry (S : Square4x4) (i j : Fin 4) : ℤ :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => S.a00 | ⟨0, _⟩, ⟨1, _⟩ => S.a01
  | ⟨0, _⟩, ⟨2, _⟩ => S.a02 | ⟨0, _⟩, ⟨3, _⟩ => S.a03
  | ⟨1, _⟩, ⟨0, _⟩ => S.a10 | ⟨1, _⟩, ⟨1, _⟩ => S.a11
  | ⟨1, _⟩, ⟨2, _⟩ => S.a12 | ⟨1, _⟩, ⟨3, _⟩ => S.a13
  | ⟨2, _⟩, ⟨0, _⟩ => S.a20 | ⟨2, _⟩, ⟨1, _⟩ => S.a21
  | ⟨2, _⟩, ⟨2, _⟩ => S.a22 | ⟨2, _⟩, ⟨3, _⟩ => S.a23
  | ⟨3, _⟩, ⟨0, _⟩ => S.a30 | ⟨3, _⟩, ⟨1, _⟩ => S.a31
  | ⟨3, _⟩, ⟨2, _⟩ => S.a32 | ⟨3, _⟩, ⟨3, _⟩ => S.a33

/-- Matrix transpose (`(i, j) ↦ (j, i)`). -/
def transpose (S : Square4x4) : Square4x4 :=
  ⟨S.a00, S.a10, S.a20, S.a30, S.a01, S.a11, S.a21, S.a31,
   S.a02, S.a12, S.a22, S.a32, S.a03, S.a13, S.a23, S.a33⟩

/-- Horizontal reflection (`j ↦ 3 - j`). -/
def reflectH (S : Square4x4) : Square4x4 :=
  ⟨S.a03, S.a02, S.a01, S.a00, S.a13, S.a12, S.a11, S.a10,
   S.a23, S.a22, S.a21, S.a20, S.a33, S.a32, S.a31, S.a30⟩

/-- Entrywise square of a `4 × 4` integer matrix. -/
def entrySq (A : Square4x4) : Square4x4 :=
  ⟨A.a00 ^ 2, A.a01 ^ 2, A.a02 ^ 2, A.a03 ^ 2, A.a10 ^ 2, A.a11 ^ 2, A.a12 ^ 2, A.a13 ^ 2,
   A.a20 ^ 2, A.a21 ^ 2, A.a22 ^ 2, A.a23 ^ 2, A.a30 ^ 2, A.a31 ^ 2, A.a32 ^ 2, A.a33 ^ 2⟩

/-- Scalar multiplication of all 16 entries by `c : ℤ`. -/
def scale (c : ℤ) (S : Square4x4) : Square4x4 :=
  ⟨c * S.a00, c * S.a01, c * S.a02, c * S.a03, c * S.a10, c * S.a11, c * S.a12, c * S.a13,
   c * S.a20, c * S.a21, c * S.a22, c * S.a23, c * S.a30, c * S.a31, c * S.a32, c * S.a33⟩

theorem scale_toList (c : ℤ) (S : Square4x4) :
    (S.scale c).toList = S.toList.map (fun x => c * x) := rfl

end Square4x4

/-- `4 × 4` semi-magic sum predicate: all 4 rows and all 4 columns sum to `M`. -/
def IsSemiMagicSum4x4 (S : Square4x4) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 + S.a03 = M ∧ S.a10 + S.a11 + S.a12 + S.a13 = M ∧
  S.a20 + S.a21 + S.a22 + S.a23 = M ∧ S.a30 + S.a31 + S.a32 + S.a33 = M ∧
  S.a00 + S.a10 + S.a20 + S.a30 = M ∧ S.a01 + S.a11 + S.a21 + S.a31 = M ∧
  S.a02 + S.a12 + S.a22 + S.a32 = M ∧ S.a03 + S.a13 + S.a23 + S.a33 = M

/-- Explicit `4 × 4` magic sum predicate: all 4 rows, 4 columns, and 2 main diagonals sum to `M`. -/
def IsMagicSum4x4 (S : Square4x4) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 + S.a03 = M ∧ S.a10 + S.a11 + S.a12 + S.a13 = M ∧
  S.a20 + S.a21 + S.a22 + S.a23 = M ∧ S.a30 + S.a31 + S.a32 + S.a33 = M ∧
  S.a00 + S.a10 + S.a20 + S.a30 = M ∧ S.a01 + S.a11 + S.a21 + S.a31 = M ∧
  S.a02 + S.a12 + S.a22 + S.a32 = M ∧ S.a03 + S.a13 + S.a23 + S.a33 = M ∧
  S.a00 + S.a11 + S.a22 + S.a33 = M ∧ S.a03 + S.a12 + S.a21 + S.a30 = M

/-- All 16 entries of `S` are pairwise distinct. -/
def AllDistinct4x4 (S : Square4x4) : Prop := S.toList.Nodup

/-- All 16 entries of `S` are strictly positive perfect squares. -/
def AllPositiveSquares4x4 (S : Square4x4) : Prop := ∀ x ∈ S.toList, IsPosSquare x

/-- A `4 × 4` magic square of 16 pairwise distinct positive perfect squares. -/
def IsMagic4x4OfSquares (S : Square4x4) : Prop :=
  (∃ M : ℤ, IsMagicSum4x4 S M) ∧ AllDistinct4x4 S ∧ AllPositiveSquares4x4 S

/-- `IsMagicSum4x4` decomposes into `IsSemiMagicSum4x4` plus the two main diagonal conditions. -/
theorem isMagicSum4x4_iff_semiMagic_and_diags (S : Square4x4) (M : ℤ) :
    IsMagicSum4x4 S M ↔
      IsSemiMagicSum4x4 S M ∧ S.a00 + S.a11 + S.a22 + S.a33 = M ∧
      S.a03 + S.a12 + S.a21 + S.a30 = M := by
  unfold IsMagicSum4x4 IsSemiMagicSum4x4; tauto

/-- The magic sum of a `Square4x4` is uniquely determined (by Row 0). -/
theorem magicSum4x4_unique {S : Square4x4} {M₁ M₂ : ℤ}
    (h₁ : IsMagicSum4x4 S M₁) (h₂ : IsMagicSum4x4 S M₂) : M₁ = M₂ := by
  linarith [h₁.1, h₂.1]

/-- The sum of all 16 entries of a `4 × 4` magic square with sum `M` equals `4 * M`. -/
theorem magicSum4x4_total_sum {S : Square4x4} {M : ℤ} (h : IsMagicSum4x4 S M) :
    S.toList.sum = 4 * M := by
  rcases h with ⟨hr0, hr1, hr2, hr3, _, _, _, _, _, _⟩
  simp only [Square4x4.toList, List.sum_cons, List.sum_nil]; linarith

/-- In every `4 × 4` semi-magic square, the 4 corners sum to the central `2 × 2` block sum. -/
theorem semiMagic4x4_corners_eq_center_block {S : Square4x4} {M : ℤ} (h : IsSemiMagicSum4x4 S M) :
    S.a00 + S.a03 + S.a30 + S.a33 = S.a11 + S.a12 + S.a21 + S.a22 := by
  rcases h with ⟨hr0, _, _, hr3, _, hc1, hc2, _⟩; linarith

/-- Universal `4 × 4` magic corner/center law: both the 4-corner sum and the central `2 × 2` block
sum equal `M` in every `4 × 4` magic square. -/
theorem magicSum4x4_corners_and_center_block {S : Square4x4} {M : ℤ} (h : IsMagicSum4x4 S M) :
    S.a00 + S.a03 + S.a30 + S.a33 = M ∧ S.a11 + S.a12 + S.a21 + S.a22 = M := by
  rcases h with ⟨hr0, _, _, hr3, _, hc1, hc2, _, hd0, hd1⟩
  exact ⟨by linarith, by linarith⟩

/-- Matrix transpose and horizontal reflection preserve `IsMagicSum4x4`. -/
theorem transpose_preserves_magicSum4x4 (S : Square4x4) (M : ℤ) (h : IsMagicSum4x4 S M) :
    IsMagicSum4x4 S.transpose M := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square4x4.transpose] <;> linarith

theorem reflectH_preserves_magicSum4x4 (S : Square4x4) (M : ℤ) (h : IsMagicSum4x4 S M) :
    IsMagicSum4x4 S.reflectH M := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square4x4.reflectH] <;> linarith

/-- Scaling a `Square4x4` by `c` scales its magic sum by `c`. -/
theorem isMagicSum4x4_scale (c : ℤ) {S : Square4x4} {M : ℤ} (h : IsMagicSum4x4 S M) :
    IsMagicSum4x4 (S.scale c) (c * M) := by
  rcases h with ⟨hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square4x4.scale]
  · rw [← hr0]; ring
  · rw [← hr1]; ring
  · rw [← hr2]; ring
  · rw [← hr3]; ring
  · rw [← hc0]; ring
  · rw [← hc1]; ring
  · rw [← hc2]; ring
  · rw [← hc3]; ring
  · rw [← hd0]; ring
  · rw [← hd1]; ring

/-- Scaling by a nonzero square `k²` preserves `IsMagic4x4OfSquares`. -/
theorem scale_sq_preserves_magic4x4OfSquares {k : ℤ} (hk : k ≠ 0) {S : Square4x4}
    (h : IsMagic4x4OfSquares S) : IsMagic4x4OfSquares (S.scale (k ^ 2)) := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  refine ⟨⟨k ^ 2 * M, isMagicSum4x4_scale (k ^ 2) hM⟩, ?_, ?_⟩
  · unfold AllDistinct4x4; rw [Square4x4.scale_toList]
    exact hdist.map (mul_right_injective₀ hk2)
  · intro y hy
    rw [Square4x4.scale_toList, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rcases hpos x hx with ⟨hxpos, r, rfl⟩
    exact ⟨mul_pos (sq_pos_of_ne_zero hk) hxpos, k * r, by ring⟩

/-! ## 2. Scaled-Orthogonal `4 × 4` Matrices and Gram–Frobenius Duality -/

/-- Row-orthogonality with common squared Euclidean norm `K` (`A * Aᵀ = K * I₄`). -/
def IsRowOrthogonal4x4 (A : Square4x4) (K : ℤ) : Prop :=
  A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 + A.a03 ^ 2 = K ∧
  A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 + A.a13 ^ 2 = K ∧
  A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 + A.a23 ^ 2 = K ∧
  A.a30 ^ 2 + A.a31 ^ 2 + A.a32 ^ 2 + A.a33 ^ 2 = K ∧
  A.a00 * A.a10 + A.a01 * A.a11 + A.a02 * A.a12 + A.a03 * A.a13 = 0 ∧
  A.a00 * A.a20 + A.a01 * A.a21 + A.a02 * A.a22 + A.a03 * A.a23 = 0 ∧
  A.a00 * A.a30 + A.a01 * A.a31 + A.a02 * A.a32 + A.a03 * A.a33 = 0 ∧
  A.a10 * A.a20 + A.a11 * A.a21 + A.a12 * A.a22 + A.a13 * A.a23 = 0 ∧
  A.a10 * A.a30 + A.a11 * A.a31 + A.a12 * A.a32 + A.a13 * A.a33 = 0 ∧
  A.a20 * A.a30 + A.a21 * A.a31 + A.a22 * A.a32 + A.a23 * A.a33 = 0

/-- Column-orthogonality with common squared Euclidean norm `K` (`Aᵀ * A = K * I₄`). -/
def IsColOrthogonal4x4 (A : Square4x4) (K : ℤ) : Prop := IsRowOrthogonal4x4 A.transpose K

/-- Exact polynomial Frobenius-norm duality `‖Aᵀ A - K I₄‖_F² = ‖A Aᵀ - K I₄‖_F²` over `ℤ`. -/
theorem gram_frobenius_duality_4x4 (A : Square4x4) (K : ℤ) :
    (A.a00 ^ 2 + A.a10 ^ 2 + A.a20 ^ 2 + A.a30 ^ 2 - K) ^ 2 +
    (A.a01 ^ 2 + A.a11 ^ 2 + A.a21 ^ 2 + A.a31 ^ 2 - K) ^ 2 +
    (A.a02 ^ 2 + A.a12 ^ 2 + A.a22 ^ 2 + A.a32 ^ 2 - K) ^ 2 +
    (A.a03 ^ 2 + A.a13 ^ 2 + A.a23 ^ 2 + A.a33 ^ 2 - K) ^ 2 +
    2 * (A.a00 * A.a01 + A.a10 * A.a11 + A.a20 * A.a21 + A.a30 * A.a31) ^ 2 +
    2 * (A.a00 * A.a02 + A.a10 * A.a12 + A.a20 * A.a22 + A.a30 * A.a32) ^ 2 +
    2 * (A.a00 * A.a03 + A.a10 * A.a13 + A.a20 * A.a23 + A.a30 * A.a33) ^ 2 +
    2 * (A.a01 * A.a02 + A.a11 * A.a12 + A.a21 * A.a22 + A.a31 * A.a32) ^ 2 +
    2 * (A.a01 * A.a03 + A.a11 * A.a13 + A.a21 * A.a23 + A.a31 * A.a33) ^ 2 +
    2 * (A.a02 * A.a03 + A.a12 * A.a13 + A.a22 * A.a23 + A.a32 * A.a33) ^ 2 =
    (A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 + A.a03 ^ 2 - K) ^ 2 +
    (A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 + A.a13 ^ 2 - K) ^ 2 +
    (A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 + A.a23 ^ 2 - K) ^ 2 +
    (A.a30 ^ 2 + A.a31 ^ 2 + A.a32 ^ 2 + A.a33 ^ 2 - K) ^ 2 +
    2 * (A.a00 * A.a10 + A.a01 * A.a11 + A.a02 * A.a12 + A.a03 * A.a13) ^ 2 +
    2 * (A.a00 * A.a20 + A.a01 * A.a21 + A.a02 * A.a22 + A.a03 * A.a23) ^ 2 +
    2 * (A.a00 * A.a30 + A.a01 * A.a31 + A.a02 * A.a32 + A.a03 * A.a33) ^ 2 +
    2 * (A.a10 * A.a20 + A.a11 * A.a21 + A.a12 * A.a22 + A.a13 * A.a23) ^ 2 +
    2 * (A.a10 * A.a30 + A.a11 * A.a31 + A.a12 * A.a32 + A.a13 * A.a33) ^ 2 +
    2 * (A.a20 * A.a30 + A.a21 * A.a31 + A.a22 * A.a32 + A.a23 * A.a33) ^ 2 := by
  ring

private theorem ten_weighted_sq_eq_zero {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ y₅ y₆ : ℤ}
    (h : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 +
      2 * y₁ ^ 2 + 2 * y₂ ^ 2 + 2 * y₃ ^ 2 + 2 * y₄ ^ 2 + 2 * y₅ ^ 2 + 2 * y₆ ^ 2 = 0) :
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧
    y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0 ∧ y₄ = 0 ∧ y₅ = 0 ∧ y₆ = 0 := by
  have hx1 := sq_nonneg x₁; have hx2 := sq_nonneg x₂
  have hx3 := sq_nonneg x₃; have hx4 := sq_nonneg x₄
  have hy1 := sq_nonneg y₁; have hy2 := sq_nonneg y₂; have hy3 := sq_nonneg y₃
  have hy4 := sq_nonneg y₄; have hy5 := sq_nonneg y₅; have hy6 := sq_nonneg y₆
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩

/-- Row-orthogonality of a `4 × 4` integer matrix implies column-orthogonality of the same norm. -/
theorem isColOrthogonal4x4_of_isRowOrthogonal4x4 {A : Square4x4} {K : ℤ}
    (h : IsRowOrthogonal4x4 A K) : IsColOrthogonal4x4 A K := by
  rcases h with ⟨hr0, hr1, hr2, hr3, ho01, ho02, ho03, ho12, ho13, ho23⟩
  have hdu := gram_frobenius_duality_4x4 A K
  have hrhs :
      (A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 + A.a03 ^ 2 - K) ^ 2 +
      (A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 + A.a13 ^ 2 - K) ^ 2 +
      (A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 + A.a23 ^ 2 - K) ^ 2 +
      (A.a30 ^ 2 + A.a31 ^ 2 + A.a32 ^ 2 + A.a33 ^ 2 - K) ^ 2 +
      2 * (A.a00 * A.a10 + A.a01 * A.a11 + A.a02 * A.a12 + A.a03 * A.a13) ^ 2 +
      2 * (A.a00 * A.a20 + A.a01 * A.a21 + A.a02 * A.a22 + A.a03 * A.a23) ^ 2 +
      2 * (A.a00 * A.a30 + A.a01 * A.a31 + A.a02 * A.a32 + A.a03 * A.a33) ^ 2 +
      2 * (A.a10 * A.a20 + A.a11 * A.a21 + A.a12 * A.a22 + A.a13 * A.a23) ^ 2 +
      2 * (A.a10 * A.a30 + A.a11 * A.a31 + A.a12 * A.a32 + A.a13 * A.a33) ^ 2 +
      2 * (A.a20 * A.a30 + A.a21 * A.a31 + A.a22 * A.a32 + A.a23 * A.a33) ^ 2 = 0 := by
    rw [hr0, hr1, hr2, hr3, ho01, ho02, ho03, ho12, ho13, ho23]; ring
  rcases ten_weighted_sq_eq_zero (hdu.trans hrhs) with
    ⟨c0, c1, c2, c3, co01, co02, co03, co12, co13, co23⟩
  unfold IsColOrthogonal4x4 IsRowOrthogonal4x4 Square4x4.transpose; dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, co01, co02, co03, co12, co13, co23⟩

/-- Squaring any row-orthogonal `4 × 4` integer matrix entrywise yields a `4 × 4` semi-magic square
of squares with sum `K`. -/
theorem entrySq_isSemiMagicSum4x4_of_rowOrthogonal {A : Square4x4} {K : ℤ}
    (h : IsRowOrthogonal4x4 A K) : IsSemiMagicSum4x4 A.entrySq K := by
  have hc := isColOrthogonal4x4_of_isRowOrthogonal4x4 h
  rcases h with ⟨hr0, hr1, hr2, hr3, _, _, _, _, _, _⟩
  rcases hc with ⟨hc0, hc1, hc2, hc3, _, _, _, _, _, _⟩
  exact ⟨hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3⟩

/-! ## 3. Euler's 1770 General 8-Parameter Quaternion / Four-Square `4 × 4` Identity -/

/-- Euler's 1770 8-parameter `4 × 4` quaternion/four-square orthogonal matrix `E(a,b,c,d,p,q,r,s)`,
arising as a row/column permutation of `L(a,b,c,d) * R(p,q,r,s)` for quaternion left-multiplication
by `a + b i + c j + d k` and right-multiplication by `p + q i + r j + s k`. -/
def eulerQuaternionMatrix4x4 (a b c d p q r s : ℤ) : Square4x4 :=
  ⟨-a * s - b * r - c * q + d * p,  a * r - b * s + c * p + d * q,
    a * q - b * p - c * s - d * r,  a * p + b * q - c * r + d * s,
    a * p - b * q + c * r + d * s,  a * q + b * p + c * s - d * r,
   -a * r - b * s + c * p - d * q,  a * s - b * r - c * q - d * p,
    a * r - b * s - c * p - d * q,  a * s + b * r - c * q + d * p,
    a * p + b * q + c * r - d * s, -a * q + b * p - c * s - d * r,
   -a * q - b * p + c * s - d * r,  a * p - b * q - c * r - d * s,
   -a * s + b * r - c * q - d * p, -a * r - b * s - c * p + d * q⟩

/-- Entrywise square of `eulerQuaternionMatrix4x4`: Euler's 8-parameter `4 × 4` grid of squares. -/
def eulerParamSquare4x4 (a b c d p q r s : ℤ) : Square4x4 :=
  (eulerQuaternionMatrix4x4 a b c d p q r s).entrySq

/-- First bilinear diagonal obstruction `D₁ = (ab - cd)(pq + rs)`. -/
def eulerDiagObstruction1 (a b c d p q r s : ℤ) : ℤ := (a * b - c * d) * (p * q + r * s)

/-- Second bilinear diagonal obstruction `D₂ = (ac - bd)(pr + qs) + (bc - ad)(ps + qr)`. -/
def eulerDiagObstruction2 (a b c d p q r s : ℤ) : ℤ :=
  (a * c - b * d) * (p * r + q * s) + (b * c - a * d) * (p * s + q * r)

/-- **Euler's 8-Parameter Orthogonal Matrix Theorem**: all 4 rows of `eulerQuaternionMatrix4x4` are
pairwise orthogonal with common squared norm `(a² + b² + c² + d²)(p² + q² + r² + s²)`. -/
theorem eulerQuaternionMatrix4x4_rowOrthogonal (a b c d p q r s : ℤ) :
    IsRowOrthogonal4x4 (eulerQuaternionMatrix4x4 a b c d p q r s)
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) := by
  unfold IsRowOrthogonal4x4 eulerQuaternionMatrix4x4; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- All 4 columns of `eulerQuaternionMatrix4x4` are likewise pairwise orthogonal of squared norm
`(a² + b² + c² + d²)(p² + q² + r² + s²)`. -/
theorem eulerQuaternionMatrix4x4_colOrthogonal (a b c d p q r s : ℤ) :
    IsColOrthogonal4x4 (eulerQuaternionMatrix4x4 a b c d p q r s)
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) :=
  isColOrthogonal4x4_of_isRowOrthogonal4x4
    (eulerQuaternionMatrix4x4_rowOrthogonal a b c d p q r s)

/-- **Euler's General 8-Parameter `4 × 4` Semi-Magic Identity**: for ALL `(a,b,c,d,p,q,r,s) ∈ ℤ⁸`,
all 4 rows and all 4 columns of `eulerParamSquare4x4` sum to `(a²+b²+c²+d²)(p²+q²+r²+s²)`. -/
theorem eulerParamSquare4x4_isSemiMagicSum4x4 (a b c d p q r s : ℤ) :
    IsSemiMagicSum4x4 (eulerParamSquare4x4 a b c d p q r s)
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) :=
  entrySq_isSemiMagicSum4x4_of_rowOrthogonal
    (eulerQuaternionMatrix4x4_rowOrthogonal a b c d p q r s)

/-- Every entry of `eulerParamSquare4x4` is a perfect square in `ℤ`. -/
theorem eulerParamSquare4x4_allSquares (a b c d p q r s : ℤ) :
    ∀ x ∈ (eulerParamSquare4x4 a b c d p q r s).toList, IsSquareInt x := by
  intro x hx
  unfold eulerParamSquare4x4 Square4x4.entrySq Square4x4.toList at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- Exact main-diagonal and anti-diagonal sums of `eulerParamSquare4x4` in terms of `D₁` and `D₂`. -/
theorem eulerParamSquare4x4_diag_sums (a b c d p q r s : ℤ) :
    let S := eulerParamSquare4x4 a b c d p q r s
    let N := (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)
    let D₁ := eulerDiagObstruction1 a b c d p q r s
    let D₂ := eulerDiagObstruction2 a b c d p q r s
    S.a00 + S.a11 + S.a22 + S.a33 = N + 4 * (D₁ + D₂) ∧
    S.a03 + S.a12 + S.a21 + S.a30 = N + 4 * (D₁ - D₂) := by
  dsimp only [eulerParamSquare4x4, eulerQuaternionMatrix4x4, Square4x4.entrySq,
    eulerDiagObstruction1, eulerDiagObstruction2]
  exact ⟨by ring, by ring⟩

/-- **Euler's 8-Parameter Full `4 × 4` Magic Square Criterion**: `eulerParamSquare4x4` satisfies the
full 10-line `IsMagicSum4x4` with sum `(a²+b²+c²+d²)(p²+q²+r²+s²)` iff `D₁ = 0 ∧ D₂ = 0`. -/
theorem eulerParamSquare4x4_isMagicSum4x4_iff (a b c d p q r s : ℤ) :
    IsMagicSum4x4 (eulerParamSquare4x4 a b c d p q r s)
        ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) ↔
      eulerDiagObstruction1 a b c d p q r s = 0 ∧
      eulerDiagObstruction2 a b c d p q r s = 0 := by
  rw [isMagicSum4x4_iff_semiMagic_and_diags]
  have hsemi := eulerParamSquare4x4_isSemiMagicSum4x4 a b c d p q r s
  rcases eulerParamSquare4x4_diag_sums a b c d p q r s with ⟨hd1, hd2⟩
  exact ⟨fun ⟨_, hm1, hm2⟩ => ⟨by linarith, by linarith⟩,
         fun ⟨hD1, hD2⟩ => ⟨hsemi, by linarith, by linarith⟩⟩

/-! ## 4. Euler's 1770 `4 × 4` Magic Square of 16 Strictly Distinct Positive Squares (`M = 8515`) -/

/-- Positive integer square roots of Euler's 1770 `4 × 4` magic square (`gcd = 1`). -/
def euler1770Roots4x4 : Square4x4 :=
  ⟨68, 29, 41, 37, 17, 31, 79, 32, 59, 28, 23, 61, 11, 77, 8, 49⟩

/-- Euler's 1770 `4 × 4` magic square of 16 strictly distinct positive squares (`M = 8515`):
`[[4624, 841, 1681, 1369], [289, 961, 6241, 1024], [3481, 784, 529, 3721], [121, 5929, 64, 2401]]`. -/
def euler1770Square4x4 : Square4x4 := euler1770Roots4x4.entrySq

/-- Euler's 1770 square arises directly from `eulerParamSquare4x4` at `(2, -6, -4, 3)` (`65`) and
`(0, -5, -5, 9)` (`131`), with `D₁ = 0`, `D₂ = 0`, and magic sum `65 * 131 = 8515`. -/
theorem euler1770Square4x4_eq_eulerParam :
    euler1770Square4x4 = eulerParamSquare4x4 2 (-6) (-4) 3 0 (-5) (-5) 9 := rfl

/-- All 4 rows, 4 columns, and both main diagonals of `euler1770Square4x4` sum to `8515`. -/
theorem euler1770Square4x4_isMagicSum4x4 : IsMagicSum4x4 euler1770Square4x4 8515 := by
  rw [euler1770Square4x4_eq_eulerParam]
  have hN : ((2 : ℤ) ^ 2 + (-6) ^ 2 + (-4) ^ 2 + 3 ^ 2) *
      ((0 : ℤ) ^ 2 + (-5) ^ 2 + (-5) ^ 2 + 9 ^ 2) = 8515 := by norm_num
  rw [← hN, eulerParamSquare4x4_isMagicSum4x4_iff]
  unfold eulerDiagObstruction1 eulerDiagObstruction2; norm_num

/-- All 16 entries of `euler1770Square4x4` are pairwise distinct. -/
theorem euler1770Square4x4_allDistinct : AllDistinct4x4 euler1770Square4x4 := by
  unfold AllDistinct4x4 euler1770Square4x4 euler1770Roots4x4 Square4x4.entrySq Square4x4.toList
  decide

/-- All 16 entries of `euler1770Square4x4` are strictly positive perfect squares. -/
theorem euler1770Square4x4_allPositiveSquares : AllPositiveSquares4x4 euler1770Square4x4 := by
  intro x hx
  simp only [euler1770Square4x4, euler1770Roots4x4, Square4x4.entrySq, Square4x4.toList,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 68, by norm_num⟩
  · exact ⟨by norm_num, 29, by norm_num⟩
  · exact ⟨by norm_num, 41, by norm_num⟩
  · exact ⟨by norm_num, 37, by norm_num⟩
  · exact ⟨by norm_num, 17, by norm_num⟩
  · exact ⟨by norm_num, 31, by norm_num⟩
  · exact ⟨by norm_num, 79, by norm_num⟩
  · exact ⟨by norm_num, 32, by norm_num⟩
  · exact ⟨by norm_num, 59, by norm_num⟩
  · exact ⟨by norm_num, 28, by norm_num⟩
  · exact ⟨by norm_num, 23, by norm_num⟩
  · exact ⟨by norm_num, 61, by norm_num⟩
  · exact ⟨by norm_num, 11, by norm_num⟩
  · exact ⟨by norm_num, 77, by norm_num⟩
  · exact ⟨by norm_num,  8, by norm_num⟩
  · exact ⟨by norm_num, 49, by norm_num⟩

/-- `euler1770Square4x4` is a valid `4 × 4` magic square of 16 distinct positive squares. -/
theorem euler1770Square4x4_isMagic4x4OfSquares : IsMagic4x4OfSquares euler1770Square4x4 :=
  ⟨⟨8515, euler1770Square4x4_isMagicSum4x4⟩,
   euler1770Square4x4_allDistinct, euler1770Square4x4_allPositiveSquares⟩

/-- **Headline Theorem**: There exists a `4 × 4` magic square of 16 strictly distinct positive
squares (`M = 8515`). -/
theorem exists_4x4_magic_square_of_16_distinct_pos_squares :
    ∃ S : Square4x4, IsMagic4x4OfSquares S :=
  ⟨euler1770Square4x4, euler1770Square4x4_isMagic4x4OfSquares⟩

/-- Unpacked existential witness theorem specifying the exact magic sum `M = 8515`. -/
theorem exists_4x4_magic_square_8515 :
    ∃ S : Square4x4, IsMagicSum4x4 S 8515 ∧ AllDistinct4x4 S ∧ AllPositiveSquares4x4 S :=
  ⟨euler1770Square4x4, euler1770Square4x4_isMagicSum4x4,
   euler1770Square4x4_allDistinct, euler1770Square4x4_allPositiveSquares⟩

/-- Injective infinite family of `4 × 4` magic squares of 16 distinct positive squares. -/
theorem infinite_family_4x4_magic_squares_of_16_distinct_pos_squares :
    ∃ f : ℕ → Square4x4, Function.Injective f ∧ ∀ n : ℕ, IsMagic4x4OfSquares (f n) := by
  refine ⟨fun n => euler1770Square4x4.scale (((n : ℤ) + 1) ^ 2), ?_, ?_⟩
  · intro m n hmn
    have h00 : ((m : ℤ) + 1) ^ 2 * 4624 = ((n : ℤ) + 1) ^ 2 * 4624 :=
      congrArg Square4x4.a00 hmn
    have hsq : ((m : ℤ) + 1) ^ 2 = ((n : ℤ) + 1) ^ 2 := by linarith
    have hfac : ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ) + 2) =
        ((m : ℤ) + 1) ^ 2 - ((n : ℤ) + 1) ^ 2 := by ring
    have hdiff : ((m : ℤ) - (n : ℤ)) * ((m : ℤ) + (n : ℤ) + 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hsub | hsum <;> omega
  · intro n
    exact scale_sq_preserves_magic4x4OfSquares (by omega) euler1770Square4x4_isMagic4x4OfSquares

end MagicSquared.Geometry.FourByFourEulerMagicSquares

export MagicSquared.Geometry.FourByFourEulerMagicSquares (
  Square4x4
  IsSemiMagicSum4x4
  IsMagicSum4x4
  AllDistinct4x4
  AllPositiveSquares4x4
  IsMagic4x4OfSquares
  eulerQuaternionMatrix4x4
  eulerParamSquare4x4
  euler1770Roots4x4
  euler1770Square4x4
  euler1770Square4x4_isMagic4x4OfSquares
  exists_4x4_magic_square_of_16_distinct_pos_squares
)
