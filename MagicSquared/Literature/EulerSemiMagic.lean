import MagicSquared.Core.Basic
import MagicSquared.Core.LineDependence
import MagicSquared.Core.Primitive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Euler's Semi-Magic Squares of Squares and Orthogonal Matrix Parametrization

This file formalizes the semi-magic relaxation of `IsMagicSquareOfSquares`:
1. `IsSemiMagicSum`: all 3 rows and all 3 columns sum to `M`, with uniqueness and symmetry lemmas.
2. `entrySq_isSemiMagicSum_of_rowOrthogonal`: via the polynomial Frobenius Gram duality identity
   `gram_frobenius_duality` (`‖A Aᵀ - K I₃‖_F² = ‖Aᵀ A - K I₃‖_F²`), any 3×3 integer matrix whose
   rows are pairwise orthogonal of squared norm `K` has pairwise orthogonal columns of squared norm
   `K`, so its entrywise square `entrySq A` satisfies `IsSemiMagicSum (entrySq A) K`.
3. `eulerSemiMagicParam`: Euler's 1770 4-parameter quaternion / `SO(3)` rotation family giving
   `IsSemiMagicSum (eulerSemiMagicParam a b c d) ((a² + b² + c² + d²)²)`.
4. `eulerSemiMagicSquare`: minimal 9-distinct-positive-square witness (`M = 3249 = 57²`, diagonals
   `2208` and `6849`), proving `exists_semi_magic_nine_distinct_pos_squares`.
-/

namespace MagicSquared.Literature.EulerSemiMagic

/-! ## 1. Semi-Magic Predicate and Symmetries -/

/-- Semi-magic sum predicate: all 3 rows and all 3 columns sum to `M`
(relaxing the two diagonal conditions of `IsMagicSum`). -/
def IsSemiMagicSum (S : Square3x3) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 = M ∧
  S.a10 + S.a11 + S.a12 = M ∧
  S.a20 + S.a21 + S.a22 = M ∧
  S.a00 + S.a10 + S.a20 = M ∧
  S.a01 + S.a11 + S.a21 = M ∧
  S.a02 + S.a12 + S.a22 = M

/-- A 3×3 semi-magic square of 9 distinct positive perfect squares. -/
def IsSemiMagicSquareOfSquares (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsSemiMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S

/-- Every magic square sum is in particular a semi-magic square sum. -/
theorem isSemiMagicSum_of_isMagicSum {S : Square3x3} {M : ℤ} (h : IsMagicSum S M) :
    IsSemiMagicSum S M := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, _hd0, _hd1⟩
  exact ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩

/-- `IsMagicSum` decomposes into `IsSemiMagicSum` plus the two diagonal equations. -/
theorem isMagicSum_iff_isSemiMagicSum_and_diags (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔
      IsSemiMagicSum S M ∧
      S.a00 + S.a11 + S.a22 = M ∧
      S.a02 + S.a11 + S.a20 = M := by
  unfold IsMagicSum IsSemiMagicSum
  tauto

/-- The semi-magic sum of a `Square3x3` is uniquely determined (by Row 0). -/
theorem semiMagicSum_unique {S : Square3x3} {M₁ M₂ : ℤ}
    (h₁ : IsSemiMagicSum S M₁) (h₂ : IsSemiMagicSum S M₂) : M₁ = M₂ := by
  linarith [h₁.1, h₂.1]

/-- The sum of all 9 entries of a semi-magic square with sum `M` is `3 * M`. -/
theorem semiMagicSum_total_sum {S : Square3x3} {M : ℤ} (h : IsSemiMagicSum S M) :
    S.toList.sum = 3 * M := by
  rcases h with ⟨hr0, hr1, hr2, _, _, _⟩
  simp only [Square3x3.toList, List.sum_cons, List.sum_nil]
  linarith

/-- Horizontal reflection preserves `IsSemiMagicSum`. -/
theorem reflectH_preserves_semiMagicSum (S : Square3x3) (M : ℤ) (h : IsSemiMagicSum S M) :
    IsSemiMagicSum S.reflectH M := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square3x3.reflectH] <;> linarith

/-- Matrix transpose preserves `IsSemiMagicSum`. -/
theorem transpose_preserves_semiMagicSum (S : Square3x3) (M : ℤ) (h : IsSemiMagicSum S M) :
    IsSemiMagicSum S.transpose M := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square3x3.transpose] <;> linarith

/-- 90° clockwise rotation preserves `IsSemiMagicSum`. -/
theorem rot90_preserves_semiMagicSum (S : Square3x3) (M : ℤ) (h : IsSemiMagicSum S M) :
    IsSemiMagicSum S.rot90 M := by
  rw [Square3x3.rot90_eq_reflectH_transpose]
  exact reflectH_preserves_semiMagicSum _ M (transpose_preserves_semiMagicSum S M h)

/-- Swapping Column 1 and Column 2 of a `Square3x3` (a semi-magic symmetry not in `D₄`). -/
def swapCol12 (S : Square3x3) : Square3x3 :=
  ⟨S.a00, S.a02, S.a01, S.a10, S.a12, S.a11, S.a20, S.a22, S.a21⟩

/-- Swapping Columns 1 and 2 preserves `IsSemiMagicSum`. -/
theorem swapCol12_preserves_semiMagicSum (S : Square3x3) (M : ℤ) (h : IsSemiMagicSum S M) :
    IsSemiMagicSum (swapCol12 S) M := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [swapCol12] <;> linarith

/-! ## 2. Scaled-Orthogonal Matrices and Entrywise-Squared Semi-Magic Identity -/

/-- Entrywise square of a 3×3 integer matrix. -/
def entrySq (A : Square3x3) : Square3x3 :=
  ⟨A.a00 ^ 2, A.a01 ^ 2, A.a02 ^ 2, A.a10 ^ 2, A.a11 ^ 2, A.a12 ^ 2,
   A.a20 ^ 2, A.a21 ^ 2, A.a22 ^ 2⟩

/-- The 3 rows of `A` are pairwise orthogonal and each has squared Euclidean norm `K`
(`A * Aᵀ = K * I₃`). -/
def IsRowOrthogonalNorm (A : Square3x3) (K : ℤ) : Prop :=
  A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 = K ∧
  A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 = K ∧
  A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 = K ∧
  A.a00 * A.a10 + A.a01 * A.a11 + A.a02 * A.a12 = 0 ∧
  A.a00 * A.a20 + A.a01 * A.a21 + A.a02 * A.a22 = 0 ∧
  A.a10 * A.a20 + A.a11 * A.a21 + A.a12 * A.a22 = 0

/-- The 3 columns of `A` are pairwise orthogonal and each has squared Euclidean norm `K`
(`Aᵀ * A = K * I₃`). -/
def IsColOrthogonalNorm (A : Square3x3) (K : ℤ) : Prop :=
  IsRowOrthogonalNorm A.transpose K

/-- Exact polynomial Frobenius-norm duality `‖Aᵀ A - K I₃‖_F² = ‖A Aᵀ - K I₃‖_F²` over `ℤ`
(with off-diagonal Gram entries weighted twice since `Aᵀ A` and `A Aᵀ` are symmetric). -/
theorem gram_frobenius_duality (A : Square3x3) (K : ℤ) :
    (A.a00 ^ 2 + A.a10 ^ 2 + A.a20 ^ 2 - K) ^ 2 +
    (A.a01 ^ 2 + A.a11 ^ 2 + A.a21 ^ 2 - K) ^ 2 +
    (A.a02 ^ 2 + A.a12 ^ 2 + A.a22 ^ 2 - K) ^ 2 +
    2 * (A.a00 * A.a01 + A.a10 * A.a11 + A.a20 * A.a21) ^ 2 +
    2 * (A.a00 * A.a02 + A.a10 * A.a12 + A.a20 * A.a22) ^ 2 +
    2 * (A.a01 * A.a02 + A.a11 * A.a12 + A.a21 * A.a22) ^ 2 =
    (A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 - K) ^ 2 +
    (A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 - K) ^ 2 +
    (A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 - K) ^ 2 +
    2 * (A.a00 * A.a10 + A.a01 * A.a11 + A.a02 * A.a12) ^ 2 +
    2 * (A.a00 * A.a20 + A.a01 * A.a21 + A.a02 * A.a22) ^ 2 +
    2 * (A.a10 * A.a20 + A.a11 * A.a21 + A.a12 * A.a22) ^ 2 := by
  ring

private theorem six_weighted_sq_eq_zero {x₁ x₂ x₃ y₁ y₂ y₃ : ℤ}
    (h : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + 2 * y₁ ^ 2 + 2 * y₂ ^ 2 + 2 * y₃ ^ 2 = 0) :
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0 := by
  have hx1 := sq_nonneg x₁; have hx2 := sq_nonneg x₂; have hx3 := sq_nonneg x₃
  have hy1 := sq_nonneg y₁; have hy2 := sq_nonneg y₂; have hy3 := sq_nonneg y₃
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩

/-- Any 3×3 integer matrix with pairwise orthogonal rows of squared norm `K` automatically has
pairwise orthogonal columns of squared norm `K`. -/
theorem isColOrthogonalNorm_of_isRowOrthogonalNorm {A : Square3x3} {K : ℤ}
    (h : IsRowOrthogonalNorm A K) : IsColOrthogonalNorm A K := by
  rcases h with ⟨hr0, hr1, hr2, ho01, ho02, ho12⟩
  have hdu := gram_frobenius_duality A K
  have hrhs :
      (A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 - K) ^ 2 +
      (A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 - K) ^ 2 +
      (A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 - K) ^ 2 +
      2 * (A.a00 * A.a10 + A.a01 * A.a11 + A.a02 * A.a12) ^ 2 +
      2 * (A.a00 * A.a20 + A.a01 * A.a21 + A.a02 * A.a22) ^ 2 +
      2 * (A.a10 * A.a20 + A.a11 * A.a21 + A.a12 * A.a22) ^ 2 = 0 := by
    rw [hr0, hr1, hr2, ho01, ho02, ho12]
    ring
  rcases six_weighted_sq_eq_zero (hdu.trans hrhs) with ⟨c0, c1, c2, co01, co02, co12⟩
  unfold IsColOrthogonalNorm IsRowOrthogonalNorm Square3x3.transpose
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, co01, co02, co12⟩

/-- Row-orthogonality with norm `K` is equivalent to column-orthogonality with norm `K`. -/
theorem isRowOrthogonalNorm_iff_isColOrthogonalNorm (A : Square3x3) (K : ℤ) :
    IsRowOrthogonalNorm A K ↔ IsColOrthogonalNorm A K := by
  constructor
  · exact isColOrthogonalNorm_of_isRowOrthogonalNorm
  · intro h
    exact isColOrthogonalNorm_of_isRowOrthogonalNorm h

/-- **Euler's Orthogonal-Matrix Semi-Magic Theorem**: For any 3×3 integer matrix `A` whose rows
are pairwise orthogonal with common squared norm `K` (in particular, any integer-scaled `SO(3)`
or `O(3)` matrix), squaring `A` entrywise yields a semi-magic square of squares with sum `K`. -/
theorem entrySq_isSemiMagicSum_of_rowOrthogonal {A : Square3x3} {K : ℤ}
    (h : IsRowOrthogonalNorm A K) : IsSemiMagicSum (entrySq A) K := by
  have hc := isColOrthogonalNorm_of_isRowOrthogonalNorm h
  rcases h with ⟨hr0, hr1, hr2, _, _, _⟩
  rcases hc with ⟨hc0, hc1, hc2, _, _, _⟩
  exact ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩

/-! ## 3. Euler's 1770 4-Parameter Quaternion / `SO(3)` Family -/

/-- Euler–Rodrigues integer rotation matrix parameterized by `(a, b, c, d) ∈ ℤ⁴`
(scaled by `a² + b² + c² + d²`). -/
def eulerRotationMatrix (a b c d : ℤ) : Square3x3 :=
  ⟨a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c),
   2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b),
   2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2⟩

/-- Euler's 4-parameter semi-magic square of squares: entrywise square of `eulerRotationMatrix`. -/
def eulerSemiMagicParam (a b c d : ℤ) : Square3x3 :=
  entrySq (eulerRotationMatrix a b c d)

/-- The rows of `eulerRotationMatrix a b c d` are pairwise orthogonal of squared norm
`(a² + b² + c² + d²)²`. -/
theorem eulerRotationMatrix_rowOrthogonal (a b c d : ℤ) :
    IsRowOrthogonalNorm (eulerRotationMatrix a b c d) ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) := by
  unfold IsRowOrthogonalNorm eulerRotationMatrix
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The columns of `eulerRotationMatrix a b c d` are pairwise orthogonal of squared norm
`(a² + b² + c² + d²)²`. -/
theorem eulerRotationMatrix_colOrthogonal (a b c d : ℤ) :
    IsColOrthogonalNorm (eulerRotationMatrix a b c d) ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) :=
  isColOrthogonalNorm_of_isRowOrthogonalNorm (eulerRotationMatrix_rowOrthogonal a b c d)

/-- `eulerRotationMatrix a b c d` has determinant `(a² + b² + c² + d²)³` (`SO(3)` orientation). -/
theorem eulerRotationMatrix_det (a b c d : ℤ) :
    let R := eulerRotationMatrix a b c d
    R.a00 * (R.a11 * R.a22 - R.a12 * R.a21) -
    R.a01 * (R.a10 * R.a22 - R.a12 * R.a20) +
    R.a02 * (R.a10 * R.a21 - R.a11 * R.a20) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 3 := by
  dsimp only [eulerRotationMatrix]
  ring

/-- **Euler's 4-Parameter Semi-Magic Square of Squares Identity**: all 3 rows and all 3 columns of
`eulerSemiMagicParam a b c d` sum to `(a² + b² + c² + d²)²`. -/
theorem eulerSemiMagicParam_isSemiMagicSum (a b c d : ℤ) :
    IsSemiMagicSum (eulerSemiMagicParam a b c d) ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) :=
  entrySq_isSemiMagicSum_of_rowOrthogonal (eulerRotationMatrix_rowOrthogonal a b c d)

/-- Every entry of `eulerSemiMagicParam a b c d` is a perfect square in `ℤ`. -/
theorem eulerSemiMagicParam_allSquares (a b c d : ℤ) :
    ∀ x ∈ (eulerSemiMagicParam a b c d).toList, IsSquareInt x := by
  intro x hx
  unfold eulerSemiMagicParam entrySq Square3x3.toList at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-! ## 4. Concrete Minimal 9-Distinct-Square Witness (`M = 3249 = 57²`) -/

/-- Positive integer square roots of the minimal 9-distinct-square Euler semi-magic square. -/
def eulerSemiMagicRootSquare : RootSquare3x3 :=
  ⟨4, 23, 52, 32, 44, 17, 47, 28, 16⟩

/-- Underlying signed orthogonal integer matrix (`Q Qᵀ = 57² I₃ = 3249 I₃`) whose entrywise
square is `eulerSemiMagicSquare`. -/
def eulerSemiMagicSignedMatrix : Square3x3 :=
  ⟨4, 23, 52, 32, -44, 17, 47, 28, -16⟩

/-- Euler's 3×3 semi-magic square of 9 distinct positive squares with semi-magic sum `3249 = 57²`:
`[[16, 529, 2704], [1024, 1936, 289], [2209, 784, 256]]`. -/
def eulerSemiMagicSquare : Square3x3 :=
  ⟨16, 529, 2704, 1024, 1936, 289, 2209, 784, 256⟩

/-- Squaring `eulerSemiMagicRootSquare` entrywise yields `eulerSemiMagicSquare`. -/
theorem eulerSemiMagicRootSquare_toSquare :
    eulerSemiMagicRootSquare.toSquare = eulerSemiMagicSquare := rfl

/-- Squaring `eulerSemiMagicSignedMatrix` entrywise yields `eulerSemiMagicSquare`. -/
theorem eulerSemiMagicSignedMatrix_entrySq :
    entrySq eulerSemiMagicSignedMatrix = eulerSemiMagicSquare := rfl

/-- `eulerSemiMagicSignedMatrix` has pairwise orthogonal rows of squared norm `3249 = 57²`. -/
theorem eulerSemiMagicSignedMatrix_rowOrthogonal :
    IsRowOrthogonalNorm eulerSemiMagicSignedMatrix 3249 := by
  unfold IsRowOrthogonalNorm eulerSemiMagicSignedMatrix
  norm_num

/-- `eulerSemiMagicSquare` arises directly from Euler's 4-parameter family at `(5, 6, 7, -2)`
upon swapping Columns 1 and 2 and dividing out the common square factor `2² = 4`. -/
theorem eulerSemiMagicSquare_from_param :
    swapCol12 (eulerSemiMagicParam 5 6 7 (-2)) = eulerSemiMagicSquare.scale 4 := rfl

/-- All 9 roots of `eulerSemiMagicRootSquare` are strictly positive. -/
theorem eulerSemiMagicRootSquare_allPos : eulerSemiMagicRootSquare.AllPos := by
  unfold RootSquare3x3.AllPos eulerSemiMagicRootSquare
  norm_num

/-- `eulerSemiMagicRootSquare` is primitive (`gcd = 1`). -/
theorem eulerSemiMagicRootSquare_isPrimitive : eulerSemiMagicRootSquare.IsPrimitive := by
  rw [RootSquare3x3.isPrimitive_iff_gcd9_eq_one]
  rfl

/-- Every entry of `eulerSemiMagicSquare` is a positive perfect square. -/
theorem eulerSemiMagicSquare_allPositiveSquares : AllPositiveSquares eulerSemiMagicSquare := by
  rw [← eulerSemiMagicRootSquare_toSquare]
  exact RootSquare3x3.allPositiveSquares_toSquare eulerSemiMagicRootSquare_allPos

/-- All 9 entries of `eulerSemiMagicSquare` are pairwise distinct. -/
theorem eulerSemiMagicSquare_allDistinct : AllDistinct eulerSemiMagicSquare := by
  unfold AllDistinct eulerSemiMagicSquare Square3x3.toList
  decide

/-- All 3 rows and all 3 columns of `eulerSemiMagicSquare` sum to `3249 = 57²`. -/
theorem eulerSemiMagicSquare_isSemiMagicSum : IsSemiMagicSum eulerSemiMagicSquare 3249 :=
  entrySq_isSemiMagicSum_of_rowOrthogonal eulerSemiMagicSignedMatrix_rowOrthogonal

/-- The main diagonal of `eulerSemiMagicSquare` sums to `2208 ≠ 3249`. -/
theorem eulerSemiMagicSquare_mainDiag_sum :
    eulerSemiMagicSquare.a00 + eulerSemiMagicSquare.a11 + eulerSemiMagicSquare.a22 = 2208 ∧
    eulerSemiMagicSquare.a00 + eulerSemiMagicSquare.a11 + eulerSemiMagicSquare.a22 ≠ 3249 := by
  norm_num [eulerSemiMagicSquare]

/-- The anti-diagonal of `eulerSemiMagicSquare` sums to `6849 ≠ 3249`. -/
theorem eulerSemiMagicSquare_antiDiag_sum :
    eulerSemiMagicSquare.a02 + eulerSemiMagicSquare.a11 + eulerSemiMagicSquare.a20 = 6849 ∧
    eulerSemiMagicSquare.a02 + eulerSemiMagicSquare.a11 + eulerSemiMagicSquare.a20 ≠ 3249 := by
  norm_num [eulerSemiMagicSquare]

/-- Full 8-line sum vector of `eulerSemiMagicSquare`: 6 lines at `3249`, diagonals `2208` and `6849`. -/
theorem eulerSemiMagicSquare_lineSums :
    eulerSemiMagicSquare.lineSums = [3249, 3249, 3249, 3249, 3249, 3249, 2208, 6849] := rfl

/-- Exactly 6 of the 8 line sums of `eulerSemiMagicSquare` equal `3249`. -/
theorem eulerSemiMagicSquare_lineSums_count :
    eulerSemiMagicSquare.lineSums.countP (fun x => x = 3249) = 6 := rfl

/-- `eulerSemiMagicSquare` is not a full 8-line magic square for any sum `M`. -/
theorem eulerSemiMagicSquare_no_magicSum : ¬ ∃ M : ℤ, IsMagicSum eulerSemiMagicSquare M := by
  rintro ⟨M, hM⟩
  have h3249 : M = 3249 :=
    semiMagicSum_unique (isSemiMagicSum_of_isMagicSum hM) eulerSemiMagicSquare_isSemiMagicSum
  subst h3249
  exact eulerSemiMagicSquare_mainDiag_sum.2 hM.2.2.2.2.2.2.1

/-- `eulerSemiMagicSquare` is not an 8-line `IsMagicSquareOfSquares`. -/
theorem eulerSemiMagicSquare_not_isMagicSquareOfSquares :
    ¬ IsMagicSquareOfSquares eulerSemiMagicSquare :=
  fun h => eulerSemiMagicSquare_no_magicSum h.1

/-- `eulerSemiMagicSquare` satisfies `IsSemiMagicSquareOfSquares`. -/
theorem eulerSemiMagicSquare_isSemiMagicSquareOfSquares :
    IsSemiMagicSquareOfSquares eulerSemiMagicSquare :=
  ⟨⟨3249, eulerSemiMagicSquare_isSemiMagicSum⟩,
    eulerSemiMagicSquare_allDistinct, eulerSemiMagicSquare_allPositiveSquares⟩

/-- **Headline Existence Theorem**: Relaxing the two diagonal conditions of `IsMagicSquareOfSquares`
admits a 3×3 semi-magic square of 9 distinct positive perfect squares. -/
theorem exists_semi_magic_nine_distinct_pos_squares :
    ∃ S : Square3x3, (∃ M : ℤ, IsSemiMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S :=
  ⟨eulerSemiMagicSquare, eulerSemiMagicSquare_isSemiMagicSquareOfSquares⟩

/-- Strengthened sharpness witness: primitive 9-distinct-positive-square semi-magic square with
square semi-magic sum `57² = 3249` and no 8-line magic sum. -/
theorem exists_semi_magic_not_magic_nine_distinct_pos_squares :
    ∃ S : Square3x3, IsSemiMagicSum S (57 ^ 2) ∧ AllDistinct S ∧
      AllPositiveSquares S ∧ ¬ ∃ M : ℤ, IsMagicSum S M :=
  ⟨eulerSemiMagicSquare, by simpa using eulerSemiMagicSquare_isSemiMagicSum,
    eulerSemiMagicSquare_allDistinct, eulerSemiMagicSquare_allPositiveSquares,
    eulerSemiMagicSquare_no_magicSum⟩

end MagicSquared.Literature.EulerSemiMagic

export MagicSquared.Literature.EulerSemiMagic
  (IsSemiMagicSum eulerSemiMagicSquare exists_semi_magic_nine_distinct_pos_squares)
