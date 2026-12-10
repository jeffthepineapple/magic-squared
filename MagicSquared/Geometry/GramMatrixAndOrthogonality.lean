import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.FourAPAndMoments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Frobenius Gram Matrix, Orthogonal Magic Basis, and Parseval–Bessel Geometry

Viewing `Square3x3` as `ℤ^{3×3}` with the Frobenius inner product `frobInner A B = ∑ A_{ij} B_{ij}`
and squared norm `frobNormSq A = frobInner A A`, the 3-dimensional Lucas magic subspace is spanned
by three canonical integer magic squares:
- `ones3x3   = lucasSquare 1 0 0` (`‖ones3x3‖_F² = 9`),
- `uBasis3x3 = lucasSquare 0 1 0` (`‖uBasis3x3‖_F² = 6`),
- `vBasis3x3 = lucasSquare 0 0 1` (`‖vBasis3x3‖_F² = 6`).

They are **pairwise Frobenius-orthogonal** (`Gram = diag(9, 6, 6)`, `det = 324 = 18²`). We prove
the orthogonal basis expansion `lucasSquare C u v = C • ones3x3 + u • uBasis3x3 + v • vBasis3x3`,
linear independence, Parseval's identity `frobNormSq (lucasSquare C u v) = 9*C^2 + 6*u^2 + 6*v^2`,
Frobenius Cauchy–Schwarz (with equality criterion), 1D/2D/3D Cauchy–Schwarz & Bessel projection
inequalities, characterization of `IsMagicSum` via Bessel equality, and the sharp norm envelope
`9 * S.a11 ^ 2 + 60 ≤ frobNormSq S < 15 * S.a11 ^ 2` on `IsMagicSquareOfSquares S`.
-/

namespace MagicSquared.Geometry.GramMatrixAndOrthogonality

/-! ## 1. Module Operations on `Square3x3` and Frobenius Inner Product -/

/-- The `3×3` zero matrix. -/
def zero3x3 : Square3x3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Entry-wise addition of two `3×3` integer grids. -/
def add3x3 (A B : Square3x3) : Square3x3 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a02 + B.a02,
   A.a10 + B.a10, A.a11 + B.a11, A.a12 + B.a12,
   A.a20 + B.a20, A.a21 + B.a21, A.a22 + B.a22⟩

/-- Entry-wise negation of a `3×3` integer grid. -/
def neg3x3 (A : Square3x3) : Square3x3 :=
  ⟨-A.a00, -A.a01, -A.a02, -A.a10, -A.a11, -A.a12, -A.a20, -A.a21, -A.a22⟩

/-- Entry-wise subtraction of two `3×3` integer grids. -/
def sub3x3 (A B : Square3x3) : Square3x3 :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a02 - B.a02,
   A.a10 - B.a10, A.a11 - B.a11, A.a12 - B.a12,
   A.a20 - B.a20, A.a21 - B.a21, A.a22 - B.a22⟩

/-- Entry-wise integer scalar multiplication on `Square3x3`. -/
def smul3x3 (c : ℤ) (A : Square3x3) : Square3x3 :=
  ⟨c * A.a00, c * A.a01, c * A.a02,
   c * A.a10, c * A.a11, c * A.a12,
   c * A.a20, c * A.a21, c * A.a22⟩

scoped instance : Zero Square3x3 := ⟨zero3x3⟩
scoped instance : Add Square3x3 := ⟨add3x3⟩
scoped instance : Neg Square3x3 := ⟨neg3x3⟩
scoped instance : Sub Square3x3 := ⟨sub3x3⟩
scoped instance : SMul ℤ Square3x3 := ⟨smul3x3⟩

@[simp] private theorem add_def (A B : Square3x3) : A + B = add3x3 A B := rfl
@[simp] private theorem sub_def (A B : Square3x3) : A - B = sub3x3 A B := rfl
@[simp] private theorem smul_def (c : ℤ) (A : Square3x3) : c • A = smul3x3 c A := rfl

/-- The Frobenius inner product `⟨A, B⟩_F = ∑_{i,j} A_{ij} B_{ij}` on `Square3x3`. -/
def frobInner (A B : Square3x3) : ℤ :=
  A.a00 * B.a00 + A.a01 * B.a01 + A.a02 * B.a02 +
  A.a10 * B.a10 + A.a11 * B.a11 + A.a12 * B.a12 +
  A.a20 * B.a20 + A.a21 * B.a21 + A.a22 * B.a22

/-- The squared Frobenius norm `‖A‖_F² = frobInner A A` on `Square3x3`. -/
def frobNormSq (A : Square3x3) : ℤ := frobInner A A

theorem frobInner_comm (A B : Square3x3) : frobInner A B = frobInner B A := by
  dsimp [frobInner]; ring

theorem frobInner_add_left (A₁ A₂ B : Square3x3) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [add_def]; dsimp [add3x3, frobInner]; ring

theorem frobInner_add_right (A B₁ B₂ : Square3x3) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [add_def]; dsimp [add3x3, frobInner]; ring

theorem frobInner_sub_left (A₁ A₂ B : Square3x3) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp only [sub_def]; dsimp [sub3x3, frobInner]; ring

theorem frobInner_sub_right (A B₁ B₂ : Square3x3) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp only [sub_def]; dsimp [sub3x3, frobInner]; ring

theorem frobInner_smul_left (c : ℤ) (A B : Square3x3) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [smul_def]; dsimp [smul3x3, frobInner]; ring

theorem frobInner_smul_right (c : ℤ) (A B : Square3x3) :
    frobInner A (c • B) = c * frobInner A B := by
  simp only [smul_def]; dsimp [smul3x3, frobInner]; ring

/-- `frobNormSq A` equals the sum of the squares of all 9 entries of `A`. -/
theorem frobNormSq_eq_sum_sq (A : Square3x3) :
    frobNormSq A =
      A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 +
      A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 +
      A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 := by
  dsimp [frobNormSq, frobInner]; ring

/-- `toList` form of `frobNormSq`. -/
theorem frobNormSq_eq_toList_sum_sq (A : Square3x3) :
    frobNormSq A = (A.toList.map (· ^ 2)).sum := by
  dsimp [frobNormSq, frobInner, Square3x3.toList]; ring

/-- Non-negativity of the squared Frobenius norm. -/
theorem frobNormSq_nonneg (A : Square3x3) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq]
  have h00 := sq_nonneg A.a00; have h01 := sq_nonneg A.a01; have h02 := sq_nonneg A.a02
  have h10 := sq_nonneg A.a10; have h11 := sq_nonneg A.a11; have h12 := sq_nonneg A.a12
  have h20 := sq_nonneg A.a20; have h21 := sq_nonneg A.a21; have h22 := sq_nonneg A.a22
  linarith

/-- Positive-definiteness of `frobNormSq`: `‖A‖_F² = 0` if and only if `A = zero3x3`. -/
theorem frobNormSq_eq_zero_iff (A : Square3x3) : frobNormSq A = 0 ↔ A = zero3x3 := by
  constructor
  · intro h
    rw [frobNormSq_eq_sum_sq] at h
    have h00 := sq_nonneg A.a00; have h01 := sq_nonneg A.a01; have h02 := sq_nonneg A.a02
    have h10 := sq_nonneg A.a10; have h11 := sq_nonneg A.a11; have h12 := sq_nonneg A.a12
    have h20 := sq_nonneg A.a20; have h21 := sq_nonneg A.a21; have h22 := sq_nonneg A.a22
    cases A; dsimp [zero3x3] at *; congr 1 <;> nlinarith
  · rintro rfl; rfl

/-- Polarization / binomial expansion for `frobNormSq (A + B)`. -/
theorem frobNormSq_add (A B : Square3x3) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  simp only [add_def]; dsimp [add3x3, frobNormSq, frobInner]; ring

/-- Dihedral `D₄` operations preserve the Frobenius inner product (`O(9)` isometries). -/
theorem frobInner_d4_invariance (A B : Square3x3) :
    frobInner A.transpose B.transpose = frobInner A B ∧
    frobInner A.reflectH B.reflectH = frobInner A B ∧
    frobInner A.reflectV B.reflectV = frobInner A B ∧
    frobInner A.rot90 B.rot90 = frobInner A B := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [frobInner, Square3x3.transpose, Square3x3.reflectH, Square3x3.reflectV, Square3x3.rot90] <;>
    ring

/-! ## 2. Canonical Orthogonal Basis of Magic Matrices & Diagonal Gram Matrix -/

/-- The all-ones basis magic square `lucasSquare 1 0 0`. -/
def ones3x3 : Square3x3 := lucasSquare 1 0 0

/-- The first traceless Lucas step basis magic square `lucasSquare 0 1 0`. -/
def uBasis3x3 : Square3x3 := lucasSquare 0 1 0

/-- The second traceless Lucas step basis magic square `lucasSquare 0 0 1`. -/
def vBasis3x3 : Square3x3 := lucasSquare 0 0 1

theorem frobNormSq_ones3x3 : frobNormSq ones3x3 = 9 := rfl
theorem frobNormSq_uBasis3x3 : frobNormSq uBasis3x3 = 6 := rfl
theorem frobNormSq_vBasis3x3 : frobNormSq vBasis3x3 = 6 := rfl
theorem frobInner_ones_uBasis : frobInner ones3x3 uBasis3x3 = 0 := rfl
theorem frobInner_ones_vBasis : frobInner ones3x3 vBasis3x3 = 0 := rfl
theorem frobInner_uBasis_vBasis : frobInner uBasis3x3 vBasis3x3 = 0 := rfl
theorem frobInner_uBasis_ones : frobInner uBasis3x3 ones3x3 = 0 := rfl
theorem frobInner_vBasis_ones : frobInner vBasis3x3 ones3x3 = 0 := rfl
theorem frobInner_vBasis_uBasis : frobInner vBasis3x3 uBasis3x3 = 0 := rfl

/-- Complete `3×3` Gram matrix of `(ones3x3, uBasis3x3, vBasis3x3)`: strictly diagonal `diag(9, 6, 6)`. -/
theorem magic_basis_gram_matrix :
    frobNormSq ones3x3 = 9 ∧ frobNormSq uBasis3x3 = 6 ∧ frobNormSq vBasis3x3 = 6 ∧
    frobInner ones3x3 uBasis3x3 = 0 ∧ frobInner ones3x3 vBasis3x3 = 0 ∧
    frobInner uBasis3x3 vBasis3x3 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The Gram determinant of `(ones3x3, uBasis3x3, vBasis3x3)` equals `9 * 6 * 6 = 324 = 18 ^ 2`. -/
theorem magic_basis_gram_det :
    frobNormSq ones3x3 * frobNormSq uBasis3x3 * frobNormSq vBasis3x3 = 324 := rfl

/-! ## 3. Orthogonal Basis Decomposition, Coordinates, and Parseval's Identity -/

/-- Every Lucas magic square decomposes into the orthogonal basis `(ones3x3, uBasis3x3, vBasis3x3)`. -/
theorem lucasSquare_eq_basis_sum (C u v : ℤ) :
    lucasSquare C u v = C • ones3x3 + u • uBasis3x3 + v • vBasis3x3 := by
  simp only [add_def, smul_def]
  dsimp [add3x3, smul3x3, lucasSquare, ones3x3, uBasis3x3, vBasis3x3]
  congr 1 <;> ring

/-- Orthogonal Fourier projection of `lucasSquare C u v` onto `ones3x3` yields `9 * C`. -/
theorem frobInner_lucas_ones3x3 (C u v : ℤ) :
    frobInner (lucasSquare C u v) ones3x3 = 9 * C := by
  dsimp [frobInner, lucasSquare, ones3x3]; ring

/-- Orthogonal Fourier projection of `lucasSquare C u v` onto `uBasis3x3` yields `6 * u`. -/
theorem frobInner_lucas_uBasis3x3 (C u v : ℤ) :
    frobInner (lucasSquare C u v) uBasis3x3 = 6 * u := by
  dsimp [frobInner, lucasSquare, uBasis3x3]; ring

/-- Orthogonal Fourier projection of `lucasSquare C u v` onto `vBasis3x3` yields `6 * v`. -/
theorem frobInner_lucas_vBasis3x3 (C u v : ℤ) :
    frobInner (lucasSquare C u v) vBasis3x3 = 6 * v := by
  dsimp [frobInner, lucasSquare, vBasis3x3]; ring

/-- `ℤ`-linear independence of `(ones3x3, uBasis3x3, vBasis3x3)`. -/
theorem magic_basis_linear_independent (C u v : ℤ) :
    C • ones3x3 + u • uBasis3x3 + v • vBasis3x3 = zero3x3 ↔ C = 0 ∧ u = 0 ∧ v = 0 := by
  rw [← lucasSquare_eq_basis_sum]
  constructor
  · intro h
    have hC : frobInner (lucasSquare C u v) ones3x3 = frobInner zero3x3 ones3x3 := by rw [h]
    have hu : frobInner (lucasSquare C u v) uBasis3x3 = frobInner zero3x3 uBasis3x3 := by rw [h]
    have hv : frobInner (lucasSquare C u v) vBasis3x3 = frobInner zero3x3 vBasis3x3 := by rw [h]
    rw [frobInner_lucas_ones3x3] at hC
    rw [frobInner_lucas_uBasis3x3] at hu
    rw [frobInner_lucas_vBasis3x3] at hv
    dsimp [frobInner, zero3x3, ones3x3, uBasis3x3, vBasis3x3, lucasSquare] at hC hu hv
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Polarized Parseval identity: Frobenius inner product of any two Lucas magic squares. -/
theorem frobInner_lucasSquare (C₁ u₁ v₁ C₂ u₂ v₂ : ℤ) :
    frobInner (lucasSquare C₁ u₁ v₁) (lucasSquare C₂ u₂ v₂) =
      9 * C₁ * C₂ + 6 * u₁ * u₂ + 6 * v₁ * v₂ := by
  dsimp [frobInner, lucasSquare]; ring

/-- **Parseval's Identity for Lucas Magic Squares**:
`frobNormSq (lucasSquare C u v) = 9 * C ^ 2 + 6 * u ^ 2 + 6 * v ^ 2`. -/
theorem parseval_lucasSquare (C u v : ℤ) :
    frobNormSq (lucasSquare C u v) = 9 * C ^ 2 + 6 * u ^ 2 + 6 * v ^ 2 := by
  rw [frobNormSq_eq_sum_sq, lucas_sum_of_squares]; ring

/-- **Parseval's Identity for General `3×3` Magic Squares**: for any `S` with `IsMagicSum S M`,
`frobNormSq S = 9 * S.a11 ^ 2 + 6 * (S.a22 - S.a11) ^ 2 + 6 * (S.a20 - S.a11) ^ 2`. -/
theorem parseval_of_isMagicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    frobNormSq S = 9 * S.a11 ^ 2 + 6 * (S.a22 - S.a11) ^ 2 + 6 * (S.a20 - S.a11) ^ 2 := by
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp h).2
  conv_lhs => rw [hS]
  exact parseval_lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)

/-! ## 4. Cauchy–Schwarz, Orthogonal Projection, and Bessel Inequalities -/

private theorem sub3x3_eq_zero_iff (X Y : Square3x3) : X - Y = zero3x3 ↔ X = Y := by
  cases X; cases Y
  simp only [sub_def]
  dsimp [sub3x3, zero3x3]
  constructor
  · intro h; injection h with h1 h2 h3 h4 h5 h6 h7 h8 h9; congr 1 <;> linarith
  · intro h; injection h with h1 h2 h3 h4 h5 h6 h7 h8 h9; congr 1 <;> linarith

/-- Exact algebraic Cauchy–Schwarz residual identity on `Square3x3`. -/
theorem frobNormSq_cauchy_residual (A B : Square3x3) :
    frobNormSq ((frobNormSq B) • A - (frobInner A B) • B) =
      frobNormSq B * (frobNormSq A * frobNormSq B - (frobInner A B) ^ 2) := by
  simp only [sub_def, smul_def]
  dsimp [sub3x3, smul3x3, frobNormSq, frobInner]; ring

/-- **Frobenius Cauchy–Schwarz Inequality**: `(frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B`. -/
theorem frob_cauchy_schwarz (A B : Square3x3) :
    (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  by_cases hB : frobNormSq B = 0
  · have hB0 : B = zero3x3 := (frobNormSq_eq_zero_iff B).mp hB
    subst hB0
    dsimp [frobNormSq, frobInner, zero3x3]; linarith
  · have hBpos : 0 < frobNormSq B := lt_of_le_of_ne (frobNormSq_nonneg B) (Ne.symm hB)
    have hres := frobNormSq_nonneg ((frobNormSq B) • A - (frobInner A B) • B)
    rw [frobNormSq_cauchy_residual] at hres
    nlinarith

/-- **Cauchy–Schwarz Equality Criterion**: `(frobInner A B) ^ 2 = frobNormSq A * frobNormSq B`
iff `(frobNormSq B) • A = (frobInner A B) • B` and `(frobNormSq A) • B = (frobInner A B) • A`. -/
theorem frob_cauchy_schwarz_eq_iff (A B : Square3x3) :
    (frobInner A B) ^ 2 = frobNormSq A * frobNormSq B ↔
      (frobNormSq B) • A = (frobInner A B) • B ∧
      (frobNormSq A) • B = (frobInner A B) • A := by
  constructor
  · intro heq
    have hres1 : frobNormSq ((frobNormSq B) • A - (frobInner A B) • B) = 0 := by
      rw [frobNormSq_cauchy_residual, heq]; ring
    have hres2 : frobNormSq ((frobNormSq A) • B - (frobInner B A) • A) = 0 := by
      rw [frobNormSq_cauchy_residual, frobInner_comm B A, heq]; ring
    rw [frobInner_comm B A] at hres2
    exact ⟨(sub3x3_eq_zero_iff _ _).mp ((frobNormSq_eq_zero_iff _).mp hres1),
           (sub3x3_eq_zero_iff _ _).mp ((frobNormSq_eq_zero_iff _).mp hres2)⟩
  · rintro ⟨h1, _⟩
    by_cases hB : frobNormSq B = 0
    · have hB0 : B = zero3x3 := (frobNormSq_eq_zero_iff B).mp hB
      subst hB0; dsimp [frobNormSq, frobInner, zero3x3]; ring
    · have hBpos : 0 < frobNormSq B := lt_of_le_of_ne (frobNormSq_nonneg B) (Ne.symm hB)
      have h0 : frobNormSq ((frobNormSq B) • A - (frobInner A B) • B) = 0 :=
        (frobNormSq_eq_zero_iff _).mpr ((sub3x3_eq_zero_iff _ _).mpr h1)
      rw [frobNormSq_cauchy_residual] at h0
      nlinarith

/-- **1D Projection Inequality onto `ones3x3`** (9-entry QM–AM). -/
theorem ones_projection_le (A : Square3x3) :
    (frobInner A ones3x3) ^ 2 ≤ 9 * frobNormSq A := by
  have h := frob_cauchy_schwarz A ones3x3; rw [frobNormSq_ones3x3] at h; linarith

/-- **1D Projection Inequality onto `uBasis3x3`**. -/
theorem uBasis_projection_le (A : Square3x3) :
    (frobInner A uBasis3x3) ^ 2 ≤ 6 * frobNormSq A := by
  have h := frob_cauchy_schwarz A uBasis3x3; rw [frobNormSq_uBasis3x3] at h; linarith

/-- **1D Projection Inequality onto `vBasis3x3`**. -/
theorem vBasis_projection_le (A : Square3x3) :
    (frobInner A vBasis3x3) ^ 2 ≤ 6 * frobNormSq A := by
  have h := frob_cauchy_schwarz A vBasis3x3; rw [frobNormSq_vBasis3x3] at h; linarith

/-- Exact `18`-scaled orthogonal projection (`lcm(9, 6, 6) = 18`) onto the 3D magic subspace. -/
def magicProj18 (A : Square3x3) : Square3x3 :=
  (2 * frobInner A ones3x3) • ones3x3 +
  (3 * frobInner A uBasis3x3) • uBasis3x3 +
  (3 * frobInner A vBasis3x3) • vBasis3x3

/-- Exact `18`-scaled orthogonal residual `(18 : ℤ) • A - magicProj18 A`. -/
def magicResid18 (A : Square3x3) : Square3x3 := (18 : ℤ) • A - magicProj18 A

/-- `magicProj18 A` lies in the Lucas magic subspace as an explicit `lucasSquare`. -/
theorem magicProj18_eq_lucasSquare (A : Square3x3) :
    magicProj18 A =
      lucasSquare (2 * frobInner A ones3x3) (3 * frobInner A uBasis3x3)
        (3 * frobInner A vBasis3x3) := by
  rw [lucasSquare_eq_basis_sum]; rfl

/-- `magicResid18 A` is Frobenius-orthogonal to `ones3x3`, `uBasis3x3`, `vBasis3x3`, and `magicProj18 A`. -/
theorem magicResid18_orthogonal (A : Square3x3) :
    frobInner (magicResid18 A) ones3x3 = 0 ∧
    frobInner (magicResid18 A) uBasis3x3 = 0 ∧
    frobInner (magicResid18 A) vBasis3x3 = 0 ∧
    frobInner (magicProj18 A) (magicResid18 A) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [magicResid18, magicProj18, sub_def, add_def, smul_def];
     dsimp [frobInner, sub3x3, add3x3, smul3x3, ones3x3, uBasis3x3, vBasis3x3, lucasSquare];
     ring)

/-- **Pythagorean Decomposition of `ℤ^{3×3}`** along the 3D magic subspace and its 6D complement. -/
theorem pythagorean_magic_decomposition (A : Square3x3) :
    324 * frobNormSq A =
      18 * (2 * (frobInner A ones3x3) ^ 2 + 3 * (frobInner A uBasis3x3) ^ 2 +
            3 * (frobInner A vBasis3x3) ^ 2) +
      frobNormSq (magicResid18 A) := by
  simp only [magicResid18, magicProj18, sub_def, add_def, smul_def]
  dsimp [frobNormSq, frobInner, sub3x3, add3x3, smul3x3, ones3x3, uBasis3x3, vBasis3x3, lucasSquare]
  ring

/-- **3D Magic Subspace Bessel / Cauchy–Schwarz Projection Inequality**. -/
theorem magic_subspace_bessel_le (A : Square3x3) :
    2 * (frobInner A ones3x3) ^ 2 + 3 * (frobInner A uBasis3x3) ^ 2 +
      3 * (frobInner A vBasis3x3) ^ 2 ≤ 18 * frobNormSq A := by
  have hpyth := pythagorean_magic_decomposition A
  have hres := frobNormSq_nonneg (magicResid18 A)
  linarith

/-- **2D Traceless Step-Subspace Projection Inequality**. -/
theorem uv_subspace_projection_le (A : Square3x3) :
    (frobInner A uBasis3x3) ^ 2 + (frobInner A vBasis3x3) ^ 2 ≤ 6 * frobNormSq A := by
  have hb := magic_subspace_bessel_le A
  have h0 := sq_nonneg (frobInner A ones3x3)
  linarith

/-- **Bessel Equality Characterizes Magic Squares**: equality holds in `magic_subspace_bessel_le`
if and only if `∃ M, IsMagicSum A M`. -/
theorem magic_subspace_bessel_eq_iff_isMagicSum (A : Square3x3) :
    2 * (frobInner A ones3x3) ^ 2 + 3 * (frobInner A uBasis3x3) ^ 2 +
      3 * (frobInner A vBasis3x3) ^ 2 = 18 * frobNormSq A ↔
      ∃ M : ℤ, IsMagicSum A M := by
  have hpyth := pythagorean_magic_decomposition A
  constructor
  · intro heq
    have hres0 : frobNormSq (magicResid18 A) = 0 := by linarith
    have hmz : magicResid18 A = zero3x3 := (frobNormSq_eq_zero_iff _).mp hres0
    have h18 : smul3x3 18 A = magicProj18 A :=
      (sub3x3_eq_zero_iff ((18 : ℤ) • A) (magicProj18 A)).mp hmz
    have hproj_magic : IsMagicSum (magicProj18 A) (3 * (2 * frobInner A ones3x3)) := by
      rw [magicProj18_eq_lucasSquare]
      exact lucasSquare_isMagicSum _ _ _
    rw [← h18] at hproj_magic
    rcases hproj_magic with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
    dsimp [smul3x3] at hr0 hr1 hr2 hc0 hc1 hc2 hd0 hd1
    refine ⟨3 * A.a11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨M, hM⟩
    have hA : A = lucasSquare A.a11 (A.a22 - A.a11) (A.a20 - A.a11) :=
      ((isMagic_iff_lucas A M).mp hM).2
    rw [hA, frobInner_lucas_ones3x3, frobInner_lucas_uBasis3x3,
      frobInner_lucas_vBasis3x3, parseval_lucasSquare]
    ring

/-! ## 5. Sharp Frobenius Norm Bounds on Distinct and Square Magic Squares -/

/-- Every distinct `3×3` Lucas magic square satisfies `10 ≤ u ^ 2 + v ^ 2` (attained by Lo Shu)
and `9 * C ^ 2 + 60 ≤ frobNormSq (lucasSquare C u v)`. -/
theorem distinct_lucas_frobNormSq_ge (C u v : ℤ) (hd : AllDistinct (lucasSquare C u v)) :
    10 ≤ u ^ 2 + v ^ 2 ∧ 9 * C ^ 2 + 60 ≤ frobNormSq (lucasSquare C u v) := by
  rcases (distinct_lucas_iff C u v).mp hd with ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
  have hsq1 : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := fun x hx => by
    rcases le_or_gt x 0 with _ | _
    · have : x ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ x := by omega
      nlinarith
  have hu1 := hsq1 u hu; have hv1 := hsq1 v hv
  have huv10 : 10 ≤ u ^ 2 + v ^ 2 := by
    by_contra hlt
    have hub : -2 ≤ u ∧ u ≤ 2 := ⟨by
      by_contra hc
      have : u ≤ -3 := by omega
      nlinarith, by
      by_contra hc
      have : 3 ≤ u := by omega
      nlinarith⟩
    have hvb : -2 ≤ v ∧ v ≤ 2 := ⟨by
      by_contra hc
      have : v ≤ -3 := by omega
      nlinarith, by
      by_contra hc
      have : 3 ≤ v := by omega
      nlinarith⟩
    omega
  refine ⟨huv10, ?_⟩
  rw [parseval_lucasSquare]; linarith

/-- **Sharp Frobenius Norm Envelope on `IsMagicSquareOfSquares`**: any `3×3` magic square of
9 distinct positive squares satisfies `9 * S.a11 ^ 2 + 60 ≤ frobNormSq S < 15 * S.a11 ^ 2`. -/
theorem magicSquareOfSquares_frobNormSq_bounds (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    9 * S.a11 ^ 2 + 60 ≤ frobNormSq S ∧ frobNormSq S < 15 * S.a11 ^ 2 := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  set C := S.a11; set u := S.a22 - S.a11; set v := S.a20 - S.a11
  have hS : S = lucasSquare C u v := ((isMagic_iff_lucas S M).mp hM).2
  have hlow := (distinct_lucas_frobNormSq_ge C u v (hS ▸ hdist)).2
  have hp01 := (hpos (lucasSquare C u v).a01 (hS ▸ by simp [Square3x3.toList, lucasSquare])).1
  have hp21 := (hpos (lucasSquare C u v).a21 (hS ▸ by simp [Square3x3.toList, lucasSquare])).1
  have hp10 := (hpos (lucasSquare C u v).a10 (hS ▸ by simp [Square3x3.toList, lucasSquare])).1
  have hp12 := (hpos (lucasSquare C u v).a12 (hS ▸ by simp [Square3x3.toList, lucasSquare])).1
  have hprod1 : 0 < (C + u + v) * (C - u - v) := mul_pos hp01 hp21
  have hprod2 : 0 < (C + u - v) * (C - u + v) := mul_pos hp10 hp12
  have huv_lt : u ^ 2 + v ^ 2 < C ^ 2 := by nlinarith
  rw [hS]; refine ⟨hlow, ?_⟩; rw [parseval_lucasSquare]; linarith

end MagicSquared.Geometry.GramMatrixAndOrthogonality
