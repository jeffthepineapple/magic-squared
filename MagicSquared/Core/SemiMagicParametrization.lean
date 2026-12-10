import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Semi-Magic Parametrization, Diagonal Obstruction, and Orthogonal Decomposition

This file develops the exact `ℤ`-linear theory of `3 × 3` semi-magic squares and their relation to
the 3-parameter `lucasSquare` magic family:

1. **`IsSemiMagic`**: all 3 rows and all 3 columns of `S : Square3x3` equal `M`, together with sum
   uniqueness, total sum `3 * M`, 5-of-6 line sufficiency, and `ℤ`-module closure.
2. **Exact 5-Parameter `ℤ`-Linear Parametrization** (`semiMagicParam`):
   `(M, a00, a01, a10, a11) ↦ S` bijectively and `ℤ`-linearly parametrizes all semi-magic `3 × 3`
   integer squares (`isSemiMagic_iff_eq_semiMagicParam`, `semiMagicParam_injective`).
3. **Exact 2-Dimensional Diagonal Obstruction** (`diagObstruction`):
   `δ(S, M) = (S.a00 + S.a11 + S.a22 - M, S.a02 + S.a11 + S.a20 - M)` vanishes on a semi-magic
   square iff `IsMagicSum S M`, satisfies `δ₁ + δ₂ = 3 * S.a11 - M`, and surjects onto `ℤ × ℤ`.
4. **Orthogonal Decomposition into `lucasSquare` + Semi-Magic Kernel** (`semiMagicKernel`):
   Under the Frobenius inner product `frobDot`, the orthogonal complement of `{lucasSquare C u v}`
   inside the semi-magic space is generated over `ℤ` by the 2-parameter centrally symmetric zero-sum
   semi-magic kernel `semiMagicKernel p q` (`isSemiMagic_ortho_lucas_iff_semiMagicKernel`). Every
   semi-magic square satisfies the exact orthogonal decomposition of `6 • S`
   (`semiMagic_orthogonal_decomposition_mul_six`), an exact integrality criterion
   (`semiMagic_integral_orthogonal_decomposition_iff`), and a Parseval identity
   (`semiMagic_parseval_identity`).
-/

namespace MagicSquared.Core.SemiMagicParametrization

/-! ## 1. `ℤ`-Linear Structure and Frobenius Inner Product on `Square3x3` -/

/-- The zero `3 × 3` integer grid. -/
def sqZero : Square3x3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Entrywise addition of `3 × 3` integer grids. -/
def sqAdd (A B : Square3x3) : Square3x3 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a02 + B.a02,
   A.a10 + B.a10, A.a11 + B.a11, A.a12 + B.a12,
   A.a20 + B.a20, A.a21 + B.a21, A.a22 + B.a22⟩

/-- Entrywise subtraction of `3 × 3` integer grids. -/
def sqSub (A B : Square3x3) : Square3x3 :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a02 - B.a02,
   A.a10 - B.a10, A.a11 - B.a11, A.a12 - B.a12,
   A.a20 - B.a20, A.a21 - B.a21, A.a22 - B.a22⟩

/-- Entrywise negation of a `3 × 3` integer grid. -/
def sqNeg (A : Square3x3) : Square3x3 :=
  ⟨-A.a00, -A.a01, -A.a02, -A.a10, -A.a11, -A.a12, -A.a20, -A.a21, -A.a22⟩

/-- Entrywise scalar multiplication by `k : ℤ`. -/
def sqSmul (k : ℤ) (A : Square3x3) : Square3x3 :=
  ⟨k * A.a00, k * A.a01, k * A.a02,
   k * A.a10, k * A.a11, k * A.a12,
   k * A.a20, k * A.a21, k * A.a22⟩

/-- Standard Frobenius inner product on `Square3x3` (`ℤ⁹`). -/
def frobDot (A B : Square3x3) : ℤ :=
  A.a00 * B.a00 + A.a01 * B.a01 + A.a02 * B.a02 +
  A.a10 * B.a10 + A.a11 * B.a11 + A.a12 * B.a12 +
  A.a20 * B.a20 + A.a21 * B.a21 + A.a22 * B.a22

/-- Squared Frobenius norm `‖A‖_F² = ⟨A, A⟩`. -/
def frobNormSq (A : Square3x3) : ℤ := frobDot A A

theorem frobDot_comm (A B : Square3x3) : frobDot A B = frobDot B A := by
  dsimp [frobDot]; ring

theorem frobDot_sqAdd_left (A₁ A₂ B : Square3x3) :
    frobDot (sqAdd A₁ A₂) B = frobDot A₁ B + frobDot A₂ B := by
  dsimp [frobDot, sqAdd]; ring

theorem frobDot_sqAdd_right (A B₁ B₂ : Square3x3) :
    frobDot A (sqAdd B₁ B₂) = frobDot A B₁ + frobDot A B₂ := by
  dsimp [frobDot, sqAdd]; ring

theorem frobDot_sqSub_left (A₁ A₂ B : Square3x3) :
    frobDot (sqSub A₁ A₂) B = frobDot A₁ B - frobDot A₂ B := by
  dsimp [frobDot, sqSub]; ring

theorem frobDot_sqSmul_left (k : ℤ) (A B : Square3x3) :
    frobDot (sqSmul k A) B = k * frobDot A B := by
  dsimp [frobDot, sqSmul]; ring

theorem frobDot_sqSmul_right (k : ℤ) (A B : Square3x3) :
    frobDot A (sqSmul k B) = k * frobDot A B := by
  dsimp [frobDot, sqSmul]; ring

theorem frobNormSq_nonneg (A : Square3x3) : 0 ≤ frobNormSq A := by
  have h00 := sq_nonneg A.a00; have h01 := sq_nonneg A.a01; have h02 := sq_nonneg A.a02
  have h10 := sq_nonneg A.a10; have h11 := sq_nonneg A.a11; have h12 := sq_nonneg A.a12
  have h20 := sq_nonneg A.a20; have h21 := sq_nonneg A.a21; have h22 := sq_nonneg A.a22
  dsimp [frobNormSq, frobDot]; linarith

theorem frobNormSq_eq_zero_iff (A : Square3x3) : frobNormSq A = 0 ↔ A = sqZero := by
  constructor
  · intro h
    have h00 := sq_nonneg A.a00; have h01 := sq_nonneg A.a01; have h02 := sq_nonneg A.a02
    have h10 := sq_nonneg A.a10; have h11 := sq_nonneg A.a11; have h12 := sq_nonneg A.a12
    have h20 := sq_nonneg A.a20; have h21 := sq_nonneg A.a21; have h22 := sq_nonneg A.a22
    have heq : A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2 + A.a10 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2 +
        A.a20 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2 = 0 := by
      dsimp [frobNormSq, frobDot] at h; linarith
    cases A; dsimp [sqZero] at *
    exact congrArg9 Square3x3.mk
      (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp (by linarith))
      (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp (by linarith))
      (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp (by linarith))
      (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp (by linarith))
      (sq_eq_zero_iff.mp (by linarith))
  · rintro rfl; rfl
where
  congrArg9 {α : Type} (f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α)
      {x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 : ℤ}
      (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) (h5 : x5 = y5)
      (h6 : x6 = y6) (h7 : x7 = y7) (h8 : x8 = y8) (h9 : x9 = y9) :
      f x1 x2 x3 x4 x5 x6 x7 x8 x9 = f y1 y2 y3 y4 y5 y6 y7 y8 y9 := by
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

/-- Pythagorean identity for Frobenius-orthogonal grids. -/
theorem frobNormSq_sqAdd_of_ortho {A B : Square3x3} (horth : frobDot A B = 0) :
    frobNormSq (sqAdd A B) = frobNormSq A + frobNormSq B := by
  have hba : frobDot B A = 0 := by rw [frobDot_comm, horth]
  dsimp [frobNormSq]
  rw [frobDot_sqAdd_left, frobDot_sqAdd_right, frobDot_sqAdd_right, horth, hba]; ring

/-! ## 2. Semi-Magic Predicate and 5-Parameter `ℤ`-Linear Parametrization -/

/-- Semi-magic predicate: all 3 rows and all 3 columns of `S` sum to `M`. -/
def IsSemiMagic (S : Square3x3) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧ S.a20 + S.a21 + S.a22 = M ∧
  S.a00 + S.a10 + S.a20 = M ∧ S.a01 + S.a11 + S.a21 = M ∧ S.a02 + S.a12 + S.a22 = M

/-- Every magic square with sum `M` is semi-magic with sum `M`. -/
theorem isSemiMagic_of_isMagicSum {S : Square3x3} {M : ℤ} (h : IsMagicSum S M) :
    IsSemiMagic S M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Every `lucasSquare C u v` is semi-magic with sum `3 * C`. -/
theorem lucasSquare_isSemiMagic (C u v : ℤ) : IsSemiMagic (lucasSquare C u v) (3 * C) :=
  isSemiMagic_of_isMagicSum (lucasSquare_isMagicSum C u v)

/-- The semi-magic sum `M` of `S` is uniquely determined. -/
theorem isSemiMagic_unique {S : Square3x3} {M₁ M₂ : ℤ}
    (h₁ : IsSemiMagic S M₁) (h₂ : IsSemiMagic S M₂) : M₁ = M₂ := by
  linarith [h₁.1, h₂.1]

/-- The sum of all 9 entries of a semi-magic square with sum `M` equals `3 * M`. -/
theorem isSemiMagic_total_sum {S : Square3x3} {M : ℤ} (h : IsSemiMagic S M) :
    S.toList.sum = 3 * M := by
  rcases h with ⟨hr0, hr1, hr2, _, _, _⟩
  simp only [Square3x3.toList, List.sum_cons, List.sum_nil]; linarith

/-- Because the 3 row sums and 3 column sums have equal total, 5 of the 6 equations force the 6th. -/
theorem isSemiMagic_iff_rows_and_two_cols (S : Square3x3) (M : ℤ) :
    IsSemiMagic S M ↔
      S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧ S.a20 + S.a21 + S.a22 = M ∧
      S.a00 + S.a10 + S.a20 = M ∧ S.a01 + S.a11 + S.a21 = M := by
  unfold IsSemiMagic
  exact ⟨fun ⟨h1, h2, h3, h4, h5, _⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5, by linarith⟩⟩

/-- Exact 5-parameter `ℤ`-linear parametrization `(M, a00, a01, a10, a11) ↦ S` of all `3 × 3`
semi-magic integer grids. -/
def semiMagicParam (M a00 a01 a10 a11 : ℤ) : Square3x3 :=
  ⟨a00, a01, M - a00 - a01,
   a10, a11, M - a10 - a11,
   M - a00 - a10, M - a01 - a11, a00 + a01 + a10 + a11 - M⟩

/-- Every output of `semiMagicParam M a00 a01 a10 a11` is semi-magic with sum `M`. -/
theorem semiMagicParam_isSemiMagic (M a00 a01 a10 a11 : ℤ) :
    IsSemiMagic (semiMagicParam M a00 a01 a10 a11) M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [semiMagicParam] <;> ring

/-- Every semi-magic square with sum `M` is reconstructed from `(M, S.a00, S.a01, S.a10, S.a11)`. -/
theorem eq_semiMagicParam_of_isSemiMagic {S : Square3x3} {M : ℤ} (h : IsSemiMagic S M) :
    S = semiMagicParam M S.a00 S.a01 S.a10 S.a11 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  cases S; dsimp [semiMagicParam] at *; congr 1 <;> linarith

/-- Exact characterization: `IsSemiMagic S M` holds iff `S` equals `semiMagicParam` on its own
top-left `2 × 2` minor and sum `M`. -/
theorem isSemiMagic_iff_eq_semiMagicParam (S : Square3x3) (M : ℤ) :
    IsSemiMagic S M ↔ S = semiMagicParam M S.a00 S.a01 S.a10 S.a11 :=
  ⟨eq_semiMagicParam_of_isSemiMagic,
   fun h => h ▸ semiMagicParam_isSemiMagic M S.a00 S.a01 S.a10 S.a11⟩

/-- Image characterization of the 5-parameter map `semiMagicParam`. -/
theorem exists_isSemiMagic_iff_exists_semiMagicParam (S : Square3x3) :
    (∃ M : ℤ, IsSemiMagic S M) ↔
      ∃ M a00 a01 a10 a11 : ℤ, S = semiMagicParam M a00 a01 a10 a11 :=
  ⟨fun ⟨M, hM⟩ => ⟨M, S.a00, S.a01, S.a10, S.a11, eq_semiMagicParam_of_isSemiMagic hM⟩,
   fun ⟨M, a00, a01, a10, a11, h⟩ => ⟨M, h ▸ semiMagicParam_isSemiMagic M a00 a01 a10 a11⟩⟩

/-- `semiMagicParam` is injective on `ℤ⁵` (`ℤ⁵ ≃ₗ[ℤ] {S | ∃ M, IsSemiMagic S M}`). -/
theorem semiMagicParam_injective (M₁ x00 x01 x10 x11 M₂ y00 y01 y10 y11 : ℤ) :
    semiMagicParam M₁ x00 x01 x10 x11 = semiMagicParam M₂ y00 y01 y10 y11 ↔
      M₁ = M₂ ∧ x00 = y00 ∧ x01 = y01 ∧ x10 = y10 ∧ x11 = y11 := by
  constructor
  · intro h
    have h00 : x00 = y00 := congrArg Square3x3.a00 h
    have h01 : x01 = y01 := congrArg Square3x3.a01 h
    have h02 : M₁ - x00 - x01 = M₂ - y00 - y01 := congrArg Square3x3.a02 h
    exact ⟨by linarith, h00, h01, congrArg Square3x3.a10 h, congrArg Square3x3.a11 h⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

theorem semiMagicParam_add (M₁ x00 x01 x10 x11 M₂ y00 y01 y10 y11 : ℤ) :
    semiMagicParam (M₁ + M₂) (x00 + y00) (x01 + y01) (x10 + y10) (x11 + y11) =
      sqAdd (semiMagicParam M₁ x00 x01 x10 x11) (semiMagicParam M₂ y00 y01 y10 y11) := by
  dsimp [semiMagicParam, sqAdd]; congr 1 <;> ring

theorem semiMagicParam_smul (k M x00 x01 x10 x11 : ℤ) :
    semiMagicParam (k * M) (k * x00) (k * x01) (k * x10) (k * x11) =
      sqSmul k (semiMagicParam M x00 x01 x10 x11) := by
  dsimp [semiMagicParam, sqSmul]; congr 1 <;> ring

theorem lucasSquare_eq_semiMagicParam (C u v : ℤ) :
    lucasSquare C u v = semiMagicParam (3 * C) (C - u) (C + u + v) (C + u - v) C := by
  dsimp [lucasSquare, semiMagicParam]; congr 1 <;> ring

theorem isSemiMagic_sqZero : IsSemiMagic sqZero 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem isSemiMagic_sqAdd {A B : Square3x3} {M₁ M₂ : ℤ}
    (hA : IsSemiMagic A M₁) (hB : IsSemiMagic B M₂) :
    IsSemiMagic (sqAdd A B) (M₁ + M₂) := by
  rw [eq_semiMagicParam_of_isSemiMagic hA, eq_semiMagicParam_of_isSemiMagic hB, ← semiMagicParam_add]
  exact semiMagicParam_isSemiMagic _ _ _ _ _

theorem isSemiMagic_sqSub {A B : Square3x3} {M₁ M₂ : ℤ}
    (hA : IsSemiMagic A M₁) (hB : IsSemiMagic B M₂) :
    IsSemiMagic (sqSub A B) (M₁ - M₂) := by
  rcases hA with ⟨a1, a2, a3, a4, a5, a6⟩; rcases hB with ⟨b1, b2, b3, b4, b5, b6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [sqSub] <;> linarith

theorem isSemiMagic_sqSmul (k : ℤ) {A : Square3x3} {M : ℤ} (hA : IsSemiMagic A M) :
    IsSemiMagic (sqSmul k A) (k * M) := by
  rw [eq_semiMagicParam_of_isSemiMagic hA, ← semiMagicParam_smul]
  exact semiMagicParam_isSemiMagic _ _ _ _ _

/-! ## 3. Exact 2-Dimensional Diagonal Obstruction to `IsMagicSum` -/

/-- Exact 2-dimensional diagonal obstruction `(δ₁, δ₂)` measuring the excess of the main diagonal
and anti-diagonal sums over `M`. -/
def diagObstruction (S : Square3x3) (M : ℤ) : ℤ × ℤ :=
  (S.a00 + S.a11 + S.a22 - M, S.a02 + S.a11 + S.a20 - M)

/-- A square has magic sum `M` iff it is semi-magic with sum `M` and its 2D diagonal obstruction
vanishes. -/
theorem isMagicSum_iff_isSemiMagic_and_diagObstruction_zero (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ IsSemiMagic S M ∧ diagObstruction S M = (0, 0) := by
  unfold IsMagicSum IsSemiMagic diagObstruction
  rw [Prod.ext_iff]; dsimp only
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨h7, h8⟩⟩ => ⟨h1, h2, h3, h4, h5, h6, by linarith, by linarith⟩⟩

/-- On any semi-magic square with sum `M`, the sum of the two diagonal obstructions equals
`3 * S.a11 - M` (measuring failure of the center law `M = 3 * S.a11`). -/
theorem diagObstruction_sum_eq_three_center_sub_sum {S : Square3x3} {M : ℤ}
    (h : IsSemiMagic S M) :
    (diagObstruction S M).1 + (diagObstruction S M).2 = 3 * S.a11 - M := by
  rcases h with ⟨hr0, _, hr2, _, hc1, _⟩; dsimp [diagObstruction]; linarith

/-- Closed-form formula for the 2D diagonal obstruction in the 5-parameter coordinates. -/
theorem diagObstruction_semiMagicParam (M a00 a01 a10 a11 : ℤ) :
    diagObstruction (semiMagicParam M a00 a01 a10 a11) M =
      (2 * a00 + a01 + a10 + 2 * a11 - 2 * M, M - 2 * a00 - a01 - a10 + a11) := by
  rw [Prod.ext_iff]; dsimp [diagObstruction, semiMagicParam]; constructor <;> ring

/-- Every `lucasSquare C u v` has zero diagonal obstruction at `M = 3 * C`. -/
theorem diagObstruction_lucasSquare (C u v : ℤ) :
    diagObstruction (lucasSquare C u v) (3 * C) = (0, 0) := by
  rw [Prod.ext_iff]; dsimp [diagObstruction, lucasSquare]; constructor <;> ring

/-- Exact 2-equation magic locus inside the 5-parameter semi-magic space. -/
theorem semiMagicParam_isMagicSum_iff (M a00 a01 a10 a11 : ℤ) :
    IsMagicSum (semiMagicParam M a00 a01 a10 a11) M ↔
      M = 3 * a11 ∧ 2 * a00 + a01 + a10 = 4 * a11 := by
  rw [isMagicSum_iff_isSemiMagic_and_diagObstruction_zero, diagObstruction_semiMagicParam,
    Prod.ext_iff]
  dsimp only
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨hM, hlin⟩ => ⟨semiMagicParam_isSemiMagic M a00 a01 a10 a11, by linarith, by linarith⟩⟩

/-- Surjectivity of `diagObstruction` onto `ℤ × ℤ` over semi-magic squares. -/
theorem diagObstruction_surjective (δ₁ δ₂ : ℤ) :
    ∃ (S : Square3x3) (M : ℤ), IsSemiMagic S M ∧ diagObstruction S M = (δ₁, δ₂) := by
  refine ⟨semiMagicParam (-(δ₁ + δ₂)) 0 (-δ₁ - 2 * δ₂) 0 0, -(δ₁ + δ₂),
    semiMagicParam_isSemiMagic _ _ _ _ _, ?_⟩
  rw [diagObstruction_semiMagicParam, Prod.ext_iff]; dsimp only; constructor <;> ring

/-! ## 4. Orthogonal Decomposition into `lucasSquare` + Semi-Magic Kernel -/

/-- Frobenius inner product of two Lucas squares: the three Lucas generators `(1,0,0)`, `(0,1,0)`,
`(0,0,1)` are pairwise orthogonal with squared norms `9`, `6`, `6`. -/
theorem frobDot_lucasSquare (C₁ u₁ v₁ C₂ u₂ v₂ : ℤ) :
    frobDot (lucasSquare C₁ u₁ v₁) (lucasSquare C₂ u₂ v₂) =
      9 * C₁ * C₂ + 6 * (u₁ * u₂ + v₁ * v₂) := by
  dsimp [frobDot, lucasSquare]; ring

/-- The 2-parameter centrally symmetric zero-sum semi-magic kernel orthogonal to all magic squares:
`[[p, q, -p - q], [q, -2 * q, q], [-p - q, q, p]]`. -/
def semiMagicKernel (p q : ℤ) : Square3x3 :=
  ⟨p, q, -p - q, q, -2 * q, q, -p - q, q, p⟩

theorem semiMagicKernel_eq_semiMagicParam (p q : ℤ) :
    semiMagicKernel p q = semiMagicParam 0 p q q (-2 * q) := by
  dsimp [semiMagicKernel, semiMagicParam]; congr 1 <;> ring

/-- Every `semiMagicKernel p q` is a zero-sum semi-magic square (`IsSemiMagic _ 0`). -/
theorem semiMagicKernel_isSemiMagic_zero (p q : ℤ) : IsSemiMagic (semiMagicKernel p q) 0 := by
  rw [semiMagicKernel_eq_semiMagicParam]; exact semiMagicParam_isSemiMagic 0 p q q (-2 * q)

/-- `semiMagicKernel p q` is symmetric and invariant under `180°` central rotation, whereas
`lucasSquare 0 u v` is skew-symmetric under `180°` central rotation. -/
theorem semiMagicKernel_symmetries (p q u v : ℤ) :
    (semiMagicKernel p q).transpose = semiMagicKernel p q ∧
    (semiMagicKernel p q).rot90.rot90 = semiMagicKernel p q ∧
    (lucasSquare 0 u v).rot90.rot90 = sqNeg (lucasSquare 0 u v) := by
  refine ⟨rfl, rfl, ?_⟩
  dsimp [lucasSquare, Square3x3.rot90, sqNeg]; congr 1 <;> ring

/-- `semiMagicKernel` is injective on `ℤ × ℤ`. -/
theorem semiMagicKernel_injective (p₁ q₁ p₂ q₂ : ℤ) :
    semiMagicKernel p₁ q₁ = semiMagicKernel p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
  ⟨fun h => ⟨congrArg Square3x3.a00 h, congrArg Square3x3.a01 h⟩,
   fun ⟨hp, hq⟩ => hp ▸ hq ▸ rfl⟩

/-- Diagonal obstruction carried by `semiMagicKernel p q`. -/
theorem diagObstruction_semiMagicKernel (p q : ℤ) :
    diagObstruction (semiMagicKernel p q) 0 = (2 * p - 2 * q, -2 * p - 4 * q) := by
  rw [Prod.ext_iff]; dsimp [diagObstruction, semiMagicKernel]; constructor <;> ring

/-- Positive-definite sum-of-two-squares form for the Frobenius norm of `semiMagicKernel p q`. -/
theorem frobNormSq_semiMagicKernel (p q : ℤ) :
    frobNormSq (semiMagicKernel p q) = (2 * p + q) ^ 2 + 9 * q ^ 2 := by
  dsimp [frobNormSq, frobDot, semiMagicKernel]; ring

/-- `semiMagicKernel p q` is orthogonal to every `lucasSquare C u v` under `frobDot`. -/
theorem frobDot_lucasSquare_semiMagicKernel (C u v p q : ℤ) :
    frobDot (lucasSquare C u v) (semiMagicKernel p q) = 0 := by
  dsimp [frobDot, lucasSquare, semiMagicKernel]; ring

/-- **Exact Characterization of the Magic-Orthogonal Semi-Magic Kernel over `ℤ`**:
A `3 × 3` integer grid `K` is semi-magic and orthogonal to every `lucasSquare C u v` if and only if
`K = semiMagicKernel p q` for some `(p, q) ∈ ℤ × ℤ`. -/
theorem isSemiMagic_ortho_lucas_iff_semiMagicKernel (K : Square3x3) :
    ((∃ M : ℤ, IsSemiMagic K M) ∧ ∀ C u v : ℤ, frobDot K (lucasSquare C u v) = 0) ↔
      ∃ p q : ℤ, K = semiMagicKernel p q := by
  constructor
  · rintro ⟨⟨M, hM⟩, horth⟩
    have hK := eq_semiMagicParam_of_isSemiMagic hM
    have h100 := horth 1 0 0; have h010 := horth 0 1 0; have h001 := horth 0 0 1
    rw [hK] at h100 h010 h001
    dsimp [frobDot, semiMagicParam, lucasSquare] at h100 h010 h001
    refine ⟨K.a00, K.a01, ?_⟩
    rw [hK]; dsimp [semiMagicParam, semiMagicKernel]; congr 1 <;> linarith
  · rintro ⟨p, q, rfl⟩
    exact ⟨⟨0, semiMagicKernel_isSemiMagic_zero p q⟩,
      fun C u v => (frobDot_comm _ _).trans (frobDot_lucasSquare_semiMagicKernel C u v p q)⟩

/-- Direct-sum uniqueness: `lucasSquare C u v` and `semiMagicKernel p q` intersect trivially, so
their sum uniquely determines all 5 integer parameters `(C, u, v, p, q)`. -/
theorem sqAdd_lucasSquare_semiMagicKernel_injective
    (C₁ u₁ v₁ p₁ q₁ C₂ u₂ v₂ p₂ q₂ : ℤ) :
    sqAdd (lucasSquare C₁ u₁ v₁) (semiMagicKernel p₁ q₁) =
      sqAdd (lucasSquare C₂ u₂ v₂) (semiMagicKernel p₂ q₂) ↔
      C₁ = C₂ ∧ u₁ = u₂ ∧ v₁ = v₂ ∧ p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    have h00 := congrArg Square3x3.a00 h; have h01 := congrArg Square3x3.a01 h
    have h02 := congrArg Square3x3.a02 h; have h20 := congrArg Square3x3.a20 h
    have h22 := congrArg Square3x3.a22 h
    dsimp [sqAdd, lucasSquare, semiMagicKernel] at h00 h01 h02 h20 h22
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- **Exact Orthogonal Decomposition of Semi-Magic Squares (Cleared by `6`)**:
Every semi-magic square `S` with sum `M` and diagonal obstruction `(δ₁, δ₂) = diagObstruction S M`
decomposes orthogonally after scaling by `6 = lcm(2, 3)` into an explicit `lucasSquare` plus
an explicit `semiMagicKernel` determined purely by `(δ₁, δ₂)`. -/
theorem semiMagic_orthogonal_decomposition_mul_six {S : Square3x3} {M : ℤ}
    (h : IsSemiMagic S M) :
    let δ := diagObstruction S M
    let L := lucasSquare (2 * M) (3 * (S.a22 - S.a00)) (3 * (S.a20 - S.a02))
    let K := semiMagicKernel (2 * δ.1 - δ.2) (-(δ.1 + δ.2))
    sqSmul 6 S = sqAdd L K ∧ frobDot L K = 0 := by
  refine ⟨?_, frobDot_lucasSquare_semiMagicKernel _ _ _ _ _⟩
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  cases S; dsimp [diagObstruction, sqSmul, sqAdd, lucasSquare, semiMagicKernel] at *
  congr 1 <;> linarith

/-- **Exact Unscaled `ℤ`-Lattice Orthogonal Decomposition Criterion**:
A semi-magic square `S` with sum `M` decomposes over `ℤ` (without scaling) as
`lucasSquare C u v + semiMagicKernel p q` iff `3 ∣ M`, `2 ∣ (S.a22 - S.a00)`, and
`2 ∣ (S.a20 - S.a02)`. -/
theorem semiMagic_integral_orthogonal_decomposition_iff {S : Square3x3} {M : ℤ}
    (h : IsSemiMagic S M) :
    (∃ C u v p q : ℤ, S = sqAdd (lucasSquare C u v) (semiMagicKernel p q)) ↔
      (3 : ℤ) ∣ M ∧ (2 : ℤ) ∣ (S.a22 - S.a00) ∧ (2 : ℤ) ∣ (S.a20 - S.a02) := by
  constructor
  · rintro ⟨C, u, v, p, q, rfl⟩
    have hSM := isSemiMagic_sqAdd (lucasSquare_isSemiMagic C u v) (semiMagicKernel_isSemiMagic_zero p q)
    have hM : M = 3 * C := by have := isSemiMagic_unique h hSM; linarith
    refine ⟨⟨C, hM⟩, ⟨u, ?_⟩, ⟨v, ?_⟩⟩ <;> dsimp [sqAdd, lucasSquare, semiMagicKernel] <;> ring
  · rintro ⟨⟨C, hM⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨C, u, v, S.a00 - C + u, S.a01 - C - u - v, ?_⟩
    rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
    cases S; dsimp [sqAdd, lucasSquare, semiMagicKernel] at *; congr 1 <;> linarith

/-- **Exact Parseval / Pythagorean Norm Identity on Semi-Magic Squares**:
Twice the squared Frobenius norm of any semi-magic square decomposes into constant-square energy
`2 * M ^ 2`, Lucas skew energy `3 * ((a22 - a00)² + (a20 - a02)²)`, and the squared Euclidean norm
`δ₁² + δ₂²` of the 2D diagonal obstruction. -/
theorem semiMagic_parseval_identity {S : Square3x3} {M : ℤ} (h : IsSemiMagic S M) :
    2 * frobNormSq S =
      2 * M ^ 2 + 3 * ((S.a22 - S.a00) ^ 2 + (S.a20 - S.a02) ^ 2) +
      ((diagObstruction S M).1 ^ 2 + (diagObstruction S M).2 ^ 2) := by
  have hS := eq_semiMagicParam_of_isSemiMagic h
  conv_lhs => rw [hS]
  conv_rhs => rw [hS]
  dsimp [frobNormSq, frobDot, semiMagicParam, diagObstruction]; ring

end MagicSquared.Core.SemiMagicParametrization
