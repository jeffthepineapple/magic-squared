import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Determinant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Matrix Multiplication, Cayley–Hamilton, and Eigenvalues of 3×3 Magic Squares

This module develops the explicit `3×3` integer matrix algebra and spectral theory of `Square3x3`
and `lucasSquare C u v`:

1. **Matrix Multiplication & Trace Invariants**:
   - `Square3x3.mul` (explicit `3×3` matrix product, matching `Fin 3` summation via
     `mul_entry_eq_sum`), `Square3x3.trace`, `trace_sq` (`(S.mul S).trace`),
     `secondInvariant` (sum of `2×2` principal minors, satisfying
     `2 * secondInvariant S = S.trace ^ 2 - (S.mul S).trace`), and `det3_mul`.
2. **Characteristic Polynomial & Cayley–Hamilton Identity**:
   - `charPoly S X = det3 (X • id3 - S) = X ^ 3 - S.trace * X ^ 2 + secondInvariant S * X - det3 S`,
   - `cayley_hamilton`: `S ^ 3 - S.trace • S ^ 2 + secondInvariant S • S - det3 S • id3 = 0`,
   - `cayley_hamilton_trace_form`: pure `(trace, trace(S^2), det3)` form without division.
3. **Universal Magic Eigenvalue `3 * C` with Eigenvector `(1, 1, 1)`**:
   - Every `lucasSquare C u v` (and every `S` with `IsMagicSum S M`, where `M = 3 * S.a11`)
     satisfies `mulVec S (1, 1, 1) = (3 * C) • (1, 1, 1)`.
   - By Cayley–Hamilton, every integer eigenpair `(μ, w)` satisfies `charPoly S μ = 0`.
4. **Exact Spectral Factorization on `lucasSquare C u v`**:
   - `(L.mul L).trace = 9 * C ^ 2 + 6 * (u ^ 2 - v ^ 2)`, `secondInvariant L = -3 * (u ^ 2 - v ^ 2)`,
     closed forms for `L ^ 2` and `L ^ 3` (`L ^ 3` is again a Lucas magic square!),
   - Exact factorization `charPoly (lucasSquare C u v) X = (X - 3 * C) * (X ^ 2 - 3 * (u ^ 2 - v ^ 2))`,
   - The remaining two eigenvalues satisfy `lucasQuadFactor u v X = X ^ 2 - 3 * (u ^ 2 - v ^ 2) = 0`
     with discriminant `lucasQuadDiscriminant u v = 12 * (u ^ 2 - v ^ 2)`,
   - Complete characterization `lucas_isEigenvalueInt_iff`: `μ : ℤ` has a nonzero integer
     eigenvector for `lucasSquare C u v` iff `μ = 3 * C ∨ μ ^ 2 - 3 * (u ^ 2 - v ^ 2) = 0`.
-/

/-- Explicit `3×3` matrix multiplication on `Square3x3`. -/
def Square3x3.mul (S T : Square3x3) : Square3x3 where
  a00 := S.a00 * T.a00 + S.a01 * T.a10 + S.a02 * T.a20
  a01 := S.a00 * T.a01 + S.a01 * T.a11 + S.a02 * T.a21
  a02 := S.a00 * T.a02 + S.a01 * T.a12 + S.a02 * T.a22
  a10 := S.a10 * T.a00 + S.a11 * T.a10 + S.a12 * T.a20
  a11 := S.a10 * T.a01 + S.a11 * T.a11 + S.a12 * T.a21
  a12 := S.a10 * T.a02 + S.a11 * T.a12 + S.a12 * T.a22
  a20 := S.a20 * T.a00 + S.a21 * T.a10 + S.a22 * T.a20
  a21 := S.a20 * T.a01 + S.a21 * T.a11 + S.a22 * T.a21
  a22 := S.a20 * T.a02 + S.a21 * T.a12 + S.a22 * T.a22

/-- Matrix trace `a00 + a11 + a22` on `Square3x3` (dot-notation companion to `trace3`). -/
def Square3x3.trace (S : Square3x3) : ℤ :=
  S.a00 + S.a11 + S.a22

namespace MagicSquared.Core.MagicMatrixEigenvalues

open BigOperators

/-! ### 1. Matrix Algebra Operations and Trace / Determinant Identities -/

/-- Namespace alias for `Square3x3.mul`. -/
abbrev mul : Square3x3 → Square3x3 → Square3x3 := Square3x3.mul

/-- Namespace alias for `Square3x3.trace`. -/
abbrev trace : Square3x3 → ℤ := Square3x3.trace

/-- `Square3x3.trace` agrees definitionally with `trace3` from `MagicSquared.Core.Determinant`. -/
theorem trace_eq_trace3 (S : Square3x3) : S.trace = trace3 S := rfl

/-- The `3×3` zero matrix. -/
def zero3 : Square3x3 where
  a00 := 0; a01 := 0; a02 := 0
  a10 := 0; a11 := 0; a12 := 0
  a20 := 0; a21 := 0; a22 := 0

/-- The `3×3` identity matrix `I`. -/
def id3 : Square3x3 where
  a00 := 1; a01 := 0; a02 := 0
  a10 := 0; a11 := 1; a12 := 0
  a20 := 0; a21 := 0; a22 := 1

/-- The `3×3` all-ones matrix `J = lucasSquare 1 0 0`. -/
def ones3 : Square3x3 := lucasSquare 1 0 0

/-- Entry-wise matrix addition on `Square3x3`. -/
def add (S T : Square3x3) : Square3x3 where
  a00 := S.a00 + T.a00; a01 := S.a01 + T.a01; a02 := S.a02 + T.a02
  a10 := S.a10 + T.a10; a11 := S.a11 + T.a11; a12 := S.a12 + T.a12
  a20 := S.a20 + T.a20; a21 := S.a21 + T.a21; a22 := S.a22 + T.a22

/-- Entry-wise matrix subtraction on `Square3x3`. -/
def sub (S T : Square3x3) : Square3x3 where
  a00 := S.a00 - T.a00; a01 := S.a01 - T.a01; a02 := S.a02 - T.a02
  a10 := S.a10 - T.a10; a11 := S.a11 - T.a11; a12 := S.a12 - T.a12
  a20 := S.a20 - T.a20; a21 := S.a21 - T.a21; a22 := S.a22 - T.a22

/-- Entry-wise matrix negation on `Square3x3`. -/
def neg (S : Square3x3) : Square3x3 where
  a00 := -S.a00; a01 := -S.a01; a02 := -S.a02
  a10 := -S.a10; a11 := -S.a11; a12 := -S.a12
  a20 := -S.a20; a21 := -S.a21; a22 := -S.a22

/-- Scalar multiplication `c • S` on `Square3x3`. -/
def smul (c : ℤ) (S : Square3x3) : Square3x3 where
  a00 := c * S.a00; a01 := c * S.a01; a02 := c * S.a02
  a10 := c * S.a10; a11 := c * S.a11; a12 := c * S.a12
  a20 := c * S.a20; a21 := c * S.a21; a22 := c * S.a22

/-- Matrix power `S ^ n` on `Square3x3`. -/
def pow (S : Square3x3) : ℕ → Square3x3
  | 0 => id3
  | n + 1 => (pow S n).mul S

scoped instance : Zero Square3x3 := ⟨zero3⟩
scoped instance : One Square3x3 := ⟨id3⟩
scoped instance : Add Square3x3 := ⟨add⟩
scoped instance : Sub Square3x3 := ⟨sub⟩
scoped instance : Neg Square3x3 := ⟨neg⟩
scoped instance : Mul Square3x3 := ⟨Square3x3.mul⟩
scoped instance : SMul ℤ Square3x3 := ⟨smul⟩
scoped instance : Pow Square3x3 ℕ := ⟨pow⟩

private theorem zero_def : (0 : Square3x3) = zero3 := rfl
private theorem add_def (S T : Square3x3) : S + T = add S T := rfl
private theorem sub_def (S T : Square3x3) : S - T = sub S T := rfl
private theorem smul_def (c : ℤ) (S : Square3x3) : c • S = smul c S := rfl

/-- Equivalence between explicit `Square3x3.mul` and `Fin 3`-indexed matrix multiplication. -/
theorem mul_entry_eq_sum (S T : Square3x3) (i j : Fin 3) :
    (S.mul T).entry i j = ∑ k : Fin 3, S.entry i k * T.entry k j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 0, _, 1, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 0, _, 2, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 1, _, 0, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 1, _, 1, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 1, _, 2, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 2, _, 0, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 2, _, 1, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]
  | 2, _, 2, _ => simp [Fin.sum_univ_three, Square3x3.mul, Square3x3.entry]

/-- Matrix multiplication on `Square3x3` is associative. -/
theorem mul_assoc_sq (A B C : Square3x3) : (A.mul B).mul C = A.mul (B.mul C) := by
  dsimp [Square3x3.mul]; congr 1 <;> ring

/-- Left identity law `id3.mul S = S`. -/
theorem id3_mul (S : Square3x3) : id3.mul S = S := by
  cases S; dsimp [id3, Square3x3.mul]; congr 1 <;> ring

/-- Right identity law `S.mul id3 = S`. -/
theorem mul_id3 (S : Square3x3) : S.mul id3 = S := by
  cases S; dsimp [id3, Square3x3.mul]; congr 1 <;> ring

theorem pow_one_sq (S : Square3x3) : S ^ 1 = S := id3_mul S

theorem pow_two_sq (S : Square3x3) : S ^ 2 = S.mul S := by
  change (id3.mul S).mul S = S.mul S
  rw [id3_mul]

theorem pow_three_sq (S : Square3x3) : S ^ 3 = (S.mul S).mul S := by
  change ((id3.mul S).mul S).mul S = (S.mul S).mul S
  rw [id3_mul]

/-- Transpose reverses matrix multiplication: `(S.mul T).transpose = T.transpose.mul S.transpose`. -/
theorem transpose_mul (S T : Square3x3) :
    (S.mul T).transpose = T.transpose.mul S.transpose := by
  dsimp [Square3x3.mul, Square3x3.transpose]; congr 1 <;> ring

/-- Multiplicativity of the `3×3` determinant: `det3 (S.mul T) = det3 S * det3 T`. -/
theorem det3_mul (S T : Square3x3) : det3 (S.mul T) = det3 S * det3 T := by
  dsimp [det3, Square3x3.mul]; ring

/-- Cyclic invariance of trace: `(S.mul T).trace = (T.mul S).trace`. -/
theorem trace_mul_comm (S T : Square3x3) : (S.mul T).trace = (T.mul S).trace := by
  dsimp [Square3x3.trace, Square3x3.mul]; ring

/-- Explicit formula for `trace (S.mul S)` in terms of the 9 entries of `S`. -/
theorem trace_sq (S : Square3x3) :
    (S.mul S).trace =
      S.a00 ^ 2 + S.a11 ^ 2 + S.a22 ^ 2 +
        2 * (S.a01 * S.a10 + S.a02 * S.a20 + S.a12 * S.a21) := by
  dsimp [Square3x3.trace, Square3x3.mul]; ring

/-- Sum of the three `2×2` principal minors of `S` (the linear coefficient `c₂(S)` of `det(X·I - S)`). -/
def secondInvariant (S : Square3x3) : ℤ :=
  (S.a00 * S.a11 - S.a01 * S.a10) +
    (S.a00 * S.a22 - S.a02 * S.a20) +
    (S.a11 * S.a22 - S.a12 * S.a21)

/-- Newton's quadratic trace identity: `2 * secondInvariant S = (S.trace)^2 - (S.mul S).trace`. -/
theorem two_mul_secondInvariant_eq_trace_sq_sub (S : Square3x3) :
    2 * secondInvariant S = S.trace ^ 2 - (S.mul S).trace := by
  dsimp [secondInvariant, Square3x3.trace, Square3x3.mul]; ring

/-! ### 2. Characteristic Polynomial and Cayley–Hamilton Theorem -/

/-- Characteristic polynomial `p_S(X) = X^3 - (trace S)·X^2 + secondInvariant(S)·X - det3(S)`. -/
def charPoly (S : Square3x3) (X : ℤ) : ℤ :=
  X ^ 3 - S.trace * X ^ 2 + secondInvariant S * X - det3 S

/-- `charPoly S X` equals the characteristic determinant `det3 (X • id3 - S)`. -/
theorem charPoly_eq_det_sub (S : Square3x3) (X : ℤ) :
    charPoly S X = det3 (X • id3 - S) := by
  simp only [sub_def, smul_def]
  dsimp [charPoly, secondInvariant, Square3x3.trace, det3, id3, smul, sub]
  ring

/-- **Cayley–Hamilton Theorem on `Square3x3`**: every `3×3` integer matrix `S` annihilates its
characteristic polynomial `S^3 - (trace S)•S^2 + secondInvariant(S)•S - (det3 S)•I = 0`. -/
theorem cayley_hamilton (S : Square3x3) :
    S ^ 3 - S.trace • S ^ 2 + secondInvariant S • S - det3 S • id3 = 0 := by
  rw [pow_three_sq, pow_two_sq]
  simp only [zero_def, add_def, sub_def, smul_def]
  dsimp [Square3x3.mul, Square3x3.trace, secondInvariant, det3, id3, zero3, smul, add, sub]
  congr 1 <;> ring

/-- Pure trace-and-determinant form of Cayley–Hamilton over `ℤ` (using `2 * c₂ = tr(S)^2 - tr(S^2)`). -/
theorem cayley_hamilton_trace_form (S : Square3x3) :
    (2 : ℤ) • S ^ 3 - (2 * S.trace) • S ^ 2 +
      (S.trace ^ 2 - (S.mul S).trace) • S - (2 * det3 S) • id3 = 0 := by
  rw [pow_three_sq, pow_two_sq]
  simp only [zero_def, add_def, sub_def, smul_def]
  dsimp [Square3x3.mul, Square3x3.trace, det3, id3, zero3, smul, add, sub]
  congr 1 <;> ring

/-- Newton–Cayley–Hamilton cubic trace identity relating `tr(S^3)`, `tr(S^2)`, `tr(S)`, and `det3 S`. -/
theorem trace_cube_identity (S : Square3x3) :
    (S ^ 3).trace - S.trace * (S.mul S).trace + secondInvariant S * S.trace - 3 * det3 S = 0 := by
  rw [pow_three_sq]
  dsimp [Square3x3.trace, Square3x3.mul, secondInvariant, det3]
  ring

/-! ### 3. Matrix–Vector Action and Universal Eigenpair `(3 * C, (1, 1, 1))` -/

/-- A 3-component integer column vector. -/
structure Vec3 where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

/-- The zero vector `(0, 0, 0)`. -/
def Vec3.zero : Vec3 := ⟨0, 0, 0⟩

/-- Scalar multiple `c • w` of a 3-vector. -/
def Vec3.smul (c : ℤ) (w : Vec3) : Vec3 :=
  ⟨c * w.x, c * w.y, c * w.z⟩

/-- The all-ones eigenvector `(1, 1, 1)`. -/
def onesVec : Vec3 := ⟨1, 1, 1⟩

theorem onesVec_ne_zero : onesVec ≠ Vec3.zero := by
  intro h
  have hx := congrArg Vec3.x h
  dsimp [onesVec, Vec3.zero] at hx
  omega

/-- Action `S *ᵥ w` of a `Square3x3` matrix on a column vector `w : Vec3`. -/
def mulVec (S : Square3x3) (w : Vec3) : Vec3 where
  x := S.a00 * w.x + S.a01 * w.y + S.a02 * w.z
  y := S.a10 * w.x + S.a11 * w.y + S.a12 * w.z
  z := S.a20 * w.x + S.a21 * w.y + S.a22 * w.z

/-- Matrix–vector action is associative with `Square3x3.mul`. -/
theorem mulVec_mul (S T : Square3x3) (w : Vec3) :
    mulVec (S.mul T) w = mulVec S (mulVec T w) := by
  dsimp [mulVec, Square3x3.mul]; congr 1 <;> ring

/-- `(μ, w)` is an integer eigenpair of `S` if `w ≠ 0` and `S *ᵥ w = μ • w`. -/
def IsEigenpair (S : Square3x3) (μ : ℤ) (w : Vec3) : Prop :=
  w ≠ Vec3.zero ∧ mulVec S w = Vec3.smul μ w

/-- `μ : ℤ` is an integer eigenvalue of `S` with a nonzero integer eigenvector. -/
def IsEigenvalueInt (S : Square3x3) (μ : ℤ) : Prop :=
  ∃ w : Vec3, IsEigenpair S μ w

private theorem vec3_ne_zero_coords {w : Vec3} (hw : w ≠ Vec3.zero) :
    w.x ≠ 0 ∨ w.y ≠ 0 ∨ w.z ≠ 0 := by
  by_contra h
  push_neg at h
  apply hw
  cases w
  dsimp [Vec3.zero] at *
  congr 1
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Every integer eigenpair `(μ, w)` of `S` satisfies `charPoly S μ = 0`. -/
theorem charPoly_eq_zero_of_isEigenpair {S : Square3x3} {μ : ℤ} {w : Vec3}
    (h : IsEigenpair S μ w) : charPoly S μ = 0 := by
  rcases h with ⟨hw, heig⟩
  have heig2 : mulVec (S.mul S) w = Vec3.smul (μ ^ 2) w := by
    rw [mulVec_mul, heig]
    have hlin : mulVec S (Vec3.smul μ w) = Vec3.smul μ (mulVec S w) := by
      dsimp [mulVec, Vec3.smul]; congr 1 <;> ring
    rw [hlin, heig]
    dsimp [Vec3.smul]; congr 1 <;> ring
  have heig3 : mulVec ((S.mul S).mul S) w = Vec3.smul (μ ^ 3) w := by
    rw [mulVec_mul, heig]
    have hlin : mulVec (S.mul S) (Vec3.smul μ w) = Vec3.smul μ (mulVec (S.mul S) w) := by
      dsimp [mulVec, Vec3.smul]; congr 1 <;> ring
    rw [hlin, heig2]
    dsimp [Vec3.smul]; congr 1 <;> ring
  have hch := cayley_hamilton S
  rw [pow_three_sq, pow_two_sq] at hch
  have hact := congrArg (fun M => mulVec M w) hch
  dsimp only at hact
  have hexpand :
      mulVec ((S.mul S).mul S - S.trace • (S.mul S) + secondInvariant S • S - det3 S • id3) w =
        Vec3.smul (charPoly S μ) w := by
    have hsub_add :
        ∀ (A B C D : Square3x3),
          mulVec (A - B + C - D) w =
            ⟨(mulVec A w).x - (mulVec B w).x + (mulVec C w).x - (mulVec D w).x,
             (mulVec A w).y - (mulVec B w).y + (mulVec C w).y - (mulVec D w).y,
             (mulVec A w).z - (mulVec B w).z + (mulVec C w).z - (mulVec D w).z⟩ := by
      intro A B C D
      simp only [add_def, sub_def]
      dsimp [mulVec, add, sub]; congr 1 <;> ring
    have hsmul : ∀ (c : ℤ) (A : Square3x3), mulVec (c • A) w = Vec3.smul c (mulVec A w) := by
      intro c A
      simp only [smul_def]
      dsimp [mulVec, smul, Vec3.smul]; congr 1 <;> ring
    have hid : mulVec id3 w = w := by cases w; dsimp [mulVec, id3]; congr 1 <;> ring
    rw [hsub_add, hsmul, hsmul, hsmul, heig3, heig2, heig, hid]
    dsimp [Vec3.smul, charPoly]
    congr 1 <;> ring
  rw [hexpand] at hact
  have hz : mulVec (0 : Square3x3) w = Vec3.zero := by
    simp only [zero_def]
    dsimp [mulVec, zero3, Vec3.zero]; congr 1 <;> ring
  rw [hz] at hact
  rcases vec3_ne_zero_coords hw with hx | hy | hz'
  · have hcx := congrArg Vec3.x hact
    dsimp [Vec3.smul, Vec3.zero] at hcx
    exact (mul_eq_zero.mp hcx).resolve_right hx
  · have hcy := congrArg Vec3.y hact
    dsimp [Vec3.smul, Vec3.zero] at hcy
    exact (mul_eq_zero.mp hcy).resolve_right hy
  · have hcz := congrArg Vec3.z hact
    dsimp [Vec3.smul, Vec3.zero] at hcz
    exact (mul_eq_zero.mp hcz).resolve_right hz'

/-- `(1, 1, 1)` is a right eigenvector of `lucasSquare C u v` with eigenvalue `3 * C`. -/
theorem lucas_mulVec_onesVec (C u v : ℤ) :
    mulVec (lucasSquare C u v) onesVec = Vec3.smul (3 * C) onesVec := by
  dsimp [mulVec, lucasSquare, onesVec, Vec3.smul]; congr 1 <;> ring

/-- `3 * C` is always an eigenvalue of `lucasSquare C u v` with eigenvector `(1, 1, 1)`. -/
theorem lucas_three_center_eigenpair (C u v : ℤ) :
    IsEigenpair (lucasSquare C u v) (3 * C) onesVec :=
  ⟨onesVec_ne_zero, lucas_mulVec_onesVec C u v⟩

theorem lucas_three_center_isEigenvalue (C u v : ℤ) :
    IsEigenvalueInt (lucasSquare C u v) (3 * C) :=
  ⟨onesVec, lucas_three_center_eigenpair C u v⟩

/-- For any `S : Square3x3` with `IsMagicSum S M`, `(1, 1, 1)` is a right and left eigenvector
with eigenvalue `M = 3 * S.a11`. -/
theorem magicSum_three_center_eigenpair (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    IsEigenpair S (3 * S.a11) onesVec ∧ IsEigenpair S.transpose (3 * S.a11) onesVec := by
  have hM : M = 3 * S.a11 := magic_sum_eq_three_center S M h
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, _, _⟩
  refine ⟨⟨onesVec_ne_zero, ?_⟩, ⟨onesVec_ne_zero, ?_⟩⟩
  · dsimp [mulVec, onesVec, Vec3.smul]; congr 1 <;> linarith
  · dsimp [mulVec, Square3x3.transpose, onesVec, Vec3.smul]; congr 1 <;> linarith

/-! ### 4. Spectral Structure and Exact Quadratic Factor of `lucasSquare C u v` -/

/-- `trace (lucasSquare C u v) = 3 * C`. -/
theorem trace_lucas (C u v : ℤ) : (lucasSquare C u v).trace = 3 * C :=
  trace3_lucas C u v

/-- Exact formula for `trace (L.mul L)` on `L = lucasSquare C u v`:
`(L.mul L).trace = 9 * C ^ 2 + 6 * (u ^ 2 - v ^ 2)`. -/
theorem trace_sq_lucas (C u v : ℤ) :
    ((lucasSquare C u v).mul (lucasSquare C u v)).trace = 9 * C ^ 2 + 6 * (u ^ 2 - v ^ 2) := by
  dsimp [Square3x3.trace, Square3x3.mul, lucasSquare]; ring

/-- Contrast with the Frobenius norm `trace (L.mul L.transpose) = 9 * C ^ 2 + 6 * (u ^ 2 + v ^ 2)`. -/
theorem trace_mul_transpose_lucas (C u v : ℤ) :
    ((lucasSquare C u v).mul (lucasSquare C u v).transpose).trace =
      9 * C ^ 2 + 6 * (u ^ 2 + v ^ 2) := by
  dsimp [Square3x3.trace, Square3x3.mul, Square3x3.transpose, lucasSquare]; ring

/-- Second characteristic invariant of `lucasSquare C u v`:
`secondInvariant (lucasSquare C u v) = -3 * (u ^ 2 - v ^ 2) = 3 * (v ^ 2 - u ^ 2)`. -/
theorem secondInvariant_lucas (C u v : ℤ) :
    secondInvariant (lucasSquare C u v) = -3 * (u ^ 2 - v ^ 2) := by
  dsimp [secondInvariant, lucasSquare]; ring

/-- Closed form of `(lucasSquare C u v)^2`: linear combination of `id3` and `ones3`. -/
theorem lucas_sq_eq (C u v : ℤ) :
    (lucasSquare C u v).mul (lucasSquare C u v) =
      (3 * (u ^ 2 - v ^ 2)) • id3 + (3 * C ^ 2 - u ^ 2 + v ^ 2) • ones3 := by
  simp only [add_def, smul_def]
  dsimp [Square3x3.mul, lucasSquare, id3, ones3, smul, add]; congr 1 <;> ring

/-- Closed form of `(lucasSquare C u v)^3`: the matrix cube of a Lucas magic square is again a
Lucas magic square, with center `9 * C ^ 3` and steps scaled by `3 * (u ^ 2 - v ^ 2)`. -/
theorem lucas_cube_eq (C u v : ℤ) :
    (lucasSquare C u v) ^ 3 =
      lucasSquare (9 * C ^ 3) (3 * (u ^ 2 - v ^ 2) * u) (3 * (u ^ 2 - v ^ 2) * v) := by
  rw [pow_three_sq]
  dsimp [Square3x3.mul, lucasSquare]; congr 1 <;> ring

/-- The matrix cube of `lucasSquare C u v` has magic sum `(3 * C) ^ 3 = 27 * C ^ 3`. -/
theorem lucas_cube_isMagicSum (C u v : ℤ) :
    IsMagicSum ((lucasSquare C u v) ^ 3) ((3 * C) ^ 3) := by
  rw [lucas_cube_eq]
  have h := lucasSquare_isMagicSum (9 * C ^ 3) (3 * (u ^ 2 - v ^ 2) * u) (3 * (u ^ 2 - v ^ 2) * v)
  have hsum : 3 * (9 * C ^ 3) = (3 * C) ^ 3 := by ring
  rwa [hsum] at h

/-- Exact depressed quadratic factor `X ^ 2 - 3 * (u ^ 2 - v ^ 2)` governing the remaining two
eigenvalues of `lucasSquare C u v` on the zero-sum subspace `x + y + z = 0`. -/
def lucasQuadFactor (u v X : ℤ) : ℤ :=
  X ^ 2 - 3 * (u ^ 2 - v ^ 2)

/-- Discriminant `b^2 - 4ac = 12 * (u ^ 2 - v ^ 2)` of `lucasQuadFactor u v X`. -/
def lucasQuadDiscriminant (u v : ℤ) : ℤ :=
  12 * (u ^ 2 - v ^ 2)

theorem lucasQuadDiscriminant_eq (u v : ℤ) :
    (0 : ℤ) ^ 2 - 4 * 1 * (-3 * (u ^ 2 - v ^ 2)) = lucasQuadDiscriminant u v := by
  dsimp [lucasQuadDiscriminant]; ring

/-- **Exact Factorization of the Characteristic Polynomial of `lucasSquare C u v`**:
`charPoly (lucasSquare C u v) X = (X - 3 * C) * (X ^ 2 - 3 * (u ^ 2 - v ^ 2))`. -/
theorem charPoly_lucas_factored (C u v X : ℤ) :
    charPoly (lucasSquare C u v) X = (X - 3 * C) * lucasQuadFactor u v X := by
  unfold charPoly lucasQuadFactor
  rw [trace_lucas, secondInvariant_lucas, det3_lucas]
  ring

/-- Factored matrix Cayley–Hamilton identity `(L - 3C·I) * (L^2 - 3(u^2 - v^2)·I) = 0`. -/
theorem lucas_factored_cayley_hamilton (C u v : ℤ) :
    (lucasSquare C u v - (3 * C) • id3).mul
      ((lucasSquare C u v).mul (lucasSquare C u v) - (3 * (u ^ 2 - v ^ 2)) • id3) = 0 := by
  simp only [zero_def, sub_def, smul_def]
  dsimp [Square3x3.mul, lucasSquare, id3, zero3, smul, sub]; congr 1 <;> ring

/-- On the 2-dimensional zero-sum hyperplane `w.x + w.y + w.z = 0`, `(lucasSquare C u v)^2` acts
as scalar multiplication by `3 * (u ^ 2 - v ^ 2)`. -/
theorem lucas_sq_mulVec_on_zero_sum (C u v : ℤ) (w : Vec3) (hw : w.x + w.y + w.z = 0) :
    mulVec ((lucasSquare C u v).mul (lucasSquare C u v)) w =
      Vec3.smul (3 * (u ^ 2 - v ^ 2)) w := by
  have hz : w.z = -w.x - w.y := by linarith
  cases w with | mk x y z =>
  dsimp at hz
  subst hz
  dsimp [mulVec, Square3x3.mul, lucasSquare, Vec3.smul]
  congr 1 <;> ring

/-- **Complete Integer Eigenvalue Theorem for `lucasSquare C u v`**:
an integer `μ` admits a nonzero integer eigenvector `w : Vec3` of `lucasSquare C u v`
if and only if `μ = 3 * C` or `lucasQuadFactor u v μ = 0` (`μ ^ 2 = 3 * (u ^ 2 - v ^ 2)`). -/
theorem lucas_isEigenvalueInt_iff (C u v μ : ℤ) :
    IsEigenvalueInt (lucasSquare C u v) μ ↔ μ = 3 * C ∨ lucasQuadFactor u v μ = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have h0 : charPoly (lucasSquare C u v) μ = 0 := charPoly_eq_zero_of_isEigenpair hw
    rw [charPoly_lucas_factored] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr h2
  · rintro (rfl | hquad)
    · exact lucas_three_center_isEigenvalue C u v
    · unfold lucasQuadFactor at hquad
      have hμ2 : μ ^ 2 = 3 * (u ^ 2 - v ^ 2) := sub_eq_zero.mp hquad
      by_cases hnz : u + 2 * v ≠ 0
      · refine ⟨⟨μ - 2 * u - v, -μ + u - v, u + 2 * v⟩, ?_, ?_⟩
        · intro hz
          exact hnz (congrArg Vec3.z hz)
        · dsimp [mulVec, lucasSquare, Vec3.smul]
          congr 1
          · calc (C - u) * (μ - 2 * u - v) + (C + u + v) * (-μ + u - v) + (C - v) * (u + 2 * v)
                = 3 * (u ^ 2 - v ^ 2) - 2 * u * μ - v * μ := by ring
              _ = μ ^ 2 - 2 * u * μ - v * μ := by rw [← hμ2]
              _ = μ * (μ - 2 * u - v) := by ring
          · calc (C + u - v) * (μ - 2 * u - v) + C * (-μ + u - v) + (C - u + v) * (u + 2 * v)
                = -(3 * (u ^ 2 - v ^ 2)) + u * μ - v * μ := by ring
              _ = -(μ ^ 2) + u * μ - v * μ := by rw [← hμ2]
              _ = μ * (-μ + u - v) := by ring
          · calc (C + v) * (μ - 2 * u - v) + (C - u - v) * (-μ + u - v) + (C + u) * (u + 2 * v)
                = u * μ + 2 * v * μ := by ring
              _ = μ * (u + 2 * v) := by ring
      · push_neg at hnz
        have hu : u = -2 * v := by linarith
        have hfac : (μ - 3 * v) * (μ + 3 * v) = 0 := by
          calc (μ - 3 * v) * (μ + 3 * v)
              = μ ^ 2 - 9 * v ^ 2 := by ring
            _ = 3 * (u ^ 2 - v ^ 2) - 9 * v ^ 2 := by rw [hμ2]
            _ = 0 := by rw [hu]; ring
        rcases mul_eq_zero.mp hfac with hm | hp
        · have hμ : μ = 3 * v := sub_eq_zero.mp hm
          refine ⟨⟨1, -1, 0⟩, ?_, ?_⟩
          · intro hz
            have hx := congrArg Vec3.x hz
            dsimp [Vec3.zero] at hx
            omega
          · subst hu hμ
            dsimp [mulVec, lucasSquare, Vec3.smul]
            congr 1 <;> ring
        · have hμ : μ = -3 * v := by linarith
          refine ⟨⟨0, 1, -1⟩, ?_, ?_⟩
          · intro hz
            have hy := congrArg Vec3.y hz
            dsimp [Vec3.zero] at hy
            omega
          · subst hu hμ
            dsimp [mulVec, lucasSquare, Vec3.smul]
            congr 1 <;> ring

/-- Every `3×3` magic square of distinct positive squares is invertible over `ℚ` (`det3 S ≠ 0`),
and `0` is never a root of its quadratic eigenvalue factor. -/
theorem det3_ne_zero_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    det3 S ≠ 0 := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hdist ⊢
  have hd := (distinct_lucas_iff S.a11 (S.a22 - S.a11) (S.a20 - S.a11)).mp hdist
  have hC_pos : 0 < S.a11 := (hpos S.a11 (by simp [Square3x3.toList])).1
  intro hdet
  rcases (det3_lucas_eq_zero_iff S.a11 (S.a22 - S.a11) (S.a20 - S.a11)).mp hdet with
    hC0 | huv | hunv
  · omega
  · exact hd.2.2.1 huv
  · exact hd.2.2.2.1 hunv

/-- On any normalized Lucas square (`0 < v < u`), the quadratic eigenvalue discriminant
`12 * (u ^ 2 - v ^ 2)` is strictly positive (`≥ 36`), so all three real eigenvalues are distinct
and nonzero when `C > 0`. -/
theorem normalized_lucasQuadDiscriminant_ge_36 {u v : ℤ} (hv : 0 < v) (hvu : v < u) :
    36 ≤ lucasQuadDiscriminant u v := by
  unfold lucasQuadDiscriminant
  nlinarith

end MagicSquared.Core.MagicMatrixEigenvalues
