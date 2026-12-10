import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Determinant
import MagicSquared.Core.Primitive
import MagicSquared.Core.AffineInvariance
import MagicSquared.Core.MagicMatrixEigenvalues
import MagicSquared.Core.RationalMagicSquares
import MagicSquared.Modular.Mod24
import MagicSquared.Geometry.DeterminantZeroLocus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Classical Adjugate, Magic Inverse Closure, and Sign-Mixing Obstruction on 3×3 Magic Squares

This module develops the classical adjugate matrix `adj3` and rational matrix inverse `invRat` on
`3×3` magic squares and magic squares of squares:

1. **Cramer's Rule, Cayley–Hamilton Formula, and `D₄` Contragredient Symmetry**:
   - `S.mul (adj3 S) = id3.scale (det3 S)` and `(adj3 S).mul S = id3.scale (det3 S)`,
   - `det3 (adj3 S) = (det3 S) ^ 2` and `adj3 (adj3 S) = S.scale (det3 S)`,
   - `adj3 S = S ^ 2 - trace(S) • S + secondInvariant(S) • I`,
   - `adj3 S.transpose = (adj3 S).transpose`, `adj3 S.reflectH = -((adj3 S).reflectV)`,
     `adj3 S.reflectV = -((adj3 S).reflectH)`, `adj3 S.rot90 = -((adj3 S).rot90.rot90.rot90)`.
2. **Exact Lucas Closure vs `L ^ 2` Diagonal Defect**:
   - While `(lucasSquare C u v) ^ 2` is only semi-magic when `u ^ 2 ≠ v ^ 2` (main-diagonal defect
     `6 * (u ^ 2 - v ^ 2)`), Cayley–Hamilton cancels this defect identically, yielding
     `adj3 (lucasSquare C u v) = lucasSquare (v ^ 2 - u ^ 2) (-3 * C * u) (-3 * C * v)`.
   - Thus the adjugate of **every** `3×3` magic square is a full 8-line magic square, preserving
     `AllDistinct` whenever `C ≠ 0`.
3. **Rational Magic Inverse (`invRat`) on `IsMagicSquareOfSquares`**:
   - Every nonsingular magic square `S` (`IsMagicSum S M`, `det3 S ≠ 0`) has two-sided rational
     inverse `invRat S` satisfying `IsMagicSumRat (invRat S) ((M : ℚ)⁻¹)` (and `AllDistinctRat`
     when `AllDistinct S`), applying unconditionally to every `IsMagicSquareOfSquares S`.
4. **Sign-Mixing Obstruction & Universal Entry Divisibility (`72 ∣ entry`, `576 ∣ center`)**:
   - On every `IsMagicSquareOfSquares S`, `adj3 S` strictly mixes positive and negative entries,
     ruling out `IsMagicSquareOfSquares ((adj3 S).scale k)` and `IsMagicSquareOfRatSquares ((invRat S).scale q)`
     for all scalars `k : ℤ` and `q : ℚ`, while `(72 : ℤ)` divides every entry of `adj3 S` and
     `(576 : ℤ)` divides `(adj3 S).a11`.
-/

namespace MagicSquared.Geometry.AdjugateAndMagicInverse

open MagicSquared.Core.MagicMatrixEigenvalues
open MagicSquared.Core.RationalMagicSquares
open MagicSquared.Geometry.DeterminantZeroLocus

/-! ## 1. Classical `3×3` Adjugate, Cramer's Rule, and `D₄` Equivariance -/

/-- Classical adjugate (transpose of the cofactor matrix) of a `3×3` integer square. -/
def adj3 (S : Square3x3) : Square3x3 where
  a00 :=  (S.a11 * S.a22 - S.a12 * S.a21)
  a01 := -(S.a01 * S.a22 - S.a02 * S.a21)
  a02 :=  (S.a01 * S.a12 - S.a02 * S.a11)
  a10 := -(S.a10 * S.a22 - S.a12 * S.a20)
  a11 :=  (S.a00 * S.a22 - S.a02 * S.a20)
  a12 := -(S.a00 * S.a12 - S.a02 * S.a10)
  a20 :=  (S.a10 * S.a21 - S.a11 * S.a20)
  a21 := -(S.a00 * S.a21 - S.a01 * S.a20)
  a22 :=  (S.a00 * S.a11 - S.a01 * S.a10)

/-- Right Cramer identity: `S · adj3(S) = det3(S) • I`. -/
theorem mul_adj3 (S : Square3x3) : S.mul (adj3 S) = id3.scale (det3 S) := by
  dsimp [Square3x3.mul, adj3, id3, Square3x3.scale, det3]
  congr 1 <;> ring

/-- Left Cramer identity: `adj3(S) · S = det3(S) • I`. -/
theorem adj3_mul (S : Square3x3) : (adj3 S).mul S = id3.scale (det3 S) := by
  dsimp [Square3x3.mul, adj3, id3, Square3x3.scale, det3]
  congr 1 <;> ring

/-- Polynomial Cayley–Hamilton representation of `adj3 S`:
`adj3 S = S ^ 2 - trace(S) • S + secondInvariant(S) • I`. -/
theorem adj3_eq_cayley_hamilton (S : Square3x3) :
    adj3 S = add (sub (S.mul S) (S.scale S.trace)) (id3.scale (secondInvariant S)) := by
  dsimp [adj3, add, sub, Square3x3.mul, Square3x3.scale, Square3x3.trace, id3, secondInvariant]
  congr 1 <;> ring

/-- `adj3` is homogeneous of degree `2` under entry-wise scaling. -/
theorem adj3_scale (k : ℤ) (S : Square3x3) : adj3 (S.scale k) = (adj3 S).scale (k ^ 2) := by
  dsimp [adj3, Square3x3.scale]; congr 1 <;> ring

/-- Cauchy–Sylvester determinant identity for the `3×3` adjugate: `det3 (adj3 S) = (det3 S) ^ 2`. -/
theorem det3_adj3 (S : Square3x3) : det3 (adj3 S) = (det3 S) ^ 2 := by
  dsimp [det3, adj3]; ring

/-- Double-adjugate identity on `3×3` matrices: `adj3 (adj3 S) = S.scale (det3 S)`. -/
theorem adj3_adj3 (S : Square3x3) : adj3 (adj3 S) = S.scale (det3 S) := by
  dsimp [adj3, det3, Square3x3.scale]; congr 1 <;> ring

/-- Contragredient `D₄` equivariance of `adj3` (`reflectH` and `reflectV` swap under `adj3`,
and `rot90` maps to `-rot270`). -/
theorem adj3_d4_symmetries (S : Square3x3) :
    adj3 S.transpose = (adj3 S).transpose ∧
    adj3 S.reflectH = ((adj3 S).reflectV).scale (-1) ∧
    adj3 S.reflectV = ((adj3 S).reflectH).scale (-1) ∧
    adj3 S.rot90 = ((adj3 S).rot90.rot90.rot90).scale (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp [adj3, Square3x3.transpose, Square3x3.reflectH, Square3x3.reflectV,
      Square3x3.rot90, Square3x3.scale]; congr 1 <;> ring)

/-! ## 2. Exact Lucas Adjugate Closure vs `L ^ 2` Diagonal Defect -/

/-- Contrast with matrix squaring: `(lucasSquare C u v) ^ 2` has all 6 row/column sums and its
anti-diagonal sum equal to `9 * C ^ 2`, while its main diagonal equals `9 * C ^ 2 + 6 * (u ^ 2 - v ^ 2)`,
so `(lucasSquare C u v) ^ 2` is magic if and only if `u ^ 2 = v ^ 2` (never when `AllDistinct`). -/
theorem lucas_mul_self_magic_iff (C u v : ℤ) :
    (∃ M : ℤ, IsMagicSum ((lucasSquare C u v).mul (lucasSquare C u v)) M) ↔ u ^ 2 = v ^ 2 := by
  constructor
  · rintro ⟨M, hr0, _, _, _, _, _, hd0, hd1⟩
    dsimp [Square3x3.mul, lucasSquare] at hr0 hd0 hd1
    have : 6 * (u ^ 2 - v ^ 2) = 0 := by linarith
    have : u ^ 2 - v ^ 2 = 0 := by omega
    linarith
  · intro huv
    refine ⟨9 * C ^ 2, ?_⟩
    have hr0 : ((lucasSquare C u v).mul (lucasSquare C u v)).a00 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a01 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a02 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; ring
    have hr1 : ((lucasSquare C u v).mul (lucasSquare C u v)).a10 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a11 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a12 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; ring
    have hr2 : ((lucasSquare C u v).mul (lucasSquare C u v)).a20 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a21 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a22 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; ring
    have hc0 : ((lucasSquare C u v).mul (lucasSquare C u v)).a00 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a10 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a20 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; ring
    have hc1 : ((lucasSquare C u v).mul (lucasSquare C u v)).a01 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a11 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a21 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; ring
    have hc2 : ((lucasSquare C u v).mul (lucasSquare C u v)).a02 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a12 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a22 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; ring
    have hd0 : ((lucasSquare C u v).mul (lucasSquare C u v)).a00 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a11 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a22 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; linear_combination 6 * huv
    have hd1 : ((lucasSquare C u v).mul (lucasSquare C u v)).a02 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a11 +
        ((lucasSquare C u v).mul (lucasSquare C u v)).a20 = 9 * C ^ 2 := by
      dsimp [Square3x3.mul, lucasSquare]; ring
    exact ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩

/-- **Exact Magic Adjugate Formula**: For every `C, u, v : ℤ`,
`adj3 (lucasSquare C u v) = lucasSquare (v ^ 2 - u ^ 2) (-3 * C * u) (-3 * C * v)`. -/
theorem adj3_lucasSquare (C u v : ℤ) :
    adj3 (lucasSquare C u v) = lucasSquare (v ^ 2 - u ^ 2) (-3 * C * u) (-3 * C * v) := by
  dsimp [adj3, lucasSquare]
  congr 1 <;> ring

/-- The adjugate of every `lucasSquare C u v` is a full 8-line magic square with magic sum
`3 * (v ^ 2 - u ^ 2)`. -/
theorem adj3_lucasSquare_isMagicSum (C u v : ℤ) :
    IsMagicSum (adj3 (lucasSquare C u v)) (3 * (v ^ 2 - u ^ 2)) := by
  rw [adj3_lucasSquare]
  exact lucasSquare_isMagicSum (v ^ 2 - u ^ 2) (-3 * C * u) (-3 * C * v)

/-- **Universal Magic Closure of `adj3`**: For every `3×3` magic square `S` (`IsMagicSum S M`),
`adj3 S` is a full 8-line magic square with magic sum `3 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2)`,
satisfying `M * (3 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2)) = det3 S`. -/
theorem adj3_isMagicSum_of_isMagicSum (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    IsMagicSum (adj3 S) (3 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2)) ∧
    M * (3 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2)) = det3 S := by
  have hS := ((isMagic_iff_lucas S M).mp h).2
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hS]
    exact adj3_lucasSquare_isMagicSum S.a11 (S.a22 - S.a11) (S.a20 - S.a11)
  · rw [det3_of_isMagicSum_magicSum S M h]; ring

/-- Whenever `C ≠ 0`, `adj3 (lucasSquare C u v)` has 9 distinct entries iff `lucasSquare C u v` does. -/
theorem allDistinct_adj3_lucas_iff {C u v : ℤ} (hC : C ≠ 0) :
    AllDistinct (adj3 (lucasSquare C u v)) ↔ AllDistinct (lucasSquare C u v) := by
  rw [adj3_lucasSquare, distinct_lucas_iff, distinct_lucas_iff]
  have h3C : (-3 * C : ℤ) ≠ 0 := by omega
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hu; apply h1; rw [hu]; ring
    · intro hv; apply h2; rw [hv]; ring
    · intro huv; apply h3; rw [huv]
    · intro huv; apply h4; rw [huv]; ring
    · intro huv; apply h5; rw [huv]; ring
    · intro huv; apply h6; rw [huv]; ring
    · intro huv; apply h7; rw [huv]; ring
    · intro huv; apply h8; rw [huv]; ring
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; exact h1 (mul_left_cancel₀ h3C (by linear_combination e))
    · intro e; exact h2 (mul_left_cancel₀ h3C (by linear_combination e))
    · intro e; exact h3 (mul_left_cancel₀ h3C (by linear_combination e))
    · intro e; exact h4 (mul_left_cancel₀ h3C (by linear_combination e))
    · intro e; exact h5 (mul_left_cancel₀ h3C (by linear_combination e))
    · intro e; exact h6 (mul_left_cancel₀ h3C (by linear_combination e))
    · intro e; exact h7 (mul_left_cancel₀ h3C (by linear_combination e))
    · intro e; exact h8 (mul_left_cancel₀ h3C (by linear_combination e))

/-- At `C = 0` (`M = 0`), `adj3 (lucasSquare 0 u v)` collapses to the constant square `lucasSquare (v^2 - u^2) 0 0`. -/
theorem adj3_lucasSquare_center_zero (u v : ℤ) :
    adj3 (lucasSquare 0 u v) = lucasSquare (v ^ 2 - u ^ 2) 0 0 := by
  rw [adj3_lucasSquare]; simp

/-! ## 3. Rational Matrix Inverse `invRat` on Nonsingular Magic Squares -/

/-- `3×3` matrix multiplication on `Square3x3Rat`. -/
def mulRat (P Q : Square3x3Rat) : Square3x3Rat where
  a00 := P.a00 * Q.a00 + P.a01 * Q.a10 + P.a02 * Q.a20
  a01 := P.a00 * Q.a01 + P.a01 * Q.a11 + P.a02 * Q.a21
  a02 := P.a00 * Q.a02 + P.a01 * Q.a12 + P.a02 * Q.a22
  a10 := P.a10 * Q.a00 + P.a11 * Q.a10 + P.a12 * Q.a20
  a11 := P.a10 * Q.a01 + P.a11 * Q.a11 + P.a12 * Q.a21
  a12 := P.a10 * Q.a02 + P.a11 * Q.a12 + P.a12 * Q.a22
  a20 := P.a20 * Q.a00 + P.a21 * Q.a10 + P.a22 * Q.a20
  a21 := P.a20 * Q.a01 + P.a21 * Q.a11 + P.a22 * Q.a21
  a22 := P.a20 * Q.a02 + P.a21 * Q.a12 + P.a22 * Q.a22

/-- The `3×3` rational identity matrix. -/
def id3Rat : Square3x3Rat := Square3x3Rat.ofSquare3x3 id3

/-- Exact rational matrix inverse `(det3 S)⁻¹ • adj3 S` of `S : Square3x3`. -/
def invRat (S : Square3x3) : Square3x3Rat :=
  (Square3x3Rat.ofSquare3x3 (adj3 S)).scale ((det3 S : ℚ)⁻¹)

private theorem ofSquare3x3_mul (S T : Square3x3) :
    mulRat (Square3x3Rat.ofSquare3x3 S) (Square3x3Rat.ofSquare3x3 T) =
      Square3x3Rat.ofSquare3x3 (S.mul T) := by
  dsimp [mulRat, Square3x3Rat.ofSquare3x3, Square3x3.mul]
  congr 1 <;> push_cast <;> ring

/-- Two-sided matrix inverse identity over `ℚ` whenever `det3 S ≠ 0`. -/
theorem mulRat_invRat_cancel {S : Square3x3} (hdet : det3 S ≠ 0) :
    mulRat (Square3x3Rat.ofSquare3x3 S) (invRat S) = id3Rat ∧
    mulRat (invRat S) (Square3x3Rat.ofSquare3x3 S) = id3Rat := by
  have hdQ : (det3 S : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hmr : ∀ (A B : Square3x3Rat) (c : ℚ), mulRat A (B.scale c) = (mulRat A B).scale c := by
    intro A B c; dsimp [mulRat, Square3x3Rat.scale]; congr 1 <;> ring
  have hml : ∀ (A B : Square3x3Rat) (c : ℚ), mulRat (A.scale c) B = (mulRat A B).scale c := by
    intro A B c; dsimp [mulRat, Square3x3Rat.scale]; congr 1 <;> ring
  dsimp [invRat, id3Rat]
  rw [hmr, hml, ofSquare3x3_mul, ofSquare3x3_mul, mul_adj3, adj3_mul,
    Square3x3Rat.ofSquare3x3_scale, Square3x3Rat.scale_scale, inv_mul_cancel₀ hdQ,
    Square3x3Rat.scale_one]
  exact ⟨rfl, rfl⟩

/-- **Magic Inverse Theorem**: For every nonsingular `3×3` magic square `S` (`IsMagicSum S M`,
`det3 S ≠ 0`), `M ≠ 0` and `invRat S` is a full 8-line rational magic square with magic sum `M⁻¹`. -/
theorem invRat_isMagicSumRat {S : Square3x3} {M : ℤ}
    (hM : IsMagicSum S M) (hdet : det3 S ≠ 0) :
    M ≠ 0 ∧ IsMagicSumRat (invRat S) ((M : ℚ)⁻¹) := by
  have hM_ne : M ≠ 0 := by
    intro h0
    exact hdet ((det3_eq_zero_iff_of_isMagicSum S M hM).mpr (Or.inl h0))
  rcases adj3_isMagicSum_of_isMagicSum S M hM with ⟨hadj, hprod⟩
  have hadjQ : IsMagicSumRat (Square3x3Rat.ofSquare3x3 (adj3 S))
      ((3 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2) : ℤ) : ℚ) := by
    rcases hadj with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp [Square3x3Rat.ofSquare3x3]; exact_mod_cast ‹_›)
  have hscaled := isMagicSumRat_scale ((det3 S : ℚ)⁻¹) _ _ hadjQ
  have hdQ : (det3 S : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hMQ : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne
  set Nz : ℤ := 3 * ((S.a20 - S.a11) ^ 2 - (S.a22 - S.a11) ^ 2)
  have hprodQ : (M : ℚ) * (Nz : ℚ) = (det3 S : ℚ) := by exact_mod_cast hprod
  have hN : (Nz : ℚ) ≠ 0 := fun h0 => hdQ (by rw [← hprodQ, h0, mul_zero])
  have hsum_eq : (det3 S : ℚ)⁻¹ * (Nz : ℚ) = (M : ℚ)⁻¹ := by
    rw [← hprodQ, mul_inv, mul_assoc, inv_mul_cancel₀ hN, mul_one]
  rw [hsum_eq] at hscaled
  exact ⟨hM_ne, hscaled⟩

/-- **Magic Square of Squares Inverse Theorem**: Every `IsMagicSquareOfSquares S` (with magic sum `M`)
possesses a two-sided rational matrix inverse `invRat S` that is itself a full 8-line magic square
with magic sum `M⁻¹` and 9 pairwise distinct rational entries (`AllDistinctRat (invRat S)`). -/
theorem magicSquareOfSquares_has_distinct_magic_inverse (S : Square3x3) (M : ℤ)
    (h : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) :
    mulRat (Square3x3Rat.ofSquare3x3 S) (invRat S) = id3Rat ∧
    mulRat (invRat S) (Square3x3Rat.ofSquare3x3 S) = id3Rat ∧
    IsMagicSumRat (invRat S) ((M : ℚ)⁻¹) ∧
    AllDistinctRat (invRat S) := by
  have hdet := det3_ne_zero_of_isMagicSquareOfSquares S h
  rcases mulRat_invRat_cancel hdet with ⟨hl, hr⟩
  have hinvM := (invRat_isMagicSumRat hM hdet).2
  have hc_ne : S.a11 ≠ 0 := by
    have hc_pos := (h.2.2 S.a11 (by simp [Square3x3.toList])).1; omega
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have hadj_dist : AllDistinct (adj3 S) := by
    conv => arg 1; arg 1; rw [hS]
    exact (allDistinct_adj3_lucas_iff hc_ne).mpr (hS ▸ h.2.1)
  have hcast_dist : AllDistinctRat (Square3x3Rat.ofSquare3x3 (adj3 S)) := by
    unfold AllDistinctRat
    rw [Square3x3Rat.ofSquare3x3_toList]
    exact hadj_dist.map Int.cast_injective
  have hdQ : (det3 S : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr hdet)
  have hinv_dist : AllDistinctRat (invRat S) := by
    unfold AllDistinctRat invRat
    rw [Square3x3Rat.scale_toList]
    exact hcast_dist.map (mul_right_injective₀ hdQ)
  exact ⟨hl, hr, hinvM, hinv_dist⟩

/-! ## 4. Sign-Mixing Obstruction and Universal `72` / `576` Adjugate Divisibility -/

/-- Any nonsingular `3×3` matrix with strictly positive entries has an adjugate that strictly mixes
signs (possessing both a strictly positive entry and a strictly negative entry). -/
theorem adj3_strictly_mixes_signs_of_all_pos {S : Square3x3}
    (hpos : ∀ x ∈ S.toList, 0 < x) (hdet : det3 S ≠ 0) :
    (∃ x ∈ (adj3 S).toList, 0 < x) ∧ (∃ y ∈ (adj3 S).toList, y < 0) := by
  have hs00 := hpos S.a00 (by simp [Square3x3.toList])
  have hs01 := hpos S.a01 (by simp [Square3x3.toList])
  have hs02 := hpos S.a02 (by simp [Square3x3.toList])
  have hoff : S.a00 * (adj3 S).a01 + S.a01 * (adj3 S).a11 + S.a02 * (adj3 S).a21 = 0 := by
    have h := congrArg Square3x3.a01 (mul_adj3 S)
    dsimp [Square3x3.mul, id3, Square3x3.scale] at h; linarith
  have hcol_ne : (adj3 S).a01 ≠ 0 ∨ (adj3 S).a11 ≠ 0 ∨ (adj3 S).a21 ≠ 0 := by
    by_contra hall0; push_neg at hall0
    rcases hall0 with ⟨z1, z2, z3⟩
    have hdet2 := det3_adj3 S
    have hz : det3 (adj3 S) = 0 := by dsimp [det3]; rw [z1, z2, z3]; ring
    rw [hz] at hdet2
    exact hdet (pow_eq_zero hdet2.symm)
  constructor
  · by_contra hno_pos; push_neg at hno_pos
    have b1 := hno_pos (adj3 S).a01 (by simp [Square3x3.toList])
    have b2 := hno_pos (adj3 S).a11 (by simp [Square3x3.toList])
    have b3 := hno_pos (adj3 S).a21 (by simp [Square3x3.toList])
    rcases hcol_ne with h1 | h2 | h3
    · have : (adj3 S).a01 < 0 := by omega
      nlinarith
    · have : (adj3 S).a11 < 0 := by omega
      nlinarith
    · have : (adj3 S).a21 < 0 := by omega
      nlinarith
  · by_contra hno_neg; push_neg at hno_neg
    have b1 := hno_neg (adj3 S).a01 (by simp [Square3x3.toList])
    have b2 := hno_neg (adj3 S).a11 (by simp [Square3x3.toList])
    have b3 := hno_neg (adj3 S).a21 (by simp [Square3x3.toList])
    rcases hcol_ne with h1 | h2 | h3
    · have : 0 < (adj3 S).a01 := by omega
      nlinarith
    · have : 0 < (adj3 S).a11 := by omega
      nlinarith
    · have : 0 < (adj3 S).a21 := by omega
      nlinarith

/-- **Inverse Disjointness Theorem**: For every `IsMagicSquareOfSquares S`, no integer scalar
multiple `(adj3 S).scale k` is an `IsMagicSquareOfSquares`, and no rational scalar multiple
`(invRat S).scale q` is an `IsMagicSquareOfRatSquares`. -/
theorem adj3_and_invRat_never_magic_of_squares (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (∀ k : ℤ, ¬ IsMagicSquareOfSquares ((adj3 S).scale k)) ∧
    (∀ q : ℚ, ¬ IsMagicSquareOfRatSquares ((invRat S).scale q)) := by
  have hpos : ∀ x ∈ S.toList, 0 < x := fun x hx => (h.2.2 x hx).1
  have hdet := det3_ne_zero_of_isMagicSquareOfSquares S h
  rcases adj3_strictly_mixes_signs_of_all_pos hpos hdet with ⟨⟨x, hx, hx_pos⟩, ⟨y, hy, hy_neg⟩⟩
  refine ⟨fun k hk => ?_, fun q hq => ?_⟩
  · have hkx : 0 < k * x := (hk.2.2 (k * x) (by rw [Square3x3.scale_toList]; exact List.mem_map_of_mem _ hx)).1
    have hky : 0 < k * y := (hk.2.2 (k * y) (by rw [Square3x3.scale_toList]; exact List.mem_map_of_mem _ hy)).1
    nlinarith
  · dsimp [invRat] at hq
    rw [Square3x3Rat.scale_scale] at hq
    set c : ℚ := q * (det3 S : ℚ)⁻¹
    have hmem_x : c * (x : ℚ) ∈ ((Square3x3Rat.ofSquare3x3 (adj3 S)).scale c).toList := by
      rw [Square3x3Rat.scale_toList, Square3x3Rat.ofSquare3x3_toList, List.map_map]
      exact List.mem_map_of_mem _ hx
    have hmem_y : c * (y : ℚ) ∈ ((Square3x3Rat.ofSquare3x3 (adj3 S)).scale c).toList := by
      rw [Square3x3Rat.scale_toList, Square3x3Rat.ofSquare3x3_toList, List.map_map]
      exact List.mem_map_of_mem _ hy
    have hcx : 0 < c * (x : ℚ) := (hq.2.2 _ hmem_x).1
    have hcy : 0 < c * (y : ℚ) := (hq.2.2 _ hmem_y).1
    have hxQ : (0 : ℚ) < x := Int.cast_pos.mpr hx_pos
    have hyQ : (y : ℚ) < 0 := Int.cast_lt_zero.mpr hy_neg
    nlinarith

/-- **Universal Adjugate Divisibility Theorem**: On every `IsMagicSquareOfSquares S`,
`72` divides every entry of `adj3 S`, `576` divides the center `(adj3 S).a11`, and
`129600 ^ 2 = 16796160000` divides `det3 (adj3 S)`. -/
theorem adj3_divisibility_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (∀ x ∈ (adj3 S).toList, (72 : ℤ) ∣ x) ∧
    (576 : ℤ) ∣ (adj3 S).a11 ∧
    (16796160000 : ℤ) ∣ det3 (adj3 S) := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagic, _, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S h
  rcases hmagic.1 with ⟨M, hM⟩
  have hluc := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  set C := R.toSquare.a11; set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  rcases twenty_four_dvd_steps R C u v hpos hprim hmagic hluc with ⟨⟨ku, hku⟩, ⟨kv, hkv⟩, _, _⟩
  have hadj_R : adj3 R.toSquare = lucasSquare (v ^ 2 - u ^ 2) (-3 * C * u) (-3 * C * v) := by
    conv_lhs => rw [hluc]
    exact adj3_lucasSquare C u v
  have hc576 : (576 : ℤ) ∣ (adj3 S).a11 := by
    rw [hscale, adj3_scale]
    dsimp [Square3x3.scale]
    have ha11 : (adj3 R.toSquare).a11 = 576 * (kv ^ 2 - ku ^ 2) := by
      rw [hadj_R]; dsimp [lucasSquare]; rw [hku, hkv]; ring
    rw [ha11]
    exact ⟨((g : ℤ) ^ 2) ^ 2 * (kv ^ 2 - ku ^ 2), by ring⟩
  have hall72 : ∀ x ∈ (adj3 S).toList, (72 : ℤ) ∣ x := by
    rw [hscale, adj3_scale, Square3x3.scale_toList, hadj_R]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy72 : (72 : ℤ) ∣ y := by
      simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) + C * ku, by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) - C * ku - C * kv, by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) + C * kv, by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) - C * ku + C * kv, by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2), by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) + C * ku - C * kv, by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) - C * kv, by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) + C * ku + C * kv, by rw [hku, hkv]; ring⟩
      · exact ⟨8 * (kv ^ 2 - ku ^ 2) - C * ku, by rw [hku, hkv]; ring⟩
    rcases hy72 with ⟨m, rfl⟩
    exact ⟨((g : ℤ) ^ 2) ^ 2 * m, by ring⟩
  have hdet_sq : (16796160000 : ℤ) ∣ det3 (adj3 S) := by
    rw [det3_adj3]
    rcases det3_dvd_129600_of_isMagicSquareOfSquares S h with ⟨k, hk⟩
    exact ⟨k ^ 2, by rw [hk]; ring⟩
  exact ⟨hall72, hc576, hdet_sq⟩

end MagicSquared.Geometry.AdjugateAndMagicInverse
