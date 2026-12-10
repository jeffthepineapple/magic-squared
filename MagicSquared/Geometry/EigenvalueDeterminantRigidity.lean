import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Determinant
import MagicSquared.Core.Primitive
import MagicSquared.Core.MagicMatrixEigenvalues
import MagicSquared.Geometry.GramMatrixAndOrthogonality
import MagicSquared.Geometry.DeterminantZeroLocus
import MagicSquared.Descent.NoCongruentStepOneOrTwo
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Split-Quaternion Basis Algebra, Spectral–Determinant Duality, and Integer-Eigenvalue Rigidity

This module unifies the orthogonal Frobenius basis `(ones3x3, uBasis3x3, vBasis3x3)` from
`GramMatrixAndOrthogonality` with the matrix-algebraic spectral theory of `MagicMatrixEigenvalues`,
the determinant divisibility/sign laws of `DeterminantZeroLocus`, and the unique squarefree core
of `NoCongruentStepOneOrTwo`:

1. **Symmetric / Skew-Symmetric Split & Clifford `Cl(1,1)` Algebra**:
   - `ones3x3` and `uBasis3x3` are symmetric (`Bᵀ = B`), whereas `vBasis3x3` is skew-symmetric
     (`vBasis3x3ᵀ = -vBasis3x3`), giving the exact symmetric/skew decomposition of `lucasSquare C u v`
     and proving every distinct `3×3` magic square is strictly non-symmetric (`Sᵀ ≠ S`, with
     `frobNormSq (S - Sᵀ) ≥ 13824` on `IsMagicSquareOfSquares S`).
   - Defining `projPerp3 = 3 • id3 - ones3x3` (`projPerp3² = 3 • projPerp3`), the traceless basis
     satisfies the split-quaternion (`Cl(1,1)`) relations `uBasis3x3² = projPerp3`,
     `vBasis3x3² = -projPerp3`, and `uBasis3x3 * vBasis3x3 + vBasis3x3 * uBasis3x3 = 0`, explaining
     the Euclidean `(+, +)` signature of `frobNormSq = 9C² + 6(u² + v²)` versus the Lorentzian
     `(+, -)` signature of `trace(L²) = 9C² + 6(u² - v²)`.
2. **Spectral–Determinant Duality, `6912` Discriminant Divisibility & `reflectH` Sign Dichotomy**:
   - `4 * det3 (lucasSquare C u v) = -3 * C * lucasQuadDiscriminant u v`,
   - `(576 : ℤ) ∣ u ^ 2 - v ^ 2`, `(6912 : ℤ) ∣ lucasQuadDiscriminant u v`, and
     `34560 ≤ |lucasQuadDiscriminant u v|` on every `IsMagicSquareOfSquares (lucasSquare C u v)`,
   - Across `(S, S.reflectH)` on `IsMagicSquareOfSquares S`, exactly one orientation (`det3 < 0`)
     has `lucasQuadDiscriminant > 0` and the other (`det3 > 0`) has `lucasQuadDiscriminant < 0`
     (hence no non-magic integer eigenvalues).
3. **Integer-Eigenvalue ↔ Determinant-Square & `squarefreeCore = 3` Rigidity Theorem**:
   - For any `IsMagicSquareOfSquares S` (`S = lucasSquare C u v`), `S` admits a non-magic integer
     eigenvalue (`charPoly S` splits over `ℤ` into `(X - 3C)(X - μ)(X + μ)`) **if and only if**
     `∃ K : ℤ, -det3 S = 3 * K ^ 2`, equivalently `∃ m ≠ 0, u ^ 2 - v ^ 2 = 3 * m ^ 2`.
   - Whenever this holds, `det3 S < 0`, `(72 : ℤ) ∣ μ`, `144 ≤ |μ|`, `|μ| < 2 * C`,
     `(24 : ℤ) ∣ m` (`20736 ∣ lucasQuadDiscriminant u v`), and
     `squarefreeCore ((u + v).natAbs * (u - v).natAbs) = 3`.
-/

namespace MagicSquared.Geometry.EigenvalueDeterminantRigidity

open MagicSquared.Geometry.GramMatrixAndOrthogonality
open MagicSquared.Geometry.DeterminantZeroLocus
open MagicSquared.Descent.NoCongruentStepOneOrTwo
open MagicSquared.Core.MagicMatrixEigenvalues
  (id3 charPoly lucasQuadFactor lucasQuadDiscriminant IsEigenvalueInt
   lucas_isEigenvalueInt_iff charPoly_lucas_factored trace_sq_lucas)

@[simp] private theorem add_def (A B : Square3x3) : A + B = add3x3 A B := rfl
@[simp] private theorem sub_def (A B : Square3x3) : A - B = sub3x3 A B := rfl
@[simp] private theorem neg_def (A : Square3x3) : -A = neg3x3 A := rfl
@[simp] private theorem smul_def (c : ℤ) (A : Square3x3) : c • A = smul3x3 c A := rfl

/-! ## 1. Symmetric / Skew-Symmetric Split & Clifford `Cl(1,1)` Basis Algebra -/

/-- `ones3x3` and `uBasis3x3` are symmetric, whereas `vBasis3x3` is skew-symmetric. -/
theorem magic_basis_transpose_laws :
    ones3x3.transpose = ones3x3 ∧
    uBasis3x3.transpose = uBasis3x3 ∧
    vBasis3x3.transpose = -vBasis3x3 :=
  ⟨rfl, rfl, rfl⟩

/-- Symmetric and skew-symmetric parts of `lucasSquare C u v` in the orthogonal magic basis. -/
theorem lucasSquare_symm_skew_decomp (C u v : ℤ) :
    lucasSquare C u v + (lucasSquare C u v).transpose =
      (2 * C) • ones3x3 + (2 * u) • uBasis3x3 ∧
    lucasSquare C u v - (lucasSquare C u v).transpose = (2 * v) • vBasis3x3 := by
  refine ⟨?_, ?_⟩ <;>
    (simp only [add_def, sub_def, smul_def];
     dsimp [lucasSquare, Square3x3.transpose, ones3x3, uBasis3x3, vBasis3x3, add3x3, sub3x3, smul3x3];
     congr 1 <;> ring)

/-- `frobNormSq (S - S.transpose) = 24 * v ^ 2` for `S = lucasSquare C u v`. -/
theorem frobNormSq_lucas_sub_transpose (C u v : ℤ) :
    frobNormSq (lucasSquare C u v - (lucasSquare C u v).transpose) = 24 * v ^ 2 := by
  simp only [sub_def]
  dsimp [frobNormSq, frobInner, sub3x3, lucasSquare, Square3x3.transpose]; ring

/-- `lucasSquare C u v` is symmetric if and only if `v = 0`. -/
theorem lucasSquare_transpose_eq_self_iff (C u v : ℤ) :
    (lucasSquare C u v).transpose = lucasSquare C u v ↔ v = 0 := by
  rw [transpose_lucasSquare]
  refine ⟨fun h => ?_, fun h => by subst h; simp⟩
  have h20 := congrArg Square3x3.a20 h; dsimp [lucasSquare] at h20; omega

/-- Every `3×3` magic square with pairwise distinct entries is strictly non-symmetric (`Sᵀ ≠ S`). -/
theorem no_symmetric_distinct_magic_square (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hd : AllDistinct S) :
    S.transpose ≠ S ∧ 24 ≤ frobNormSq (S - S.transpose) := by
  have hS := ((isMagic_iff_lucas S M).mp hM).2
  have hv0 : S.a20 - S.a11 ≠ 0 := ((distinct_lucas_iff _ _ _).mp (hS ▸ hd)).2.1
  have hv_sq : 1 ≤ (S.a20 - S.a11) ^ 2 := by
    rcases le_or_gt (S.a20 - S.a11) 0 with _ | _
    · have : S.a20 - S.a11 ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ S.a20 - S.a11 := by omega
      nlinarith
  refine ⟨fun hsym => hv0 ?_, ?_⟩
  · conv at hsym => lhs; rw [hS]
    conv at hsym => rhs; rw [hS]
    exact (lucasSquare_transpose_eq_self_iff _ _ _).mp hsym
  · conv_rhs => rw [hS]
    rw [frobNormSq_lucas_sub_transpose]; linarith

/-- The `3`-scaled orthogonal projector `3 • id3 - ones3x3` onto the zero-sum subspace. -/
def projPerp3 : Square3x3 := (3 : ℤ) • id3 - ones3x3

/-- **Clifford `Cl(1,1)` / Split-Quaternion Algebra of `(ones3x3, uBasis3x3, vBasis3x3)`**:
`ones3x3² = 3 • ones3x3`, `projPerp3² = 3 • projPerp3`, `ones3x3` annihilates `uBasis3x3`,
`vBasis3x3`, and `projPerp3` on both sides, while `uBasis3x3² = projPerp3`,
`vBasis3x3² = -projPerp3`, and `uBasis3x3 * vBasis3x3 + vBasis3x3 * uBasis3x3 = zero3x3`. -/
theorem magic_basis_clifford_algebra :
    ones3x3.mul ones3x3 = (3 : ℤ) • ones3x3 ∧
    projPerp3.mul projPerp3 = (3 : ℤ) • projPerp3 ∧
    ones3x3.mul uBasis3x3 = zero3x3 ∧ uBasis3x3.mul ones3x3 = zero3x3 ∧
    ones3x3.mul vBasis3x3 = zero3x3 ∧ vBasis3x3.mul ones3x3 = zero3x3 ∧
    uBasis3x3.mul uBasis3x3 = projPerp3 ∧
    vBasis3x3.mul vBasis3x3 = -projPerp3 ∧
    uBasis3x3.mul vBasis3x3 + vBasis3x3.mul uBasis3x3 = zero3x3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lorentzian quadratic law on the traceless step plane:
`(u • uBasis3x3 + v • vBasis3x3)² = (u ^ 2 - v ^ 2) • projPerp3`. -/
theorem traceless_step_mul_self (u v : ℤ) :
    (u • uBasis3x3 + v • vBasis3x3).mul (u • uBasis3x3 + v • vBasis3x3) =
      (u ^ 2 - v ^ 2) • projPerp3 := by
  simp only [projPerp3, add_def, sub_def, smul_def]
  dsimp [Square3x3.mul, add3x3, sub3x3, smul3x3, id3, ones3x3, uBasis3x3, vBasis3x3, lucasSquare]
  congr 1 <;> ring

/-- Exact Euclidean–Lorentzian duality identities pairing `frobNormSq` and `trace (L.mul L)`. -/
theorem frobNormSq_trace_sq_duality (C u v : ℤ) :
    frobNormSq (lucasSquare C u v) - ((lucasSquare C u v).mul (lucasSquare C u v)).trace =
      12 * v ^ 2 ∧
    frobNormSq (lucasSquare C u v) + ((lucasSquare C u v).mul (lucasSquare C u v)).trace =
      18 * C ^ 2 + 12 * u ^ 2 := by
  rw [parseval_lucasSquare, trace_sq_lucas]
  exact ⟨by ring, by ring⟩

/-! ## 2. Spectral–Determinant Duality, `6912` Divisibility, and `reflectH` Dichotomy -/

/-- Exact polynomial bridge between `det3` and `lucasQuadDiscriminant = 12 * (u ^ 2 - v ^ 2)`. -/
theorem four_mul_det3_eq_neg_three_center_mul_discriminant (C u v : ℤ) :
    4 * det3 (lucasSquare C u v) = -3 * C * lucasQuadDiscriminant u v := by
  rw [det3_lucas]; dsimp [lucasQuadDiscriminant]; ring

/-- `det3 (lucasSquare C u v)` equals the product `(3 * C) * lucasQuadFactor u v 0`. -/
theorem det3_lucas_eq_three_center_mul_quadFactor_zero (C u v : ℤ) :
    det3 (lucasSquare C u v) = (3 * C) * lucasQuadFactor u v 0 := by
  rw [det3_lucas]; dsimp [lucasQuadFactor]; ring

/-- On **every** `IsMagicSquareOfSquares S` (`S = lucasSquare C u v`),
`(576 : ℤ) ∣ u ^ 2 - v ^ 2`, `(6912 : ℤ) ∣ lucasQuadDiscriminant u v`,
`2880 ≤ |u ^ 2 - v ^ 2|`, and `34560 ≤ |lucasQuadDiscriminant u v|`. -/
theorem discriminant_divisibility_and_lower_bound_of_magic (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v) :
    (576 : ℤ) ∣ (u ^ 2 - v ^ 2) ∧
    (6912 : ℤ) ∣ lucasQuadDiscriminant u v ∧
    2880 ≤ |u ^ 2 - v ^ 2| ∧
    34560 ≤ |lucasQuadDiscriminant u v| ∧
    (13824 : ℤ) ≤ frobNormSq (S - S.transpose) := by
  have ha11 : S.a11 = C := by rw [hL]; rfl
  have hC_pos : 0 < C := ha11 ▸ (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
  rcases center_mul_5184_dvd_det3 S hS with ⟨k, hk⟩
  rw [ha11, hL, det3_lucas] at hk
  have h9C : (9 * C : ℤ) ≠ 0 := by omega
  have h576_eq : u ^ 2 - v ^ 2 = 576 * (-k) :=
    mul_left_cancel₀ h9C (by linarith)
  have hdvd576 : (576 : ℤ) ∣ (u ^ 2 - v ^ 2) := ⟨-k, h576_eq⟩
  have hdvd6912 : (6912 : ℤ) ∣ lucasQuadDiscriminant u v := by
    refine ⟨-k, ?_⟩; dsimp [lucasQuadDiscriminant]; linarith
  have hlo := (abs_det3_lower_bounds_of_magic S hS).1
  rw [ha11, hL, det3_lucas, abs_mul, abs_of_pos (by omega : 0 < 9 * C),
    abs_sub_comm] at hlo
  have h2880 : 2880 ≤ |u ^ 2 - v ^ 2| := by nlinarith
  have hdisc_abs : |lucasQuadDiscriminant u v| = 12 * |u ^ 2 - v ^ 2| := by
    dsimp [lucasQuadDiscriminant]
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 12)]
  -- Also `24 ∣ v` on primitives scales by `g^2` to `24 ∣ v` on all `IsMagicSquareOfSquares S`
  have hv24 : (24 : ℤ) ∣ v := by
    obtain ⟨_, R, g, _, _, hpos, hprim, hmagic, _, _, _, _, _, _, _, hscale, _⟩ :=
      exists_primitive_of_magic_explicit S hS
    rcases hmagic.1 with ⟨M', hM'⟩
    have hlucR := ((isMagic_iff_lucas R.toSquare M').mp hM').2
    rcases twenty_four_dvd_steps R _ _ _ hpos hprim hmagic hlucR with ⟨_, ⟨kv, hkv⟩, _, _⟩
    have hv_eq : v = (g : ℤ) ^ 2 * (R.toSquare.a20 - R.toSquare.a11) := by
      have e20 := congrArg Square3x3.a20 (hL.symm.trans hscale)
      have e11 := congrArg Square3x3.a11 (hL.symm.trans hscale)
      dsimp [lucasSquare, Square3x3.scale] at e20 e11; linarith
    exact ⟨(g : ℤ) ^ 2 * kv, by rw [hv_eq, hkv]; ring⟩
  have hv_ne : v ≠ 0 := ((distinct_lucas_iff C u v).mp (hL ▸ hS.2.1)).2.1
  rcases hv24 with ⟨qv, hqv⟩
  have hqv_ne : qv ≠ 0 := fun h0 => hv_ne (by rw [hqv, h0, mul_zero])
  have hqv_sq : 1 ≤ qv ^ 2 := by
    rcases le_or_gt qv 0 with _ | _
    · have : qv ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ qv := by omega
      nlinarith
  have hskew : 13824 ≤ frobNormSq (S - S.transpose) := by
    rw [hL, frobNormSq_lucas_sub_transpose, hqv]; nlinarith
  exact ⟨hdvd576, hdvd6912, h2880, by linarith, hskew⟩

/-- **`reflectH` Real vs. Complex Spectral Dichotomy**: across `(S, S.reflectH)` on any
`IsMagicSquareOfSquares S` (`S = lucasSquare C u v`), one orientation has `det3 < 0` and
`0 < lucasQuadDiscriminant` while the other has `0 < det3` and `lucasQuadDiscriminant < 0`
(admitting `3 * C` as its **unique** integer eigenvalue). -/
theorem spectral_reflectH_sign_dichotomy (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ((det3 (lucasSquare C u v) < 0 ∧ 0 < lucasQuadDiscriminant u v ∧
      0 < det3 (lucasSquare C v u) ∧ lucasQuadDiscriminant v u < 0) ∨
     (0 < det3 (lucasSquare C u v) ∧ lucasQuadDiscriminant u v < 0 ∧
      det3 (lucasSquare C v u) < 0 ∧ 0 < lucasQuadDiscriminant v u)) ∧
    (0 < det3 (lucasSquare C u v) →
      ∀ μ : ℤ, IsEigenvalueInt (lucasSquare C u v) μ ↔ μ = 3 * C) := by
  have hC : 0 < C := (h.2.2 C (by simp [Square3x3.toList, lucasSquare])).1
  have hrel1 := four_mul_det3_eq_neg_three_center_mul_discriminant C u v
  have hrel2 := four_mul_det3_eq_neg_three_center_mul_discriminant C v u
  have hanti : lucasQuadDiscriminant v u = -lucasQuadDiscriminant u v := by
    dsimp [lucasQuadDiscriminant]; ring
  refine ⟨?_, ?_⟩
  · rcases det3_sign_dichotomy_of_magic (lucasSquare C u v) h with ⟨hn, hp⟩ | ⟨hp, hn⟩
    · rw [reflectH_lucasSquare] at hp
      have hd1 : 0 < lucasQuadDiscriminant u v := by nlinarith
      exact Or.inl ⟨hn, hd1, hp, by linarith⟩
    · rw [reflectH_lucasSquare] at hn
      have hd1 : lucasQuadDiscriminant u v < 0 := by nlinarith
      exact Or.inr ⟨hp, hd1, hn, by linarith⟩
  · intro hpos μ
    rw [lucas_isEigenvalueInt_iff]
    refine ⟨fun h' => h'.elim id (fun hq => ?_), Or.inl⟩
    exfalso
    dsimp [lucasQuadFactor] at hq
    dsimp [lucasQuadDiscriminant] at hrel1
    have hμ0 := sq_nonneg μ
    nlinarith

/-! ## 3. Integer-Eigenvalue ↔ Determinant-Square & `squarefreeCore = 3` Rigidity -/

private theorem three_dvd_of_three_dvd_sq {x : ℤ} (h : (3 : ℤ) ∣ x ^ 2) : (3 : ℤ) ∣ x := by
  have hx : x = 3 * (x / 3) + x % 3 := (Int.ediv_add_emod x 3).symm
  set q := x / 3
  rcases h with ⟨k, hk⟩
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with r0 | r1 | r2
  · exact ⟨q, by omega⟩
  · exfalso; have hx' : x = 3 * q + 1 := by omega
    rw [hx'] at hk; have : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by ring
    omega
  · exfalso; have hx' : x = 3 * q + 2 := by omega
    rw [hx'] at hk; have : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by ring
    omega

/-- **Integer-Eigenvalue ↔ Determinant-Square Rigidity Theorem**:
For any `IsMagicSquareOfSquares S` (`S = lucasSquare C u v`), the following are equivalent:
1. `S` has an integer eigenvalue `μ ≠ 3 * C`,
2. `charPoly S` splits over `ℤ` as `(X - 3 * C) * (X - μ) * (X + μ)` with `0 < μ`,
3. `∃ m : ℤ, m ≠ 0 ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2`,
4. `∃ K : ℤ, -det3 S = 3 * K ^ 2` (`-det3 S` is `3` times a perfect square). -/
theorem magic_integer_eigenvalue_rigidity_tfae (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v) :
    ((∃ μ : ℤ, μ ≠ 3 * C ∧ IsEigenvalueInt S μ) ↔
      (∃ μ : ℤ, 0 < μ ∧ ∀ X : ℤ, charPoly S X = (X - 3 * C) * (X - μ) * (X + μ))) ∧
    ((∃ μ : ℤ, 0 < μ ∧ ∀ X : ℤ, charPoly S X = (X - 3 * C) * (X - μ) * (X + μ)) ↔
      (∃ m : ℤ, m ≠ 0 ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2)) ∧
    ((∃ m : ℤ, m ≠ 0 ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2) ↔
      (∃ K : ℤ, -det3 S = 3 * K ^ 2)) := by
  have ha11 : S.a11 = C := by rw [hL]; rfl
  have hC_pos_sq : IsPosSquare C := ha11 ▸ hS.2.2 S.a11 (by simp [Square3x3.toList])
  rcases (isPosSquare_iff_exists_pos_root C).mp hC_pos_sq with ⟨c, hc_pos, hC_eq⟩
  have hdet_ne : det3 S ≠ 0 := det3_ne_zero_of_isMagicSquareOfSquares S hS
  have huv_ne : u ^ 2 - v ^ 2 ≠ 0 := fun h0 =>
    hdet_ne (by rw [hL, det3_lucas, show v ^ 2 - u ^ 2 = -(u ^ 2 - v ^ 2) by ring, h0]; ring)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) ↔ (2)
    constructor
    · rintro ⟨μ, hne, heig⟩
      rw [hL, lucas_isEigenvalueInt_iff] at heig
      have hq : μ ^ 2 - 3 * (u ^ 2 - v ^ 2) = 0 := heig.resolve_left hne
      have hμ_ne : μ ≠ 0 := fun h0 => huv_ne (by rw [h0] at hq; linarith)
      refine ⟨|μ|, abs_pos.mpr hμ_ne, fun X => ?_⟩
      rw [hL, charPoly_lucas_factored]
      dsimp [lucasQuadFactor]
      have hsq : |μ| ^ 2 = 3 * (u ^ 2 - v ^ 2) := by rw [sq_abs]; linarith
      rw [← hsq]; ring
    · rintro ⟨μ, hμ_pos, hsplit⟩
      have h0 := hsplit 0
      rw [hL, charPoly_lucas_factored] at h0
      dsimp [lucasQuadFactor] at h0
      have hC_pos : 0 < C := hC_pos_sq.1
      have hμ2 : μ ^ 2 = 3 * (u ^ 2 - v ^ 2) :=
        mul_left_cancel₀ (by omega : (-3 * C : ℤ) ≠ 0) (by linarith)
      refine ⟨-μ, by omega, ?_⟩
      rw [hL, lucas_isEigenvalueInt_iff]
      exact Or.inr (by dsimp [lucasQuadFactor]; linarith)
  · -- (2) ↔ (3)
    constructor
    · rintro ⟨μ, hμ_pos, hsplit⟩
      have h0 := hsplit 0
      rw [hL, charPoly_lucas_factored] at h0
      dsimp [lucasQuadFactor] at h0
      have hC_pos : 0 < C := hC_pos_sq.1
      have hμ2 : μ ^ 2 = 3 * (u ^ 2 - v ^ 2) :=
        mul_left_cancel₀ (by omega : (-3 * C : ℤ) ≠ 0) (by linarith)
      rcases three_dvd_of_three_dvd_sq ⟨u ^ 2 - v ^ 2, hμ2⟩ with ⟨m, rfl⟩
      exact ⟨m, by omega, by linarith⟩
    · rintro ⟨m, hm_ne, hm_eq⟩
      refine ⟨3 * |m|, by positivity, fun X => ?_⟩
      rw [hL, charPoly_lucas_factored]
      dsimp [lucasQuadFactor]
      have hsq : (3 * |m|) ^ 2 = 3 * (u ^ 2 - v ^ 2) := by
        calc (3 * |m|) ^ 2 = 9 * |m| ^ 2 := by ring
          _ = 9 * m ^ 2 := by rw [sq_abs]
          _ = 3 * (u ^ 2 - v ^ 2) := by rw [hm_eq]; ring
      rw [← hsq]; ring
  · -- (3) ↔ (4)
    constructor
    · rintro ⟨m, _, hm_eq⟩
      refine ⟨3 * c * m, ?_⟩
      rw [hL, det3_lucas, hC_eq]; linear_combination 9 * c ^ 2 * hm_eq
    · rintro ⟨K, hK⟩
      rw [hL, det3_lucas, hC_eq] at hK
      have hK_ne : K ≠ 0 := fun h0 => hdet_ne (by rw [hL, det3_lucas, hC_eq]; rw [h0] at hK; linarith)
      have hpos3 : 0 < 3 * (u ^ 2 - v ^ 2) := by
        have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK_ne
        nlinarith
      have hprod_int : c ^ 2 * (3 * (u ^ 2 - v ^ 2)) = K ^ 2 := by linarith
      set N : ℕ := (3 * (u ^ 2 - v ^ 2)).toNat
      have hN_cast : (N : ℤ) = 3 * (u ^ 2 - v ^ 2) := Int.toNat_of_nonneg (le_of_lt hpos3)
      have hN_pos : 0 < N := by omega
      set cn : ℕ := c.toNat
      have hcn_cast : (cn : ℤ) = c := Int.toNat_of_nonneg (le_of_lt hc_pos)
      have hcn_pos : 0 < cn := by omega
      have hKn_pos : 0 < K.natAbs := Int.natAbs_pos.mpr hK_ne
      have hprod_nat : cn ^ 2 * N = K.natAbs ^ 2 := by
        have h1 : ((cn ^ 2 * N : ℕ) : ℤ) = ((K.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast; rw [hcn_cast, hN_cast, sq_abs]; exact hprod_int
        exact Int.ofNat.inj h1
      have hcore1 : squarefreeCore (cn ^ 2 * N) = squarefreeCore N :=
        squarefreeCore_sq_mul hN_pos hcn_pos
      have hsq1 : Squarefree (1 : ℕ) := fun x hx =>
        Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (dvd_trans ⟨x, rfl⟩ hx))
      have hcoreK : squarefreeCore (K.natAbs ^ 2) = 1 := by
        symm
        exact (eq_squarefreeCore_iff (Nat.pow_pos hKn_pos)).mpr ⟨hsq1, K.natAbs, by ring⟩
      have hcoreN : squarefreeCore N = 1 := by rw [← hcore1, hprod_nat, hcoreK]
      have hN_sq : N = (squareRootPart N) ^ 2 := by
        have hfac := (squarefreeCore_spec hN_pos).2.2.2
        rw [hcoreN, one_mul] at hfac; exact hfac
      have hcast : (N : ℤ) = (squareRootPart N : ℤ) ^ 2 := by exact_mod_cast hN_sq
      have hμ2 : (squareRootPart N : ℤ) ^ 2 = 3 * (u ^ 2 - v ^ 2) := by linarith
      rcases three_dvd_of_three_dvd_sq ⟨u ^ 2 - v ^ 2, hμ2⟩ with ⟨m, hm⟩
      rw [hm] at hμ2
      have hm_eq : u ^ 2 - v ^ 2 = 3 * m ^ 2 := by linarith
      exact ⟨m, fun h0 => huv_ne (by rw [hm_eq, h0]; ring), hm_eq⟩

private theorem squarefree_three : Squarefree (3 : ℕ) := by
  intro x hx
  rw [Nat.isUnit_iff]
  have hle : x * x ≤ 3 := Nat.le_of_dvd (by omega) hx
  have hx1 : x ≤ 1 := by nlinarith
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
  omega

private theorem even_of_even_three_mul_sq {z : ℤ} (hz : (2 : ℤ) ∣ 3 * z ^ 2) : (2 : ℤ) ∣ z := by
  have he := (Int.ediv_add_emod z 2).symm
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with r0 | r1
  · exact ⟨z / 2, by omega⟩
  · exfalso; rcases hz with ⟨t, ht⟩
    have hz' : z = 2 * (z / 2) + 1 := by omega
    rw [hz'] at ht
    have : 3 * (2 * (z / 2) + 1) ^ 2 = 2 * (6 * (z / 2) ^ 2 + 6 * (z / 2) + 1) + 1 := by ring
    omega

private theorem seventy_two_dvd_of_576_dvd {u v μ : ℤ}
    (hq : μ ^ 2 = 3 * (u ^ 2 - v ^ 2)) (hdvd : (576 : ℤ) ∣ u ^ 2 - v ^ 2) :
    ∃ m4 : ℤ, μ = 72 * m4 ∧ u ^ 2 - v ^ 2 = 1728 * m4 ^ 2 := by
  rcases three_dvd_of_three_dvd_sq (x := μ) ⟨u ^ 2 - v ^ 2, hq⟩ with ⟨m, rfl⟩
  have hm_eq : u ^ 2 - v ^ 2 = 3 * m ^ 2 := by linarith
  rcases hdvd with ⟨k, hk⟩
  rcases three_dvd_of_three_dvd_sq (x := m) ⟨64 * k, by linarith⟩ with ⟨m1, rfl⟩
  rcases even_of_even_three_mul_sq (z := m1) ⟨32 * k, by linarith⟩ with ⟨m2, rfl⟩
  rcases even_of_even_three_mul_sq (z := m2) ⟨8 * k, by linarith⟩ with ⟨m3, rfl⟩
  rcases even_of_even_three_mul_sq (z := m3) ⟨2 * k, by linarith⟩ with ⟨m4, rfl⟩
  exact ⟨m4, by ring, by linear_combination hm_eq⟩

/-- **Arithmetic & `squarefreeCore = 3` Consequences of Integer Eigenvalues**:
Whenever `IsMagicSquareOfSquares S` (`S = lucasSquare C u v`) has a non-magic integer eigenvalue
`μ ≠ 3 * C`, one necessarily has `det3 S < 0`, `(72 : ℤ) ∣ μ`, `144 ≤ |μ|`, `|μ| < 2 * C`,
`(20736 : ℤ) ∣ lucasQuadDiscriminant u v`, and
`squarefreeCore ((u + v).natAbs * (u - v).natAbs) = 3`. -/
theorem magic_integer_eigenvalue_consequences (S : Square3x3) (C u v μ : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (hne : μ ≠ 3 * C) (heig : IsEigenvalueInt S μ) :
    det3 S < 0 ∧
    (72 : ℤ) ∣ μ ∧
    144 ≤ |μ| ∧
    |μ| < 2 * C ∧
    (20736 : ℤ) ∣ lucasQuadDiscriminant u v ∧
    squarefreeCore ((u + v).natAbs * (u - v).natAbs) = 3 := by
  have ha11 : S.a11 = C := by rw [hL]; rfl
  have hC_pos : 0 < C := ha11 ▸ (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
  rcases discriminant_divisibility_and_lower_bound_of_magic S C u v hS hL with
    ⟨hdvd576, _, h2880, _, _⟩
  rw [hL, lucas_isEigenvalueInt_iff] at heig
  have hq : μ ^ 2 = 3 * (u ^ 2 - v ^ 2) := sub_eq_zero.mp (heig.resolve_left hne)
  rcases seventy_two_dvd_of_576_dvd hq hdvd576 with ⟨m4, hμ_eq, huv_eq⟩
  have hdet_ne : det3 S ≠ 0 := det3_ne_zero_of_isMagicSquareOfSquares S hS
  have hm4_ne : m4 ≠ 0 := fun h0 =>
    hdet_ne (by rw [hL, det3_lucas, show v ^ 2 - u ^ 2 = -(u ^ 2 - v ^ 2) by ring, huv_eq, h0]; ring)
  have huv_pos : 0 < u ^ 2 - v ^ 2 := by
    have := sq_pos_of_ne_zero hm4_ne; linarith
  have hdet_neg : det3 S < 0 := by rw [hL, det3_lucas]; nlinarith
  have h2880_pos : 2880 ≤ u ^ 2 - v ^ 2 := by rwa [abs_of_pos huv_pos] at h2880
  have hm4_sq_ge : 2 ≤ m4 ^ 2 := by omega
  have hm4_abs_ge : 2 ≤ |m4| := by
    by_contra hlt
    have hle1 : |m4| ≤ 1 := by omega
    have h0 := abs_nonneg m4
    have : m4 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
    omega
  have h144 : 144 ≤ |μ| := by
    rw [hμ_eq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 72)]; linarith
  have huv_lt_C2 : u ^ 2 - v ^ 2 < C ^ 2 := by
    have hp01 := (hS.2.2 (lucasSquare C u v).a01 (hL ▸ by simp [Square3x3.toList, lucasSquare])).1
    have hp21 := (hS.2.2 (lucasSquare C u v).a21 (hL ▸ by simp [Square3x3.toList, lucasSquare])).1
    have hp10 := (hS.2.2 (lucasSquare C u v).a10 (hL ▸ by simp [Square3x3.toList, lucasSquare])).1
    have hp12 := (hS.2.2 (lucasSquare C u v).a12 (hL ▸ by simp [Square3x3.toList, lucasSquare])).1
    have hprod1 : 0 < (C + u + v) * (C - u - v) := mul_pos hp01 hp21
    have hprod2 : 0 < (C + u - v) * (C - u + v) := mul_pos hp10 hp12
    have := sq_nonneg v; nlinarith
  have hμ_lt : |μ| < 2 * C := by
    have hsq_lt : |μ| ^ 2 < (2 * C) ^ 2 := by rw [sq_abs, hq]; nlinarith
    have hnn := abs_nonneg μ
    by_contra hge; nlinarith
  have hdvd20736 : (20736 : ℤ) ∣ lucasQuadDiscriminant u v :=
    ⟨m4 ^ 2, by dsimp [lucasQuadDiscriminant]; linarith⟩
  set M_step : ℤ := 24 * m4
  have hM_ne : M_step ≠ 0 := mul_ne_zero (by omega) hm4_ne
  have hprod_nat : (u + v).natAbs * (u - v).natAbs = 3 * M_step.natAbs ^ 2 := by
    rw [← Int.natAbs_mul]
    have heq_int : (u + v) * (u - v) = 3 * M_step ^ 2 := by
      dsimp [M_step]; linear_combination huv_eq
    have hnn_prod : 0 ≤ (u + v) * (u - v) := by
      have : (u + v) * (u - v) = u ^ 2 - v ^ 2 := by ring
      linarith
    have h1 : (((u + v) * (u - v)).natAbs : ℤ) = ((3 * M_step.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnn_prod]; push_cast; rw [sq_abs]; exact heq_int
    exact Int.ofNat.inj h1
  have hcore3 : squarefreeCore ((u + v).natAbs * (u - v).natAbs) = 3 := by
    symm
    have hM_pos : 0 < M_step.natAbs := Int.natAbs_pos.mpr hM_ne
    have hd_pos : 0 < (u + v).natAbs * (u - v).natAbs := by rw [hprod_nat]; positivity
    exact (eq_squarefreeCore_iff hd_pos).mpr ⟨squarefree_three, M_step.natAbs, hprod_nat⟩
  exact ⟨hdet_neg, ⟨m4, hμ_eq⟩, h144, hμ_lt, hdvd20736, hcore3⟩

end MagicSquared.Geometry.EigenvalueDeterminantRigidity
