import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Determinant
import MagicSquared.Core.Primitive
import MagicSquared.Core.AffineInvariance
import MagicSquared.Core.MagicMatrixEigenvalues
import MagicSquared.Geometry.GramMatrixAndOrthogonality
import MagicSquared.Descent.PellCornerAndEdgeEquations
import MagicSquared.Modular.Mod24
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Spectral–Frobenius–Determinant Synthesis and Sharpened Fourth-Moment Bounds (`P005`)

This module unifies `MagicMatrixEigenvalues`, `GramMatrixAndOrthogonality`, `DeterminantZeroLocus`,
`PellCornerAndEdgeEquations`, and `Mod24`:

1. **Universal Frobenius–Trace Asymmetry Duality**: For every `3×3` integer matrix `S`,
   `frobNormSq S = (S.mul S.transpose).trace` and
   `frobNormSq (sub3x3 S S.transpose) = 2 * (frobNormSq S - (S.mul S).trace)`, whence
   `(S.mul S).trace ≤ frobNormSq S` with equality iff `S = S.transpose`. On `L = lucasSquare C u v`,
   `frobNormSq L - (L.mul L).trace = 12 * v ^ 2`, forcing strict asymmetry (`S ≠ S.transpose`) on
   every distinct `3×3` magic square.
2. **Spectral–Determinant Bridge & Integer Eigenvalue Rigidity**: Connects `det3 L = L.trace * secondInvariant L`,
   `4 * det3 L = -3 * C * lucasQuadDiscriminant u v`, and characterizes secondary integer eigenvalues
   `μ ≠ 3 * C` via `∃ m, μ = 3 * m ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2`, which forces `-det3 S = 3 * (3 * c * m) ^ 2`
   (`det3 S < 0`) and strict Perron–Frobenius spectral dominance `μ ^ 2 < 3 * S.a11 ^ 2 < (3 * S.a11) ^ 2`.
3. **576× / 960× Mod-24 Sharpened Envelopes**: Lifting `twenty_four_dvd_steps` to all
   `IsMagicSquareOfSquares S` proves `3456 ∣ (frobNormSq S - 9 * S.a11 ^ 2)`,
   `6912 ∣ lucasQuadDiscriminant u v`, `9 * S.a11 ^ 2 + 34560 ≤ frobNormSq S < 15 * S.a11 ^ 2`
   (576× sharper than `+ 60`), and `34560 ≤ lucasQuadDiscriminant u v` on normalized grids.
4. **Root Fourth-Moment & Edge–Center–Corner Balance Law**: Links `frobNormSq R.toSquare` to `∑ rᵢⱼ⁴`,
   `PellCornerAndEdgeEquations` chord differences, and the subtraction-free `ℕ` fourth-power law
   `r01⁴ + r21⁴ + r10⁴ + r12⁴ + 4 * r11⁴ = 2 * (r00⁴ + r22⁴ + r02⁴ + r20⁴)`.
-/

namespace MagicSquared.Geometry.SpectralFrobeniusSynthesis

open MagicSquared.Core.MagicMatrixEigenvalues
  (lucasQuadFactor lucasQuadDiscriminant IsEigenvalueInt secondInvariant charPoly
   trace_lucas trace_sq_lucas secondInvariant_lucas charPoly_lucas_factored
   lucas_isEigenvalueInt_iff)
open MagicSquared.Geometry.GramMatrixAndOrthogonality
  (frobNormSq sub3x3 parseval_lucasSquare distinct_lucas_frobNormSq_ge
   magicSquareOfSquares_frobNormSq_bounds)
open MagicSquared.Descent.PellCornerAndEdgeEquations (antipodal_root_sq_sums)

/-! ## 1. Universal Frobenius–Trace Duality & Asymmetry Gap -/

/-- For every `3×3` matrix `S`, `frobNormSq S = trace (S * Sᵀ)`. -/
theorem frobNormSq_eq_trace_mul_transpose (S : Square3x3) :
    frobNormSq S = (S.mul S.transpose).trace := by
  rw [MagicSquared.Geometry.GramMatrixAndOrthogonality.frobNormSq_eq_sum_sq]
  dsimp [Square3x3.mul, Square3x3.transpose, Square3x3.trace]
  ring

/-- Universal skew-symmetry identity: `‖S - Sᵀ‖_F² = 2 * (‖S‖_F² - trace(S²))`. -/
theorem frobNormSq_sub_transpose_eq (S : Square3x3) :
    frobNormSq (sub3x3 S S.transpose) = 2 * (frobNormSq S - (S.mul S).trace) := by
  rw [MagicSquared.Geometry.GramMatrixAndOrthogonality.frobNormSq_eq_sum_sq,
    MagicSquared.Geometry.GramMatrixAndOrthogonality.frobNormSq_eq_sum_sq]
  dsimp [sub3x3, Square3x3.transpose, Square3x3.mul, Square3x3.trace]
  ring

/-- Explicit sum-of-squares expansion of `‖S‖_F² - trace(S²)`. -/
theorem frobNormSq_sub_trace_sq_eq_offDiag_sq (S : Square3x3) :
    frobNormSq S - (S.mul S).trace =
      (S.a01 - S.a10) ^ 2 + (S.a02 - S.a20) ^ 2 + (S.a12 - S.a21) ^ 2 := by
  rw [MagicSquared.Geometry.GramMatrixAndOrthogonality.frobNormSq_eq_sum_sq]
  dsimp [Square3x3.mul, Square3x3.trace]
  ring

/-- For every `3×3` integer matrix `S`, `trace(S²) ≤ ‖S‖_F²`. -/
theorem trace_sq_le_frobNormSq (S : Square3x3) :
    (S.mul S).trace ≤ frobNormSq S := by
  have h := frobNormSq_sub_trace_sq_eq_offDiag_sq S
  nlinarith [sq_nonneg (S.a01 - S.a10), sq_nonneg (S.a02 - S.a20), sq_nonneg (S.a12 - S.a21)]

/-- Equality `trace(S²) = ‖S‖_F²` holds if and only if `S` is symmetric (`S = S.transpose`). -/
theorem trace_sq_eq_frobNormSq_iff_symmetric (S : Square3x3) :
    (S.mul S).trace = frobNormSq S ↔ S = S.transpose := by
  have h := frobNormSq_sub_trace_sq_eq_offDiag_sq S
  constructor
  · intro heq
    have h0 : (S.a01 - S.a10) ^ 2 + (S.a02 - S.a20) ^ 2 + (S.a12 - S.a21) ^ 2 = 0 := by linarith
    have h1 : S.a01 = S.a10 := by
      nlinarith [sq_nonneg (S.a01 - S.a10), sq_nonneg (S.a02 - S.a20), sq_nonneg (S.a12 - S.a21)]
    have h2 : S.a02 = S.a20 := by
      nlinarith [sq_nonneg (S.a01 - S.a10), sq_nonneg (S.a02 - S.a20), sq_nonneg (S.a12 - S.a21)]
    have h3 : S.a12 = S.a21 := by
      nlinarith [sq_nonneg (S.a01 - S.a10), sq_nonneg (S.a02 - S.a20), sq_nonneg (S.a12 - S.a21)]
    cases S; dsimp [Square3x3.transpose] at *; congr 1 <;> omega
  · intro hsym
    have h01 : S.a01 = S.a10 := congrArg Square3x3.a01 hsym
    have h02 : S.a02 = S.a20 := congrArg Square3x3.a02 hsym
    have h12 : S.a12 = S.a21 := congrArg Square3x3.a12 hsym
    rw [h01, h02, h12] at h
    linarith

/-- On `L = lucasSquare C u v`, the Frobenius–trace asymmetry gap recovers `12 * v²` and the
symmetric trace combination recovers `12 * u²`. -/
theorem lucas_frobenius_trace_parameter_recovery (C u v : ℤ) :
    frobNormSq (lucasSquare C u v) - ((lucasSquare C u v).mul (lucasSquare C u v)).trace =
      12 * v ^ 2 ∧
    frobNormSq (sub3x3 (lucasSquare C u v) (lucasSquare C u v).transpose) = 24 * v ^ 2 ∧
    frobNormSq (lucasSquare C u v) + ((lucasSquare C u v).mul (lucasSquare C u v)).trace -
      18 * C ^ 2 = 12 * u ^ 2 := by
  have hp := parseval_lucasSquare C u v
  have ht := trace_sq_lucas C u v
  have hs := frobNormSq_sub_transpose_eq (lucasSquare C u v)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Every distinct `3×3` magic square is strictly non-symmetric (`S ≠ S.transpose`) with
`12 ≤ frobNormSq S - (S.mul S).trace`. -/
theorem distinct_magic_strictly_asymmetric (S : Square3x3) {M : ℤ}
    (hm : IsMagicSum S M) (hd : AllDistinct S) :
    S ≠ S.transpose ∧ (S.mul S).trace < frobNormSq S ∧ 12 ≤ frobNormSq S - (S.mul S).trace := by
  set C := S.a11; set u := S.a22 - S.a11; set v := S.a20 - S.a11
  have hS : S = lucasSquare C u v := ((isMagic_iff_lucas S M).mp hm).2
  have hv0 : v ≠ 0 := ((distinct_lucas_iff C u v).mp (hS ▸ hd)).2.1
  have hv2 : 1 ≤ v ^ 2 := by
    rcases le_or_gt v 0 with _ | _
    · have : v ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ v := by omega
      nlinarith
  have hgap : frobNormSq S - (S.mul S).trace = 12 * v ^ 2 := by
    rw [hS]; exact (lucas_frobenius_trace_parameter_recovery C u v).1
  have hge12 : 12 ≤ frobNormSq S - (S.mul S).trace := by linarith
  have hlt : (S.mul S).trace < frobNormSq S := by linarith
  refine ⟨?_, hlt, hge12⟩
  intro hsym
  have heq := (trace_sq_eq_frobNormSq_iff_symmetric S).mpr hsym
  linarith

/-! ## 2. Spectral–Determinant Bridge & Integer Eigenvalue Rigidity -/

/-- Exact identities linking `det3`, `trace`, `secondInvariant`, `(L.mul L).trace`, and
`lucasQuadDiscriminant` on `L = lucasSquare C u v`. -/
theorem lucas_spectral_determinant_identities (C u v : ℤ) :
    det3 (lucasSquare C u v) =
      (lucasSquare C u v).trace * secondInvariant (lucasSquare C u v) ∧
    4 * det3 (lucasSquare C u v) = -3 * C * lucasQuadDiscriminant u v ∧
    2 * (((lucasSquare C u v).mul (lucasSquare C u v)).trace - 9 * C ^ 2) =
      lucasQuadDiscriminant u v := by
  rw [det3_lucas, trace_lucas, secondInvariant_lucas, trace_sq_lucas]
  dsimp [lucasQuadDiscriminant]
  exact ⟨by ring, by ring, by ring⟩

private theorem three_dvd_of_sq_eq_three_mul {μ w : ℤ} (h : μ ^ 2 = 3 * w) : (3 : ℤ) ∣ μ := by
  have hmod : μ % 3 = 0 ∨ μ % 3 = 1 ∨ μ % 3 = 2 := by omega
  have hq : μ = 3 * (μ / 3) + μ % 3 := (Int.ediv_add_emod μ 3).symm
  set q := μ / 3
  rcases hmod with h0 | h1 | h2
  · exact ⟨q, by omega⟩
  · exfalso; have hμ : μ = 3 * q + 1 := by omega
    have hlin : 3 * (3 * q ^ 2 + 2 * q - w) + 1 = 0 := by rw [hμ] at h; linarith
    omega
  · exfalso; have hμ : μ = 3 * q + 2 := by omega
    have hlin : 3 * (3 * q ^ 2 + 4 * q + 1 - w) + 1 = 0 := by rw [hμ] at h; linarith
    omega

/-- A root `μ` of `lucasQuadFactor u v μ = 0` exists iff `μ = 3 * m` and `u² - v² = 3 * m²`. -/
theorem lucasQuadFactor_eq_zero_iff (u v μ : ℤ) :
    lucasQuadFactor u v μ = 0 ↔ ∃ m : ℤ, μ = 3 * m ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2 := by
  unfold lucasQuadFactor
  constructor
  · intro h
    have hsq : μ ^ 2 = 3 * (u ^ 2 - v ^ 2) := sub_eq_zero.mp h
    obtain ⟨m, rfl⟩ := three_dvd_of_sq_eq_three_mul hsq
    refine ⟨m, rfl, ?_⟩
    linarith
  · rintro ⟨m, rfl, hm⟩
    rw [hm]; ring

/-- **Integer Eigenvalue Rigidity & Perron–Frobenius Spectral Dominance on `IsMagicSquareOfSquares`**:
if `S = lucasSquare ((c : ℤ) ^ 2) u v` is a magic square of distinct positive squares and admits any
secondary integer eigenvalue `μ ≠ 3 * S.a11`, then:
1. `μ = 3 * m` with `m ≠ 0` and `u ^ 2 - v ^ 2 = 3 * m ^ 2`,
2. `-det3 S = 3 * (3 * (c : ℤ) * m) ^ 2` (so `det3 S < 0` and `-det3 S` is `3` times a square),
3. `μ ^ 2 < 3 * S.a11 ^ 2` and `μ ^ 2 < (3 * S.a11) ^ 2` (the magic sum `3 * S.a11` strictly dominates `μ`). -/
theorem magic_secondary_integer_eigenvalue_rigidity (S : Square3x3) {c : ℕ} {u v μ : ℤ}
    (hS : IsMagicSquareOfSquares S) (hluc : S = lucasSquare ((c : ℤ) ^ 2) u v)
    (heig : IsEigenvalueInt S μ) (hne : μ ≠ 3 * S.a11) :
    (∃ m : ℤ, m ≠ 0 ∧ μ = 3 * m ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2 ∧
      -det3 S = 3 * (3 * (c : ℤ) * m) ^ 2) ∧
    det3 S < 0 ∧ μ ^ 2 < 3 * S.a11 ^ 2 ∧ μ ^ 2 < (3 * S.a11) ^ 2 := by
  have ha11 : S.a11 = (c : ℤ) ^ 2 := by rw [hluc]; rfl
  have hCpos : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
  have hc0 : (c : ℤ) ≠ 0 := by intro hc; rw [hc] at ha11; norm_num at ha11; omega
  have heigL : IsEigenvalueInt (lucasSquare ((c : ℤ) ^ 2) u v) μ := hluc ▸ heig
  have hquad : lucasQuadFactor u v μ = 0 :=
    ((lucas_isEigenvalueInt_iff ((c : ℤ) ^ 2) u v μ).mp heigL).resolve_left (ha11 ▸ hne)
  obtain ⟨m, rfl, huv_m⟩ := (lucasQuadFactor_eq_zero_iff u v μ).mp hquad
  have hm0 : m ≠ 0 := by
    intro hm; subst hm
    have hvu0 : v ^ 2 - u ^ 2 = 0 := by linarith
    have hdet0 : det3 S = 0 := by rw [hluc, det3_lucas, hvu0, mul_zero]
    exact MagicSquared.Core.MagicMatrixEigenvalues.det3_ne_zero_of_magic S hS hdet0
  have hdet_eq : -det3 S = 3 * (3 * (c : ℤ) * m) ^ 2 := by
    rw [hluc, det3_lucas]
    have : -(9 * (c : ℤ) ^ 2 * (v ^ 2 - u ^ 2)) = 9 * (c : ℤ) ^ 2 * (u ^ 2 - v ^ 2) := by ring
    rw [this, huv_m]; ring
  have hcm_nz : 3 * (c : ℤ) * m ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc0) hm0
  have hdet_neg : det3 S < 0 := by nlinarith [sq_pos_of_ne_zero hcm_nz]
  have hfrob := (magicSquareOfSquares_frobNormSq_bounds S hS).2
  have hpv : frobNormSq S = 9 * S.a11 ^ 2 + 6 * (u ^ 2 + v ^ 2) := by
    rw [hluc, parseval_lucasSquare]; dsimp [lucasSquare]; ring
  have huv_lt : u ^ 2 + v ^ 2 < S.a11 ^ 2 := by linarith
  have hmu_lt1 : (3 * m) ^ 2 < 3 * S.a11 ^ 2 := by
    have hsq : (3 * m) ^ 2 = 3 * (u ^ 2 - v ^ 2) := by rw [huv_m]; ring
    nlinarith [sq_nonneg v]
  have hmu_lt2 : (3 * m) ^ 2 < (3 * S.a11) ^ 2 := by
    nlinarith [sq_pos_of_pos hCpos]
  exact ⟨⟨m, hm0, rfl, huv_m, hdet_eq⟩, hdet_neg, hmu_lt1, hmu_lt2⟩

/-! ## 3. Unconditional Mod-24 Spectral & Frobenius Sharpenings -/

/-- Unconditional lift of `twenty_four_dvd_steps`: in **any** (primitive or scaled) magic square of
squares `S = lucasSquare C u v`, all four Lucas steps `u, v, u + v, u - v` are divisible by `24`. -/
theorem magic_twenty_four_dvd_lucas_steps (S : Square3x3) {C u v : ℤ}
    (hS : IsMagicSquareOfSquares S) (hluc : S = lucasSquare C u v) :
    (24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v) := by
  obtain ⟨_R₀, R, g, -, -, hpos, hprim, hRmag, -, -, -, -, -, -, -, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S hS
  set C₀ := R.toSquare.a11
  set u₀ := R.toSquare.a22 - R.toSquare.a11
  set v₀ := R.toSquare.a20 - R.toSquare.a11
  have hRluc : R.toSquare = lucasSquare C₀ u₀ v₀ :=
    ((isMagic_iff_lucas R.toSquare _).mp hRmag.1.choose_spec).2
  obtain ⟨hu₀, hv₀, -, -⟩ := twenty_four_dvd_steps R C₀ u₀ v₀ hpos hprim hRmag hRluc
  have hS2 : lucasSquare C u v = lucasSquare ((g : ℤ) ^ 2 * C₀) ((g : ℤ) ^ 2 * u₀) ((g : ℤ) ^ 2 * v₀) := by
    rw [← hluc, hscale, hRluc, scale_lucasSquare]
  have hC_eq : C = (g : ℤ) ^ 2 * C₀ := congrArg Square3x3.a11 hS2
  have hu_eq : u = (g : ℤ) ^ 2 * u₀ := by
    have h22 := congrArg Square3x3.a22 hS2; dsimp [lucasSquare] at h22; linarith
  have hv_eq : v = (g : ℤ) ^ 2 * v₀ := by
    have h20 := congrArg Square3x3.a20 hS2; dsimp [lucasSquare] at h20; linarith
  have hu24 : (24 : ℤ) ∣ u := by rw [hu_eq]; exact dvd_mul_of_dvd_right hu₀ _
  have hv24 : (24 : ℤ) ∣ v := by rw [hv_eq]; exact dvd_mul_of_dvd_right hv₀ _
  exact ⟨hu24, hv24, dvd_add hu24 hv24, dvd_sub hu24 hv24⟩

/-- Exact mod-3456 / mod-6912 / mod-1728 divisibility laws for Frobenius and spectral invariants
on any `IsMagicSquareOfSquares S`. -/
theorem magic_spectral_frobenius_divisibility (S : Square3x3) {C u v : ℤ}
    (hS : IsMagicSquareOfSquares S) (hluc : S = lucasSquare C u v) :
    (3456 : ℤ) ∣ (frobNormSq S - 9 * S.a11 ^ 2) ∧
    (3456 : ℤ) ∣ ((S.mul S).trace - 9 * S.a11 ^ 2) ∧
    (6912 : ℤ) ∣ (frobNormSq S - (S.mul S).trace) ∧
    (6912 : ℤ) ∣ lucasQuadDiscriminant u v ∧
    (1728 : ℤ) ∣ secondInvariant S := by
  obtain ⟨⟨u₁, rfl⟩, ⟨v₁, rfl⟩, -, -⟩ := magic_twenty_four_dvd_lucas_steps S hS hluc
  refine ⟨⟨u₁ ^ 2 + v₁ ^ 2, ?_⟩, ⟨u₁ ^ 2 - v₁ ^ 2, ?_⟩, ⟨v₁ ^ 2, ?_⟩,
    ⟨u₁ ^ 2 - v₁ ^ 2, ?_⟩, ⟨v₁ ^ 2 - u₁ ^ 2, ?_⟩⟩
  · rw [hluc, parseval_lucasSquare]; dsimp [lucasSquare]; ring
  · rw [hluc, trace_sq_lucas]; dsimp [lucasSquare]; ring
  · rw [hluc, (lucas_frobenius_trace_parameter_recovery C (24 * u₁) (24 * v₁)).1]; ring
  · dsimp [lucasQuadDiscriminant]; ring
  · rw [hluc, secondInvariant_lucas]; ring

/-- **576× Sharpened Frobenius Norm & Asymmetry Bounds on `IsMagicSquareOfSquares`**:
every `3×3` magic square of 9 distinct positive squares satisfies
`9 * S.a11 ^ 2 + 34560 ≤ frobNormSq S < 15 * S.a11 ^ 2` and `6912 ≤ frobNormSq S - (S.mul S).trace`. -/
theorem magic_sharpened_frobNormSq_bounds (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    9 * S.a11 ^ 2 + 34560 ≤ frobNormSq S ∧
    frobNormSq S < 15 * S.a11 ^ 2 ∧
    6912 ≤ frobNormSq S - (S.mul S).trace := by
  set C := S.a11; set u := S.a22 - S.a11; set v := S.a20 - S.a11
  have hluc : S = lucasSquare C u v := ((isMagic_iff_lucas S _).mp hS.1.choose_spec).2
  obtain ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, -, -⟩ := magic_twenty_four_dvd_lucas_steps S hS hluc
  have hd : AllDistinct (lucasSquare C u v) := hluc ▸ hS.2.1
  rcases (distinct_lucas_iff C u v).mp hd with ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
  have hd₁ : AllDistinct (lucasSquare 0 u₁ v₁) := by
    rw [distinct_lucas_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have huv10 : 10 ≤ u₁ ^ 2 + v₁ ^ 2 := (distinct_lucas_frobNormSq_ge 0 u₁ v₁ hd₁).1
  have hv₁_nz : v₁ ≠ 0 := by omega
  have hv₁_sq : 1 ≤ v₁ ^ 2 := by
    rcases le_or_gt v₁ 0 with _ | _
    · have : v₁ ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ v₁ := by omega
      nlinarith
  have hfrob : frobNormSq S = 9 * S.a11 ^ 2 + 3456 * (u₁ ^ 2 + v₁ ^ 2) := by
    rw [hluc, parseval_lucasSquare, hu₁, hv₁]; dsimp [lucasSquare]; ring
  have hasym : frobNormSq S - (S.mul S).trace = 6912 * v₁ ^ 2 := by
    rw [hluc, (lucas_frobenius_trace_parameter_recovery C u v).1, hv₁]; ring
  exact ⟨by linarith, (magicSquareOfSquares_frobNormSq_bounds S hS).2, by linarith⟩

/-- **960× Sharpened Quadratic Eigenvalue Discriminant Bound on Normalized Magic Squares**:
for `IsMagicSquareOfSquares (lucasSquare C u v)` with `0 < v < u`, `34560 ≤ lucasQuadDiscriminant u v`
(attained algebraically at `(u, v) = (72, 48)`). -/
theorem normalized_magic_lucasQuadDiscriminant_ge_34560 {C u v : ℤ}
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) (hv : 0 < v) (hvu : v < u) :
    34560 ≤ lucasQuadDiscriminant u v := by
  obtain ⟨⟨u₁, rfl⟩, ⟨v₁, rfl⟩, -, -⟩ := magic_twenty_four_dvd_lucas_steps _ hS rfl
  have hu2v : 24 * u₁ ≠ 2 * (24 * v₁) := ((distinct_lucas_iff C _ _).mp hS.2.1).2.2.2.2.1
  have hv₁_pos : 1 ≤ v₁ := by omega
  have hu₁_gt : v₁ + 1 ≤ u₁ := by omega
  have hdiff5 : 5 ≤ u₁ ^ 2 - v₁ ^ 2 := by
    rcases eq_or_lt_of_le hv₁_pos with h1 | hgt1
    · have hu3 : 3 ≤ u₁ := by omega
      nlinarith
    · have hv2 : 2 ≤ v₁ := by omega
      nlinarith
  dsimp [lucasQuadDiscriminant]
  nlinarith

/-! ## 4. Root Fourth-Moment & Edge–Center–Corner Balance Law -/

/-- Sum of fourth powers of the 9 integer roots of `R : RootSquare3x3`. -/
def rootFourthMoment (R : RootSquare3x3) : ℤ :=
  (R.r00 : ℤ) ^ 4 + (R.r01 : ℤ) ^ 4 + (R.r02 : ℤ) ^ 4 +
  (R.r10 : ℤ) ^ 4 + (R.r11 : ℤ) ^ 4 + (R.r12 : ℤ) ^ 4 +
  (R.r20 : ℤ) ^ 4 + (R.r21 : ℤ) ^ 4 + (R.r22 : ℤ) ^ 4

/-- `rootFourthMoment R` equals the Frobenius squared norm `frobNormSq R.toSquare`. -/
theorem rootFourthMoment_eq_frobNormSq (R : RootSquare3x3) :
    rootFourthMoment R = frobNormSq R.toSquare := by
  rw [MagicSquared.Geometry.GramMatrixAndOrthogonality.frobNormSq_eq_sum_sq]
  dsimp [rootFourthMoment, RootSquare3x3.toSquare]
  ring

/-- **Subtraction-Free `ℕ` Fourth-Power Edge–Center–Corner Balance Law**:
on any `RootSquare3x3` magic square of squares,
`r01⁴ + r21⁴ + r10⁴ + r12⁴ + 4 * r11⁴ = 2 * (r00⁴ + r22⁴ + r02⁴ + r20⁴)`. -/
theorem root_fourth_power_edge_corner_balance (R : RootSquare3x3)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r01 ^ 4 + R.r21 ^ 4 + R.r10 ^ 4 + R.r12 ^ 4 + 4 * R.r11 ^ 4 =
      2 * (R.r00 ^ 4 + R.r22 ^ 4 + R.r02 ^ 4 + R.r20 ^ 4) := by
  set C := R.toSquare.a11; set u := R.toSquare.a22 - C; set v := R.toSquare.a20 - C
  have hluc : R.toSquare = lucasSquare C u v :=
    ((isMagic_iff_lucas R.toSquare _).mp hmag.1.choose_spec).2
  have e00 : ((R.r00 : ℤ) ^ 2) = C - u := congrArg Square3x3.a00 hluc
  have e01 : ((R.r01 : ℤ) ^ 2) = C + u + v := congrArg Square3x3.a01 hluc
  have e02 : ((R.r02 : ℤ) ^ 2) = C - v := congrArg Square3x3.a02 hluc
  have e10 : ((R.r10 : ℤ) ^ 2) = C + u - v := congrArg Square3x3.a10 hluc
  have e11 : ((R.r11 : ℤ) ^ 2) = C := congrArg Square3x3.a11 hluc
  have e12 : ((R.r12 : ℤ) ^ 2) = C - u + v := congrArg Square3x3.a12 hluc
  have e20 : ((R.r20 : ℤ) ^ 2) = C + v := congrArg Square3x3.a20 hluc
  have e21 : ((R.r21 : ℤ) ^ 2) = C - u - v := congrArg Square3x3.a21 hluc
  have e22 : ((R.r22 : ℤ) ^ 2) = C + u := congrArg Square3x3.a22 hluc
  have hZ : ((R.r01 ^ 4 + R.r21 ^ 4 + R.r10 ^ 4 + R.r12 ^ 4 + 4 * R.r11 ^ 4 : ℕ) : ℤ) =
      ((2 * (R.r00 ^ 4 + R.r22 ^ 4 + R.r02 ^ 4 + R.r20 ^ 4) : ℕ) : ℤ) := by
    push_cast
    calc (R.r01 : ℤ) ^ 4 + (R.r21 : ℤ) ^ 4 + (R.r10 : ℤ) ^ 4 + (R.r12 : ℤ) ^ 4 +
            4 * (R.r11 : ℤ) ^ 4
        = ((R.r01 : ℤ) ^ 2) ^ 2 + ((R.r21 : ℤ) ^ 2) ^ 2 + ((R.r10 : ℤ) ^ 2) ^ 2 +
            ((R.r12 : ℤ) ^ 2) ^ 2 + 4 * ((R.r11 : ℤ) ^ 2) ^ 2 := by ring
      _ = (C + u + v) ^ 2 + (C - u - v) ^ 2 + (C + u - v) ^ 2 + (C - u + v) ^ 2 + 4 * C ^ 2 := by
            rw [e01, e21, e10, e12, e11]
      _ = 2 * ((C - u) ^ 2 + (C + u) ^ 2 + (C - v) ^ 2 + (C + v) ^ 2) := by ring
      _ = 2 * (((R.r00 : ℤ) ^ 2) ^ 2 + ((R.r22 : ℤ) ^ 2) ^ 2 + ((R.r02 : ℤ) ^ 2) ^ 2 +
            ((R.r20 : ℤ) ^ 2) ^ 2) := by rw [← e00, ← e22, ← e02, ← e20]
      _ = 2 * ((R.r00 : ℤ) ^ 4 + (R.r22 : ℤ) ^ 4 + (R.r02 : ℤ) ^ 4 + (R.r20 : ℤ) ^ 4) := by ring
  exact_mod_cast hZ

/-- Exact fourth-moment decomposition via antipodal Pell/chord differences and sharp `ℕ` bounds. -/
theorem root_fourth_moment_chord_and_bounds (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    2 * rootFourthMoment R =
      18 * (R.r11 : ℤ) ^ 4 +
      ((R.r22 : ℤ) ^ 2 - (R.r00 : ℤ) ^ 2) ^ 2 +
      ((R.r20 : ℤ) ^ 2 - (R.r02 : ℤ) ^ 2) ^ 2 +
      ((R.r01 : ℤ) ^ 2 - (R.r21 : ℤ) ^ 2) ^ 2 +
      ((R.r10 : ℤ) ^ 2 - (R.r12 : ℤ) ^ 2) ^ 2 ∧
    9 * (R.r11 : ℤ) ^ 4 + 34560 ≤ rootFourthMoment R ∧
    rootFourthMoment R < 15 * (R.r11 : ℤ) ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  have s1 : (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h1
  have s2 : (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h2
  have s3 : (R.r21 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h3
  have s4 : (R.r12 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h4
  have hpair : ∀ a b c : ℤ, a ^ 2 + b ^ 2 = 2 * c ^ 2 →
      2 * (a ^ 4 + b ^ 4) = 4 * c ^ 4 + (b ^ 2 - a ^ 2) ^ 2 := fun a b c hs => by
    calc 2 * (a ^ 4 + b ^ 4) = (a ^ 2 + b ^ 2) ^ 2 + (b ^ 2 - a ^ 2) ^ 2 := by ring
      _ = (2 * c ^ 2) ^ 2 + (b ^ 2 - a ^ 2) ^ 2 := by rw [hs]
      _ = 4 * c ^ 4 + (b ^ 2 - a ^ 2) ^ 2 := by ring
  have p1 := hpair _ _ _ s1; have p2 := hpair _ _ _ s2
  have p3 := hpair _ _ _ s3; have p4 := hpair _ _ _ s4
  have hmom : 2 * rootFourthMoment R =
      18 * (R.r11 : ℤ) ^ 4 + ((R.r22 : ℤ) ^ 2 - (R.r00 : ℤ) ^ 2) ^ 2 +
      ((R.r20 : ℤ) ^ 2 - (R.r02 : ℤ) ^ 2) ^ 2 + ((R.r01 : ℤ) ^ 2 - (R.r21 : ℤ) ^ 2) ^ 2 +
      ((R.r10 : ℤ) ^ 2 - (R.r12 : ℤ) ^ 2) ^ 2 := by
    dsimp [rootFourthMoment]; linarith
  have hb := magic_sharpened_frobNormSq_bounds R.toSquare hmag
  have ha11 : R.toSquare.a11 ^ 2 = (R.r11 : ℤ) ^ 4 := by dsimp [RootSquare3x3.toSquare]; ring
  rw [← rootFourthMoment_eq_frobNormSq, ha11] at hb
  exact ⟨hmom, hb.1, hb.2.1⟩

end MagicSquared.Geometry.SpectralFrobeniusSynthesis
