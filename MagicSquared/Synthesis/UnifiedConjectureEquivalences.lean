import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.PythagoreanEquiv
import MagicSquared.Core.RationalMagicSquares
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.UniversalPureLowerBound1000
import MagicSquared.Geometry.SixQuadricsVariety
import MagicSquared.Descent.NoSquareStep
import MagicSquared.Descent.NoDoubleSquareStep
import MagicSquared.Descent.NonNegativeSquaresPrimePower
import MagicSquared.Descent.NoEqualStepSquarefreeCores
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Elliptic.TwoIsogenyDescent
import MagicSquared.Elliptic.LinkedGenusFiveSystem
import MagicSquared.Literature.NearMissTaxonomicTable
import MagicSquared.Synthesis.ReducedConjectureEquivalence
import MagicSquared.Synthesis.EllipticObstructionIsolation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Ten-Way Cross-Domain Equivalences of the Magic Square of Squares Conjecture

This synthesis module unifies all 8 mathematical frameworks across Waves 1–4 into a single
pure-kernel (`VERIFIED`, standard axioms only) 10-way logical equivalence chain for
`∃ S : Square3x3, IsMagicSquareOfSquares S`:

1. **Canonical Integer Grid**: `∃ S : Square3x3, IsMagicSquareOfSquares S` (`Core.Basic`).
2. **Non-Negative Integer Squares**: `∃ S : Square3x3, IsMagicSquareOfNonNegSquares S`
   (`NonNegativeSquaresPrimePower`).
3. **Rational Grid over `ℚ`**: `∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q`
   (`Core.RationalMagicSquares`).
4. **Computable `(8, 9, 9)` Zero Taxonomic Deficit**: `∃ S : Square3x3, taxonomyDeficit S = 0`
   (`Literature.NearMissTaxonomicTable`).
5. **Six-Quadrics Complete-Intersection Variety in `ℙ⁸`**:
   `∃ R : RootSquare3x3, SixQuadricsSystem R ∧ AllDistinct R.toSquare ∧ R.AllPos`
   (`Geometry.SixQuadricsVariety`).
6. **Four Equal-Hypotenuse Pythagorean Triangles**: `p_i^2 + q_i^2 = c^2` with `p_3*q_3 = p_1*q_1 + p_2*q_2`
   and `p_4*q_4 = p_1*q_1 - p_2*q_2` (`Core.PythagoreanEquiv`).
7. **Strengthened Wave-4 Open Frontier Witness (`Wave4OpenFrontierWitness`)**: non-circular
   primitive witness encoding `1525 ≤ R.r11`, `R.r11 % 4 = 1`, `R.r11 ≠ p^k`, `R.r11 ≠ p*q`,
   `59,430,571,200 ∣ u*v`, `10,874,305,049,245,244,006,400 ∣ u*v*(u+v)*(u-v)`, `d ≠ w^2, 2*w^2`,
   and absence of `(A, A, B, B)` step squarefree cores.
8. **Linked Genus-Five Curve System**: `∃ L : LinkedCurveSystem, L.AllPos ∧ L.NonDegenerate`
   (`Elliptic.LinkedGenusFiveSystem`).
9. **Shared Bachet–Fermat Doubled Abscissa `[2]Q_k` over `ℚ`**: `SharedDoubledAbscissaRat`
   (`Synthesis.EllipticObstructionIsolation`).
10. **Shared Dual 2-Isogeny Kummer Abscissa over `ℚ`**: `SharedDualKummerAbscissaRat` on the four
    dual curves `E'_u, E'_v, E'_{u+v}, E'_{u-v}` (`Elliptic.TwoIsogenyDescent`), contrasted with
    unconditional solvability of `UncoupledDualKummerAbscissaRat` at distinct abscissas.
-/

namespace MagicSquared.Synthesis.UnifiedConjectureEquivalences

open MagicSquared.Core.PythagoreanEquiv
  (magic_of_four_pythagorean_triangles exists_magic_iff_exists_center_four_pythagorean_triangles)
open MagicSquared.Core.RationalMagicSquares
  (Square3x3Rat IsMagicSquareOfRatSquares exists_rat_magic_iff_exists_int_magic)
open MagicSquared.Modular.MasterStepDivisor (master_uv_divisor master_step_prod_divisor)
open MagicSquared.Gaussian.PrimePowerImpossibility (no_magic_square_prime_power_center)
open MagicSquared.Gaussian.SemiprimeCenterImpossibility (no_magic_square_semiprime_center)
open MagicSquared.Gaussian.UniversalPureLowerBound1000 (pure_no_primitive_magic_center_le_1524)
open MagicSquared.Geometry.SixQuadricsVariety
  (SixQuadricsSystem isMagicSquareOfSquares_roots_iff_sixQuadrics)
open MagicSquared.Descent.NoSquareStep (no_step_is_square)
open MagicSquared.Descent.NoDoubleSquareStep (no_step_is_double_square)
open MagicSquared.Descent.NonNegativeSquaresPrimePower
  (IsMagicSquareOfNonNegSquares exists_magicSquareOfNonNegSquares_iff)
open MagicSquared.Descent.NoEqualStepSquarefreeCores
  (SameSquarefreeCore not_sameSquarefreeCore_sum_diff_of_uv)
open MagicSquared.Elliptic.CongruentCurve (IsNonTwoTorsionPointRat)
open MagicSquared.Elliptic.DuplicationFormula (X2)
open MagicSquared.Elliptic.TwoIsogenyDescent
  (OnDualCurveRat IsNonTwoTorsionDualRat phi phiX phiY dualPhiX
   phiX_eq_sq phi_preserves_nonTwoTorsion dualPhiX_comp_phi_eq_X2 mem_image_phi_iff_sq_abscissa)
open MagicSquared.Elliptic.LinkedGenusFiveSystem
  (LinkedCurveSystem exists_magicSquareOfSquares_iff_linked_system)
open MagicSquared.Literature.NearMissTaxonomicTable (taxonomyDeficit taxonomyDeficit_eq_zero_iff)
open MagicSquared.Synthesis.ReducedConjectureEquivalence
  (exists_normalized_primitive_lucas pythagorean_triangles_of_normalized_lucas)
open MagicSquared.Synthesis.EllipticObstructionIsolation
  (UncoupledDoubledAbscissaRat SharedDoubledAbscissaRat
   uncoupled_doubled_abscissa_exists exists_magic_iff_shared_doubled_abscissa)

/-! ## 1. Dual 2-Isogeny Kummer Characterization of Doubled Abscissas (`P₉ ↔ P₁₀`) -/

/-- For `d ≠ 0`, `X : ℚ` arises as `X2 d x y` of a non-2-torsion point `(x, y)` on `E_d(ℚ)` iff
`X` arises via `dualPhiX (t^2) Y'` from a non-2-torsion square-abscissa point `(t^2, Y')` on the
dual 2-isogenous curve `E'_d(ℚ) : Y'^2 = X'^3 + 4 * d^2 * X'`. -/
theorem exists_doubled_abscissa_iff_dual_kummer {d X : ℚ} (hd : d ≠ 0) :
    (∃ Q : ℚ × ℚ, IsNonTwoTorsionPointRat d Q.1 Q.2 ∧ X2 d Q.1 Q.2 = X) ↔
      (∃ t Y' : ℚ, t ≠ 0 ∧ IsNonTwoTorsionDualRat d (t ^ 2) Y' ∧ dualPhiX (t ^ 2) Y' = X) := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hc, hy⟩, hX⟩
    rcases phi_preserves_nonTwoTorsion hc hy with ⟨hx, _, hdual⟩
    refine ⟨y / x, phiY d x y, div_ne_zero hy hx, ?_, ?_⟩
    · rwa [← phiX_eq_sq]
    · rw [← phiX_eq_sq, dualPhiX_comp_phi_eq_X2 d x y hx hy, hX]
  · rintro ⟨t, Y', ht, ⟨hdual, hY'⟩, hX⟩
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    obtain ⟨x, y, hc, hx, hmap⟩ := (mem_image_phi_iff_sq_abscissa hd hdual ht2).mpr ⟨t, rfl⟩
    have hX' : phiX x y = t ^ 2 := congrArg Prod.fst hmap
    have hY'' : phiY d x y = Y' := congrArg Prod.snd hmap
    have hy : y ≠ 0 := fun hy0 => hY' (by rw [← hY'']; unfold phiY; rw [hy0]; simp)
    refine ⟨(x, y), ⟨hc, hy⟩, ?_⟩
    rw [← dualPhiX_comp_phi_eq_X2 d x y hx hy, hX', hY'', hX]

/-- **Uncoupled Dual 2-Isogeny Kummer System**: normalized steps `0 < v < u` (`u ≠ 2*v`) with
non-2-torsion square-abscissa points `(t_k^2, Y'_k)` on `(E'_u, E'_v, E'_{u+v}, E'_{u-v})` mapping
under `dualPhiX` to pairwise distinct abscissas `[X_1, X_2, X_3, X_4]`. -/
def UncoupledDualKummerAbscissaRat : Prop :=
  ∃ (u v : ℤ) (X₁ X₂ X₃ X₄ t₁ Y'₁ t₂ Y'₂ t₃ Y'₃ t₄ Y'₄ : ℚ),
    0 < v ∧ v < u ∧ u ≠ 2 * v ∧ [X₁, X₂, X₃, X₄].Nodup ∧
    t₁ ≠ 0 ∧ IsNonTwoTorsionDualRat (u : ℚ) (t₁ ^ 2) Y'₁ ∧ dualPhiX (t₁ ^ 2) Y'₁ = X₁ ∧
    t₂ ≠ 0 ∧ IsNonTwoTorsionDualRat (v : ℚ) (t₂ ^ 2) Y'₂ ∧ dualPhiX (t₂ ^ 2) Y'₂ = X₂ ∧
    t₃ ≠ 0 ∧ IsNonTwoTorsionDualRat ((u + v : ℤ) : ℚ) (t₃ ^ 2) Y'₃ ∧ dualPhiX (t₃ ^ 2) Y'₃ = X₃ ∧
    t₄ ≠ 0 ∧ IsNonTwoTorsionDualRat ((u - v : ℤ) : ℚ) (t₄ ^ 2) Y'₄ ∧ dualPhiX (t₄ ^ 2) Y'₄ = X₄

/-- **Shared Dual 2-Isogeny Kummer System** (zero grid predicates): all four square-abscissa dual
points `(t_k^2, Y'_k)` on `(E'_u, E'_v, E'_{u+v}, E'_{u-v})` (`0 < v < u`, `u ≠ 2*v`) map under
`dualPhiX` to **one single shared abscissa `X`**. -/
def SharedDualKummerAbscissaRat : Prop :=
  ∃ (u v : ℤ) (X t₁ Y'₁ t₂ Y'₂ t₃ Y'₃ t₄ Y'₄ : ℚ),
    0 < v ∧ v < u ∧ u ≠ 2 * v ∧
    t₁ ≠ 0 ∧ IsNonTwoTorsionDualRat (u : ℚ) (t₁ ^ 2) Y'₁ ∧ dualPhiX (t₁ ^ 2) Y'₁ = X ∧
    t₂ ≠ 0 ∧ IsNonTwoTorsionDualRat (v : ℚ) (t₂ ^ 2) Y'₂ ∧ dualPhiX (t₂ ^ 2) Y'₂ = X ∧
    t₃ ≠ 0 ∧ IsNonTwoTorsionDualRat ((u + v : ℤ) : ℚ) (t₃ ^ 2) Y'₃ ∧ dualPhiX (t₃ ^ 2) Y'₃ = X ∧
    t₄ ≠ 0 ∧ IsNonTwoTorsionDualRat ((u - v : ℤ) : ℚ) (t₄ ^ 2) Y'₄ ∧ dualPhiX (t₄ ^ 2) Y'₄ = X

/-- `UncoupledDualKummerAbscissaRat` holds unconditionally (witnessed at `(u, v) = (2880, 2016)`). -/
theorem uncoupled_dual_kummer_abscissa_exists : UncoupledDualKummerAbscissaRat := by
  rcases uncoupled_doubled_abscissa_exists with
    ⟨u, v, X₁, X₂, X₃, X₄, Q₁, Q₂, Q₃, Q₄, hv, hvu, hu2v, hnod, hQ₁, hQ₂, hQ₃, hQ₄, e₁, e₂, e₃, e₄⟩
  obtain ⟨t₁, Y'₁, ht₁, hd₁, hx₁⟩ := (exists_doubled_abscissa_iff_dual_kummer
    (Int.cast_ne_zero.mpr (by omega : u ≠ 0))).mp ⟨Q₁, hQ₁, e₁⟩
  obtain ⟨t₂, Y'₂, ht₂, hd₂, hx₂⟩ := (exists_doubled_abscissa_iff_dual_kummer
    (Int.cast_ne_zero.mpr (by omega : v ≠ 0))).mp ⟨Q₂, hQ₂, e₂⟩
  obtain ⟨t₃, Y'₃, ht₃, hd₃, hx₃⟩ := (exists_doubled_abscissa_iff_dual_kummer
    (Int.cast_ne_zero.mpr (by omega : u + v ≠ 0))).mp ⟨Q₃, hQ₃, e₃⟩
  obtain ⟨t₄, Y'₄, ht₄, hd₄, hx₄⟩ := (exists_doubled_abscissa_iff_dual_kummer
    (Int.cast_ne_zero.mpr (by omega : u - v ≠ 0))).mp ⟨Q₄, hQ₄, e₄⟩
  exact ⟨u, v, X₁, X₂, X₃, X₄, t₁, Y'₁, t₂, Y'₂, t₃, Y'₃, t₄, Y'₄, hv, hvu, hu2v, hnod,
    ht₁, hd₁, hx₁, ht₂, hd₂, hx₂, ht₃, hd₃, hx₃, ht₄, hd₄, hx₄⟩

/-- Exact equivalence between `SharedDoubledAbscissaRat` and `SharedDualKummerAbscissaRat`. -/
theorem shared_doubled_iff_shared_dual_kummer :
    SharedDoubledAbscissaRat ↔ SharedDualKummerAbscissaRat := by
  constructor
  · rintro ⟨u, v, X, Q₁, Q₂, Q₃, Q₄, hv, hvu, hu2v, hQ₁, hQ₂, hQ₃, hQ₄, e₁, e₂, e₃, e₄⟩
    obtain ⟨t₁, Y'₁, ht₁, hd₁, hx₁⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : u ≠ 0))).mp ⟨Q₁, hQ₁, e₁⟩
    obtain ⟨t₂, Y'₂, ht₂, hd₂, hx₂⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : v ≠ 0))).mp ⟨Q₂, hQ₂, e₂⟩
    obtain ⟨t₃, Y'₃, ht₃, hd₃, hx₃⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : u + v ≠ 0))).mp ⟨Q₃, hQ₃, e₃⟩
    obtain ⟨t₄, Y'₄, ht₄, hd₄, hx₄⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : u - v ≠ 0))).mp ⟨Q₄, hQ₄, e₄⟩
    exact ⟨u, v, X, t₁, Y'₁, t₂, Y'₂, t₃, Y'₃, t₄, Y'₄, hv, hvu, hu2v,
      ht₁, hd₁, hx₁, ht₂, hd₂, hx₂, ht₃, hd₃, hx₃, ht₄, hd₄, hx₄⟩
  · rintro ⟨u, v, X, t₁, Y'₁, t₂, Y'₂, t₃, Y'₃, t₄, Y'₄, hv, hvu, hu2v,
      ht₁, hd₁, hx₁, ht₂, hd₂, hx₂, ht₃, hd₃, hx₃, ht₄, hd₄, hx₄⟩
    obtain ⟨Q₁, hQ₁, e₁⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : u ≠ 0))).mpr ⟨t₁, Y'₁, ht₁, hd₁, hx₁⟩
    obtain ⟨Q₂, hQ₂, e₂⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : v ≠ 0))).mpr ⟨t₂, Y'₂, ht₂, hd₂, hx₂⟩
    obtain ⟨Q₃, hQ₃, e₃⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : u + v ≠ 0))).mpr ⟨t₃, Y'₃, ht₃, hd₃, hx₃⟩
    obtain ⟨Q₄, hQ₄, e₄⟩ := (exists_doubled_abscissa_iff_dual_kummer
      (Int.cast_ne_zero.mpr (by omega : u - v ≠ 0))).mpr ⟨t₄, Y'₄, ht₄, hd₄, hx₄⟩
    exact ⟨u, v, X, Q₁, Q₂, Q₃, Q₄, hv, hvu, hu2v, hQ₁, hQ₂, hQ₃, hQ₄, e₁, e₂, e₃, e₄⟩

/-! ## 2. Strengthened Non-Circular Wave-4 Open Frontier Witness (`P₁ ↔ P₇`) -/

/-- Strengthened Wave-4 open-frontier predicate (zero embedded `IsMagicSquareOfSquares`,
`IsMagicSum`, `AllDistinct`, or `AllPositiveSquares`): upgrades `OpenFrontierWitness` with
pure-kernel `1525 ≤ R.r11`, prime-power and semiprime exclusions (`Ω_{1 mod 4}(R.r11) ≥ 3`),
`59,430,571,200 ∣ u*v`, `10,874,305,049,245,244,006,400 ∣ u*v*(u+v)*(u-v)`, and absence of
simultaneous equal squarefree cores. -/
def Wave4OpenFrontierWitness : Prop :=
  ∃ (R : RootSquare3x3) (u v : ℤ) (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ),
    R.AllPos ∧ R.IsPrimitive ∧
    1525 ≤ R.r11 ∧ R.r11 % 4 = 1 ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
    (∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → R.r11 ≠ p * q) ∧
    0 < v ∧ v < u ∧ u ≠ 2 * v ∧
    R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v ∧
    ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
    (59430571200 : ℤ) ∣ u * v ∧
    (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    ¬ (SameSquarefreeCore u.natAbs v.natAbs ∧
       SameSquarefreeCore (u + v).natAbs (u - v).natAbs) ∧
    (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2) ∧
    (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
      2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
      2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
    u = 2 * (p₁ : ℤ) * (q₁ : ℤ) ∧ v = 2 * (p₂ : ℤ) * (q₂ : ℤ) ∧
    p₂ * q₂ < p₁ * q₁ ∧ p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧ p₄ * q₄ = p₁ * q₁ - p₂ * q₂

/-- Exact equivalence between `∃ S, IsMagicSquareOfSquares S` and `Wave4OpenFrontierWitness`. -/
theorem exists_magic_iff_wave4_open_frontier :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ Wave4OpenFrontierWitness := by
  constructor
  · intro hex
    obtain ⟨R₀, hpos₀, hprim₀, hmag₀⟩ := exists_primitive_of_exists hex
    obtain ⟨R, u, v, hpos, hprim, _, hmag, hv, hvu, hu2v, hluc⟩ :=
      exists_normalized_primitive_lucas hpos₀ hprim₀ hmag₀
    have hc : 0 < R.r11 := hpos.2.2.2.2.1
    have h1525 : 1525 ≤ R.r11 := pure_no_primitive_magic_center_le_1524 R hpos hprim hmag
    have hmod4 := primitive_center_primes_one_mod_four R hpos hprim hmag
    have hnot_pp : ∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k := fun p k hp heq =>
      no_magic_square_prime_power_center p k hp R.toSquare hmag
        (by change (R.r11 : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2; rw [heq])
    have hnot_sp : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → R.r11 ≠ p * q := fun p q hp hq heq =>
      no_magic_square_semiprime_center p q hp hq R.toSquare hmag
        (by change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2; rw [heq])
    have h24 := twenty_four_dvd_steps R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
    have huv_div := master_uv_divisor R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
    have hprod_div := master_step_prod_divisor R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
    have hmag_luc : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc ▸ hmag
    have hnosq : ∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
        ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 := fun d hd w =>
      ⟨no_step_is_square R.toSquare ((R.r11 : ℤ) ^ 2) u v hmag hluc d hd w,
       no_step_is_double_square R.toSquare ((R.r11 : ℤ) ^ 2) u v hmag hluc d hd w⟩
    have hnocores : ¬ (SameSquarefreeCore u.natAbs v.natAbs ∧
        SameSquarefreeCore (u + v).natAbs (u - v).natAbs) :=
      fun ⟨c1, c2⟩ => not_sameSquarefreeCore_sum_diff_of_uv ((R.r11 : ℤ) ^ 2) u v hmag_luc c1 c2
    obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, t1, t2, t3, t4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩ :=
      pythagorean_triangles_of_normalized_lucas R.r11 u v hc hv hvu hu2v hmag_luc
    exact ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      hpos, hprim, h1525, hmod4.2, hmod4.1, hnot_pp, hnot_sp, hv, hvu, hu2v, hluc,
      h24, huv_div, hprod_div, hnosq, hnocores, t1, t2, t3, t4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩
  · rintro ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      hpos, _, _, _, _, _, _, _, _, _, hluc, _, _, _, _, _,
      t1, t2, t3, t4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩
    refine ⟨R.toSquare, ?_⟩
    rw [hluc, hu_eq, hv_eq]
    exact magic_of_four_pythagorean_triangles R.r11 p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄
      hpos.2.2.2.2.1 t1 t2 t3 t4 hsteps hlt hsum hdiff

/-! ## 3. Master Ten-Way Cross-Domain Equivalence Theorem -/

/-- Six-quadrics existential equivalence (`P₁ ↔ P₅`). -/
theorem exists_magic_iff_six_quadrics :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ R : RootSquare3x3, SixQuadricsSystem R ∧ AllDistinct R.toSquare ∧ R.AllPos) := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨R, _, _, hmag⟩ := exists_roots_of_magic S hS
    exact ⟨R, (isMagicSquareOfSquares_roots_iff_sixQuadrics R).mp hmag⟩
  · rintro ⟨R, hR⟩
    exact ⟨R.toSquare, (isMagicSquareOfSquares_roots_iff_sixQuadrics R).mpr hR⟩

/-- **Master Ten-Way Conjecture Equivalence Theorem (`ten_way_magic_square_conjecture_equivalences`)**:
proves the pairwise equivalence of `∃ S : Square3x3, IsMagicSquareOfSquares S` across all 10
formulations spanning integer grids, non-negative squares, rational grids, taxonomic deficits,
projective 6-quadric geometry, Pythagorean triangles, the Wave-4 primitive Diophantine frontier,
linked genus-5 systems, Bachet–Fermat doubled abscissas, and dual 2-isogeny Kummer lifts. -/
theorem ten_way_magic_square_conjecture_equivalences :
    -- (1 ↔ 2) Non-negative squares (0 automatically impossible)
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ S : Square3x3, IsMagicSquareOfNonNegSquares S)) ∧
    -- (1 ↔ 3) Rational 3×3 magic squares of squares over ℚ
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q)) ∧
    -- (1 ↔ 4) Computable taxonomic (8, 9, 9) zero-deficit grids
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ S : Square3x3, taxonomyDeficit S = 0)) ∧
    -- (1 ↔ 5) Six-quadrics variety in ℙ⁸
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ R : RootSquare3x3, SixQuadricsSystem R ∧ AllDistinct R.toSquare ∧ R.AllPos)) ∧
    -- (1 ↔ 6) Four equal-hypotenuse Pythagorean triangles
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
        0 < c ∧
        (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
        (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
        (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
        (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
        (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
          2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
          2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
        p₂ * q₂ < p₁ * q₁ ∧ p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧ p₄ * q₄ = p₁ * q₁ - p₂ * q₂)) ∧
    -- (1 ↔ 7) Strengthened Wave-4 Open Frontier Witness (1525 ≤ R.r11, Ω ≥ 3, D_master)
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ Wave4OpenFrontierWitness) ∧
    -- (1 ↔ 8) Linked genus-5 curve system
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ L : LinkedCurveSystem, L.AllPos ∧ L.NonDegenerate)) ∧
    -- (1 ↔ 9) Shared Bachet–Fermat doubled abscissa [2]Q_k over ℚ
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedDoubledAbscissaRat) ∧
    -- (1 ↔ 10) Shared dual 2-isogeny Kummer abscissa on E'_u, E'_v, E'_{u+v}, E'_{u-v}
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedDualKummerAbscissaRat) ∧
    -- Uncoupled dual-Kummer solvability contrast (dropping shared abscissa X₁ = X₂ = X₃ = X₄)
    UncoupledDualKummerAbscissaRat :=
  ⟨exists_magicSquareOfNonNegSquares_iff.symm,
   exists_rat_magic_iff_exists_int_magic.symm,
   exists_congr (fun S => (taxonomyDeficit_eq_zero_iff S).symm),
   exists_magic_iff_six_quadrics,
   exists_magic_iff_exists_center_four_pythagorean_triangles,
   exists_magic_iff_wave4_open_frontier,
   exists_magicSquareOfSquares_iff_linked_system,
   exists_magic_iff_shared_doubled_abscissa.2,
   exists_magic_iff_shared_doubled_abscissa.2.trans shared_doubled_iff_shared_dual_kummer,
   uncoupled_dual_kummer_abscissa_exists⟩

end MagicSquared.Synthesis.UnifiedConjectureEquivalences

namespace MagicSquared.Synthesis
export UnifiedConjectureEquivalences (
  UncoupledDualKummerAbscissaRat
  SharedDualKummerAbscissaRat
  Wave4OpenFrontierWitness
  uncoupled_dual_kummer_abscissa_exists
  shared_doubled_iff_shared_dual_kummer
  exists_magic_iff_wave4_open_frontier
  ten_way_magic_square_conjecture_equivalences
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.UnifiedConjectureEquivalences (
  Wave4OpenFrontierWitness
  ten_way_magic_square_conjecture_equivalences
)
