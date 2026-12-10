import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.HomogeneousTwoCover
import MagicSquared.Elliptic.TwoIsogenyDescent
import MagicSquared.Elliptic.SimultaneousSelmerConditions
import MagicSquared.Modular.MasterStepDivisor
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Shared-Abscissa Dual-Isogeny Vieta Fiber, Cross-Curve Syzygies, and Step Envelope (`P002`)

For `φ̂ : E'_d → E_d` (`E'_d : Y'^2 = X'^3 + 4 * d^2 * X'`, `E_d : Y^2 = X^3 - d^2 * X`), we prove:
1. **Bridge & complete 2-element `φ̂`-fiber (`dualPhi_fiber_iff`)**: `TwoIsogenyDescent`'s half-point
   equals `SimultaneousSelmerConditions.halfPoint c x z`; under `NonDegenerateTwoCoverRat d c x z`,
   `dualPhi d X' Y' = (c^2, c * x * z)` (`X' ≠ 0`) **iff** `(X', Y')` is `dualLiftPos c x z =
   ((z + x)^2, 2*c*(z + x)^2)` or `dualLiftNeg c x z = ((z - x)^2, -2*c*(z - x)^2)`, whose abscissas
   factor the Vieta quadratic `T^2 - 4 * c^2 * T + 4 * d^2`.
2. **Cross-curve dual-abscissa circle & chord syzygies**: all four `(s_k, t_k) = (z_k + x_k, z_k - x_k)`
   lie on `s_k^2 + t_k^2 = 4 * c^2` with `s₃ * t₃ = s₁ * t₁ + s₂ * t₂`, `s₄ * t₄ = s₁ * t₁ - s₂ * t₂`,
   `P₃ + P₄ = 2 * (P₁ + P₂)`, `(P₃ - P₄)^2 = 16 * P₁ * P₂`, and `P₃ * P₄ = (P₁ - P₂)^2`.
3. **Universal step envelope & `(2880, 2016)` scaling blowup**: every normalized `0 < v < u` with
   `IsMagicSquareOfSquares (lucasSquare C u v)` satisfies `409981 ≤ u`, `579801 ≤ u + v`, `579802 ≤ C`,
   ruling out `(13, 7)`, `(20, 14)`, `(2880, 2016)` over `ℤ` and forcing `9,180,964,938,145 ∣ k` on
   any quadratic scaling `(k^2 * 2880, k^2 * 2016)`.
-/

namespace MagicSquared.Elliptic.SharedAbscissaCrossSyzygy

open MagicSquared.Elliptic.CongruentCurve
open MagicSquared.Elliptic.HomogeneousTwoCover
open MagicSquared.Elliptic.TwoIsogenyDescent
open MagicSquared.Elliptic.SimultaneousSelmerConditions
open MagicSquared.Modular.MasterStepDivisor

/-! ## 1. Bridge Identity, Vieta Quadratic, and Exact 2-Element `dualPhi` Fiber -/

/-- Ring-polymorphic equation of the dual 2-isogenous curve `E'_d : Y'^2 = X'^3 + 4 * d^2 * X'`. -/
def OnDualCurve {R : Type*} [CommRing R] (d X' Y' : R) : Prop :=
  Y' ^ 2 = X' ^ 3 + 4 * d ^ 2 * X'

/-- Positive-branch denominator-free dual preimage `((z + x)^2, 2 * c * (z + x)^2)` on `E'_d`. -/
def dualLiftPos {R : Type*} [CommRing R] (c x z : R) : R × R :=
  ((z + x) ^ 2, 2 * c * (z + x) ^ 2)

/-- Negative-branch denominator-free dual preimage `((z - x)^2, -2 * c * (z - x)^2)` on `E'_d`. -/
def dualLiftNeg {R : Type*} [CommRing R] (c x z : R) : R × R :=
  ((z - x) ^ 2, -2 * c * (z - x) ^ 2)

/-- Exact bridge between `TwoIsogenyDescent.three_ap_halving_via_two_isogeny` and
`SimultaneousSelmerConditions.halfPoint`: under `TwoCoverRat d c x z`, the half-point with `/ 2`
simplifies identically to the denominator-free `((c + x) * (c + z), (c + x) * (c + z) * (x + z))`. -/
theorem twoIsogeny_halfPoint_eq_halfPoint {d c x z : ℚ} (h : TwoCoverRat d c x z) :
    ((x + z) * (2 * c + x + z) / 2, (x + z) ^ 2 * (2 * c + x + z) / 2) = halfPoint c x z := by
  have hnorm : (x + z) ^ 2 = 2 * (c ^ 2 + x * z) := by
    rw [show x + z = z + x by ring]; exact selmer_norm_add_sq h
  unfold halfPoint halfPointX halfPointY
  ext <;> dsimp
  · linear_combination (1 / 2 : ℚ) * hnorm
  · linear_combination ((x + z) / 2) * hnorm

/-- Over any commutative ring, `dualLiftPos c x z` and `dualLiftNeg c x z` both lie on `E'_d`. -/
theorem dualLifts_on_dualCurve {R : Type*} [CommRing R] {d c x z : R} (h : IsTwoCover d c x z) :
    OnDualCurve d (dualLiftPos c x z).1 (dualLiftPos c x z).2 ∧
      OnDualCurve d (dualLiftNeg c x z).1 (dualLiftNeg c x z).2 := by
  rcases twoCover_three_ap h with ⟨hsum, hdiff⟩
  have h4c2 : 4 * c ^ 2 = 2 * (x ^ 2 + z ^ 2) := by
    calc 4 * c ^ 2 = 2 * (2 * c ^ 2) := by ring
      _ = 2 * (x ^ 2 + z ^ 2) := by rw [← hsum]
  have h4d2 : 4 * d ^ 2 = (z ^ 2 - x ^ 2) ^ 2 := by
    calc 4 * d ^ 2 = (2 * d) ^ 2 := by ring
      _ = (z ^ 2 - x ^ 2) ^ 2 := by rw [← hdiff]
  unfold OnDualCurve dualLiftPos dualLiftNeg; dsimp
  constructor
  · calc (2 * c * (z + x) ^ 2) ^ 2 = (4 * c ^ 2) * (z + x) ^ 4 := by ring
      _ = 2 * (x ^ 2 + z ^ 2) * (z + x) ^ 4 := by rw [h4c2]
      _ = ((z + x) ^ 2) ^ 3 + (z ^ 2 - x ^ 2) ^ 2 * (z + x) ^ 2 := by ring
      _ = ((z + x) ^ 2) ^ 3 + 4 * d ^ 2 * (z + x) ^ 2 := by rw [← h4d2]
  · calc (-2 * c * (z - x) ^ 2) ^ 2 = (4 * c ^ 2) * (z - x) ^ 4 := by ring
      _ = 2 * (x ^ 2 + z ^ 2) * (z - x) ^ 4 := by rw [h4c2]
      _ = ((z - x) ^ 2) ^ 3 + (z ^ 2 - x ^ 2) ^ 2 * (z - x) ^ 2 := by ring
      _ = ((z - x) ^ 2) ^ 3 + 4 * d ^ 2 * (z - x) ^ 2 := by rw [← h4d2]

/-- **Vieta Quadratic Identity on `E'_d`**: for `IsTwoCover d c x z`, the two dual-lift abscissas
`(z + x)^2` and `(z - x)^2` sum to `4 * c^2`, multiply to `4 * d^2`, differ by `4 * x * z`, and
factor the characteristic dual-abscissa polynomial `T^2 - 4 * c^2 * T + 4 * d^2`. -/
theorem vieta_dual_abscissa_quadratic {R : Type*} [CommRing R] {d c x z : R}
    (h : IsTwoCover d c x z) (T : R) :
    (z + x) ^ 2 + (z - x) ^ 2 = 4 * c ^ 2 ∧
      (z + x) ^ 2 * (z - x) ^ 2 = 4 * d ^ 2 ∧
      (z + x) ^ 2 - (z - x) ^ 2 = 4 * x * z ∧
      (T - (z + x) ^ 2) * (T - (z - x) ^ 2) = T ^ 2 - 4 * c ^ 2 * T + 4 * d ^ 2 := by
  rcases twoCover_three_ap h with ⟨hsum, hdiff⟩
  have hs : (z + x) ^ 2 + (z - x) ^ 2 = 4 * c ^ 2 := by
    calc (z + x) ^ 2 + (z - x) ^ 2 = 2 * (x ^ 2 + z ^ 2) := by ring
      _ = 2 * (2 * c ^ 2) := by rw [hsum]
      _ = 4 * c ^ 2 := by ring
  have hm : (z + x) ^ 2 * (z - x) ^ 2 = 4 * d ^ 2 := by
    calc (z + x) ^ 2 * (z - x) ^ 2 = (z ^ 2 - x ^ 2) ^ 2 := by ring
      _ = (2 * d) ^ 2 := by rw [hdiff]
      _ = 4 * d ^ 2 := by ring
  refine ⟨hs, hm, by ring, ?_⟩
  calc (T - (z + x) ^ 2) * (T - (z - x) ^ 2)
      = T ^ 2 - ((z + x) ^ 2 + (z - x) ^ 2) * T + (z + x) ^ 2 * (z - x) ^ 2 := by ring
    _ = T ^ 2 - 4 * c ^ 2 * T + 4 * d ^ 2 := by rw [hs, hm]

/-- **Complete 2-Element `dualPhi` Fiber Theorem on `E'_d(ℚ)`**: for any `NonDegenerateTwoCoverRat`
`(d, c, x, z ≠ 0)`, the affine `φ̂`-preimages of `(c^2, c * x * z)` on `E'_d(ℚ)` (`X' ≠ 0`) are
**precisely** the two distinct points `dualLiftPos c x z` and `dualLiftNeg c x z`. -/
theorem dualPhi_fiber_iff {d c x z X' Y' : ℚ} (hnd : NonDegenerateTwoCoverRat d c x z) :
    dualLiftPos c x z ≠ dualLiftNeg c x z ∧
      ((OnDualCurveRat d X' Y' ∧ X' ≠ 0 ∧ dualPhi d X' Y' = (c ^ 2, c * x * z)) ↔
        (X', Y') = dualLiftPos c x z ∨ (X', Y') = dualLiftNeg c x z) := by
  rcases hnd with ⟨hcov, hd, _hc, hx0, hz0⟩
  have h2d : z ^ 2 - x ^ 2 = 2 * d := (twoCover_three_ap hcov).2
  have hzx_ne : (z + x) * (z - x) ≠ 0 := by
    rw [show (z + x) * (z - x) = z ^ 2 - x ^ 2 by ring, h2d]
    exact mul_ne_zero two_ne_zero hd
  have hzp : (z + x) ^ 2 ≠ 0 := pow_ne_zero 2 (left_ne_zero_of_mul hzx_ne)
  have hzm : (z - x) ^ 2 ≠ 0 := pow_ne_zero 2 (right_ne_zero_of_mul hzx_ne)
  have hxz : x * z ≠ 0 := mul_ne_zero hx0 hz0
  have hne_lifts : dualLiftPos c x z ≠ dualLiftNeg c x z := by
    intro heq
    have hfst : (z + x) ^ 2 - (z - x) ^ 2 = 0 := sub_eq_zero.mpr (congrArg Prod.fst heq)
    rw [show (z + x) ^ 2 - (z - x) ^ 2 = 4 * (x * z) by ring] at hfst
    exact mul_ne_zero (by norm_num) hxz hfst
  rcases dualLifts_on_dualCurve hcov with ⟨hcPos, hcNeg⟩
  have hmul : (z + x) ^ 2 * (z - x) ^ 2 = 4 * d ^ 2 := (vieta_dual_abscissa_quadratic hcov 0).2.1
  refine ⟨hne_lifts, ?_⟩
  constructor
  · rintro ⟨hdual, hX', hmap⟩
    rcases Prod.mk.inj hmap with ⟨hXeq, hYeq⟩
    rw [dualPhiX_eq_add_div_on_curve hdual hX'] at hXeq
    have hquad : X' ^ 2 - 4 * c ^ 2 * X' + 4 * d ^ 2 = 0 := by
      have h4X : 4 * X' ≠ 0 := mul_ne_zero (by norm_num) hX'
      have h1 : X' ^ 2 + 4 * d ^ 2 = c ^ 2 * (4 * X') := (div_eq_iff h4X).mp hXeq
      linarith
    rw [← (vieta_dual_abscissa_quadratic hcov X').2.2.2] at hquad
    rcases mul_eq_zero.mp hquad with hp | hm
    · left
      have hXp : X' = (z + x) ^ 2 := sub_eq_zero.mp hp
      subst hXp
      unfold dualPhiY at hYeq
      have hnum : ((z + x) ^ 2) ^ 2 - 4 * d ^ 2 = 4 * (x * z) * (z + x) ^ 2 := by
        rw [← hmul]; ring
      rw [hnum] at hYeq
      have h8 : (8 : ℚ) * ((z + x) ^ 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hzp)
      have hlin : Y' * (4 * (x * z) * (z + x) ^ 2) = c * x * z * (8 * ((z + x) ^ 2) ^ 2) :=
        (div_eq_iff h8).mp hYeq
      have hfac : (4 * (x * z) * (z + x) ^ 2) * (Y' - 2 * c * (z + x) ^ 2) = 0 := by
        linear_combination hlin
      have hY' : Y' = 2 * c * (z + x) ^ 2 := sub_eq_zero.mp
        ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hxz) hzp))
      unfold dualLiftPos; rw [hY']
    · right
      have hXm : X' = (z - x) ^ 2 := sub_eq_zero.mp hm
      subst hXm
      unfold dualPhiY at hYeq
      have hnum : ((z - x) ^ 2) ^ 2 - 4 * d ^ 2 = -4 * (x * z) * (z - x) ^ 2 := by
        rw [← hmul]; ring
      rw [hnum] at hYeq
      have h8 : (8 : ℚ) * ((z - x) ^ 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hzm)
      have hlin : Y' * (-4 * (x * z) * (z - x) ^ 2) = c * x * z * (8 * ((z - x) ^ 2) ^ 2) :=
        (div_eq_iff h8).mp hYeq
      have hfac : (4 * (x * z) * (z - x) ^ 2) * (Y' + 2 * c * (z - x) ^ 2) = 0 := by
        linear_combination -hlin
      have hY0 : Y' + 2 * c * (z - x) ^ 2 = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hxz) hzm)
      have hY' : Y' = -2 * c * (z - x) ^ 2 := by linarith
      unfold dualLiftNeg; rw [hY']
  · rintro (hpos | hneg)
    · rcases Prod.mk.inj hpos with ⟨rfl, rfl⟩
      refine ⟨hcPos, hzp, ?_⟩
      unfold dualPhi dualPhiX dualPhiY
      ext <;> dsimp
      · field_simp [hzp]; ring
      · rw [← hmul]; field_simp [hzp]; ring
    · rcases Prod.mk.inj hneg with ⟨rfl, rfl⟩
      refine ⟨hcNeg, hzm, ?_⟩
      unfold dualPhi dualPhiX dualPhiY
      ext <;> dsimp
      · field_simp [hzm]; ring
      · rw [← hmul]; field_simp [hzm]; ring

/-! ## 2. Cross-Curve Dual-Abscissa Circle & Chord Syzygies Across All Four Dual Curves -/

/-- **Four-Curve Dual-Abscissa Circle & Chord Syzygies**: for any four 2-coverings sharing `c`
across `u, v, u + v, u - v`, let `s_k = z_k + x_k` and `t_k = z_k - x_k` be the dual-abscissa
roots (`X'_{k,+} = s_k^2`, `X'_{k,-} = t_k^2`) and `P_k = s_k^2 * t_k^2` their products. Then:
1. All four pairs lie on the shared circle `s_k^2 + t_k^2 = 4 * c^2`;
2. The bilinear chord products satisfy `s₃ * t₃ = s₁ * t₁ + s₂ * t₂` and `s₄ * t₄ = s₁ * t₁ - s₂ * t₂`;
3. The dual products `P_k = 4 * d_k^2` satisfy `P₃ + P₄ = 2 * (P₁ + P₂)`,
   `(P₃ - P₄)^2 = 16 * P₁ * P₂`, and `(P₃) * (P₄) = (P₁ - P₂)^2`. -/
theorem four_dual_curves_circle_and_chord_syzygies
    {c u v x₁ z₁ x₂ z₂ x₃ z₃ x₄ z₄ : ℤ}
    (h₁ : TwoCoverInt u c x₁ z₁) (h₂ : TwoCoverInt v c x₂ z₂)
    (h₃ : TwoCoverInt (u + v) c x₃ z₃) (h₄ : TwoCoverInt (u - v) c x₄ z₄) :
    let s₁ := z₁ + x₁; let t₁ := z₁ - x₁
    let s₂ := z₂ + x₂; let t₂ := z₂ - x₂
    let s₃ := z₃ + x₃; let t₃ := z₃ - x₃
    let s₄ := z₄ + x₄; let t₄ := z₄ - x₄
    (s₁ ^ 2 + t₁ ^ 2 = 4 * c ^ 2 ∧ s₂ ^ 2 + t₂ ^ 2 = 4 * c ^ 2 ∧
      s₃ ^ 2 + t₃ ^ 2 = 4 * c ^ 2 ∧ s₄ ^ 2 + t₄ ^ 2 = 4 * c ^ 2) ∧
    (s₁ * t₁ = 2 * u ∧ s₂ * t₂ = 2 * v ∧
      s₃ * t₃ = s₁ * t₁ + s₂ * t₂ ∧ s₄ * t₄ = s₁ * t₁ - s₂ * t₂) ∧
    (s₃ ^ 2 * t₃ ^ 2 + s₄ ^ 2 * t₄ ^ 2 = 2 * (s₁ ^ 2 * t₁ ^ 2 + s₂ ^ 2 * t₂ ^ 2) ∧
      (s₃ ^ 2 * t₃ ^ 2 - s₄ ^ 2 * t₄ ^ 2) ^ 2 = 16 * (s₁ ^ 2 * t₁ ^ 2) * (s₂ ^ 2 * t₂ ^ 2) ∧
      (s₃ ^ 2 * t₃ ^ 2) * (s₄ ^ 2 * t₄ ^ 2) = (s₁ ^ 2 * t₁ ^ 2 - s₂ ^ 2 * t₂ ^ 2) ^ 2) := by
  dsimp only
  have c1 := (vieta_dual_abscissa_quadratic h₁ 0).1
  have c2 := (vieta_dual_abscissa_quadratic h₂ 0).1
  have c3 := (vieta_dual_abscissa_quadratic h₃ 0).1
  have c4 := (vieta_dual_abscissa_quadratic h₄ 0).1
  have p1 : (z₁ + x₁) * (z₁ - x₁) = 2 * u := by
    rw [show (z₁ + x₁) * (z₁ - x₁) = z₁ ^ 2 - x₁ ^ 2 by ring]; exact (twoCover_three_ap h₁).2
  have p2 : (z₂ + x₂) * (z₂ - x₂) = 2 * v := by
    rw [show (z₂ + x₂) * (z₂ - x₂) = z₂ ^ 2 - x₂ ^ 2 by ring]; exact (twoCover_three_ap h₂).2
  have p3 : (z₃ + x₃) * (z₃ - x₃) = 2 * (u + v) := by
    rw [show (z₃ + x₃) * (z₃ - x₃) = z₃ ^ 2 - x₃ ^ 2 by ring]; exact (twoCover_three_ap h₃).2
  have p4 : (z₄ + x₄) * (z₄ - x₄) = 2 * (u - v) := by
    rw [show (z₄ + x₄) * (z₄ - x₄) = z₄ ^ 2 - x₄ ^ 2 by ring]; exact (twoCover_three_ap h₄).2
  have m1 := (vieta_dual_abscissa_quadratic h₁ 0).2.1
  have m2 := (vieta_dual_abscissa_quadratic h₂ 0).2.1
  have m3 := (vieta_dual_abscissa_quadratic h₃ 0).2.1
  have m4 := (vieta_dual_abscissa_quadratic h₄ 0).2.1
  refine ⟨⟨c1, c2, c3, c4⟩, ⟨p1, p2, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [m1, m2, m3, m4]; ring
  · rw [m1, m2, m3, m4]; ring
  · rw [m1, m2, m3, m4]; ring

/-! ## 3. Universal Shared-Abscissa Step Envelope & Separation on Congruent Witnesses -/

/-- Exact sum-of-squares envelopes: for `0 < v < u`,
`108 * (u * v * (u + v) * (u - v))^2 ≤ (u + v)^8` and `27 * (u * v * (u + v) * (u - v))^2 ≤ 4 * u^8`. -/
theorem step_prod_sos_and_quartic_envelope {u v : ℤ} (hv : 0 < v) (hvu : v < u) :
    108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8 ∧
      0 < u * v * (u + v) * (u - v) ∧
      27 * (u * v * (u + v) * (u - v)) ^ 2 ≤ 4 * u ^ 8 := by
  have hsos1 : (u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by ring
  have hsos2 : 4 * u ^ 8 - 27 * (u * v * (u + v) * (u - v)) ^ 2 =
      u ^ 2 * (u ^ 2 - 3 * v ^ 2) ^ 2 * (4 * u ^ 2 - 3 * v ^ 2) := by ring
  have h1 : 0 ≤ (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by nlinarith)
  have h2 : 0 ≤ u ^ 2 * (u ^ 2 - 3 * v ^ 2) ^ 2 * (4 * u ^ 2 - 3 * v ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by nlinarith)
  have hprod_pos : 0 < u * v * (u + v) * (u - v) :=
    mul_pos (mul_pos (mul_pos (by linarith) hv) (by linarith)) (by linarith)
  exact ⟨by linarith, hprod_pos, by linarith⟩

/-- **Universal Shared-Abscissa Step Lower Bound**: for EVERY normalized Lucas pair `0 < v < u`
admitting `IsMagicSquareOfSquares (lucasSquare C u v)`, pure polynomial SOS + `MasterStepDivisor`
forces `409981 ≤ u`, `579801 ≤ u + v`, and `579802 ≤ C`. -/
theorem normalized_shared_abscissa_step_bounds {C u v : ℤ} (hv : 0 < v) (hvu : v < u)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    409981 ≤ u ∧ 579801 ≤ u + v ∧ 579802 ≤ C := by
  obtain ⟨hsos1, hP_pos, hsos2⟩ := step_prod_sos_and_quartic_envelope hv hvu
  obtain ⟨k, hk⟩ := master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkle : k ≤ 0 := by linarith
    have hPle : u * v * (u + v) * (u - v) ≤ 0 := by rw [hk]; nlinarith
    linarith
  have hD_le : (10874305049245244006400 : ℤ) ≤ u * v * (u + v) * (u - v) := by rw [hk]; nlinarith
  have hP2 : (10874305049245244006400 : ℤ) ^ 2 ≤ (u * v * (u + v) * (u - v)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hD_le 2
  have hu_ge : 409981 ≤ u := by
    by_contra hu_lt
    have hu8 : u ^ 8 ≤ 409980 ^ 8 := pow_le_pow_left₀ (by omega) (by omega) 8
    have hnum : 4 * (409980 : ℤ) ^ 8 < 27 * (10874305049245244006400 : ℤ) ^ 2 := by norm_num
    linarith
  have huv_ge : 579801 ≤ u + v := by
    by_contra huv_lt
    have huv8 : (u + v) ^ 8 ≤ 579800 ^ 8 := pow_le_pow_left₀ (by omega) (by omega) 8
    have hnum : (579800 : ℤ) ^ 8 < 108 * (10874305049245244006400 : ℤ) ^ 2 := by norm_num
    linarith
  have ha21_pos : 0 < C - u - v :=
    (hmag.2.2 ((lucasSquare C u v).a21) (by simp [Square3x3.toList, lucasSquare])).1
  exact ⟨hu_ge, huv_ge, by linarith⟩

private theorem int_prime_dvd_of_dvd_pow8 {p : ℕ} {k : ℤ} (hp : Nat.Prime p)
    (hdvd : (p : ℤ) ∣ k ^ 8) : (p : ℤ) ∣ k := by
  have hnat : p ∣ (k ^ 8).natAbs := Int.ofNat_dvd_left.mp hdvd
  rw [Int.natAbs_pow] at hnat
  exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow hnat)

private theorem coprime_mul_dvd {m n k x y : ℤ} (hbez : x * m + y * n = 1)
    (hm : m ∣ k) (hn : n ∣ k) : m * n ∣ k := by
  rcases hm with ⟨a, ha⟩; rcases hn with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  calc k = (x * m + y * n) * k := by rw [hbez]; ring
    _ = x * m * k + y * n * k := by ring
    _ = x * m * (n * b) + y * n * (m * a) :=
      congrArg₂ (· + ·) (congrArg (x * m * ·) hb) (congrArg (y * n * ·) ha)
    _ = m * n * (x * b + y * a) := by ring

/-- **Congruent-Quadruple Shared-Abscissa Impossibility & `(2880, 2016)` Scaling Blowup**:
1. None of `FourCongruentStepsWitness`'s normalized four-congruent-step quadruples `(13, 7)`,
   `(20, 14)`, or `(2880, 2016)` admits any integer center `C` forming `IsMagicSquareOfSquares`;
2. Even under arbitrary quadratic scaling `(k^2 * 2880, k^2 * 2016)` (`k ≠ 0`), any hypothetical
   shared-abscissa magic square forces `9,180,964,938,145 ∣ k` (`|k| ≥ 9,180,964,938,145`). -/
theorem congruent_witnesses_no_shared_abscissa_and_scaling_blowup :
    (∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C 13 7)) ∧
      (∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C 20 14)) ∧
      (∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C 2880 2016)) ∧
      (∀ C k : ℤ, IsMagicSquareOfSquares (lucasSquare C (k ^ 2 * 2880) (k ^ 2 * 2016)) →
        (9180964938145 : ℤ) ∣ k) := by
  refine ⟨fun C h => ?_, fun C h => ?_, fun C h => ?_, fun C k h => ?_⟩
  · have := (normalized_shared_abscissa_step_bounds (by norm_num) (by norm_num) h).1; norm_num at this
  · have := (normalized_shared_abscissa_step_bounds (by norm_num) (by norm_num) h).1; norm_num at this
  · have := (normalized_shared_abscissa_step_bounds (by norm_num) (by norm_num) h).1; norm_num at this
  · obtain ⟨q, hq⟩ := master_step_prod_divisor_of_magic _ C (k ^ 2 * 2880) (k ^ 2 * 2016) h rfl
    have hfac : (k ^ 2 * 2880) * (k ^ 2 * 2016) * (k ^ 2 * 2880 + k ^ 2 * 2016) *
        (k ^ 2 * 2880 - k ^ 2 * 2016) = 1184440320 * (20736 * k ^ 8) := by ring
    rw [hfac] at hq
    have hcancel : 20736 * k ^ 8 = 9180964938145 * q := by linarith
    have hdvd_k8 : (9180964938145 : ℤ) ∣ k ^ 8 := ⟨97 * k ^ 8 - 42947222174 * q, by
      calc k ^ 8 = (97 * 9180964938145 - 42947222174 * 20736) * k ^ 8 := by norm_num
        _ = 97 * 9180964938145 * k ^ 8 - 42947222174 * (20736 * k ^ 8) := by ring
        _ = 97 * 9180964938145 * k ^ 8 - 42947222174 * (9180964938145 * q) := by rw [hcancel]
        _ = 9180964938145 * (97 * k ^ 8 - 42947222174 * q) := by ring⟩
    have d5 : (5 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨1836192987629, rfl⟩ hdvd_k8)
    have d7 : (7 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨1311566419735, rfl⟩ hdvd_k8)
    have d11 : (11 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨834633176195, rfl⟩ hdvd_k8)
    have d13 : (13 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨706228072165, rfl⟩ hdvd_k8)
    have d19 : (19 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨483208680955, rfl⟩ hdvd_k8)
    have d23 : (23 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨399172388615, rfl⟩ hdvd_k8)
    have d31 : (31 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨296160159295, rfl⟩ hdvd_k8)
    have d43 : (43 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨213510812515, rfl⟩ hdvd_k8)
    have d47 : (47 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨195339679535, rfl⟩ hdvd_k8)
    have d67 : (67 : ℤ) ∣ k := int_prime_dvd_of_dvd_pow8 (by norm_num) (dvd_trans ⟨137029327435, rfl⟩ hdvd_k8)
    have c1 : (35 : ℤ) ∣ k := coprime_mul_dvd (x := 3) (y := -2) (by norm_num) d5 d7
    have c2 : (385 : ℤ) ∣ k := coprime_mul_dvd (x := -5) (y := 16) (by norm_num) c1 d11
    have c3 : (5005 : ℤ) ∣ k := coprime_mul_dvd (x := 5) (y := -148) (by norm_num) c2 d13
    have c4 : (95095 : ℤ) ∣ k := coprime_mul_dvd (x := -7) (y := 1844) (by norm_num) c3 d19
    have c5 : (2187185 : ℤ) ∣ k := coprime_mul_dvd (x := -7) (y := 28942) (by norm_num) c4 d23
    have c6 : (67802735 : ℤ) ∣ k := coprime_mul_dvd (x := -14) (y := 987761) (by norm_num) c5 d31
    have c7 : (2915517605 : ℤ) ∣ k := coprime_mul_dvd (x := 19) (y := -29959348) (by norm_num) c6 d43
    have c8 : (137029327435 : ℤ) ∣ k := coprime_mul_dvd (x := 15) (y := -930484342) (by norm_num) c7 d47
    exact coprime_mul_dvd (x := 16) (y := -32723421477) (by norm_num) c8 d67

end MagicSquared.Elliptic.SharedAbscissaCrossSyzygy
