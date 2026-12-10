import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.HomogeneousTwoCover
import MagicSquared.Elliptic.TwoIsogenyDescent
import MagicSquared.Elliptic.PointAdditionLaw
import MagicSquared.Elliptic.SimultaneousSelmerConditions
import MagicSquared.Literature.FourCongruentStepsWitness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Simultaneous Dual 2-Isogeny Lifts and the 4-to-2-to-1 Klein-Four Fiber Tower

Unifies `TwoIsogenyDescent`, `PointAdditionLaw`, `SimultaneousSelmerConditions`, and
`FourCongruentStepsWitness` across the 2-isogeny factorization `[2] = φ̂ ∘ φ`:

1. **Integral Dual Lifts (`dualLiftPos`, `dualLiftNeg`)**: for any `IsTwoCover d c x z`
   (`c^2 - d = x^2 ∧ c^2 + d = z^2`), `Q'_+ = ((z + x)^2, 2 * c * (z + x)^2)` and
   `Q'_- = ((z - x)^2, -2 * c * (z - x)^2)` lie on `E'_d : Y'^2 = X'^3 + 4 * d^2 * X'` over any
   commutative ring, swapped by the dual `(0, 0)`-involution `(4 * d^2 / X', -4 * d^2 * Y' / X'^2)`.
2. **Klein-Four Action on `[2]`-Preimages**: `TwoIsogenyDescent`'s half-point equals
   `SimultaneousSelmerConditions.halfPoint c x z` identically, and `PointAdditionLaw`'s 2-torsion
   translations `(tauZero, tauPos, tauNeg)` permute `halfPoint c x z` onto the remaining three
   integral `[2]`-preimages `halfPoint c (-x) (-z)`, `halfPoint (-c) x (-z)`, `halfPoint (-c) (-x) z`.
3. **4-to-2-to-1 Fiber Tower**: `φ : E_d → E'_d` collapses `{Q, tauZero Q} ↦ Q'_+` and
   `{tauPos Q, tauNeg Q} ↦ Q'_-`, and `φ̂ : E'_d → E_d` collapses `{Q'_+, Q'_-} ↦ (c^2, c * x * z)`.
4. **Simultaneous 4-Curve Magic Square Dual Lifts**: every `IsMagicSquareOfSquares` lifts across
   `d ∈ [u, v, u + v, u - v]` to 8 distinct non-2-torsion integral square-abscissa points on `E'_d(ℤ)`
   (all with `4 ∣ X'` and `8 ∣ Y'` on primitives) sharing `dualPhiX = c^2`, contrasted with
   `FourCongruentStepsWitness`'s `(2880, 2016)` uncoupled integral dual lifts.
-/

namespace MagicSquared.Elliptic.SimultaneousDualIsogenyLift

open MagicSquared.Elliptic.CongruentCurve (OnCongruentCurve IsNonTwoTorsionPoint
  OnCongruentCurveRat IsNonTwoTorsionPointRat)
open MagicSquared.Elliptic.HomogeneousTwoCover (IsTwoCover TwoCoverInt TwoCoverRat
  NonDegenerateTwoCoverRat)
open MagicSquared.Elliptic.TwoIsogenyDescent (OnDualCurveRat IsNonTwoTorsionDualRat
  phiX phiY phi dualPhiX dualPhiY dualPhi)
open MagicSquared.Elliptic.PointAdditionLaw (tauZeroX tauZeroY tauZero
  tauPosX tauPosY tauPos tauNegX tauNegY tauNeg abscissa_avoids_twoTorsion_of_nonTwoTorsion
  tauPos_comp_tauZero_eq_tauNeg)
open MagicSquared.Elliptic.SimultaneousSelmerConditions (halfPointX halfPointY halfPoint
  selmer_norm_add_sq selmer_norm_sub_sq selmer_norm_mul_sq halfPoint_nonTwoTorsion_rat)

/-! ## 1. Denominator-Free Dual Curve Model and Explicit Dual Lifts `Q'_+`, `Q'_-` -/

/-- Integral point `(X', Y')` on the dual 2-isogenous curve `E'_d : Y'^2 = X'^3 + 4 * d^2 * X'`. -/
def OnDualCurveInt (d X' Y' : ℤ) : Prop :=
  Y' ^ 2 = X' ^ 3 + 4 * d ^ 2 * X'

/-- Non-2-torsion integral point `(X', Y')` on `E'_d`. -/
def IsNonTwoTorsionDualInt (d X' Y' : ℤ) : Prop :=
  OnDualCurveInt d X' Y' ∧ Y' ≠ 0

/-- Abscissa `(z + x)^2` of the positive dual 2-isogeny lift `Q'_+` on `E'_d`. -/
def dualLiftPosX {R : Type*} [CommRing R] (x z : R) : R := (z + x) ^ 2

/-- Ordinate `2 * c * (z + x)^2` of the positive dual 2-isogeny lift `Q'_+` on `E'_d`. -/
def dualLiftPosY {R : Type*} [CommRing R] (c x z : R) : R := 2 * c * (z + x) ^ 2

/-- Positive denominator-free dual lift `Q'_+ = ((z + x)^2, 2 * c * (z + x)^2)`. -/
def dualLiftPos {R : Type*} [CommRing R] (c x z : R) : R × R :=
  (dualLiftPosX x z, dualLiftPosY c x z)

/-- Abscissa `(z - x)^2` of the negative dual 2-isogeny lift `Q'_-` on `E'_d`. -/
def dualLiftNegX {R : Type*} [CommRing R] (x z : R) : R := (z - x) ^ 2

/-- Ordinate `-2 * c * (z - x)^2` of the negative dual 2-isogeny lift `Q'_-` on `E'_d`. -/
def dualLiftNegY {R : Type*} [CommRing R] (c x z : R) : R := -2 * c * (z - x) ^ 2

/-- Negative denominator-free dual lift `Q'_- = ((z - x)^2, -2 * c * (z - x)^2)`. -/
def dualLiftNeg {R : Type*} [CommRing R] (c x z : R) : R × R :=
  (dualLiftNegX x z, dualLiftNegY c x z)

theorem dualLiftNeg_eq_pos_signed {R : Type*} [CommRing R] (c x z : R) :
    dualLiftNeg c x z = dualLiftPos (-c) (-x) z := by
  unfold dualLiftNeg dualLiftNegX dualLiftNegY dualLiftPos dualLiftPosX dualLiftPosY
  ext <;> dsimp <;> ring

/-- Over any commutative ring, `dualLiftPos c x z` lies on `E'_d : Y'^2 = X'^3 + 4 * d^2 * X'`. -/
theorem dualLiftPos_on_dualCurve {R : Type*} [CommRing R] {d c x z : R}
    (h : IsTwoCover d c x z) :
    (dualLiftPosY c x z) ^ 2 = (dualLiftPosX x z) ^ 3 + 4 * d ^ 2 * (dualLiftPosX x z) := by
  have hmul := (selmer_norm_mul_sq h).1
  rcases h with ⟨hx, hz⟩
  have hc4 : 4 * c ^ 2 = (z + x) ^ 2 + (z - x) ^ 2 := by linear_combination 2 * hx + 2 * hz
  unfold dualLiftPosX dualLiftPosY
  calc
    (2 * c * (z + x) ^ 2) ^ 2 = 4 * c ^ 2 * (z + x) ^ 4 := by ring
    _ = ((z + x) ^ 2 + (z - x) ^ 2) * (z + x) ^ 4 := by rw [hc4]
    _ = ((z + x) ^ 2) ^ 3 + ((z + x) ^ 2 * (z - x) ^ 2) * (z + x) ^ 2 := by ring
    _ = ((z + x) ^ 2) ^ 3 + 4 * d ^ 2 * (z + x) ^ 2 := by rw [hmul]

/-- Over any commutative ring, `dualLiftNeg c x z` lies on `E'_d : Y'^2 = X'^3 + 4 * d^2 * X'`. -/
theorem dualLiftNeg_on_dualCurve {R : Type*} [CommRing R] {d c x z : R}
    (h : IsTwoCover d c x z) :
    (dualLiftNegY c x z) ^ 2 = (dualLiftNegX x z) ^ 3 + 4 * d ^ 2 * (dualLiftNegX x z) := by
  have h' : IsTwoCover d (-c) (-x) z :=
    ⟨by rw [neg_sq, neg_sq]; exact h.1, by rw [neg_sq]; exact h.2⟩
  have hpos := dualLiftPos_on_dualCurve h'
  unfold dualLiftPosX dualLiftPosY at hpos
  unfold dualLiftNegX dualLiftNegY
  linear_combination hpos

/-- Fundamental Vieta sum and product invariants of the dual lift abscissas:
`X'_+ + X'_- = 4 * c^2` and `X'_+ * X'_- = 4 * d^2`, with gap `X'_+ - X'_- = 4 * x * z`. -/
theorem dualLift_abscissa_sum_prod_diff {R : Type*} [CommRing R] {d c x z : R}
    (h : IsTwoCover d c x z) :
    dualLiftPosX x z + dualLiftNegX x z = 4 * c ^ 2 ∧
      dualLiftPosX x z * dualLiftNegX x z = 4 * d ^ 2 ∧
      dualLiftPosX x z - dualLiftNegX x z = 4 * x * z := by
  have hmul := (selmer_norm_mul_sq h).1
  rcases h with ⟨hx, hz⟩
  unfold dualLiftPosX dualLiftNegX
  exact ⟨by linear_combination -2 * hx - 2 * hz, hmul, by ring⟩

/-- Dual `(0, 0)`-translation `(X', Y') ↦ (4 * d^2 / X', -4 * d^2 * Y' / X'^2)` on `E'_d(ℚ)`
preserves `dualPhi` identically (`X' ≠ 0`, `d ≠ 0`). -/
def dualTauZero (d X' Y' : ℚ) : ℚ × ℚ :=
  (4 * d ^ 2 / X', -4 * d ^ 2 * Y' / X' ^ 2)

theorem dualPhi_invariant_under_dualTauZero {d X' Y' : ℚ} (hd : d ≠ 0) (hX' : X' ≠ 0) :
    dualPhi d (dualTauZero d X' Y').1 (dualTauZero d X' Y').2 = dualPhi d X' Y' := by
  unfold dualPhi dualPhiX dualPhiY dualTauZero
  ext <;> dsimp <;> field_simp [hd, hX'] <;> ring

/-- `dualTauZero` swaps `dualLiftPos c x z` and `dualLiftNeg c x z` (`d ≠ 0`). -/
theorem dualTauZero_dualLiftPos_eq_neg {d c x z : ℚ}
    (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    dualTauZero d (dualLiftPosX x z) (dualLiftPosY c x z) = dualLiftNeg c x z := by
  have hmul := (selmer_norm_mul_sq h).1
  have hxz_ne : z + x ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero, zero_mul] at hmul
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd) hmul.symm
  have hd2 : d ^ 2 = (z + x) ^ 2 * (z - x) ^ 2 / 4 := by linarith
  unfold dualTauZero dualLiftPosX dualLiftPosY dualLiftNeg dualLiftNegX dualLiftNegY
  rw [hd2]
  ext
  · dsimp; field_simp [hxz_ne]
  · dsimp; field_simp [hxz_ne]; ring

/-! ## 2. Exact Agreement of Half-Points and Klein-Four Action on `[2]`-Preimages -/

/-- Exact agreement between `SimultaneousSelmerConditions.halfPoint` and `TwoIsogenyDescent`'s
half-point `((x + z) * (2 * c + x + z) / 2, (x + z)^2 * (2 * c + x + z) / 2)`. -/
theorem halfPoint_eq_twoIsogeny_halfPoint {d c x z : ℚ} (h : TwoCoverRat d c x z) :
    halfPoint c x z = ((x + z) * (2 * c + x + z) / 2, (x + z) ^ 2 * (2 * c + x + z) / 2) := by
  rcases h with ⟨hx, hz⟩
  unfold halfPoint halfPointX halfPointY
  ext
  · dsimp; linear_combination (hx + hz) / 2
  · dsimp; linear_combination (x + z) * (hx + hz) / 2

/-- Translation by `(0, 0)` on `E_d(ℚ)` maps `halfPoint c x z` to `halfPoint c (-x) (-z)`. -/
theorem tauZero_halfPoint {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    tauZero d (halfPointX c x z) (halfPointY c x z) = halfPoint c (-x) (-z) := by
  have hnt := halfPoint_nonTwoTorsion_rat h hd
  have hX : halfPointX c x z ≠ 0 := (abscissa_avoids_twoTorsion_of_nonTwoTorsion hnt).1
  rcases h with ⟨hx, hz⟩
  have hd2_fac : d ^ 2 = -((c + x) * (c + z) * (c - x) * (c - z)) := by
    calc
      d ^ 2 = -(d * (-d)) := by ring
      _ = -((c ^ 2 - x ^ 2) * (c ^ 2 - z ^ 2)) := by
          rw [show c ^ 2 - x ^ 2 = d by linarith, show c ^ 2 - z ^ 2 = -d by linarith]
      _ = -((c + x) * (c + z) * (c - x) * (c - z)) := by ring
  unfold halfPointX at hX
  unfold tauZero tauZeroX tauZeroY halfPoint halfPointX halfPointY
  rw [hd2_fac]
  ext <;> dsimp <;> field_simp [hX] <;> ring

/-- Translation by `(d, 0)` on `E_d(ℚ)` maps `halfPoint c x z` to `halfPoint (-c) x (-z)`. -/
theorem tauPos_halfPoint {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    tauPos d (halfPointX c x z) (halfPointY c x z) = halfPoint (-c) x (-z) := by
  have hnt := halfPoint_nonTwoTorsion_rat h hd
  have hXd : halfPointX c x z ≠ d := (abscissa_avoids_twoTorsion_of_nonTwoTorsion hnt).2.1
  have hsub_ne : halfPointX c x z - d ≠ 0 := sub_ne_zero.mpr hXd
  rcases h with ⟨hx, hz⟩
  have hsub_eq : halfPointX c x z - d = (c + x) * (x + z) := by
    unfold halfPointX; linear_combination hx
  have hadd_eq : halfPointX c x z + d = (c + z) * (x + z) := by
    unfold halfPointX; linear_combination hz
  have hd_cx : d = (c + x) * (c - x) := by linear_combination -hx
  have h2d_xz : 2 * d = (x + z) * (z - x) := by linear_combination hz - hx
  unfold tauPos tauPosX tauPosY halfPoint halfPointY
  rw [hsub_eq, hadd_eq]
  rw [hsub_eq] at hsub_ne
  have hcx : c + x ≠ 0 := left_ne_zero_of_mul hsub_ne
  have hxz : x + z ≠ 0 := right_ne_zero_of_mul hsub_ne
  unfold halfPointX
  ext
  · dsimp; rw [hd_cx]; field_simp [hcx, hxz]; ring
  · dsimp
    have h2d2 : 2 * d ^ 2 = (x + z) * (z - x) * (c + x) * (c - x) := by
      calc 2 * d ^ 2 = (2 * d) * d := by ring
        _ = ((x + z) * (z - x)) * ((c + x) * (c - x)) := by rw [h2d_xz, hd_cx]
        _ = (x + z) * (z - x) * (c + x) * (c - x) := by ring
    field_simp [hcx, hxz]
    rw [h2d2]; ring

/-- Translation by `(-d, 0)` on `E_d(ℚ)` maps `halfPoint c x z` to `halfPoint (-c) (-x) z`. -/
theorem tauNeg_halfPoint {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    tauNeg d (halfPointX c x z) (halfPointY c x z) = halfPoint (-c) (-x) z := by
  have hnt := halfPoint_nonTwoTorsion_rat h hd
  rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion hnt with ⟨hX0, _, hXnd⟩
  rw [← tauPos_comp_tauZero_eq_tauNeg d _ _ hd hX0 hXnd]
  have htz := tauZero_halfPoint h hd
  have h1 : tauZeroX d (halfPointX c x z) = halfPointX c (-x) (-z) := congrArg Prod.fst htz
  have h2 : tauZeroY d (halfPointX c x z) (halfPointY c x z) = halfPointY c (-x) (-z) :=
    congrArg Prod.snd htz
  rw [h1, h2]
  have h' : TwoCoverRat d c (-x) (-z) := ⟨by rw [neg_sq]; exact h.1, by rw [neg_sq]; exact h.2⟩
  rw [tauPos_halfPoint h' hd]
  unfold halfPoint halfPointX halfPointY
  ext <;> dsimp <;> ring

/-! ## 3. The 4-to-2-to-1 Two-Isogeny Fiber Tower `[2] = φ̂ ∘ φ` -/

/-- Forward 2-isogeny `φ` maps `halfPoint c x z` (and `halfPoint c (-x) (-z)`) onto `dualLiftPos`. -/
theorem phi_halfPoint_eq_dualLiftPos {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    phi d (halfPointX c x z) (halfPointY c x z) = dualLiftPos c x z ∧
      phi d (halfPointX c (-x) (-z)) (halfPointY c (-x) (-z)) = dualLiftPos c x z := by
  have hnt := halfPoint_nonTwoTorsion_rat h hd
  have hX : halfPointX c x z ≠ 0 := (abscissa_avoids_twoTorsion_of_nonTwoTorsion hnt).1
  have hnum := SimultaneousSelmerConditions.halfPoint_dupRoot_num h
  have h1 : phi d (halfPointX c x z) (halfPointY c x z) = dualLiftPos c x z := by
    unfold phi phiX phiY dualLiftPos dualLiftPosX dualLiftPosY
    rw [hnum]
    unfold halfPointX at hX
    unfold halfPointY halfPointX
    ext <;> dsimp <;> field_simp [hX] <;> ring
  have htz := tauZero_halfPoint h hd
  have h2 : phi d (halfPointX c (-x) (-z)) (halfPointY c (-x) (-z)) = dualLiftPos c x z := by
    have hfst : halfPointX c (-x) (-z) = -d ^ 2 / halfPointX c x z := (congrArg Prod.fst htz).symm
    have hsnd : halfPointY c (-x) (-z) = d ^ 2 * halfPointY c x z / (halfPointX c x z) ^ 2 :=
      (congrArg Prod.snd htz).symm
    rw [hfst, hsnd, TwoIsogenyDescent.phi_invariant_under_kernel_translation hd hX, h1]
  exact ⟨h1, h2⟩

/-- Forward 2-isogeny `φ` maps `halfPoint (-c) x (-z)` and `halfPoint (-c) (-x) z` onto `dualLiftNeg`. -/
theorem phi_halfPoint_eq_dualLiftNeg {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    phi d (halfPointX (-c) x (-z)) (halfPointY (-c) x (-z)) = dualLiftNeg c x z ∧
      phi d (halfPointX (-c) (-x) z) (halfPointY (-c) (-x) z) = dualLiftNeg c x z := by
  have h' : TwoCoverRat d (-c) (-x) z :=
    ⟨by rw [neg_sq, neg_sq]; exact h.1, by rw [neg_sq]; exact h.2⟩
  obtain ⟨hp1, hp2⟩ := phi_halfPoint_eq_dualLiftPos h' hd
  rw [← dualLiftNeg_eq_pos_signed c x z] at hp1 hp2
  have hx1 : halfPointX (-c) (- -x) (-z) = halfPointX (-c) x (-z) := by unfold halfPointX; ring
  have hy1 : halfPointY (-c) (- -x) (-z) = halfPointY (-c) x (-z) := by unfold halfPointY; ring
  rw [hx1, hy1] at hp2
  exact ⟨hp2, hp1⟩

/-- Dual 2-isogeny `φ̂` maps both `dualLiftPos c x z` and `dualLiftNeg c x z` to `(c^2, c * x * z)`. -/
theorem dualPhi_dualLifts_eq_target {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    dualPhi d (dualLiftPosX x z) (dualLiftPosY c x z) = (c ^ 2, c * x * z) ∧
      dualPhi d (dualLiftNegX x z) (dualLiftNegY c x z) = (c ^ 2, c * x * z) := by
  have hmul := (selmer_norm_mul_sq h).1
  have hpos_ne : dualLiftPosX x z ≠ 0 := by
    intro h0; unfold dualLiftPosX at h0; rw [h0, zero_mul] at hmul
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd) hmul.symm
  have h1 : dualPhi d (dualLiftPosX x z) (dualLiftPosY c x z) = (c ^ 2, c * x * z) := by
    have hd2 : d ^ 2 = (z + x) ^ 2 * (z - x) ^ 2 / 4 := by linarith
    have hxz : z + x ≠ 0 := fun h0 => hpos_ne (by unfold dualLiftPosX; rw [h0]; ring)
    unfold dualPhi dualPhiX dualPhiY dualLiftPosX dualLiftPosY
    rw [hd2]
    ext <;> dsimp <;> field_simp [hxz] <;> ring
  have h2 : dualPhi d (dualLiftNegX x z) (dualLiftNegY c x z) = (c ^ 2, c * x * z) := by
    have hswap := dualTauZero_dualLiftPos_eq_neg h hd
    have hfst : dualLiftNegX x z = (dualTauZero d (dualLiftPosX x z) (dualLiftPosY c x z)).1 :=
      (congrArg Prod.fst hswap).symm
    have hsnd : dualLiftNegY c x z = (dualTauZero d (dualLiftPosX x z) (dualLiftPosY c x z)).2 :=
      (congrArg Prod.snd hswap).symm
    rw [hfst, hsnd, dualPhi_invariant_under_dualTauZero hd hpos_ne, h1]
  exact ⟨h1, h2⟩

/-- **Complete 4-to-2-to-1 Fiber Tower Theorem**: for any `NonDegenerateTwoCoverRat d c x z`,
`dualLiftPos` and `dualLiftNeg` are distinct non-2-torsion square-abscissa points on `E'_d(ℚ)`
forming the 2-to-1 image under `φ` of the Klein-four `[2]`-coset on `E_d(ℚ)` and mapping 2-to-1
under `φ̂` onto `(c^2, c * x * z)`. -/
theorem nonDegenerate_two_isogeny_fiber_tower {d c x z : ℚ}
    (hnd : NonDegenerateTwoCoverRat d c x z) :
    IsNonTwoTorsionDualRat d (dualLiftPosX x z) (dualLiftPosY c x z) ∧
      IsNonTwoTorsionDualRat d (dualLiftNegX x z) (dualLiftNegY c x z) ∧
      dualLiftPosX x z ≠ dualLiftNegX x z ∧
      phi d (halfPointX c x z) (halfPointY c x z) = dualLiftPos c x z ∧
      phi d (halfPointX c (-x) (-z)) (halfPointY c (-x) (-z)) = dualLiftPos c x z ∧
      phi d (halfPointX (-c) x (-z)) (halfPointY (-c) x (-z)) = dualLiftNeg c x z ∧
      phi d (halfPointX (-c) (-x) z) (halfPointY (-c) (-x) z) = dualLiftNeg c x z ∧
      dualPhi d (dualLiftPosX x z) (dualLiftPosY c x z) = (c ^ 2, c * x * z) ∧
      dualPhi d (dualLiftNegX x z) (dualLiftNegY c x z) = (c ^ 2, c * x * z) := by
  rcases hnd with ⟨h, hd, hc, hx, hz⟩
  have hmul := (selmer_norm_mul_sq h).1
  have hposX : dualLiftPosX x z ≠ 0 := by
    intro h0; unfold dualLiftPosX at h0; rw [h0, zero_mul] at hmul
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd) hmul.symm
  have hnegX : dualLiftNegX x z ≠ 0 := by
    intro h0; unfold dualLiftNegX at h0; rw [h0, mul_zero] at hmul
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd) hmul.symm
  have hne : dualLiftPosX x z ≠ dualLiftNegX x z := by
    intro heq
    have hdiff := (dualLift_abscissa_sum_prod_diff h).2.2
    rw [heq, sub_self] at hdiff
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx) hz hdiff.symm
  exact ⟨⟨dualLiftPos_on_dualCurve h, mul_ne_zero (mul_ne_zero two_ne_zero hc) hposX⟩,
    ⟨dualLiftNeg_on_dualCurve h,
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hc) hnegX⟩,
    hne, (phi_halfPoint_eq_dualLiftPos h hd).1, (phi_halfPoint_eq_dualLiftPos h hd).2,
    (phi_halfPoint_eq_dualLiftNeg h hd).1, (phi_halfPoint_eq_dualLiftNeg h hd).2,
    (dualPhi_dualLifts_eq_target h hd).1, (dualPhi_dualLifts_eq_target h hd).2⟩

/-! ## 4. Simultaneous 4-Curve Magic Square Dual-Isogeny Lifts & Parity Obstruction -/

private theorem single_step_integral_dual_lifts {c d : ℤ} (hc : 0 < c) (hd : d ≠ 0)
    (hsub : IsPosSquare (c ^ 2 - d)) (hadd : IsPosSquare (c ^ 2 + d)) :
    ∃ x z : ℤ,
      0 < x ∧ 0 < z ∧ TwoCoverInt d c x z ∧
      0 < dualLiftPosX x z ∧ 0 < dualLiftNegX x z ∧
      dualLiftPosX x z ≠ dualLiftNegX x z ∧
      dualLiftPosX x z + dualLiftNegX x z = 4 * c ^ 2 ∧
      dualLiftPosX x z * dualLiftNegX x z = 4 * d ^ 2 ∧
      IsNonTwoTorsionDualInt d (dualLiftPosX x z) (dualLiftPosY c x z) ∧
      IsNonTwoTorsionDualInt d (dualLiftNegX x z) (dualLiftNegY c x z) ∧
      dualPhi (d : ℚ) (Int.cast (dualLiftPosX x z)) (Int.cast (dualLiftPosY c x z)) =
        ((c : ℚ) ^ 2, (c : ℚ) * (x : ℚ) * (z : ℚ)) ∧
      dualPhi (d : ℚ) (Int.cast (dualLiftNegX x z)) (Int.cast (dualLiftNegY c x z)) =
        ((c : ℚ) ^ 2, (c : ℚ) * (x : ℚ) * (z : ℚ)) := by
  obtain ⟨x, hx, hx_eq⟩ := (isPosSquare_iff_exists_pos_root (c ^ 2 - d)).mp hsub
  obtain ⟨z, hz, hz_eq⟩ := (isPosSquare_iff_exists_pos_root (c ^ 2 + d)).mp hadd
  have hcov : TwoCoverInt d c x z := ⟨hx_eq, hz_eq⟩
  have hcovQ : TwoCoverRat (d : ℚ) (c : ℚ) (x : ℚ) (z : ℚ) :=
    ⟨by exact_mod_cast hx_eq, by exact_mod_cast hz_eq⟩
  have hzx_ne : z - x ≠ 0 := by
    intro h0; apply hd
    have hzx : z = x := by linarith
    rw [hzx] at hz_eq; linarith
  have hpX : 0 < dualLiftPosX x z := sq_pos_of_pos (add_pos hz hx)
  have hnX : 0 < dualLiftNegX x z := sq_pos_of_ne_zero hzx_ne
  obtain ⟨hsum, hprod, hdiff⟩ := dualLift_abscissa_sum_prod_diff hcov
  have hne : dualLiftPosX x z ≠ dualLiftNegX x z := fun heq => by
    have : 4 * x * z = 0 := by linarith
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) hx) hz) this
  obtain ⟨hdp1, hdp2⟩ := dualPhi_dualLifts_eq_target hcovQ (by exact_mod_cast hd)
  exact ⟨x, z, hx, hz, hcov, hpX, hnX, hne, hsum, hprod,
    ⟨dualLiftPos_on_dualCurve hcov, ne_of_gt (mul_pos (mul_pos (by norm_num) hc) hpX)⟩,
    ⟨dualLiftNeg_on_dualCurve hcov,
      ne_of_lt (mul_neg_of_neg_of_pos (by linarith) hnX)⟩,
    by simpa [dualLiftPosX, dualLiftPosY] using hdp1,
    by simpa [dualLiftNegX, dualLiftNegY] using hdp2⟩

/-- **Main Theorem (`magic_square_simultaneous_dual_isogeny_lifts`)**: any `3 × 3` magic square of
squares `lucasSquare ((c : ℤ)^2) u v` (`0 < c`) yields across all four steps `d ∈ [u, v, u+v, u-v]`
pairs of distinct non-2-torsion **integral** square-abscissa points `(Q'_+, Q'_-)` on `E'_d(ℤ)`
with `X'_+ + X'_- = 4 * c^2`, `X'_+ * X'_- = 4 * d^2`, and shared `φ̂`-abscissa `(c : ℚ)^2`. -/
theorem magic_square_simultaneous_dual_isogeny_lifts {c : ℕ} (hc : 0 < c) (u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
      ∀ d ∈ [u, v, u + v, u - v],
        d ≠ 0 ∧ ∃ x z : ℤ,
          0 < x ∧ 0 < z ∧ TwoCoverInt d (c : ℤ) x z ∧
          0 < dualLiftPosX x z ∧ 0 < dualLiftNegX x z ∧
          dualLiftPosX x z ≠ dualLiftNegX x z ∧
          dualLiftPosX x z + dualLiftNegX x z = 4 * (c : ℤ) ^ 2 ∧
          dualLiftPosX x z * dualLiftNegX x z = 4 * d ^ 2 ∧
          IsNonTwoTorsionDualInt d (dualLiftPosX x z) (dualLiftPosY (c : ℤ) x z) ∧
          IsNonTwoTorsionDualInt d (dualLiftNegX x z) (dualLiftNegY (c : ℤ) x z) ∧
          dualPhi (d : ℚ) (Int.cast (dualLiftPosX x z)) (Int.cast (dualLiftPosY (c : ℤ) x z)) =
            ((c : ℚ) ^ 2, (c : ℚ) * (x : ℚ) * (z : ℚ)) ∧
          dualPhi (d : ℚ) (Int.cast (dualLiftNegX x z)) (Int.cast (dualLiftNegY (c : ℤ) x z)) =
            ((c : ℚ) ^ 2, (c : ℚ) * (x : ℚ) * (z : ℚ)) := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Int.ofNat_pos.mpr hc
  rcases h with ⟨_hm, hdist, hpos⟩
  obtain ⟨hnodup, hu, hv, huv_add, huv_sub⟩ := lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hdist
  unfold AllPositiveSquares Square3x3.toList lucasSquare at hpos
  have ha21 : IsPosSquare ((c : ℤ) ^ 2 - (u + v)) := by
    rw [show (c : ℤ) ^ 2 - (u + v) = (c : ℤ) ^ 2 - u - v by ring]; exact hpos _ (by simp)
  have ha01 : IsPosSquare ((c : ℤ) ^ 2 + (u + v)) := by
    rw [show (c : ℤ) ^ 2 + (u + v) = (c : ℤ) ^ 2 + u + v by ring]; exact hpos _ (by simp)
  have ha12 : IsPosSquare ((c : ℤ) ^ 2 - (u - v)) := by
    rw [show (c : ℤ) ^ 2 - (u - v) = (c : ℤ) ^ 2 - u + v by ring]; exact hpos _ (by simp)
  have ha10 : IsPosSquare ((c : ℤ) ^ 2 + (u - v)) := by
    rw [show (c : ℤ) ^ 2 + (u - v) = (c : ℤ) ^ 2 + u - v by ring]; exact hpos _ (by simp)
  refine ⟨hnodup, fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨hu, single_step_integral_dual_lifts hcZ hu (hpos _ (by simp)) (hpos _ (by simp))⟩
  · exact ⟨hv, single_step_integral_dual_lifts hcZ hv (hpos _ (by simp)) (hpos _ (by simp))⟩
  · exact ⟨huv_add, single_step_integral_dual_lifts hcZ huv_add ha21 ha01⟩
  · exact ⟨huv_sub, single_step_integral_dual_lifts hcZ huv_sub ha12 ha10⟩

/-- Whenever `4 ∣ dualLiftPosX x z` and `4 ∣ dualLiftNegX x z`, `8` divides both dual ordinates. -/
theorem dualLift_ordinates_dvd_eight {c x z : ℤ}
    (hp : (4 : ℤ) ∣ dualLiftPosX x z) (hn : (4 : ℤ) ∣ dualLiftNegX x z) :
    (8 : ℤ) ∣ dualLiftPosY c x z ∧ (8 : ℤ) ∣ dualLiftNegY c x z := by
  rcases hp with ⟨kp, hkp⟩; rcases hn with ⟨kn, hkn⟩
  unfold dualLiftPosY dualLiftNegY
  unfold dualLiftPosX at hkp; unfold dualLiftNegX at hkn
  exact ⟨⟨c * kp, by rw [hkp]; ring⟩, ⟨-(c * kn), by rw [hkn]; ring⟩⟩

/-- On any primitive root square `R`, all eight integral dual lift abscissas `(z_k ± x_k)^2` are
divisible by `4` (and hence by `dualLift_ordinates_dvd_eight`, all eight ordinates by `8`). -/
theorem primitive_rootSquare_eight_even_sq_dual_lifts (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (4 : ℤ) ∣ dualLiftPosX (R.r00 : ℤ) (R.r22 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r00 : ℤ) (R.r22 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftPosX (R.r02 : ℤ) (R.r20 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r02 : ℤ) (R.r20 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftPosX (R.r21 : ℤ) (R.r01 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r21 : ℤ) (R.r01 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftPosX (R.r12 : ℤ) (R.r10 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r12 : ℤ) (R.r10 : ℤ) := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ :=
    MagicSquared.Core.CenterParityAndSign.primitive_opposite_root_sums_even R hpos hprim hmag
  obtain ⟨hd1, hd2, hd3, hd4⟩ :=
    MagicSquared.Core.CenterParityAndSign.primitive_opposite_root_diffs_even_int R hpos hprim hmag
  have sq4_pos : ∀ {a b : ℕ}, 2 ∣ a + b → (4 : ℤ) ∣ dualLiftPosX (a : ℤ) (b : ℤ) := by
    rintro a b ⟨k, hk⟩; unfold dualLiftPosX
    refine ⟨(k : ℤ) ^ 2, ?_⟩
    have hsum : (b : ℤ) + (a : ℤ) = 2 * (k : ℤ) := by omega
    rw [hsum]; ring
  have sq4_neg : ∀ {a b : ℤ}, (2 : ℤ) ∣ b - a → (4 : ℤ) ∣ dualLiftNegX a b := by
    rintro a b ⟨k, hk⟩; unfold dualLiftNegX
    exact ⟨k ^ 2, by rw [hk]; ring⟩
  exact ⟨sq4_pos hs1, sq4_neg hd1, sq4_pos hs3, sq4_neg hd3,
    sq4_pos (by rwa [Nat.add_comm] at hs2), sq4_neg hd2,
    sq4_pos (by rwa [Nat.add_comm] at hs4), sq4_neg hd4⟩

/-- Uncoupled integral dual-lift benchmark on `(u, v) = (2880, 2016)` (`FourCongruentStepsWitness`):
all four dual curves `E'_{2880}, E'_{2016}, E'_{4896}, E'_{864}` admit explicit non-2-torsion
integral square-abscissa points mapping via `φ̂` onto uncoupled square abscissas `[82², 65², 145², 30²]`. -/
theorem uncoupled_four_dual_curves_witness_2880_2016 :
    AllDistinct (lucasSquare 0 2880 2016) ∧
      IsNonTwoTorsionDualInt 2880 (dualLiftPosX 62 98) (dualLiftPosY 82 62 98) ∧
      IsNonTwoTorsionDualInt 2016 (dualLiftPosX 47 79) (dualLiftPosY 65 47 79) ∧
      IsNonTwoTorsionDualInt (2880 + 2016) (dualLiftPosX 127 161) (dualLiftPosY 145 127 161) ∧
      IsNonTwoTorsionDualInt (2880 - 2016) (dualLiftPosX 6 42) (dualLiftPosY 30 6 42) ∧
      [(dualPhi 2880 (dualLiftPosX 62 98) (dualLiftPosY 82 62 98)).1,
       (dualPhi 2016 (dualLiftPosX 47 79) (dualLiftPosY 65 47 79)).1,
       (dualPhi (2880 + 2016) (dualLiftPosX 127 161) (dualLiftPosY 145 127 161)).1,
       (dualPhi (2880 - 2016) (dualLiftPosX 6 42) (dualLiftPosY 30 6 42)).1].Nodup := by
  have hd := (MagicSquared.Literature.FourCongruentStepsWitness.normalized_lucas_allDistinct
    (u := 2880) (v := 2016) (by norm_num) (by norm_num) (by norm_num)).1 0
  refine ⟨hd, ?_⟩
  unfold IsNonTwoTorsionDualInt OnDualCurveInt dualLiftPosX dualLiftPosY dualPhi dualPhiX
  norm_num

end MagicSquared.Elliptic.SimultaneousDualIsogenyLift
