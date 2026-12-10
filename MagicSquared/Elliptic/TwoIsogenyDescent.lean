import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.DuplicationFormula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Two-Isogeny Descent on Congruent Number Curves

For the congruent number elliptic curve `E_d : Y^2 = X^3 - d^2 * X` over `ℚ`, its dual 2-isogenous
curve is `E'_d : Y'^2 = X'^3 + 4 * d^2 * X'`.

This module formalizes over `ℚ`:
1. `OnDualCurveRat d X' Y' := Y' ^ 2 = X' ^ 3 + 4 * d ^ 2 * X'`, its unique rational 2-torsion
   point `(0, 0)`, and pointed models `Option (ℚ × ℚ)` (`none = ∞`).
2. The 2-isogeny `φ(X, Y) = (Y^2 / X^2, Y * (X^2 + d^2) / X^2)` (`X ≠ 0`) mapping `E_d` to `E'_d`,
   with extended map `phiExtended` having exact kernel `{∞, (0, 0)}`.
3. The dual 2-isogeny `φ̂(X', Y') = (Y'^2 / (4 * X'^2), Y' * (X'^2 - 4 * d^2) / (8 * X'^2))`
   (`X' ≠ 0`) mapping `E'_d` back to `E_d`, with exact kernel `{∞, (0, 0)}`.
4. The factorization `(φ̂ ∘ φ)(X, Y) = (X2 d X Y, Y2 d X Y)` (`Y ≠ 0`) recovering Bachet–Fermat
   duplication `[2]` on `E_d` (and symmetrically `φ ∘ φ̂ = [2]` on `E'_d`).
5. Exact Kummer image characterizations (`im φ` and `im φ̂` cut out by rational square abscissas
   when `d ≠ 0`) and explicit 2-isogeny halving of 3-AP square points `(c^2, c * x * z)`.
-/

namespace MagicSquared.Elliptic.TwoIsogenyDescent

open MagicSquared.Elliptic.CongruentCurve (OnCongruentCurveRat IsNonTwoTorsionPointRat)
open MagicSquared.Elliptic.DuplicationFormula (X2 Y2 X_ne_zero_of_curve X_sq_add_d_sq_pos)

/-! ## 1. The Dual 2-Isogenous Curve `E'_d` and Extended (`∞`-Pointed) Models -/

/-- Rational point `(X', Y')` on the dual 2-isogenous curve `E'_d : Y'^2 = X'^3 + 4 * d^2 * X'`. -/
def OnDualCurveRat (d X' Y' : ℚ) : Prop :=
  Y' ^ 2 = X' ^ 3 + 4 * d ^ 2 * X'

/-- Non-2-torsion rational point `(X', Y')` on `E'_d`. -/
def IsNonTwoTorsionDualRat (d X' Y' : ℚ) : Prop :=
  OnDualCurveRat d X' Y' ∧ Y' ≠ 0

/-- Extended rational point on `E_d`, with `none` representing `∞` and `some (X, Y)` affine. -/
def OnExtendedCongruentCurveRat (d : ℚ) : Option (ℚ × ℚ) → Prop
  | none => True
  | some (X, Y) => OnCongruentCurveRat d X Y

/-- Extended rational point on `E'_d`, with `none` representing `∞` and `some (X', Y')` affine. -/
def OnExtendedDualCurveRat (d : ℚ) : Option (ℚ × ℚ) → Prop
  | none => True
  | some (X', Y') => OnDualCurveRat d X' Y'

theorem onDualCurveRat_zero (d : ℚ) : OnDualCurveRat d 0 0 := by
  unfold OnDualCurveRat; ring

theorem onDualCurveRat_neg_d (d X' Y' : ℚ) :
    OnDualCurveRat (-d) X' Y' ↔ OnDualCurveRat d X' Y' := by
  unfold OnDualCurveRat; rw [neg_sq]

theorem onDualCurveRat_neg_y (d X' Y' : ℚ) :
    OnDualCurveRat d X' (-Y') ↔ OnDualCurveRat d X' Y' := by
  unfold OnDualCurveRat; rw [neg_sq]

/-- Over `ℚ`, `(0, 0)` is the unique affine 2-torsion point on `E'_d`: `Y' = 0 ↔ X' = 0`. -/
theorem dualCurve_two_torsion_iff {d X' Y' : ℚ} (hcurve : OnDualCurveRat d X' Y') :
    Y' = 0 ↔ X' = 0 := by
  unfold OnDualCurveRat at hcurve
  constructor
  · intro hY'
    by_contra hX'
    have hX2 : 0 < X' ^ 2 := sq_pos_of_ne_zero hX'
    have hd2 : 0 ≤ 4 * d ^ 2 := by positivity
    have hfac : X' * (X' ^ 2 + 4 * d ^ 2) = 0 := by
      calc
        X' * (X' ^ 2 + 4 * d ^ 2) = X' ^ 3 + 4 * d ^ 2 * X' := by ring
        _ = Y' ^ 2 := hcurve.symm
        _ = 0 := by rw [hY']; ring
    rcases mul_eq_zero.mp hfac with h0 | hsum
    · exact hX' h0
    · linarith
  · intro hX'
    rw [hX'] at hcurve
    exact pow_eq_zero (by linarith : Y' ^ 2 = 0)

theorem dualCurve_abscissa_ne_zero {d X' Y' : ℚ}
    (hcurve : OnDualCurveRat d X' Y') (hY' : Y' ≠ 0) : X' ≠ 0 :=
  mt (dualCurve_two_torsion_iff hcurve).mpr hY'

/-- On `E_d`, an affine point has `X = 0` if and only if `(X, Y) = (0, 0)`. -/
theorem congruentCurve_abscissa_zero_iff {d X Y : ℚ} (hcurve : OnCongruentCurveRat d X Y) :
    X = 0 ↔ X = 0 ∧ Y = 0 := by
  unfold OnCongruentCurveRat at hcurve
  refine ⟨fun hX => ⟨hX, ?_⟩, fun h => h.1⟩
  rw [hX] at hcurve
  exact pow_eq_zero (by linarith : Y ^ 2 = 0)

/-! ## 2. Forward 2-Isogeny `φ : E_d → E'_d` and Kernel `{∞, (0, 0)}` -/

/-- Abscissa `Y^2 / X^2` of the 2-isogeny `φ : E_d → E'_d`. -/
def phiX (X Y : ℚ) : ℚ := Y ^ 2 / X ^ 2

/-- Ordinate `Y * (X^2 + d^2) / X^2` of the 2-isogeny `φ : E_d → E'_d`. -/
def phiY (d X Y : ℚ) : ℚ := Y * (X ^ 2 + d ^ 2) / X ^ 2

/-- Affine 2-isogeny `φ(X, Y) = (Y^2 / X^2, Y * (X^2 + d^2) / X^2)` (`X ≠ 0`). -/
def phi (d X Y : ℚ) : ℚ × ℚ := (phiX X Y, phiY d X Y)

/-- Extended 2-isogeny `φ : E_d(ℚ) → E'_d(ℚ)` sending `∞` and `(0, 0)` (`X = 0`) to `∞`. -/
def phiExtended (d : ℚ) : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none => none
  | some (X, Y) => if X = 0 then none else some (phi d X Y)

theorem phiX_eq_sq (X Y : ℚ) : phiX X Y = (Y / X) ^ 2 := by
  unfold phiX; rw [div_pow]

theorem phiX_eq_sub_div_on_curve {d X Y : ℚ}
    (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    phiX X Y = (X ^ 2 - d ^ 2) / X := by
  unfold phiX; unfold OnCongruentCurveRat at hcurve
  rw [hcurve]; field_simp [hX]; ring

/-- Main Part (1a): for `(X, Y)` on `E_d` with `X ≠ 0`, `φ(X, Y)` lies on `E'_d`. -/
theorem phi_maps_to_dualCurve {d X Y : ℚ}
    (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    OnDualCurveRat d (phi d X Y).1 (phi d X Y).2 := by
  unfold OnDualCurveRat phi phiX phiY; unfold OnCongruentCurveRat at hcurve
  dsimp; field_simp [hX]
  rw [mul_pow, hcurve]; ring

/-- Non-2-torsion points `(X, Y)` (`Y ≠ 0`) on `E_d` map via `φ` to non-2-torsion points on `E'_d`. -/
theorem phi_preserves_nonTwoTorsion {d X Y : ℚ}
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    X ≠ 0 ∧ phiX X Y ≠ 0 ∧ IsNonTwoTorsionDualRat d (phiX X Y) (phiY d X Y) := by
  have hX : X ≠ 0 := X_ne_zero_of_curve d X Y hcurve hY
  have hsum_ne : X ^ 2 + d ^ 2 ≠ 0 := ne_of_gt (X_sq_add_d_sq_pos d X Y hcurve hY)
  have hX2_ne : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  exact ⟨hX, div_ne_zero (pow_ne_zero 2 hY) hX2_ne,
    phi_maps_to_dualCurve hcurve hX, div_ne_zero (mul_ne_zero hY hsum_ne) hX2_ne⟩

/-- Affine points on `E_d` with `X ≠ 0` map to `(0, 0)` under `φ` iff `Y = 0` (`X = ±d`). -/
theorem phi_maps_other_two_torsion_to_origin {d X Y : ℚ}
    (_hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    phi d X Y = (0, 0) ↔ Y = 0 := by
  unfold phi phiX phiY
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  refine ⟨fun h => ?_, fun hY => by subst hY; ext <;> simp⟩
  rcases div_eq_zero_iff.mp (congrArg Prod.fst h) with hY2 | hX20
  · exact pow_eq_zero hY2
  · exact False.elim (hX2 hX20)

/-- Translation by the kernel generator `(0, 0)` (`(X, Y) ↦ (-d^2 / X, d^2 * Y / X^2)`) preserves `φ`. -/
theorem phi_invariant_under_kernel_translation {d X Y : ℚ} (hd : d ≠ 0) (hX : X ≠ 0) :
    phi d (-d ^ 2 / X) (d ^ 2 * Y / X ^ 2) = phi d X Y := by
  unfold phi phiX phiY; ext <;> dsimp <;> field_simp [hd, hX] <;> ring

/-- Extended `φ` maps every point of `E_d(ℚ)` into `E'_d(ℚ)`. -/
theorem phiExtended_maps_to_dualCurve {d : ℚ} {P : Option (ℚ × ℚ)}
    (hP : OnExtendedCongruentCurveRat d P) :
    OnExtendedDualCurveRat d (phiExtended d P) := by
  cases P with
  | none => trivial
  | some p =>
    rcases p with ⟨X, Y⟩
    simp only [phiExtended]
    split_ifs with hX
    · trivial
    · exact phi_maps_to_dualCurve hP hX

/-- Main Part (1b): on `E_d(ℚ)`, the kernel of `phiExtended` is `{∞, (0, 0)}`. -/
theorem phiExtended_kernel_iff {d : ℚ} {P : Option (ℚ × ℚ)}
    (hP : OnExtendedCongruentCurveRat d P) :
    phiExtended d P = none ↔ P = none ∨ P = some (0, 0) := by
  cases P with
  | none => simp [phiExtended]
  | some p =>
    rcases p with ⟨X, Y⟩
    simp only [phiExtended]
    split_ifs with hX
    · rcases (congruentCurve_abscissa_zero_iff hP).mp hX with ⟨rfl, rfl⟩; simp
    · simp [hX]

/-! ## 3. Dual 2-Isogeny `φ̂ : E'_d → E_d` and Kernel `{∞, (0, 0)}` -/

/-- Abscissa `Y'^2 / (4 * X'^2)` of the dual 2-isogeny `φ̂ : E'_d → E_d`. -/
def dualPhiX (X' Y' : ℚ) : ℚ := Y' ^ 2 / (4 * X' ^ 2)

/-- Ordinate `Y' * (X'^2 - 4 * d^2) / (8 * X'^2)` of the dual 2-isogeny `φ̂ : E'_d → E_d`. -/
def dualPhiY (d X' Y' : ℚ) : ℚ := Y' * (X' ^ 2 - 4 * d ^ 2) / (8 * X' ^ 2)

/-- Affine dual 2-isogeny `φ̂(X', Y') = (Y'^2 / (4 * X'^2), Y' * (X'^2 - 4 * d^2) / (8 * X'^2))`. -/
def dualPhi (d X' Y' : ℚ) : ℚ × ℚ := (dualPhiX X' Y', dualPhiY d X' Y')

/-- Extended dual 2-isogeny `φ̂ : E'_d(ℚ) → E_d(ℚ)` sending `∞` and `(0, 0)` (`X' = 0`) to `∞`. -/
def dualPhiExtended (d : ℚ) : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none => none
  | some (X', Y') => if X' = 0 then none else some (dualPhi d X' Y')

theorem dualPhiX_eq_sq (X' Y' : ℚ) : dualPhiX X' Y' = (Y' / (2 * X')) ^ 2 := by
  unfold dualPhiX; rw [div_pow, show (2 * X') ^ 2 = 4 * X' ^ 2 by ring]

theorem dualPhiX_eq_add_div_on_curve {d X' Y' : ℚ}
    (hcurve : OnDualCurveRat d X' Y') (hX' : X' ≠ 0) :
    dualPhiX X' Y' = (X' ^ 2 + 4 * d ^ 2) / (4 * X') := by
  unfold dualPhiX; unfold OnDualCurveRat at hcurve
  rw [hcurve]; field_simp [hX']; ring

/-- Main Part (2a): for `(X', Y')` on `E'_d` with `X' ≠ 0`, `φ̂(X', Y')` lies back on `E_d`. -/
theorem dualPhi_maps_to_congruentCurve {d X' Y' : ℚ}
    (hcurve : OnDualCurveRat d X' Y') (hX' : X' ≠ 0) :
    OnCongruentCurveRat d (dualPhi d X' Y').1 (dualPhi d X' Y').2 := by
  unfold OnCongruentCurveRat dualPhi dualPhiX dualPhiY; unfold OnDualCurveRat at hcurve
  dsimp; field_simp [hX']
  rw [mul_pow, hcurve]; ring

/-- Extended `φ̂` maps every point of `E'_d(ℚ)` into `E_d(ℚ)`. -/
theorem dualPhiExtended_maps_to_congruentCurve {d : ℚ} {Q : Option (ℚ × ℚ)}
    (hQ : OnExtendedDualCurveRat d Q) :
    OnExtendedCongruentCurveRat d (dualPhiExtended d Q) := by
  cases Q with
  | none => trivial
  | some q =>
    rcases q with ⟨X', Y'⟩
    simp only [dualPhiExtended]
    split_ifs with hX'
    · trivial
    · exact dualPhi_maps_to_congruentCurve hQ hX'

/-- Main Part (2b): on `E'_d(ℚ)`, the kernel of `dualPhiExtended` is `{∞, (0, 0)}`. -/
theorem dualPhiExtended_kernel_iff {d : ℚ} {Q : Option (ℚ × ℚ)}
    (hQ : OnExtendedDualCurveRat d Q) :
    dualPhiExtended d Q = none ↔ Q = none ∨ Q = some (0, 0) := by
  cases Q with
  | none => simp [dualPhiExtended]
  | some q =>
    rcases q with ⟨X', Y'⟩
    simp only [dualPhiExtended]
    split_ifs with hX'
    · have hY' : Y' = 0 := (dualCurve_two_torsion_iff hQ).mpr hX'
      subst hX'; subst hY'; simp
    · simp [hX']

/-! ## 4. Composition `φ̂ ∘ φ = [2]` (Bachet–Fermat Duplication) -/

/-- Abscissa identity: `(φ̂ ∘ φ)_X (X, Y) = X2 d X Y` whenever `X ≠ 0` and `Y ≠ 0`. -/
theorem dualPhiX_comp_phi_eq_X2 (d X Y : ℚ) (hX : X ≠ 0) (hY : Y ≠ 0) :
    dualPhiX (phiX X Y) (phiY d X Y) = X2 d X Y := by
  unfold dualPhiX phiX phiY X2; field_simp [hX, hY]; ring

/-- Ordinate identity: `(φ̂ ∘ φ)_Y (X, Y) = Y2 d X Y` for any non-2-torsion `(X, Y)` on `E_d`. -/
theorem dualPhiY_comp_phi_eq_Y2 {d X Y : ℚ}
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    dualPhiY d (phiX X Y) (phiY d X Y) = Y2 d X Y := by
  have hX : X ≠ 0 := X_ne_zero_of_curve d X Y hcurve hY
  unfold OnCongruentCurveRat at hcurve
  have hpoly : (Y ^ 2) ^ 2 - (X ^ 2) ^ 2 * (4 * d ^ 2) =
      X ^ 2 * (X ^ 4 - 6 * d ^ 2 * X ^ 2 + d ^ 4) := by
    rw [hcurve]; ring
  unfold dualPhiY phiX phiY Y2
  field_simp [hX, hY]
  rw [hpoly]; ring

/-- Main Part (3): for any non-2-torsion rational point `(X, Y)` on `E_d` (`Y ≠ 0`),
`(φ̂ ∘ φ)(X, Y)` equals the Bachet–Fermat duplication point `(X2 d X Y, Y2 d X Y)`. -/
theorem dualPhi_comp_phi_eq_duplication {d X Y : ℚ}
    (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    dualPhi d (phi d X Y).1 (phi d X Y).2 = (X2 d X Y, Y2 d X Y) := by
  have hX : X ≠ 0 := X_ne_zero_of_curve d X Y hcurve hY
  unfold dualPhi phi; dsimp
  rw [dualPhiX_comp_phi_eq_X2 d X Y hX hY, dualPhiY_comp_phi_eq_Y2 hcurve hY]

/-- Extended composition on `E_d(ℚ)`: sends 2-torsion points (`Y = 0`) to `∞` and non-2-torsion
points `some (X, Y)` to `some (X2 d X Y, Y2 d X Y)`. -/
theorem dualPhiExtended_comp_phiExtended {d X Y : ℚ}
    (hcurve : OnCongruentCurveRat d X Y) :
    dualPhiExtended d (phiExtended d (some (X, Y))) =
      if Y = 0 then none else some (X2 d X Y, Y2 d X Y) := by
  by_cases hY : Y = 0
  · subst hY
    simp only [phiExtended]
    split_ifs with hX
    · simp [dualPhiExtended]
    · simp [dualPhiExtended, phi, phiX]
  · rcases phi_preserves_nonTwoTorsion hcurve hY with ⟨hX, hphiX, _⟩
    simp only [phiExtended, if_neg hX, phi, dualPhiExtended, if_neg hphiX, if_neg hY]
    congr 1
    exact dualPhi_comp_phi_eq_duplication hcurve hY

/-- Dual doubled coordinates `[2]_{E'_d}(X', Y')` on `E'_d`. -/
def dualX2 (d X' Y' : ℚ) : ℚ := (X' ^ 2 - 4 * d ^ 2) ^ 2 / (4 * Y' ^ 2)

/-- Dual doubled ordinate on `E'_d`. -/
def dualY2 (d X' Y' : ℚ) : ℚ :=
  (X' ^ 2 - 4 * d ^ 2) * (X' ^ 4 + 24 * d ^ 2 * X' ^ 2 + 16 * d ^ 4) / (8 * Y' ^ 3)

/-- Dual composition `(φ ∘ φ̂)(X', Y') = (dualX2 d X' Y', dualY2 d X' Y')` on `E'_d` (`Y' ≠ 0`). -/
theorem phi_comp_dualPhi_eq_dualDuplication {d X' Y' : ℚ}
    (hcurve : OnDualCurveRat d X' Y') (hY' : Y' ≠ 0) :
    phi d (dualPhi d X' Y').1 (dualPhi d X' Y').2 = (dualX2 d X' Y', dualY2 d X' Y') := by
  have hX' : X' ≠ 0 := dualCurve_abscissa_ne_zero hcurve hY'
  unfold OnDualCurveRat at hcurve
  have hpoly : (Y' ^ 2) ^ 2 + d ^ 2 * (4 * X' ^ 2) ^ 2 =
      X' ^ 2 * (X' ^ 4 + 24 * d ^ 2 * X' ^ 2 + 16 * d ^ 4) := by
    rw [hcurve]; ring
  unfold phi phiX phiY dualPhi dualPhiX dualPhiY dualX2 dualY2
  ext
  · dsimp; field_simp [hX', hY']; ring
  · dsimp; field_simp [hX', hY']; rw [hpoly]; ring

/-! ## 5. Kummer Image Characterizations and 3-AP Point Halving via 2-Isogeny Descent -/

/-- Exact Kummer image of `φ̂` (`d ≠ 0`): `(X, Y)` on `E_d(ℚ)` (`X ≠ 0`) lies in the image of `φ̂`
from `{Q ∈ E'_d(ℚ) | X' ≠ 0}` if and only if `X` is a rational square. -/
theorem mem_image_dualPhi_iff_sq_abscissa {d X Y : ℚ}
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    (∃ X' Y' : ℚ, OnDualCurveRat d X' Y' ∧ X' ≠ 0 ∧ dualPhi d X' Y' = (X, Y)) ↔
      ∃ α : ℚ, X = α ^ 2 := by
  constructor
  · rintro ⟨X', Y', _hQ, _hX', hmap⟩
    exact ⟨Y' / (2 * X'), by rw [← (Prod.mk.inj hmap).1, dualPhiX_eq_sq]⟩
  · rintro ⟨α, rfl⟩
    have hα : α ≠ 0 := fun h0 => hX (by rw [h0]; ring)
    unfold OnCongruentCurveRat at hcurve
    have hdiff : (α ^ 3 + Y) * (α ^ 3 - Y) = d ^ 2 * α ^ 2 := by
      calc
        (α ^ 3 + Y) * (α ^ 3 - Y) = α ^ 6 - Y ^ 2 := by ring
        _ = α ^ 6 - ((α ^ 2) ^ 3 - d ^ 2 * α ^ 2) := by rw [hcurve]
        _ = d ^ 2 * α ^ 2 := by ring
    have hsum_ne : α ^ 3 + Y ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdiff
      exact mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hα) hdiff.symm
    have hd2_mul : d ^ 2 * α ^ 2 = α ^ 6 - Y ^ 2 := by
      linarith [show (α ^ 2) ^ 3 = α ^ 6 by ring]
    have hd2_eq : d ^ 2 = (α ^ 6 - Y ^ 2) / α ^ 2 := by
      field_simp [hα]; exact hd2_mul
    refine ⟨2 * (α ^ 3 + Y) / α, 4 * (α ^ 3 + Y), ?_,
      div_ne_zero (mul_ne_zero two_ne_zero hsum_ne) hα, ?_⟩
    · unfold OnDualCurveRat; rw [hd2_eq]; field_simp [hα]; ring
    · unfold dualPhi dualPhiX dualPhiY; rw [hd2_eq]
      ext <;> dsimp <;> field_simp [hα, hsum_ne] <;> ring

/-- Exact Kummer image of `φ` (`d ≠ 0`): `(X', Y')` on `E'_d(ℚ)` (`X' ≠ 0`) lies in the image of
`φ` from `{P ∈ E_d(ℚ) | X ≠ 0}` if and only if `X'` is a rational square. -/
theorem mem_image_phi_iff_sq_abscissa {d X' Y' : ℚ}
    (hd : d ≠ 0) (hcurve : OnDualCurveRat d X' Y') (hX' : X' ≠ 0) :
    (∃ X Y : ℚ, OnCongruentCurveRat d X Y ∧ X ≠ 0 ∧ phi d X Y = (X', Y')) ↔
      ∃ t : ℚ, X' = t ^ 2 := by
  constructor
  · rintro ⟨X, Y, _hP, _hX, hmap⟩
    exact ⟨Y / X, by rw [← (Prod.mk.inj hmap).1, phiX_eq_sq]⟩
  · rintro ⟨t, rfl⟩
    have ht : t ≠ 0 := fun h0 => hX' (by rw [h0]; ring)
    unfold OnDualCurveRat at hcurve
    have hd2_mul : 4 * d ^ 2 * t ^ 2 = Y' ^ 2 - t ^ 6 := by
      linarith [show (t ^ 2) ^ 3 = t ^ 6 by ring]
    have hd2_eq : d ^ 2 = (Y' ^ 2 - t ^ 6) / (4 * t ^ 2) := by
      field_simp [ht]; linarith
    have hsum_ne : Y' + t ^ 3 ≠ 0 := by
      intro h0
      have hprod : (Y' + t ^ 3) * (Y' - t ^ 3) = 4 * d ^ 2 * t ^ 2 := by
        linarith [show (Y' + t ^ 3) * (Y' - t ^ 3) = Y' ^ 2 - t ^ 6 by ring]
      rw [h0, zero_mul] at hprod
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) (pow_ne_zero 2 ht) hprod.symm
    refine ⟨(Y' + t ^ 3) / (2 * t), (Y' + t ^ 3) / 2, ?_,
      div_ne_zero hsum_ne (mul_ne_zero two_ne_zero ht), ?_⟩
    · unfold OnCongruentCurveRat; rw [hd2_eq]; field_simp [ht]; ring
    · unfold phi phiX phiY; rw [hd2_eq]
      ext <;> dsimp <;> field_simp [ht, hsum_ne] <;> ring

/-- Explicit 2-isogeny descent halving formula: for `d ≠ 0` and any 3-AP of rational squares
`(x^2, c^2, z^2)` (`c ≠ 0`, `c^2 - x^2 = d`, `z^2 - c^2 = d`), the explicit half-point
`((x + z) * (2 * c + x + z) / 2, (x + z)^2 * (2 * c + x + z) / 2)` is non-2-torsion on `E_d`
and satisfies `[2] P₀ = (φ̂ ∘ φ)(P₀) = (c^2, c * x * z)`. -/
theorem three_ap_halving_via_two_isogeny {d x c z : ℚ}
    (hd : d ≠ 0) (_hc : c ≠ 0)
    (h1 : c ^ 2 - x ^ 2 = d) (h2 : z ^ 2 - c ^ 2 = d) :
    let X₀ := (x + z) * (2 * c + x + z) / 2
    let Y₀ := (x + z) ^ 2 * (2 * c + x + z) / 2
    OnCongruentCurveRat d X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      phi d X₀ Y₀ = ((x + z) ^ 2, 2 * c * (x + z) ^ 2) ∧
      (X2 d X₀ Y₀, Y2 d X₀ Y₀) = (c ^ 2, c * x * z) := by
  intro X₀ Y₀
  have hxz_ne : x + z ≠ 0 := by
    intro h0
    have hdiff : z ^ 2 - x ^ 2 = 0 := by
      calc z ^ 2 - x ^ 2 = (z - x) * (x + z) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact mul_ne_zero two_ne_zero hd (by linarith)
  have h2cxz_ne : 2 * c + x + z ≠ 0 := by
    intro h0
    have hc_neg : 2 * c = -(x + z) := by linarith
    have h4c2 : 4 * c ^ 2 = (x + z) ^ 2 := by
      calc 4 * c ^ 2 = (2 * c) ^ 2 := by ring
        _ = (-(x + z)) ^ 2 := by rw [hc_neg]
        _ = (x + z) ^ 2 := by ring
    have hcz : c ^ 2 = x * z := by
      linarith [show (x + z) ^ 2 = x ^ 2 + z ^ 2 + 2 * (x * z) by ring]
    have hd2 : d ^ 2 = 0 := by
      calc
        d ^ 2 = (c ^ 2) ^ 2 - (c ^ 2 - d) * (c ^ 2 + d) := by ring
        _ = (c ^ 2) ^ 2 - x ^ 2 * z ^ 2 := by
            rw [show c ^ 2 - d = x ^ 2 by linarith, show c ^ 2 + d = z ^ 2 by linarith]
        _ = (c ^ 2) ^ 2 - (x * z) ^ 2 := by ring
        _ = 0 := by rw [hcz]; ring
    exact hd (pow_eq_zero hd2)
  have hX₀ : X₀ ≠ 0 := div_ne_zero (mul_ne_zero hxz_ne h2cxz_ne) two_ne_zero
  have hY₀ : Y₀ ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hxz_ne) h2cxz_ne) two_ne_zero
  have hY₀_rel : Y₀ = (x + z) * X₀ := by dsimp only [X₀, Y₀]; ring
  have hd_four : 4 * d ^ 2 = (z - x) ^ 2 * (x + z) ^ 2 := by
    have hdiff : 2 * d = z ^ 2 - x ^ 2 := by linarith
    calc 4 * d ^ 2 = (2 * d) ^ 2 := by ring
      _ = (z ^ 2 - x ^ 2) ^ 2 := by rw [hdiff]
      _ = (z - x) ^ 2 * (x + z) ^ 2 := by ring
  have hc_four : 4 * c ^ 2 = 2 * x ^ 2 + 2 * z ^ 2 := by linarith
  have hX₀_sub : X₀ ^ 2 - (x + z) ^ 2 * X₀ = d ^ 2 := by
    dsimp only [X₀]
    calc
      ((x + z) * (2 * c + x + z) / 2) ^ 2 - (x + z) ^ 2 * ((x + z) * (2 * c + x + z) / 2)
          = (x + z) ^ 2 * (4 * c ^ 2 - (x + z) ^ 2) / 4 := by ring
      _ = (z - x) ^ 2 * (x + z) ^ 2 / 4 := by rw [hc_four]; ring
      _ = 4 * d ^ 2 / 4 := by rw [← hd_four]
      _ = d ^ 2 := by ring
  have hX₀_add : X₀ ^ 2 + d ^ 2 = 2 * c * (x + z) * X₀ := by
    have hlin : 2 * X₀ - (x + z) ^ 2 = 2 * c * (x + z) := by dsimp only [X₀]; ring
    calc
      X₀ ^ 2 + d ^ 2 = X₀ ^ 2 + (X₀ ^ 2 - (x + z) ^ 2 * X₀) := by rw [← hX₀_sub]
      _ = (2 * X₀ - (x + z) ^ 2) * X₀ := by ring
      _ = 2 * c * (x + z) * X₀ := by rw [hlin]
  have hcurve₀ : OnCongruentCurveRat d X₀ Y₀ := by
    unfold OnCongruentCurveRat
    calc
      Y₀ ^ 2 = ((x + z) * X₀) ^ 2 := by rw [hY₀_rel]
      _ = ((x + z) ^ 2 * X₀) * X₀ := by ring
      _ = (X₀ ^ 2 - d ^ 2) * X₀ := by rw [show (x + z) ^ 2 * X₀ = X₀ ^ 2 - d ^ 2 by linarith]
      _ = X₀ ^ 3 - d ^ 2 * X₀ := by ring
  have hphi₀ : phi d X₀ Y₀ = ((x + z) ^ 2, 2 * c * (x + z) ^ 2) := by
    unfold phi phiX phiY
    rw [hY₀_rel, hX₀_add]
    ext <;> dsimp <;> field_simp [hX₀] <;> ring
  have hdup₀ : (X2 d X₀ Y₀, Y2 d X₀ Y₀) = (c ^ 2, c * x * z) := by
    rw [← dualPhi_comp_phi_eq_duplication hcurve₀ hY₀, hphi₀]
    unfold dualPhi dualPhiX dualPhiY
    ext
    · dsimp; field_simp [hxz_ne]; ring
    · dsimp; field_simp [hxz_ne]
      linear_combination -2 * c * (x + z) ^ 2 * hd_four
  exact ⟨hcurve₀, hY₀, hphi₀, hdup₀⟩

end MagicSquared.Elliptic.TwoIsogenyDescent
