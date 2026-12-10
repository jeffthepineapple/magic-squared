import MagicSquared.Elliptic.CongruentCurve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Chord Group-Addition Law and 2-Torsion Translations on Congruent Number Curves

Formalizes the Weierstrass chord addition law on `E_d : Y^2 = X^3 - d^2 * X` over `ℚ` for `X₁ ≠ X₂`
(`chordSlope`, `addX`, `addY`), proving curve closure (`chord_addition_on_curve`), commutativity,
negation `(X, -Y)`, chord cancellation, and exact closed-form 2-torsion translation involutions
`P + (0, 0) = (-d^2 / X, d^2 * Y / X^2)`, `P + (d, 0) = (d * (X + d) / (X - d), -2 * d^2 * Y / (X - d)^2)`,
and `P + (-d, 0) = (-d * (X - d) / (X + d), -2 * d^2 * Y / (X + d)^2)`.
-/

namespace MagicSquared.Elliptic.PointAdditionLaw

def chordSlope (X₁ Y₁ X₂ Y₂ : ℚ) : ℚ := (Y₂ - Y₁) / (X₂ - X₁)
def addX (X₁ Y₁ X₂ Y₂ : ℚ) : ℚ := (chordSlope X₁ Y₁ X₂ Y₂) ^ 2 - X₁ - X₂
def addY (X₁ Y₁ X₂ Y₂ : ℚ) : ℚ := chordSlope X₁ Y₁ X₂ Y₂ * (X₁ - addX X₁ Y₁ X₂ Y₂) - Y₁
def addPoint (X₁ Y₁ X₂ Y₂ : ℚ) : ℚ × ℚ := (addX X₁ Y₁ X₂ Y₂, addY X₁ Y₁ X₂ Y₂)
def negPoint (X Y : ℚ) : ℚ × ℚ := (X, -Y)

def tauZeroX (d X : ℚ) : ℚ := -d ^ 2 / X
def tauZeroY (d X Y : ℚ) : ℚ := d ^ 2 * Y / X ^ 2
def tauZero (d X Y : ℚ) : ℚ × ℚ := (tauZeroX d X, tauZeroY d X Y)

def tauPosX (d X : ℚ) : ℚ := d * (X + d) / (X - d)
def tauPosY (d X Y : ℚ) : ℚ := -2 * d ^ 2 * Y / (X - d) ^ 2
def tauPos (d X Y : ℚ) : ℚ × ℚ := (tauPosX d X, tauPosY d X Y)

def tauNegX (d X : ℚ) : ℚ := -d * (X - d) / (X + d)
def tauNegY (d X Y : ℚ) : ℚ := -2 * d ^ 2 * Y / (X + d) ^ 2
def tauNeg (d X Y : ℚ) : ℚ × ℚ := (tauNegX d X, tauNegY d X Y)

/-! ### 2. Curve closure of the chord group-addition law -/

/-- Exact polynomial residual identity for Vieta's third intersection point `X₃ = L^2 - X₁ - X₂`
along the secant line `Y = Y₁ + L * (X - X₁)` on `E_d : Y^2 = X^3 - d^2 * X`. -/
theorem chord_cubic_residual_identity (d X₁ Y₁ X₂ L : ℚ) :
    (X₂ - X₁) * ((L * (X₁ - (L ^ 2 - X₁ - X₂)) - Y₁) ^ 2 -
        ((L ^ 2 - X₁ - X₂) ^ 3 - d ^ 2 * (L ^ 2 - X₁ - X₂))) =
      ((L ^ 2 - X₁ - X₂) - X₁) * ((Y₁ + L * (X₂ - X₁)) ^ 2 - (X₂ ^ 3 - d ^ 2 * X₂)) -
      ((L ^ 2 - X₁ - X₂) - X₂) * (Y₁ ^ 2 - (X₁ ^ 3 - d ^ 2 * X₁)) := by
  ring

/-- Equation-level closure of chord addition on `E_d : Y^2 = X^3 - d^2 * X` for `X₁ ≠ X₂`. -/
theorem chord_addition_eq_curve (d X₁ Y₁ X₂ Y₂ : ℚ)
    (h₁ : Y₁ ^ 2 = X₁ ^ 3 - d ^ 2 * X₁) (h₂ : Y₂ ^ 2 = X₂ ^ 3 - d ^ 2 * X₂) (hne : X₁ ≠ X₂) :
    (addY X₁ Y₁ X₂ Y₂) ^ 2 = (addX X₁ Y₁ X₂ Y₂) ^ 3 - d ^ 2 * addX X₁ Y₁ X₂ Y₂ := by
  have hsub : X₂ - X₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsec : Y₁ + chordSlope X₁ Y₁ X₂ Y₂ * (X₂ - X₁) = Y₂ := by
    unfold chordSlope; field_simp [hsub]
  have hres := chord_cubic_residual_identity d X₁ Y₁ X₂ (chordSlope X₁ Y₁ X₂ Y₂)
  unfold addY addX
  rw [hsec, h₁, h₂] at hres
  have hmul : (X₂ - X₁) *
      ((chordSlope X₁ Y₁ X₂ Y₂ * (X₁ - (chordSlope X₁ Y₁ X₂ Y₂ ^ 2 - X₁ - X₂)) - Y₁) ^ 2 -
        ((chordSlope X₁ Y₁ X₂ Y₂ ^ 2 - X₁ - X₂) ^ 3 -
          d ^ 2 * (chordSlope X₁ Y₁ X₂ Y₂ ^ 2 - X₁ - X₂))) = 0 := by
    rw [hres]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsub)

/-- Predicate-level closure: for `X₁ ≠ X₂`, the chord sum of two rational points on `E_d`
lies on `E_d`. -/
theorem chord_addition_on_curve (d X₁ Y₁ X₂ Y₂ : ℚ)
    (h₁ : OnCongruentCurveRat d X₁ Y₁) (h₂ : OnCongruentCurveRat d X₂ Y₂) (hne : X₁ ≠ X₂) :
    OnCongruentCurveRat d (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) :=
  chord_addition_eq_curve d X₁ Y₁ X₂ Y₂ h₁ h₂ hne

/-! ### 3. Commutativity, negation `(X, -Y)`, and chord cancellation -/

theorem chordSlope_comm (X₁ Y₁ X₂ Y₂ : ℚ) :
    chordSlope X₂ Y₂ X₁ Y₁ = chordSlope X₁ Y₁ X₂ Y₂ := by
  unfold chordSlope
  rw [show Y₁ - Y₂ = -(Y₂ - Y₁) by ring, show X₁ - X₂ = -(X₂ - X₁) by ring, neg_div_neg_eq]

theorem addX_comm (X₁ Y₁ X₂ Y₂ : ℚ) : addX X₂ Y₂ X₁ Y₁ = addX X₁ Y₁ X₂ Y₂ := by
  unfold addX; rw [chordSlope_comm]; ring

theorem addY_comm (X₁ Y₁ X₂ Y₂ : ℚ) (hne : X₁ ≠ X₂) :
    addY X₂ Y₂ X₁ Y₁ = addY X₁ Y₁ X₂ Y₂ := by
  have hsub : X₂ - X₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  unfold addY; rw [chordSlope_comm, addX_comm]
  unfold chordSlope; field_simp [hsub]; ring

theorem addPoint_comm (X₁ Y₁ X₂ Y₂ : ℚ) (hne : X₁ ≠ X₂) :
    addPoint X₂ Y₂ X₁ Y₁ = addPoint X₁ Y₁ X₂ Y₂ := by
  unfold addPoint; rw [addX_comm, addY_comm X₁ Y₁ X₂ Y₂ hne]

theorem onCongruentCurveRat_neg (d X Y : ℚ) : OnCongruentCurveRat d X (-Y) ↔ OnCongruentCurveRat d X Y := by
  unfold OnCongruentCurveRat; rw [neg_sq]
theorem isNonTwoTorsionPointRat_neg (d X Y : ℚ) :
    IsNonTwoTorsionPointRat d X (-Y) ↔ IsNonTwoTorsionPointRat d X Y := by
  unfold IsNonTwoTorsionPointRat; rw [onCongruentCurveRat_neg, neg_ne_zero]
theorem negPoint_involutive (X Y : ℚ) : negPoint X (-Y) = (X, Y) := by unfold negPoint; rw [neg_neg]
theorem negPoint_eq_self_iff (X Y : ℚ) : negPoint X Y = (X, Y) ↔ Y = 0 := by
  unfold negPoint; simp only [Prod.mk.injEq, true_and]
  exact ⟨fun h => by linarith, fun h => by rw [h, neg_zero]⟩
theorem chordSlope_neg (X₁ Y₁ X₂ Y₂ : ℚ) :
    chordSlope X₁ (-Y₁) X₂ (-Y₂) = -chordSlope X₁ Y₁ X₂ Y₂ := by
  unfold chordSlope; rw [show -Y₂ - -Y₁ = -(Y₂ - Y₁) by ring, neg_div]
theorem addX_neg (X₁ Y₁ X₂ Y₂ : ℚ) : addX X₁ (-Y₁) X₂ (-Y₂) = addX X₁ Y₁ X₂ Y₂ := by
  unfold addX; rw [chordSlope_neg, neg_sq]
theorem addY_neg (X₁ Y₁ X₂ Y₂ : ℚ) : addY X₁ (-Y₁) X₂ (-Y₂) = -addY X₁ Y₁ X₂ Y₂ := by
  unfold addY; rw [chordSlope_neg, addX_neg]; ring
theorem addPoint_neg (X₁ Y₁ X₂ Y₂ : ℚ) :
    addPoint X₁ (-Y₁) X₂ (-Y₂) = negPoint (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) := by
  unfold addPoint negPoint; rw [addX_neg, addY_neg]

/-- Chord inverse cancellation `(P₁ + P₂) + (-P₁) = P₂` whenever `X₁ ≠ X₂` and `X₃ ≠ X₁`. -/
theorem addPoint_cancel_left (X₁ Y₁ X₂ Y₂ : ℚ)
    (hne : X₁ ≠ X₂) (hne₃ : addX X₁ Y₁ X₂ Y₂ ≠ X₁) :
    addPoint (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁) = (X₂, Y₂) := by
  have hsub₁₂ : X₂ - X₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub₃₁ : X₁ - addX X₁ Y₁ X₂ Y₂ ≠ 0 := sub_ne_zero.mpr hne₃.symm
  have hslope : chordSlope (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁) =
      -chordSlope X₁ Y₁ X₂ Y₂ := by
    change (-Y₁ - (chordSlope X₁ Y₁ X₂ Y₂ * (X₁ - addX X₁ Y₁ X₂ Y₂) - Y₁)) /
        (X₁ - addX X₁ Y₁ X₂ Y₂) = -chordSlope X₁ Y₁ X₂ Y₂
    field_simp [hsub₃₁]; ring
  have hx : addX (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁) = X₂ := by
    calc
      addX (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁)
          = (chordSlope (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁)) ^ 2 -
              addX X₁ Y₁ X₂ Y₂ - X₁ := rfl
      _ = (-chordSlope X₁ Y₁ X₂ Y₂) ^ 2 -
            ((chordSlope X₁ Y₁ X₂ Y₂) ^ 2 - X₁ - X₂) - X₁ := by rw [hslope]; rfl
      _ = X₂ := by ring
  have hy : addY (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁) = Y₂ := by
    calc
      addY (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁)
          = chordSlope (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁) *
              (addX X₁ Y₁ X₂ Y₂ -
                addX (addX X₁ Y₁ X₂ Y₂) (addY X₁ Y₁ X₂ Y₂) X₁ (-Y₁)) -
              addY X₁ Y₁ X₂ Y₂ := rfl
      _ = (-chordSlope X₁ Y₁ X₂ Y₂) * (addX X₁ Y₁ X₂ Y₂ - X₂) -
            (chordSlope X₁ Y₁ X₂ Y₂ * (X₁ - addX X₁ Y₁ X₂ Y₂) - Y₁) := by
            rw [hslope, hx]; rfl
      _ = Y₁ + chordSlope X₁ Y₁ X₂ Y₂ * (X₂ - X₁) := by ring
      _ = Y₂ := by unfold chordSlope; field_simp [hsub₁₂]
  exact Prod.ext hx hy

/-! ### 4. Two-torsion points and pairwise addition in `E_d(ℚ)[2]` -/

theorem twoTorsion_zero_on_curve (d : ℚ) : OnCongruentCurveRat d 0 0 := by unfold OnCongruentCurveRat; ring
theorem twoTorsion_pos_on_curve (d : ℚ) : OnCongruentCurveRat d d 0 := by unfold OnCongruentCurveRat; ring
theorem twoTorsion_neg_on_curve (d : ℚ) : OnCongruentCurveRat d (-d) 0 := by unfold OnCongruentCurveRat; ring

/-- Every non-2-torsion rational point `(X, Y)` on `E_d` avoids `0`, `d`, and `-d`. -/
theorem abscissa_avoids_twoTorsion_of_nonTwoTorsion {d X Y : ℚ}
    (hP : IsNonTwoTorsionPointRat d X Y) : X ≠ 0 ∧ X ≠ d ∧ X ≠ -d := by
  rcases hP with ⟨hcurve, hY⟩; unfold OnCongruentCurveRat at hcurve
  refine ⟨?_, ?_, ?_⟩ <;> (intro hX; apply hY; rw [hX] at hcurve; exact pow_eq_zero (hcurve.trans (by ring)))

theorem addPoint_twoTorsion_zero_pos {d : ℚ} (_hd : d ≠ 0) : addPoint 0 0 d 0 = (-d, 0) := by
  unfold addPoint addX addY chordSlope; apply Prod.ext <;> simp

theorem addPoint_twoTorsion_zero_neg {d : ℚ} (_hd : d ≠ 0) : addPoint 0 0 (-d) 0 = (d, 0) := by
  unfold addPoint addX addY chordSlope; apply Prod.ext <;> simp

theorem addPoint_twoTorsion_pos_neg {d : ℚ} (_hd : d ≠ 0) : addPoint d 0 (-d) 0 = (0, 0) := by
  unfold addPoint addX addY chordSlope; apply Prod.ext <;> simp

/-! ### 5. Exact 2-torsion translation involutions `P + (0, 0)`, `P + (d, 0)`, `P + (-d, 0)` -/

/-- Exact abscissa of `P + (0, 0)` on `E_d` (`X ≠ 0`): `addX X Y 0 0 = -d^2 / X`. -/
theorem addX_twoTorsion_zero (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    addX X Y 0 0 = -d ^ 2 / X := by
  unfold OnCongruentCurveRat at hcurve
  unfold addX chordSlope
  have hsub : 0 - X ≠ 0 := sub_ne_zero.mpr hX.symm
  field_simp [hX, hsub]; rw [hcurve]; ring

/-- Exact ordinate of `P + (0, 0)` on `E_d` (`X ≠ 0`): `addY X Y 0 0 = d^2 * Y / X^2`. -/
theorem addY_twoTorsion_zero (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    addY X Y 0 0 = d ^ 2 * Y / X ^ 2 := by
  unfold addY; rw [addX_twoTorsion_zero d X Y hcurve hX]
  unfold chordSlope
  have hsub : 0 - X ≠ 0 := sub_ne_zero.mpr hX.symm
  field_simp [hX, hsub]; ring

/-- Exact formula for `P + (0, 0)` on `E_d` (`X ≠ 0`): `(-d^2 / X, d^2 * Y / X^2)`. -/
theorem addPoint_twoTorsion_zero (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    addPoint X Y 0 0 = (-d ^ 2 / X, d ^ 2 * Y / X ^ 2) :=
  Prod.ext (addX_twoTorsion_zero d X Y hcurve hX) (addY_twoTorsion_zero d X Y hcurve hX)

theorem tauZero_on_curve (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    OnCongruentCurveRat d (tauZeroX d X) (tauZeroY d X Y) := by
  unfold tauZeroX tauZeroY
  rw [← addX_twoTorsion_zero d X Y hcurve hX, ← addY_twoTorsion_zero d X Y hcurve hX]
  exact chord_addition_on_curve d X Y 0 0 hcurve (twoTorsion_zero_on_curve d) hX

theorem tauZero_involutive (d X Y : ℚ) (hd : d ≠ 0) (hX : X ≠ 0) :
    tauZero d (tauZeroX d X) (tauZeroY d X Y) = (X, Y) := by
  unfold tauZero tauZeroX tauZeroY
  have hX' : -d ^ 2 / X ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd)) hX
  exact Prod.ext (by field_simp [hd, hX, hX']) (by field_simp [hd, hX, hX']; ring)

/-- Chord-level involution `(P + (0, 0)) + (0, 0) = P` (`d ≠ 0`, `X ≠ 0`). -/
theorem addPoint_twoTorsion_zero_involutive (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hX : X ≠ 0) :
    addPoint (addX X Y 0 0) (addY X Y 0 0) 0 0 = (X, Y) := by
  have hX' : tauZeroX d X ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd)) hX
  rw [addX_twoTorsion_zero d X Y hcurve hX, addY_twoTorsion_zero d X Y hcurve hX]
  change addPoint (tauZeroX d X) (tauZeroY d X Y) 0 0 = (X, Y)
  rw [addPoint_twoTorsion_zero d _ _ (tauZero_on_curve d X Y hcurve hX) hX']
  exact tauZero_involutive d X Y hd hX

/-- Exact abscissa of `P + (d, 0)` on `E_d` (`X ≠ d`): `addX X Y d 0 = d * (X + d) / (X - d)`. -/
theorem addX_twoTorsion_pos (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXd : X ≠ d) :
    addX X Y d 0 = d * (X + d) / (X - d) := by
  unfold OnCongruentCurveRat at hcurve
  unfold addX chordSlope
  have hsub1 : d - X ≠ 0 := sub_ne_zero.mpr hXd.symm
  have hsub2 : X - d ≠ 0 := sub_ne_zero.mpr hXd
  field_simp [hsub1, hsub2]; rw [hcurve]; ring

/-- Exact ordinate of `P + (d, 0)` on `E_d` (`X ≠ d`): `-2 * d^2 * Y / (X - d)^2`. -/
theorem addY_twoTorsion_pos (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXd : X ≠ d) :
    addY X Y d 0 = -2 * d ^ 2 * Y / (X - d) ^ 2 := by
  unfold addY; rw [addX_twoTorsion_pos d X Y hcurve hXd]
  unfold chordSlope
  have hsub1 : d - X ≠ 0 := sub_ne_zero.mpr hXd.symm
  have hsub2 : X - d ≠ 0 := sub_ne_zero.mpr hXd
  field_simp [hsub1, hsub2]; ring

/-- Exact formula for `P + (d, 0)` on `E_d` (`X ≠ d`):
`addPoint X Y d 0 = (d * (X + d) / (X - d), -2 * d^2 * Y / (X - d)^2)`. -/
theorem addPoint_twoTorsion_pos (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXd : X ≠ d) :
    addPoint X Y d 0 = (d * (X + d) / (X - d), -2 * d ^ 2 * Y / (X - d) ^ 2) :=
  Prod.ext (addX_twoTorsion_pos d X Y hcurve hXd) (addY_twoTorsion_pos d X Y hcurve hXd)

theorem tauPos_on_curve (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXd : X ≠ d) :
    OnCongruentCurveRat d (tauPosX d X) (tauPosY d X Y) := by
  unfold tauPosX tauPosY
  rw [← addX_twoTorsion_pos d X Y hcurve hXd, ← addY_twoTorsion_pos d X Y hcurve hXd]
  exact chord_addition_on_curve d X Y d 0 hcurve (twoTorsion_pos_on_curve d) hXd

theorem tauPos_involutive (d X Y : ℚ) (hd : d ≠ 0) (hXd : X ≠ d) :
    tauPos d (tauPosX d X) (tauPosY d X Y) = (X, Y) := by
  unfold tauPos tauPosX tauPosY
  have hsub : X - d ≠ 0 := sub_ne_zero.mpr hXd
  have hdiff : d * (X + d) / (X - d) - d = 2 * d ^ 2 / (X - d) := by field_simp [hsub]; ring
  have hadd : d * (X + d) / (X - d) + d = 2 * d * X / (X - d) := by field_simp [hsub]; ring
  exact Prod.ext (by rw [hadd, hdiff]; field_simp [hd, hsub]; ring)
    (by rw [hdiff]; field_simp [hd, hsub]; ring)

/-- Chord-level involution `(P + (d, 0)) + (d, 0) = P` (`d ≠ 0`, `X ≠ d`). -/
theorem addPoint_twoTorsion_pos_involutive (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hXd : X ≠ d) :
    addPoint (addX X Y d 0) (addY X Y d 0) d 0 = (X, Y) := by
  have hsub : X - d ≠ 0 := sub_ne_zero.mpr hXd
  have hXd' : tauPosX d X ≠ d := by
    intro h
    have hdiff : d * (X + d) / (X - d) - d = 2 * d ^ 2 / (X - d) := by field_simp [hsub]; ring
    have h0 : 2 * d ^ 2 / (X - d) = 0 := by rw [← hdiff]; unfold tauPosX at h; linarith
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd)) hsub h0
  rw [addX_twoTorsion_pos d X Y hcurve hXd, addY_twoTorsion_pos d X Y hcurve hXd]
  change addPoint (tauPosX d X) (tauPosY d X Y) d 0 = (X, Y)
  rw [addPoint_twoTorsion_pos d (tauPosX d X) (tauPosY d X Y)
    (tauPos_on_curve d X Y hcurve hXd) hXd']
  exact tauPos_involutive d X Y hd hXd

/-- Exact abscissa of `P + (-d, 0)` on `E_d` (`X ≠ -d`): `-d * (X - d) / (X + d)`. -/
theorem addX_twoTorsion_neg (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXnd : X ≠ -d) :
    addX X Y (-d) 0 = -d * (X - d) / (X + d) := by
  have hcurve' : OnCongruentCurveRat (-d) X Y := by unfold OnCongruentCurveRat at hcurve ⊢; rw [neg_sq]; exact hcurve
  have h := addX_twoTorsion_pos (-d) X Y hcurve' hXnd
  rw [show (-d) * (X + -d) / (X - -d) = -d * (X - d) / (X + d) by ring] at h; exact h

/-- Exact ordinate of `P + (-d, 0)` on `E_d` (`X ≠ -d`): `-2 * d^2 * Y / (X + d)^2`. -/
theorem addY_twoTorsion_neg (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXnd : X ≠ -d) :
    addY X Y (-d) 0 = -2 * d ^ 2 * Y / (X + d) ^ 2 := by
  have hcurve' : OnCongruentCurveRat (-d) X Y := by unfold OnCongruentCurveRat at hcurve ⊢; rw [neg_sq]; exact hcurve
  have h := addY_twoTorsion_pos (-d) X Y hcurve' hXnd
  rw [show -2 * (-d) ^ 2 * Y / (X - -d) ^ 2 = -2 * d ^ 2 * Y / (X + d) ^ 2 by ring] at h; exact h

/-- Exact formula for `P + (-d, 0)` on `E_d` (`X ≠ -d`):
`addPoint X Y (-d) 0 = (-d * (X - d) / (X + d), -2 * d^2 * Y / (X + d)^2)`. -/
theorem addPoint_twoTorsion_neg (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXnd : X ≠ -d) :
    addPoint X Y (-d) 0 = (-d * (X - d) / (X + d), -2 * d ^ 2 * Y / (X + d) ^ 2) :=
  Prod.ext (addX_twoTorsion_neg d X Y hcurve hXnd) (addY_twoTorsion_neg d X Y hcurve hXnd)

theorem tauNeg_on_curve (d X Y : ℚ)
    (hcurve : OnCongruentCurveRat d X Y) (hXnd : X ≠ -d) :
    OnCongruentCurveRat d (tauNegX d X) (tauNegY d X Y) := by
  unfold tauNegX tauNegY
  rw [← addX_twoTorsion_neg d X Y hcurve hXnd, ← addY_twoTorsion_neg d X Y hcurve hXnd]
  exact chord_addition_on_curve d X Y (-d) 0 hcurve (twoTorsion_neg_on_curve d) hXnd

theorem tauNeg_involutive (d X Y : ℚ) (hd : d ≠ 0) (hXnd : X ≠ -d) :
    tauNeg d (tauNegX d X) (tauNegY d X Y) = (X, Y) := by
  have h := tauPos_involutive (-d) X Y (neg_ne_zero.mpr hd) hXnd
  have hx : tauPosX (-d) X = tauNegX d X := by unfold tauPosX tauNegX; ring
  have hy : tauPosY (-d) X Y = tauNegY d X Y := by unfold tauPosY tauNegY; ring
  have hx2 : tauPosX (-d) (tauNegX d X) = tauNegX d (tauNegX d X) := by unfold tauPosX tauNegX; ring
  have hy2 : tauPosY (-d) (tauNegX d X) (tauNegY d X Y) =
      tauNegY d (tauNegX d X) (tauNegY d X Y) := by unfold tauPosY tauNegY; ring
  unfold tauPos at h; rw [hx, hy, hx2, hy2] at h; exact h

/-- Chord-level involution `(P + (-d, 0)) + (-d, 0) = P` (`d ≠ 0`, `X ≠ -d`). -/
theorem addPoint_twoTorsion_neg_involutive (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hXnd : X ≠ -d) :
    addPoint (addX X Y (-d) 0) (addY X Y (-d) 0) (-d) 0 = (X, Y) := by
  have hcurve' : OnCongruentCurveRat (-d) X Y := by
    unfold OnCongruentCurveRat at hcurve ⊢; rw [neg_sq]; exact hcurve
  exact addPoint_twoTorsion_pos_involutive (-d) X Y (neg_ne_zero.mpr hd) hcurve' hXnd

/-- Klein four-group composition law on `E_d` (`d ≠ 0`, `X ≠ 0`, `X ≠ -d`):
`(P + (0, 0)) + (d, 0) = P + (-d, 0)`. -/
theorem tauPos_comp_tauZero_eq_tauNeg (d X Y : ℚ)
    (hd : d ≠ 0) (hX : X ≠ 0) (hXnd : X ≠ -d) :
    tauPos d (tauZeroX d X) (tauZeroY d X Y) = tauNeg d X Y := by
  unfold tauPos tauPosX tauPosY tauZeroX tauZeroY tauNeg tauNegX tauNegY
  have hsum : X + d ≠ 0 := fun h => hXnd (by linarith)
  have hdiff : -d ^ 2 / X - d = -d * (X + d) / X := by field_simp [hX]; ring
  have hadd : -d ^ 2 / X + d = d * (X - d) / X := by field_simp [hX]; ring
  exact Prod.ext (by rw [hadd, hdiff]; field_simp [hd, hX, hsum]; ring)
    (by rw [hdiff]; field_simp [hd, hX, hsum]; ring)

/-- Non-2-torsion preservation under all three 2-torsion translations (`d ≠ 0`). -/
theorem twoTorsion_translations_preserve_nonTwoTorsion {d X Y : ℚ}
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    IsNonTwoTorsionPointRat d (tauZeroX d X) (tauZeroY d X Y) ∧
    IsNonTwoTorsionPointRat d (tauPosX d X) (tauPosY d X Y) ∧
    IsNonTwoTorsionPointRat d (tauNegX d X) (tauNegY d X Y) := by
  rcases abscissa_avoids_twoTorsion_of_nonTwoTorsion hP with ⟨hX0, hXd, hXnd⟩
  rcases hP with ⟨hcurve, hY⟩
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hm2d2 : -2 * d ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hd2
  refine ⟨⟨tauZero_on_curve d X Y hcurve hX0,
      div_ne_zero (mul_ne_zero hd2 hY) (pow_ne_zero 2 hX0)⟩,
    ⟨tauPos_on_curve d X Y hcurve hXd,
      div_ne_zero (mul_ne_zero hm2d2 hY) (pow_ne_zero 2 (sub_ne_zero.mpr hXd))⟩,
    ⟨tauNeg_on_curve d X Y hcurve hXnd,
      div_ne_zero (mul_ne_zero hm2d2 hY) (pow_ne_zero 2 (fun h => hXnd (by linarith)))⟩⟩

end MagicSquared.Elliptic.PointAdditionLaw
