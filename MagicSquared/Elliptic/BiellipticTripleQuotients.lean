import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Geometry.MissingCenterEightSquares
import MagicSquared.Literature.BremnerSevenSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Bielliptic Genus-2 Triple Quotients and Simultaneous Cubic `[2]`-Preimages

For any three center-line steps `(d₁, d₂, d₃)` with `C^2 - d_m^2 = A_m^2` (`e_m = d_m^2`),
`Y = A₁ * A₂ * A₃` lies on the genus-2 sextic `H_{e₁,e₂,e₃} : Y^2 = (C^2 - e₁)(C^2 - e₂)(C^2 - e₃)`
and projects onto two bielliptic Weierstrass cubics over `ℚ`:
* `π_+(C, Y) = (C^2, Y)` onto `E^+ : W^2 = (X - e₁)(X - e₂)(X - e₃)`,
* `π_-(C, Y) = (-e₁*e₂*e₃ / C^2, e₁*e₂*e₃*Y / C^3)` onto `E^- : V'^2 = (U' + e₂*e₃)(U' + e₁*e₃)(U' + e₁*e₂)`.
We prove monic-cubic tangent duplication, 4-point Klein-4 `[2]`-halving on `E^+(ℤ)` and `E^-(ℚ)`,
constructive witnesses on `missingCenter1105` and `bremnerSevenSquares`, and simultaneous 4-triple
coupled `[2]`-lifting for all 8-of-9 missing-center and 9-of-9 magic squares.
-/

namespace MagicSquared.Elliptic.BiellipticTripleQuotients

open MagicSquared.Geometry.MissingCenterEightSquares
  (AllPerimeterPositiveSquares allPositiveSquares_iff_center_and_perimeter missingCenter1105)
open MagicSquared.Literature.BremnerSevenSquares (bremnerSevenSquares)

/-! ### 1. Monic Weierstrass Cubics, Tangent Duplication, and Integral `[2]`-Halving -/

def OnMonicCubic (r₁ r₂ r₃ X W : ℚ) : Prop := W ^ 2 = (X - r₁) * (X - r₂) * (X - r₃)
def OnMonicCubicInt (r₁ r₂ r₃ X W : ℤ) : Prop := W ^ 2 = (X - r₁) * (X - r₂) * (X - r₃)
def cubicDiscFactor (r₁ r₂ r₃ : ℚ) : ℚ := (r₁ - r₂) ^ 2 * (r₁ - r₃) ^ 2 * (r₂ - r₃) ^ 2

theorem cubicDiscFactor_ne_zero_iff (r₁ r₂ r₃ : ℚ) :
    cubicDiscFactor r₁ r₂ r₃ ≠ 0 ↔ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
  unfold cubicDiscFactor
  rw [ne_eq, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff,
      sub_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

def cubicTangentSlope (r₁ r₂ r₃ X W : ℚ) : ℚ :=
  ((X - r₂) * (X - r₃) + (X - r₁) * (X - r₃) + (X - r₁) * (X - r₂)) / (2 * W)
def cubicDupX (r₁ r₂ r₃ X W : ℚ) : ℚ :=
  (cubicTangentSlope r₁ r₂ r₃ X W) ^ 2 + (r₁ + r₂ + r₃) - 2 * X
def cubicDupW (r₁ r₂ r₃ X W : ℚ) : ℚ :=
  cubicTangentSlope r₁ r₂ r₃ X W * (X - cubicDupX r₁ r₂ r₃ X W) - W
def cubicDup (r₁ r₂ r₃ X W : ℚ) : ℚ × ℚ := (cubicDupX r₁ r₂ r₃ X W, cubicDupW r₁ r₂ r₃ X W)

/-- Exact polynomial residual identity for tangent duplication on any monic cubic. -/
theorem cubic_tangent_residual_identity (r₁ r₂ r₃ X W L : ℚ) :
    (L * (X - (L ^ 2 + (r₁ + r₂ + r₃) - 2 * X)) - W) ^ 2 -
        ((L ^ 2 + (r₁ + r₂ + r₃) - 2 * X - r₁) *
         (L ^ 2 + (r₁ + r₂ + r₃) - 2 * X - r₂) *
         (L ^ 2 + (r₁ + r₂ + r₃) - 2 * X - r₃)) =
      (W ^ 2 - (X - r₁) * (X - r₂) * (X - r₃)) +
      (L ^ 2 + (r₁ + r₂ + r₃) - 3 * X) *
        (2 * L * W - ((X - r₂) * (X - r₃) + (X - r₁) * (X - r₃) + (X - r₁) * (X - r₂))) := by
  ring

/-- Point-doubling `cubicDup` preserves `OnMonicCubic` whenever `W ≠ 0`. -/
theorem cubicDup_on_curve (r₁ r₂ r₃ X W : ℚ)
    (hcurve : OnMonicCubic r₁ r₂ r₃ X W) (hW : W ≠ 0) :
    OnMonicCubic r₁ r₂ r₃ (cubicDupX r₁ r₂ r₃ X W) (cubicDupW r₁ r₂ r₃ X W) := by
  have h2W : 2 * W ≠ 0 := mul_ne_zero two_ne_zero hW
  have htan : 2 * cubicTangentSlope r₁ r₂ r₃ X W * W =
      (X - r₂) * (X - r₃) + (X - r₁) * (X - r₃) + (X - r₁) * (X - r₂) := by
    unfold cubicTangentSlope; field_simp [h2W]; ring
  have hres := cubic_tangent_residual_identity r₁ r₂ r₃ X W (cubicTangentSlope r₁ r₂ r₃ X W)
  unfold OnMonicCubic at hcurve
  unfold OnMonicCubic cubicDupW cubicDupX
  rw [hcurve, htan] at hres
  linear_combination hres

def halvingX (X₀ B₁ B₂ B₃ : ℚ) : ℚ := X₀ + B₁ * B₂ + B₁ * B₃ + B₂ * B₃
def halvingW (B₁ B₂ B₃ : ℚ) : ℚ := (B₁ + B₂) * (B₁ + B₃) * (B₂ + B₃)
def halvingPoint (X₀ B₁ B₂ B₃ : ℚ) : ℚ × ℚ := (halvingX X₀ B₁ B₂ B₃, halvingW B₁ B₂ B₃)
def halvingXInt (X₀ B₁ B₂ B₃ : ℤ) : ℤ := X₀ + B₁ * B₂ + B₁ * B₃ + B₂ * B₃
def halvingWInt (B₁ B₂ B₃ : ℤ) : ℤ := (B₁ + B₂) * (B₁ + B₃) * (B₂ + B₃)

/-- Denominator-free integral preimage theorem on `E_{r₁,r₂,r₃}(ℤ)`. -/
theorem halvingInt_on_curve (r₁ r₂ r₃ X₀ B₁ B₂ B₃ : ℤ)
    (h1 : X₀ - r₁ = B₁ ^ 2) (h2 : X₀ - r₂ = B₂ ^ 2) (h3 : X₀ - r₃ = B₃ ^ 2) :
    OnMonicCubicInt r₁ r₂ r₃ (halvingXInt X₀ B₁ B₂ B₃) (halvingWInt B₁ B₂ B₃) := by
  unfold OnMonicCubicInt halvingXInt halvingWInt
  have hr1 : r₁ = X₀ - B₁ ^ 2 := by linarith
  have hr2 : r₂ = X₀ - B₂ ^ 2 := by linarith
  have hr3 : r₃ = X₀ - B₃ ^ 2 := by linarith
  rw [hr1, hr2, hr3]; ring

/-- Master 2-descent halving theorem on `E_{r₁,r₂,r₃}(ℚ)`: if `X₀ - r_m = B_m^2` and
`cubicDiscFactor r₁ r₂ r₃ ≠ 0`, then `halvingPoint X₀ B₁ B₂ B₃` has `W ≠ 0`, tangent slope
`B₁ + B₂ + B₃`, and `[2]`-double `(X₀, B₁ * B₂ * B₃)`. -/
theorem halvingPoint_doubles_to_target (r₁ r₂ r₃ X₀ B₁ B₂ B₃ : ℚ)
    (hdisc : cubicDiscFactor r₁ r₂ r₃ ≠ 0)
    (h1 : X₀ - r₁ = B₁ ^ 2) (h2 : X₀ - r₂ = B₂ ^ 2) (h3 : X₀ - r₃ = B₃ ^ 2) :
    OnMonicCubic r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) ∧
    halvingW B₁ B₂ B₃ ≠ 0 ∧
    cubicTangentSlope r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) = B₁ + B₂ + B₃ ∧
    cubicDup r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) = (X₀, B₁ * B₂ * B₃) := by
  rcases (cubicDiscFactor_ne_zero_iff r₁ r₂ r₃).mp hdisc with ⟨h12, h13, h23⟩
  have hr1 : r₁ = X₀ - B₁ ^ 2 := by linarith
  have hr2 : r₂ = X₀ - B₂ ^ 2 := by linarith
  have hr3 : r₃ = X₀ - B₃ ^ 2 := by linarith
  have hcurve : OnMonicCubic r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) := by
    unfold OnMonicCubic halvingX halvingW; rw [hr1, hr2, hr3]; ring
  have hb12 : B₁ + B₂ ≠ 0 := fun h => h12 (by have : B₁ ^ 2 = B₂ ^ 2 := by linear_combination (B₁ - B₂) * h
                                              linarith)
  have hb13 : B₁ + B₃ ≠ 0 := fun h => h13 (by have : B₁ ^ 2 = B₃ ^ 2 := by linear_combination (B₁ - B₃) * h
                                              linarith)
  have hb23 : B₂ + B₃ ≠ 0 := fun h => h23 (by have : B₂ ^ 2 = B₃ ^ 2 := by linear_combination (B₂ - B₃) * h
                                              linarith)
  have hW : halvingW B₁ B₂ B₃ ≠ 0 := mul_ne_zero (mul_ne_zero hb12 hb13) hb23
  have hslope : cubicTangentSlope r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) = B₁ + B₂ + B₃ := by
    unfold cubicTangentSlope; rw [div_eq_iff (mul_ne_zero two_ne_zero hW)]
    unfold halvingX halvingW; rw [hr1, hr2, hr3]; ring
  have hdupX : cubicDupX r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) = X₀ := by
    unfold cubicDupX; rw [hslope]; unfold halvingX; rw [hr1, hr2, hr3]; ring
  have hdupW : cubicDupW r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) = B₁ * B₂ * B₃ := by
    unfold cubicDupW; rw [hslope, hdupX]; unfold halvingX halvingW; ring
  exact ⟨hcurve, hW, hslope, Prod.ext hdupX hdupW⟩

/-- All 4 sign-even Klein-4 preimages double to `(X₀, B₁ * B₂ * B₃)`. -/
theorem four_klein_preimages_double_to_target (r₁ r₂ r₃ X₀ B₁ B₂ B₃ : ℚ)
    (hdisc : cubicDiscFactor r₁ r₂ r₃ ≠ 0)
    (h1 : X₀ - r₁ = B₁ ^ 2) (h2 : X₀ - r₂ = B₂ ^ 2) (h3 : X₀ - r₃ = B₃ ^ 2) :
    cubicDup r₁ r₂ r₃ (halvingX X₀ B₁ B₂ B₃) (halvingW B₁ B₂ B₃) = (X₀, B₁ * B₂ * B₃) ∧
    cubicDup r₁ r₂ r₃ (halvingX X₀ B₁ (-B₂) (-B₃)) (halvingW B₁ (-B₂) (-B₃)) =
      (X₀, B₁ * B₂ * B₃) ∧
    cubicDup r₁ r₂ r₃ (halvingX X₀ (-B₁) B₂ (-B₃)) (halvingW (-B₁) B₂ (-B₃)) =
      (X₀, B₁ * B₂ * B₃) ∧
    cubicDup r₁ r₂ r₃ (halvingX X₀ (-B₁) (-B₂) B₃) (halvingW (-B₁) (-B₂) B₃) =
      (X₀, B₁ * B₂ * B₃) := by
  have hn1 : X₀ - r₁ = (-B₁) ^ 2 := by rw [neg_sq]; exact h1
  have hn2 : X₀ - r₂ = (-B₂) ^ 2 := by rw [neg_sq]; exact h2
  have hn3 : X₀ - r₃ = (-B₃) ^ 2 := by rw [neg_sq]; exact h3
  exact ⟨(halvingPoint_doubles_to_target r₁ r₂ r₃ X₀ B₁ B₂ B₃ hdisc h1 h2 h3).2.2.2,
    by simpa [mul_neg, neg_mul, neg_neg] using
      (halvingPoint_doubles_to_target r₁ r₂ r₃ X₀ B₁ (-B₂) (-B₃) hdisc h1 hn2 hn3).2.2.2,
    by simpa [mul_neg, neg_mul, neg_neg] using
      (halvingPoint_doubles_to_target r₁ r₂ r₃ X₀ (-B₁) B₂ (-B₃) hdisc hn1 h2 hn3).2.2.2,
    by simpa [mul_neg, neg_mul, neg_neg] using
      (halvingPoint_doubles_to_target r₁ r₂ r₃ X₀ (-B₁) (-B₂) B₃ hdisc hn1 hn2 h3).2.2.2⟩

/-! ### 2. Bielliptic Genus-2 Sextic Curve and Dual Quotient Maps `π_+`, `π_-` -/

def OnGenusTwoTripleSextic (e₁ e₂ e₃ C Y : ℚ) : Prop :=
  Y ^ 2 = (C ^ 2 - e₁) * (C ^ 2 - e₂) * (C ^ 2 - e₃)
def piPlus (C Y : ℚ) : ℚ × ℚ := (C ^ 2, Y)
def piMinusX (e₁ e₂ e₃ C : ℚ) : ℚ := -(e₁ * e₂ * e₃) / C ^ 2
def piMinusW (e₁ e₂ e₃ C Y : ℚ) : ℚ := e₁ * e₂ * e₃ * Y / C ^ 3
def piMinus (e₁ e₂ e₃ C Y : ℚ) : ℚ × ℚ := (piMinusX e₁ e₂ e₃ C, piMinusW e₁ e₂ e₃ C Y)

theorem piPlus_maps_to_cubic (e₁ e₂ e₃ C Y : ℚ) (hH : OnGenusTwoTripleSextic e₁ e₂ e₃ C Y) :
    OnMonicCubic e₁ e₂ e₃ (piPlus C Y).1 (piPlus C Y).2 := hH

theorem piMinus_maps_to_cubic (e₁ e₂ e₃ C Y : ℚ) (hC : C ≠ 0)
    (hH : OnGenusTwoTripleSextic e₁ e₂ e₃ C Y) :
    OnMonicCubic (-(e₂ * e₃)) (-(e₁ * e₃)) (-(e₁ * e₂))
      (piMinusX e₁ e₂ e₃ C) (piMinusW e₁ e₂ e₃ C Y) := by
  unfold OnMonicCubic piMinusX piMinusW; unfold OnGenusTwoTripleSextic at hH
  field_simp [hC]
  rw [show (e₁ * e₂ * e₃ * Y) ^ 2 = (e₁ * e₂ * e₃) ^ 2 * Y ^ 2 by ring, hH]; ring

theorem dual_cubicDiscFactor_eq (e₁ e₂ e₃ : ℚ) :
    cubicDiscFactor (-(e₂ * e₃)) (-(e₁ * e₃)) (-(e₁ * e₂)) =
      (e₁ * e₂ * e₃) ^ 2 * cubicDiscFactor e₁ e₂ e₃ := by unfold cubicDiscFactor; ring

/-- Complete bielliptic `[2]`-descent theorem for any 3 square center-lines `C^2 - d_m^2 = A_m^2`:
projects onto smooth cubics `E^+` and `E^-` and lifts to integral `[2]`-preimages in `E^+(ℤ)` and
rational `[2]`-preimages in `E^-(ℚ)`. -/
theorem triple_center_lines_bielliptic_two_descent (C d₁ d₂ d₃ A₁ A₂ A₃ : ℤ)
    (h1 : C ^ 2 - d₁ ^ 2 = A₁ ^ 2) (h2 : C ^ 2 - d₂ ^ 2 = A₂ ^ 2) (h3 : C ^ 2 - d₃ ^ 2 = A₃ ^ 2)
    (h12 : d₁ ^ 2 ≠ d₂ ^ 2) (h13 : d₁ ^ 2 ≠ d₃ ^ 2) (h23 : d₂ ^ 2 ≠ d₃ ^ 2)
    (hC : C ≠ 0) (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0) :
    OnGenusTwoTripleSextic ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2)
      (C : ℚ) ((A₁ : ℚ) * A₂ * A₃) ∧
    OnMonicCubicInt (d₁ ^ 2) (d₂ ^ 2) (d₃ ^ 2)
      (halvingXInt (C ^ 2) A₁ A₂ A₃) (halvingWInt A₁ A₂ A₃) ∧
    cubicDiscFactor ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) ≠ 0 ∧
    cubicDiscFactor (-((d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2)) (-((d₁ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2))
      (-((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2)) ≠ 0 ∧
    cubicDup ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2)
      (halvingXInt (C ^ 2) A₁ A₂ A₃ : ℚ) (halvingWInt A₁ A₂ A₃ : ℚ) =
      piPlus (C : ℚ) ((A₁ : ℚ) * A₂ * A₃) ∧
    cubicDup (-((d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2)) (-((d₁ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2))
      (-((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2))
      (halvingX (piMinusX ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) (C : ℚ))
        ((d₂ : ℚ) * d₃ * A₁ / C) ((d₁ : ℚ) * d₃ * A₂ / C) ((d₁ : ℚ) * d₂ * A₃ / C))
      (halvingW ((d₂ : ℚ) * d₃ * A₁ / C) ((d₁ : ℚ) * d₃ * A₂ / C) ((d₁ : ℚ) * d₂ * A₃ / C)) =
      piMinus ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) (C : ℚ) ((A₁ : ℚ) * A₂ * A₃) := by
  have h1Q : (C : ℚ) ^ 2 - (d₁ : ℚ) ^ 2 = (A₁ : ℚ) ^ 2 := by exact_mod_cast h1
  have h2Q : (C : ℚ) ^ 2 - (d₂ : ℚ) ^ 2 = (A₂ : ℚ) ^ 2 := by exact_mod_cast h2
  have h3Q : (C : ℚ) ^ 2 - (d₃ : ℚ) ^ 2 = (A₃ : ℚ) ^ 2 := by exact_mod_cast h3
  have he12 : (d₁ : ℚ) ^ 2 ≠ (d₂ : ℚ) ^ 2 := by exact_mod_cast h12
  have he13 : (d₁ : ℚ) ^ 2 ≠ (d₃ : ℚ) ^ 2 := by exact_mod_cast h13
  have he23 : (d₂ : ℚ) ^ 2 ≠ (d₃ : ℚ) ^ 2 := by exact_mod_cast h23
  have hdiscPlus : cubicDiscFactor ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) ≠ 0 :=
    (cubicDiscFactor_ne_zero_iff _ _ _).mpr ⟨he12, he13, he23⟩
  have he_prod : (d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd1))
      (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd2))) (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd3))
  have hdiscMinus : cubicDiscFactor (-((d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2))
      (-((d₁ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2)) (-((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2)) ≠ 0 := by
    rw [dual_cubicDiscFactor_eq]
    exact mul_ne_zero (pow_ne_zero 2 he_prod) hdiscPlus
  have hsextic : OnGenusTwoTripleSextic ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2)
      (C : ℚ) ((A₁ : ℚ) * A₂ * A₃) := by
    unfold OnGenusTwoTripleSextic; rw [h1Q, h2Q, h3Q]; ring
  have hint := halvingInt_on_curve (d₁ ^ 2) (d₂ ^ 2) (d₃ ^ 2) (C ^ 2) A₁ A₂ A₃ h1 h2 h3
  have hplus := (halvingPoint_doubles_to_target ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2)
    ((C : ℚ) ^ 2) (A₁ : ℚ) (A₂ : ℚ) (A₃ : ℚ) hdiscPlus h1Q h2Q h3Q).2.2.2
  have hCQ : (C : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC
  have hm1 : piMinusX ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) (C : ℚ) -
      (-((d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2)) = ((d₂ : ℚ) * d₃ * A₁ / C) ^ 2 := by
    unfold piMinusX; field_simp [hCQ]; linear_combination ((d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2) * h1Q
  have hm2 : piMinusX ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) (C : ℚ) -
      (-((d₁ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2)) = ((d₁ : ℚ) * d₃ * A₂ / C) ^ 2 := by
    unfold piMinusX; field_simp [hCQ]; linear_combination ((d₁ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2) * h2Q
  have hm3 : piMinusX ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) (C : ℚ) -
      (-((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2)) = ((d₁ : ℚ) * d₂ * A₃ / C) ^ 2 := by
    unfold piMinusX; field_simp [hCQ]; linear_combination ((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2) * h3Q
  have hminus := (halvingPoint_doubles_to_target (-((d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2))
    (-((d₁ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2)) (-((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2))
    (piMinusX ((d₁ : ℚ) ^ 2) ((d₂ : ℚ) ^ 2) ((d₃ : ℚ) ^ 2) (C : ℚ))
    ((d₂ : ℚ) * d₃ * A₁ / C) ((d₁ : ℚ) * d₃ * A₂ / C) ((d₁ : ℚ) * d₂ * A₃ / C)
    hdiscMinus hm1 hm2 hm3).2.2.2
  refine ⟨hsextic, hint, hdiscPlus, hdiscMinus, ?_, ?_⟩
  · unfold halvingXInt halvingWInt piPlus; push_cast; exact hplus
  · rw [hminus]; unfold piMinus piMinusW
    exact Prod.ext rfl (by field_simp [hCQ]; ring)

/-! ### 3. Constructive Witnesses: `missingCenter1105` (6-of-9) and `bremnerSevenSquares` (7-of-9) -/

theorem missingCenter1105_bielliptic_triple_witness :
    cubicDiscFactor (264 ^ 2 : ℚ) (1104 ^ 2 : ℚ) (576 ^ 2 : ℚ) ≠ 0 ∧
    OnMonicCubicInt (264 ^ 2) (1104 ^ 2) (576 ^ 2) 2327616 2235340800 ∧
    cubicDup (264 ^ 2 : ℚ) (1104 ^ 2 : ℚ) (576 ^ 2 : ℚ) 2327616 2235340800 =
      ((missingCenter1105.a11 : ℚ) ^ 2, (1073 * 47 * 943 : ℚ)) := by
  unfold cubicDiscFactor OnMonicCubicInt cubicDup cubicDupW cubicDupX cubicTangentSlope
    missingCenter1105
  norm_num

theorem bremnerSevenSquares_cubic_two_descent_witness :
    cubicDiscFactor (138600 ^ 2 : ℚ) (97104 ^ 2 : ℚ) 0 ≠ 0 ∧
    OnMonicCubicInt (138600 ^ 2) (97104 ^ 2) 0
      (halvingXInt (180625 ^ 2) 115825 152303 180625)
      (halvingWInt 115825 152303 180625) ∧
    cubicDup (138600 ^ 2 : ℚ) (97104 ^ 2 : ℚ) 0
      (halvingXInt (180625 ^ 2) 115825 152303 180625 : ℚ)
      (halvingWInt 115825 152303 180625 : ℚ) =
      ((bremnerSevenSquares.a11 : ℚ) ^ 2, (115825 * 152303 * 180625 : ℚ)) := by
  unfold cubicDiscFactor OnMonicCubicInt cubicDup cubicDupW cubicDupX cubicTangentSlope
    halvingXInt halvingWInt bremnerSevenSquares
  norm_num

/-! ### 4. Simultaneous 4-Triple Coupled Bielliptic Tower for 8-of-9 and 9-of-9 Magic Squares -/

private theorem sq_ne_sq_of_natAbs_ne {x y : ℤ} (h : x.natAbs ≠ y.natAbs) : x ^ 2 ≠ y ^ 2 := by
  intro hsq
  have hfac : (x - y) * (x + y) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact h (congrArg Int.natAbs (by linarith))
  · have hneg : x = -y := by linarith
    exact h (by rw [hneg, Int.natAbs_neg])

/-- Simultaneous 4-triple coupled bielliptic `[2]`-lift theorem for EVERY 8-of-9 missing-center
magic square (`AllDistinct` + `AllPerimeterPositiveSquares`). -/
theorem perimeter_squares_four_bielliptic_triples (C u v : ℤ)
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∃ A₁ A₂ A₃ A₄ : ℤ,
      0 < C ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < A₄ ∧
      [(u : ℚ) ^ 2, (v : ℚ) ^ 2, ((u + v : ℤ) : ℚ) ^ 2, ((u - v : ℤ) : ℚ) ^ 2].Nodup ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₃ : ℚ) (halvingWInt A₁ A₂ A₃ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₃) ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₄ : ℚ) (halvingWInt A₁ A₂ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₄) ∧
      cubicDup ((u : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₃ A₄ : ℚ) (halvingWInt A₁ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₃ * A₄) ∧
      cubicDup ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₂ A₃ A₄ : ℚ) (halvingWInt A₂ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₂ : ℚ) * A₃ * A₄) := by
  rcases hperim with ⟨h00, h01, h02, h10, h12, h20, h21, h22⟩
  obtain ⟨s₁, hs₁, es₁⟩ := (isPosSquare_iff_exists_pos_root _).mp h00
  obtain ⟨r₁, hr₁, er₁⟩ := (isPosSquare_iff_exists_pos_root _).mp h22
  obtain ⟨s₂, hs₂, es₂⟩ := (isPosSquare_iff_exists_pos_root _).mp h02
  obtain ⟨r₂, hr₂, er₂⟩ := (isPosSquare_iff_exists_pos_root _).mp h20
  obtain ⟨s₃, hs₃, es₃⟩ := (isPosSquare_iff_exists_pos_root _).mp h21
  obtain ⟨r₃, hr₃, er₃⟩ := (isPosSquare_iff_exists_pos_root _).mp h01
  obtain ⟨s₄, hs₄, es₄⟩ := (isPosSquare_iff_exists_pos_root _).mp h12
  obtain ⟨r₄, hr₄, er₄⟩ := (isPosSquare_iff_exists_pos_root _).mp h10
  dsimp [lucasSquare] at es₁ er₁ es₂ er₂ es₃ er₃ es₄ er₄
  have hCpos : 0 < C := by nlinarith
  rcases lucas_four_steps_distinct C u v hdist with ⟨hnodup, hu0, hv0, huv0, humv0⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨h12a, h13a, h14a⟩, ⟨h23a, h24a⟩, h34a⟩
  have s12 := sq_ne_sq_of_natAbs_ne h12a; have s13 := sq_ne_sq_of_natAbs_ne h13a
  have s14 := sq_ne_sq_of_natAbs_ne h14a; have s23 := sq_ne_sq_of_natAbs_ne h23a
  have s24 := sq_ne_sq_of_natAbs_ne h24a; have s34 := sq_ne_sq_of_natAbs_ne h34a
  have eq1 : C ^ 2 - u ^ 2 = (r₁ * s₁) ^ 2 := by linear_combination (C - u) * er₁ + r₁ ^ 2 * es₁
  have eq2 : C ^ 2 - v ^ 2 = (r₂ * s₂) ^ 2 := by linear_combination (C - v) * er₂ + r₂ ^ 2 * es₂
  have eq3 : C ^ 2 - (u + v) ^ 2 = (r₃ * s₃) ^ 2 := by linear_combination (C - (u + v)) * er₃ + r₃ ^ 2 * es₃
  have eq4 : C ^ 2 - (u - v) ^ 2 = (r₄ * s₄) ^ 2 := by linear_combination (C - (u - v)) * er₄ + r₄ ^ 2 * es₄
  have t123 := (triple_center_lines_bielliptic_two_descent C u v (u + v)
    (r₁ * s₁) (r₂ * s₂) (r₃ * s₃) eq1 eq2 eq3 s12 s13 s23 (ne_of_gt hCpos) hu0 hv0 huv0).2.2.2.2.1
  have t124 := (triple_center_lines_bielliptic_two_descent C u v (u - v)
    (r₁ * s₁) (r₂ * s₂) (r₄ * s₄) eq1 eq2 eq4 s12 s14 s24 (ne_of_gt hCpos) hu0 hv0 humv0).2.2.2.2.1
  have t134 := (triple_center_lines_bielliptic_two_descent C u (u + v) (u - v)
    (r₁ * s₁) (r₃ * s₃) (r₄ * s₄) eq1 eq3 eq4 s13 s14 s34 (ne_of_gt hCpos) hu0 huv0 humv0).2.2.2.2.1
  have t234 := (triple_center_lines_bielliptic_two_descent C v (u + v) (u - v)
    (r₂ * s₂) (r₃ * s₃) (r₄ * s₄) eq2 eq3 eq4 s23 s24 s34 (ne_of_gt hCpos) hv0 huv0 humv0).2.2.2.2.1
  refine ⟨r₁ * s₁, r₂ * s₂, r₃ * s₃, r₄ * s₄, hCpos,
    mul_pos hr₁ hs₁, mul_pos hr₂ hs₂, mul_pos hr₃ hs₃, mul_pos hr₄ hs₄, ?_,
    t123, t124, t134, t234⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨by exact_mod_cast s12, by exact_mod_cast s13, by exact_mod_cast s14⟩,
    ⟨by exact_mod_cast s23, by exact_mod_cast s24⟩, by exact_mod_cast s34⟩

/-- Full 9-of-9 specialization: every `IsMagicSquareOfSquares (lucasSquare C u v)` induces the
coupled 4-triple bielliptic `[2]`-lift system with shared abscissa `C^2 = c^4`. -/
theorem magicSquare_four_bielliptic_triples (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∃ A₁ A₂ A₃ A₄ : ℤ,
      0 < C ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < A₄ ∧
      [(u : ℚ) ^ 2, (v : ℚ) ^ 2, ((u + v : ℤ) : ℚ) ^ 2, ((u - v : ℤ) : ℚ) ^ 2].Nodup ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₃ : ℚ) (halvingWInt A₁ A₂ A₃ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₃) ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₄ : ℚ) (halvingWInt A₁ A₂ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₄) ∧
      cubicDup ((u : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₃ A₄ : ℚ) (halvingWInt A₁ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₃ * A₄) ∧
      cubicDup ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₂ A₃ A₄ : ℚ) (halvingWInt A₂ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₂ : ℚ) * A₃ * A₄) := by
  have hperim := (allPositiveSquares_iff_center_and_perimeter _).mp hmag.2.2
  exact perimeter_squares_four_bielliptic_triples C u v hmag.2.1 hperim.2

end MagicSquared.Elliptic.BiellipticTripleQuotients
