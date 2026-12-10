import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Elliptic.CrossRatioInvariants
import MagicSquared.Elliptic.OneAndTwoNotCongruent
import MagicSquared.Geometry.MissingCenterEightSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pairwise Genus-1 Quartic Quotients, Split 2-Torsion Cubics, and Infinite Step-Ratio Exclusions

For any two antipodal square pairs `C - d₁ = x₁²`, `C + d₁ = z₁²` and `C - d₂ = x₂²`,
`C + d₂ = z₂²` sharing center `C` (`C` need **not** be a square), `W = x₁ z₁ x₂ z₂` lies on
`Q_{d₁, d₂} : W² = (C² - d₁²)(C² - d₂²)`. We formalize:
1. Denominator-free map & two-sided `ℚ`-birational equivalence onto the split 2-torsion cubic
   `E_{d₁, d₂} : Y² = X (X + (d₁ - d₂)²)(X + (d₁ + d₂)²)` with positive discriminant across all 6 pairs.
2. Simultaneous trivial complete 2-descent (`X + (d₁ ∓ d₂)² = s₁,₂²`, `(2C)² X = (s₁ s₂)² > 0`) across
   all 6 pairwise curves of every 8-of-9 missing-center and 9-of-9 magic square of squares.
3. Elementary Fermat descent on `a² + b² = c² ∧ a² + 4 b² = d²`, proving `d₁² ≠ 9 d₂²` (`d₂ ≠ 0`),
   Euler's 4-squares-in-AP theorem (`no_four_squares_in_ap`), and unconditional exclusion of all 20
   projective step-ratio rays `dᵢ² = 9 dⱼ²` (including `[u : v] = [3 : 1]`, `[3 : 2]`, `[4 : 1]`, `[4 : 3]`).
-/

namespace MagicSquared.Elliptic.PairwiseQuarticQuotients

open MagicSquared.Elliptic.CrossRatioInvariants
open MagicSquared.Elliptic.OneAndTwoNotCongruent
open MagicSquared.Geometry.MissingCenterEightSquares

/-! ## 1. Pairwise Quartic & Split Weierstrass Cubics, Discriminants, and Birational Equivalence -/

/-- Pairwise genus-1 quartic quotient curve `Q_{d₁, d₂} : W ^ 2 = (C ^ 2 - d₁ ^ 2) * (C ^ 2 - d₂ ^ 2)`. -/
def OnPairwiseQuartic {R : Type*} [CommRing R] (d₁ d₂ C W : R) : Prop :=
  W ^ 2 = (C ^ 2 - d₁ ^ 2) * (C ^ 2 - d₂ ^ 2)

/-- Split 2-torsion Weierstrass cubic `E_{d₁, d₂} : Y ^ 2 = X * (X + (d₁ - d₂) ^ 2) * (X + (d₁ + d₂) ^ 2)`. -/
def OnSplitWeierstrass {R : Type*} [CommRing R] (d₁ d₂ X Y : R) : Prop :=
  Y ^ 2 = X * (X + (d₁ - d₂) ^ 2) * (X + (d₁ + d₂) ^ 2)

/-- Common discriminant `16 * d₁ ^ 2 * d₂ ^ 2 * (d₁ ^ 2 - d₂ ^ 2) ^ 4` of `Q_{d₁, d₂}` and `E_{d₁, d₂}`. -/
def pairwiseDiscriminant {R : Type*} [CommRing R] (d₁ d₂ : R) : R :=
  16 * d₁ ^ 2 * d₂ ^ 2 * (d₁ ^ 2 - d₂ ^ 2) ^ 4

/-- Both the quartic root-difference square of `[d₁, -d₁, d₂, -d₂]` and the Weierstrass 2-torsion
discriminant of `[0, -(d₁ - d₂) ^ 2, -(d₁ + d₂) ^ 2]` equal `pairwiseDiscriminant`. -/
theorem quartic_and_weierstrass_discriminant_eq {R : Type*} [CommRing R] (d₁ d₂ : R) :
    ((d₁ - -d₁) * (d₁ - d₂) * (d₁ - -d₂) * (-d₁ - d₂) * (-d₁ - -d₂) * (d₂ - -d₂)) ^ 2 =
      pairwiseDiscriminant d₁ d₂ ∧
    ((0 - -(d₁ - d₂) ^ 2) * (0 - -(d₁ + d₂) ^ 2) * (-(d₁ - d₂) ^ 2 - -(d₁ + d₂) ^ 2)) ^ 2 =
      pairwiseDiscriminant d₁ d₂ :=
  ⟨by dsimp [pairwiseDiscriminant]; ring, by dsimp [pairwiseDiscriminant]; ring⟩

/-- Strict positivity of `pairwiseDiscriminant` whenever `0 < d₁ ^ 2`, `0 < d₂ ^ 2`, `d₁ ^ 2 ≠ d₂ ^ 2`. -/
theorem pairwiseDiscriminant_pos {d₁ d₂ : ℤ} (h1 : 0 < d₁ ^ 2) (h2 : 0 < d₂ ^ 2)
    (hne : d₁ ^ 2 ≠ d₂ ^ 2) : 0 < pairwiseDiscriminant d₁ d₂ := by
  have hsq2 : 0 < (d₁ ^ 2 - d₂ ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsq4 : 0 < (d₁ ^ 2 - d₂ ^ 2) ^ 4 := by
    rw [show (d₁ ^ 2 - d₂ ^ 2) ^ 4 = ((d₁ ^ 2 - d₂ ^ 2) ^ 2) ^ 2 by ring]
    exact sq_pos_of_ne_zero (ne_of_gt hsq2)
  exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) hsq4

/-- Under `AllDistinct (lucasSquare C u v)`, all 6 Lucas step pairs have `0 < pairwiseDiscriminant`. -/
theorem six_lucas_pairs_discriminant_pos {C u v : ℤ} (hd : AllDistinct (lucasSquare C u v)) :
    ∀ p ∈ [(u, v), (u, u + v), (u, u - v), (v, u + v), (v, u - v), (u + v, u - v)],
      0 < pairwiseDiscriminant p.1 p.2 := by
  obtain ⟨hnodup, hu2, hv2, huv2, hsub2⟩ := sq_steps_nodup_and_pos_of_allDistinct hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairwiseDiscriminant_pos hu2 hv2 h12
  · exact pairwiseDiscriminant_pos hu2 huv2 h13
  · exact pairwiseDiscriminant_pos hu2 hsub2 h14
  · exact pairwiseDiscriminant_pos hv2 huv2 h23
  · exact pairwiseDiscriminant_pos hv2 hsub2 h24
  · exact pairwiseDiscriminant_pos huv2 hsub2 h34

/-- Denominator-free Weierstrass abscissa `X = 2 * C ^ 2 - 2 * W - d₁ ^ 2 - d₂ ^ 2`. -/
def quarticToWeierstrassX {R : Type*} [CommRing R] (d₁ d₂ C W : R) : R :=
  2 * C ^ 2 - 2 * W - d₁ ^ 2 - d₂ ^ 2

/-- Denominator-free Weierstrass ordinate `Y = 2 * C * X`. -/
def quarticToWeierstrassY {R : Type*} [CommRing R] (d₁ d₂ C W : R) : R :=
  2 * C * quarticToWeierstrassX d₁ d₂ C W

/-- Over any commutative ring, `(quarticToWeierstrassX, quarticToWeierstrassY)` maps `Q_{d₁, d₂}` into `E_{d₁, d₂}`. -/
theorem quarticToWeierstrass_on_curve {R : Type*} [CommRing R] {d₁ d₂ C W : R}
    (hq : OnPairwiseQuartic d₁ d₂ C W) :
    OnSplitWeierstrass d₁ d₂ (quarticToWeierstrassX d₁ d₂ C W)
      (quarticToWeierstrassY d₁ d₂ C W) := by
  unfold OnSplitWeierstrass quarticToWeierstrassY quarticToWeierstrassX
  have hid : (2 * C * (2 * C ^ 2 - 2 * W - d₁ ^ 2 - d₂ ^ 2)) ^ 2 -
      (2 * C ^ 2 - 2 * W - d₁ ^ 2 - d₂ ^ 2) * (2 * C ^ 2 - 2 * W - d₁ ^ 2 - d₂ ^ 2 + (d₁ - d₂) ^ 2) *
        (2 * C ^ 2 - 2 * W - d₁ ^ 2 - d₂ ^ 2 + (d₁ + d₂) ^ 2) =
      4 * (-2 * C ^ 2 + 2 * W + d₁ ^ 2 + d₂ ^ 2) * (W ^ 2 - (C ^ 2 - d₁ ^ 2) * (C ^ 2 - d₂ ^ 2)) := by ring
  rw [sub_eq_zero.mpr hq, mul_zero] at hid
  exact sub_eq_zero.mp hid

/-- Inverse rational center coordinate `C = Y / (2 * X)` (`X ≠ 0`). -/
def weierstrassToQuarticC (X Y : ℚ) : ℚ := Y / (2 * X)

/-- Inverse rational quartic ordinate `W = (Y / (2 * X)) ^ 2 - (X + d₁ ^ 2 + d₂ ^ 2) / 2`. -/
def weierstrassToQuarticW (d₁ d₂ X Y : ℚ) : ℚ :=
  (Y / (2 * X)) ^ 2 - (X + d₁ ^ 2 + d₂ ^ 2) / 2

/-- Exact two-sided birational equivalence over `ℚ` away from `X = 0`. -/
theorem quartic_weierstrass_birational (d₁ d₂ : ℚ) :
    (∀ X Y : ℚ, OnSplitWeierstrass d₁ d₂ X Y → X ≠ 0 →
      OnPairwiseQuartic d₁ d₂ (weierstrassToQuarticC X Y) (weierstrassToQuarticW d₁ d₂ X Y)) ∧
    (∀ C W : ℚ, quarticToWeierstrassX d₁ d₂ C W ≠ 0 →
      weierstrassToQuarticC (quarticToWeierstrassX d₁ d₂ C W) (quarticToWeierstrassY d₁ d₂ C W) = C ∧
        weierstrassToQuarticW d₁ d₂ (quarticToWeierstrassX d₁ d₂ C W) (quarticToWeierstrassY d₁ d₂ C W) = W) ∧
    (∀ X Y : ℚ, X ≠ 0 →
      quarticToWeierstrassX d₁ d₂ (weierstrassToQuarticC X Y) (weierstrassToQuarticW d₁ d₂ X Y) = X ∧
        quarticToWeierstrassY d₁ d₂ (weierstrassToQuarticC X Y) (weierstrassToQuarticW d₁ d₂ X Y) = Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y he hX
    unfold OnPairwiseQuartic weierstrassToQuarticC weierstrassToQuarticW
    unfold OnSplitWeierstrass at he
    have hY2 : (Y / (2 * X)) ^ 2 = (X + (d₁ - d₂) ^ 2) * (X + (d₁ + d₂) ^ 2) / (4 * X) := by
      calc (Y / (2 * X)) ^ 2 = Y ^ 2 / (4 * X ^ 2) := by ring
        _ = (X * (X + (d₁ - d₂) ^ 2) * (X + (d₁ + d₂) ^ 2)) / (4 * X ^ 2) := by rw [he]
        _ = (X + (d₁ - d₂) ^ 2) * (X + (d₁ + d₂) ^ 2) / (4 * X) := by field_simp [hX]; ring
    rw [hY2]; field_simp [hX]; ring
  · intro C W hX
    unfold weierstrassToQuarticC weierstrassToQuarticW quarticToWeierstrassY
    have h2X : (2 : ℚ) * quarticToWeierstrassX d₁ d₂ C W ≠ 0 := mul_ne_zero two_ne_zero hX
    refine ⟨by field_simp [h2X]; ring, ?_⟩
    unfold quarticToWeierstrassX at h2X ⊢; field_simp [h2X]; ring
  · intro X Y hX
    unfold quarticToWeierstrassY quarticToWeierstrassX weierstrassToQuarticC weierstrassToQuarticW
    have h2X : (2 : ℚ) * X ≠ 0 := mul_ne_zero two_ne_zero hX
    constructor <;> (field_simp [h2X]; ring)

/-! ## 2. Simultaneous Trivial Complete 2-Descent Across Antipodal Square Pairs -/

/-- Any two antipodal square pairs sharing center `C` yield an integral point on `E_{d₁, d₂}` with
trivial complete 2-descent (`X + (d₁ - d₂)² = s₁²`, `X + (d₁ + d₂)² = s₂²`, `(2C)² X = (s₁ s₂)²`). -/
theorem two_ap_pairs_twoDescent_identities {C d₁ d₂ x₁ z₁ x₂ z₂ : ℤ}
    (hx₁ : C - d₁ = x₁ ^ 2) (hz₁ : C + d₁ = z₁ ^ 2)
    (hx₂ : C - d₂ = x₂ ^ 2) (hz₂ : C + d₂ = z₂ ^ 2) :
    let W := x₁ * z₁ * x₂ * z₂
    let X := quarticToWeierstrassX d₁ d₂ C W
    let Y := quarticToWeierstrassY d₁ d₂ C W
    OnPairwiseQuartic d₁ d₂ C W ∧ OnSplitWeierstrass d₁ d₂ X Y ∧
      X + (d₁ - d₂) ^ 2 = (x₁ * z₂ - z₁ * x₂) ^ 2 ∧
      X + (d₁ + d₂) ^ 2 = (x₁ * x₂ - z₁ * z₂) ^ 2 ∧
      (2 * C) ^ 2 * X = ((x₁ * z₂ - z₁ * x₂) * (x₁ * x₂ - z₁ * z₂)) ^ 2 ∧
      (x₁ * z₂ - z₁ * x₂) * (x₁ * z₂ + z₁ * x₂) = 2 * C * (d₂ - d₁) ∧
      (x₁ * x₂ - z₁ * z₂) * (x₁ * x₂ + z₁ * z₂) = -2 * C * (d₁ + d₂) := by
  have hq : OnPairwiseQuartic d₁ d₂ C (x₁ * z₁ * x₂ * z₂) := by
    unfold OnPairwiseQuartic
    calc (x₁ * z₁ * x₂ * z₂) ^ 2 = (x₁ ^ 2 * z₁ ^ 2) * (x₂ ^ 2 * z₂ ^ 2) := by ring
      _ = ((C - d₁) * (C + d₁)) * ((C - d₂) * (C + d₂)) := by rw [← hx₁, ← hz₁, ← hx₂, ← hz₂]
      _ = (C ^ 2 - d₁ ^ 2) * (C ^ 2 - d₂ ^ 2) := by ring
  have h4C : (2 * C) * (2 * C) = (x₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + z₂ ^ 2) :=
    congrArg₂ (· * ·) (by linarith) (by linarith)
  have h2d₁ : 2 * d₁ = z₁ ^ 2 - x₁ ^ 2 := by linarith
  have h2d₂ : 2 * d₂ = z₂ ^ 2 - x₂ ^ 2 := by linarith
  have hs₁ : quarticToWeierstrassX d₁ d₂ C (x₁ * z₁ * x₂ * z₂) + (d₁ - d₂) ^ 2 =
      (x₁ * z₂ - z₁ * x₂) ^ 2 := by
    unfold quarticToWeierstrassX
    have h4 : 4 * (2 * C ^ 2 - 2 * (x₁ * z₁ * x₂ * z₂) - d₁ ^ 2 - d₂ ^ 2 + (d₁ - d₂) ^ 2) =
        4 * (x₁ * z₂ - z₁ * x₂) ^ 2 := by
      calc 4 * (2 * C ^ 2 - 2 * (x₁ * z₁ * x₂ * z₂) - d₁ ^ 2 - d₂ ^ 2 + (d₁ - d₂) ^ 2)
          = 2 * ((2 * C) * (2 * C)) - 8 * (x₁ * z₁ * x₂ * z₂) - (2 * d₁) ^ 2 - (2 * d₂) ^ 2 +
              (2 * d₁ - 2 * d₂) ^ 2 := by ring
        _ = 2 * ((x₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + z₂ ^ 2)) - 8 * (x₁ * z₁ * x₂ * z₂) -
              (z₁ ^ 2 - x₁ ^ 2) ^ 2 - (z₂ ^ 2 - x₂ ^ 2) ^ 2 +
              ((z₁ ^ 2 - x₁ ^ 2) - (z₂ ^ 2 - x₂ ^ 2)) ^ 2 := by rw [h4C, h2d₁, h2d₂]
        _ = 4 * (x₁ * z₂ - z₁ * x₂) ^ 2 := by ring
    linarith
  have hs₂ : quarticToWeierstrassX d₁ d₂ C (x₁ * z₁ * x₂ * z₂) + (d₁ + d₂) ^ 2 =
      (x₁ * x₂ - z₁ * z₂) ^ 2 := by
    unfold quarticToWeierstrassX
    have h4 : 4 * (2 * C ^ 2 - 2 * (x₁ * z₁ * x₂ * z₂) - d₁ ^ 2 - d₂ ^ 2 + (d₁ + d₂) ^ 2) =
        4 * (x₁ * x₂ - z₁ * z₂) ^ 2 := by
      calc 4 * (2 * C ^ 2 - 2 * (x₁ * z₁ * x₂ * z₂) - d₁ ^ 2 - d₂ ^ 2 + (d₁ + d₂) ^ 2)
          = 2 * ((2 * C) * (2 * C)) - 8 * (x₁ * z₁ * x₂ * z₂) - (2 * d₁) ^ 2 - (2 * d₂) ^ 2 +
              (2 * d₁ + 2 * d₂) ^ 2 := by ring
        _ = 2 * ((x₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + z₂ ^ 2)) - 8 * (x₁ * z₁ * x₂ * z₂) -
              (z₁ ^ 2 - x₁ ^ 2) ^ 2 - (z₂ ^ 2 - x₂ ^ 2) ^ 2 +
              ((z₁ ^ 2 - x₁ ^ 2) + (z₂ ^ 2 - x₂ ^ 2)) ^ 2 := by rw [h4C, h2d₁, h2d₂]
        _ = 4 * (x₁ * x₂ - z₁ * z₂) ^ 2 := by ring
    linarith
  have hp₁ : (x₁ * z₂ - z₁ * x₂) * (x₁ * z₂ + z₁ * x₂) = 2 * C * (d₂ - d₁) := by
    calc (x₁ * z₂ - z₁ * x₂) * (x₁ * z₂ + z₁ * x₂) = x₁ ^ 2 * z₂ ^ 2 - z₁ ^ 2 * x₂ ^ 2 := by ring
      _ = (C - d₁) * (C + d₂) - (C + d₁) * (C - d₂) := by rw [← hx₁, ← hz₁, ← hx₂, ← hz₂]
      _ = 2 * C * (d₂ - d₁) := by ring
  have hp₂ : (x₁ * x₂ - z₁ * z₂) * (x₁ * x₂ + z₁ * z₂) = -2 * C * (d₁ + d₂) := by
    calc (x₁ * x₂ - z₁ * z₂) * (x₁ * x₂ + z₁ * z₂) = x₁ ^ 2 * x₂ ^ 2 - z₁ ^ 2 * z₂ ^ 2 := by ring
      _ = (C - d₁) * (C - d₂) - (C + d₁) * (C + d₂) := by rw [← hx₁, ← hz₁, ← hx₂, ← hz₂]
      _ = -2 * C * (d₁ + d₂) := by ring
  have h2CX : (2 * C) ^ 2 * quarticToWeierstrassX d₁ d₂ C (x₁ * z₁ * x₂ * z₂) =
      ((x₁ * z₂ - z₁ * x₂) * (x₁ * x₂ - z₁ * z₂)) ^ 2 := by
    unfold quarticToWeierstrassX
    have hAB : x₁ ^ 2 + z₁ ^ 2 - (x₂ ^ 2 + z₂ ^ 2) = 0 := by linarith
    have h4 : 4 * ((2 * C) ^ 2 * (2 * C ^ 2 - 2 * (x₁ * z₁ * x₂ * z₂) - d₁ ^ 2 - d₂ ^ 2) -
        ((x₁ * z₂ - z₁ * x₂) * (x₁ * x₂ - z₁ * z₂)) ^ 2) = 0 := by
      calc 4 * ((2 * C) ^ 2 * (2 * C ^ 2 - 2 * (x₁ * z₁ * x₂ * z₂) - d₁ ^ 2 - d₂ ^ 2) -
            ((x₁ * z₂ - z₁ * x₂) * (x₁ * x₂ - z₁ * z₂)) ^ 2)
          = ((2 * C) * (2 * C)) * (2 * ((2 * C) * (2 * C)) - 8 * (x₁ * z₁ * x₂ * z₂) -
              (2 * d₁) ^ 2 - (2 * d₂) ^ 2) - 4 * ((x₁ * z₂ - z₁ * x₂) * (x₁ * x₂ - z₁ * z₂)) ^ 2 := by ring
        _ = ((x₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + z₂ ^ 2)) *
              (2 * ((x₁ ^ 2 + z₁ ^ 2) * (x₂ ^ 2 + z₂ ^ 2)) - 8 * (x₁ * z₁ * x₂ * z₂) -
                (z₁ ^ 2 - x₁ ^ 2) ^ 2 - (z₂ ^ 2 - x₂ ^ 2) ^ 2) -
              4 * ((x₁ * z₂ - z₁ * x₂) * (x₁ * x₂ - z₁ * z₂)) ^ 2 := by rw [h4C, h2d₁, h2d₂]
        _ = (x₁ ^ 2 + z₁ ^ 2 - (x₂ ^ 2 + z₂ ^ 2)) *
              (-x₁ ^ 4 * x₂ ^ 2 - x₁ ^ 4 * z₂ ^ 2 + x₁ ^ 2 * x₂ ^ 4 + 2 * x₁ ^ 2 * x₂ ^ 2 * z₁ ^ 2 -
                2 * x₁ ^ 2 * x₂ ^ 2 * z₂ ^ 2 + 2 * x₁ ^ 2 * z₁ ^ 2 * z₂ ^ 2 + x₁ ^ 2 * z₂ ^ 4 +
                x₂ ^ 4 * z₁ ^ 2 - x₂ ^ 2 * z₁ ^ 4 - 2 * x₂ ^ 2 * z₁ ^ 2 * z₂ ^ 2 -
                z₁ ^ 4 * z₂ ^ 2 + z₁ ^ 2 * z₂ ^ 4) := by ring
        _ = 0 := by rw [hAB, zero_mul]
    linarith
  exact ⟨hq, quarticToWeierstrass_on_curve hq, hs₁, hs₂, h2CX, hp₁, hp₂⟩

/-- Simultaneous 6-curve positive integral points with trivial complete 2-descent for every
distinct 8-of-9 missing-center magic square (and hence every 9-of-9 magic square of squares). -/
theorem allPerimeterPositiveSquares_six_pairwise_twoDescent {C u v : ℤ}
    (hd : AllDistinct (lucasSquare C u v))
    (hp : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∀ pair ∈ [(u, v), (u, u + v), (u, u - v), (v, u + v), (v, u - v), (u + v, u - v)],
      ∃ W X Y s₁ s₂ : ℤ,
        OnPairwiseQuartic pair.1 pair.2 C W ∧ OnSplitWeierstrass pair.1 pair.2 X Y ∧
          0 < X ∧ 0 < Y ∧ X + (pair.1 - pair.2) ^ 2 = s₁ ^ 2 ∧
          X + (pair.1 + pair.2) ^ 2 = s₂ ^ 2 ∧ (2 * C) ^ 2 * X = (s₁ * s₂) ^ 2 := by
  have hC : 0 < C := center_pos_of_allPerimeterPositiveSquares_lucas hp
  obtain ⟨hnodup, _, _, _, _⟩ := sq_steps_nodup_and_pos_of_allDistinct hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  rcases hp with ⟨⟨_, x_u, hx_u⟩, ⟨_, z_uv, hz_uv⟩, ⟨_, x_v, hx_v⟩, ⟨_, z_umv, hz_umv⟩,
    ⟨_, x_umv, hx_umv⟩, ⟨_, z_v, hz_v⟩, ⟨_, x_uv, hx_uv⟩, ⟨_, z_u, hz_u⟩⟩
  have eu1 : C - u = x_u ^ 2 := hx_u
  have eu2 : C + u = z_u ^ 2 := hz_u
  have ev1 : C - v = x_v ^ 2 := hx_v
  have ev2 : C + v = z_v ^ 2 := hz_v
  have euv1 : C - (u + v) = x_uv ^ 2 := by dsimp [lucasSquare] at hx_uv; linarith
  have euv2 : C + (u + v) = z_uv ^ 2 := by dsimp [lucasSquare] at hz_uv; linarith
  have eumv1 : C - (u - v) = x_umv ^ 2 := by dsimp [lucasSquare] at hx_umv; linarith
  have eumv2 : C + (u - v) = z_umv ^ 2 := by dsimp [lucasSquare] at hz_umv; linarith
  have build_pair : ∀ {d₁ d₂ x₁ z₁ x₂ z₂ : ℤ}, d₁ ^ 2 ≠ d₂ ^ 2 →
      C - d₁ = x₁ ^ 2 → C + d₁ = z₁ ^ 2 → C - d₂ = x₂ ^ 2 → C + d₂ = z₂ ^ 2 →
      ∃ W X Y s₁ s₂ : ℤ, OnPairwiseQuartic d₁ d₂ C W ∧ OnSplitWeierstrass d₁ d₂ X Y ∧
        0 < X ∧ 0 < Y ∧ X + (d₁ - d₂) ^ 2 = s₁ ^ 2 ∧ X + (d₁ + d₂) ^ 2 = s₂ ^ 2 ∧
        (2 * C) ^ 2 * X = (s₁ * s₂) ^ 2 := by
    intro d₁ d₂ x₁ z₁ x₂ z₂ hne e1m e1p e2m e2p
    obtain ⟨hq, he, hs₁, hs₂, h2CX, hp₁, hp₂⟩ := two_ap_pairs_twoDescent_identities e1m e1p e2m e2p
    have hs₁_ne : x₁ * z₂ - z₁ * x₂ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hp₁
      exact mul_ne_zero (by omega) (fun h => hne (by rw [show d₁ = d₂ by omega])) hp₁.symm
    have hs₂_ne : x₁ * x₂ - z₁ * z₂ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hp₂
      exact mul_ne_zero (by omega) (fun h => hne (by rw [show d₁ = -d₂ by omega]; ring)) hp₂.symm
    have hprod_pos : 0 < ((x₁ * z₂ - z₁ * x₂) * (x₁ * x₂ - z₁ * z₂)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hs₁_ne hs₂_ne)
    have hX_pos : 0 < quarticToWeierstrassX d₁ d₂ C (x₁ * z₁ * x₂ * z₂) := by
      by_contra hle; push_neg at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (2 * C)) hle]
    exact ⟨_, _, _, _, _, hq, he, hX_pos, mul_pos (by omega) hX_pos, hs₁, hs₂, h2CX⟩
  intro pair hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact build_pair h12 eu1 eu2 ev1 ev2
  · exact build_pair h13 eu1 eu2 euv1 euv2
  · exact build_pair h14 eu1 eu2 eumv1 eumv2
  · exact build_pair h23 ev1 ev2 euv1 euv2
  · exact build_pair h24 ev1 ev2 eumv1 eumv2
  · exact build_pair h34 euv1 euv2 eumv1 eumv2

/-! ## 3. Rank-0 `Q_{3d, d}` Descent, Euler's 4-Squares-in-AP, and 20 Step-Ratio Exclusions -/

private theorem pos_of_mul_left_nat {a b m : ℕ} (hm : 0 < m) (h : m = a * b) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at h; omega
  · exact ha

private theorem pos_of_mul_right_nat {a b m : ℕ} (hm : 0 < m) (h : m = a * b) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at h; omega
  · exact hb

private theorem lt_of_sq_lt_sq_nat {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge; have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2; omega

private theorem mul_eq_mul_param_nat {m n r s : ℕ} (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    (heq : m * n = r * s) (hcop : Nat.Coprime m n) :
    ∃ a b d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧
      Nat.Coprime d e ∧ Nat.Coprime a b ∧ m = d * a ∧ r = e * a ∧ s = d * b ∧ n = e * b := by
  obtain ⟨a, d, e, ha_pos, hcop_de, hm_da, hr_ea⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left r hm)
  have hd_pos : 0 < d := pos_of_mul_left_nat hm hm_da
  have he_pos : 0 < e := pos_of_mul_left_nat hr hr_ea
  have hdn_es : d * n = e * s := Nat.eq_of_mul_eq_mul_left ha_pos
    (calc a * (d * n) = m * n := by rw [hm_da]; ring
      _ = r * s := heq
      _ = a * (e * s) := by rw [hr_ea]; ring)
  obtain ⟨b, hs_db⟩ : d ∣ s := hcop_de.dvd_of_dvd_mul_left ⟨n, hdn_es.symm⟩
  have hb_pos : 0 < b := pos_of_mul_right_nat hs hs_db
  have hn_eb : n = e * b := Nat.eq_of_mul_eq_mul_left hd_pos
    (calc d * n = e * s := hdn_es
      _ = d * (e * b) := by rw [hs_db]; ring)
  exact ⟨a, b, d, e, ha_pos, hb_pos, hd_pos, he_pos, hcop_de,
    Nat.Coprime.of_dvd ⟨d, by rw [hm_da, mul_comm]⟩ ⟨e, by rw [hn_eb, mul_comm]⟩ hcop,
    hm_da, hr_ea, hs_db, hn_eb⟩

private theorem prim_pyth_odd_leg {p₁ q c : ℕ} (hp₁ : 0 < p₁) (hq_odd : q % 2 = 1)
    (hcop : Nat.Coprime (2 * p₁) q) (hpyth : (2 * p₁) ^ 2 + q ^ 2 = c ^ 2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      u ^ 2 + v ^ 2 = c ∧ v ^ 2 + q = u ^ 2 ∧ u * v = p₁ := by
  have hc_odd : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · exfalso
      have h2p : (2 * p₁) ^ 2 % 2 = 0 := by rw [mul_pow]; omega
      have hq2 : q ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hq_odd]
      have hc2 : c ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hc0]
      omega
    · exact hc1
  have hqc_lt : q < c := lt_of_sq_lt_sq_nat (by have := Nat.pow_pos hp₁ (n := 2); nlinarith)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, 2 * u₀ = c + q := ⟨(c + q) / 2, by omega⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, 2 * v₀ = c - q := ⟨(c - q) / 2, by omega⟩
  have hu₀_pos : 0 < u₀ := by omega
  have hv₀_pos : 0 < v₀ := by omega
  have huv_prod : u₀ * v₀ = p₁ ^ 2 := by
    have hdiff : q ^ 2 + 4 * (u₀ * v₀) = c ^ 2 := by
      rw [← (show u₀ + v₀ = c by omega), ← (show v₀ + q = u₀ by omega)]; ring
    have h4 : 4 * (u₀ * v₀) = 4 * p₁ ^ 2 := by linarith [show (2 * p₁) ^ 2 = 4 * p₁ ^ 2 by ring]
    omega
  have hcop_uv : Nat.Coprime u₀ v₀ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdu : Nat.gcd u₀ v₀ ∣ u₀ := Nat.gcd_dvd_left u₀ v₀
    have hdv : Nat.gcd u₀ v₀ ∣ v₀ := Nat.gcd_dvd_right u₀ v₀
    have hdq : Nat.gcd u₀ v₀ ∣ q := (show u₀ - v₀ = q by omega) ▸ Nat.dvd_sub' hdu hdv
    have hdp₁ : Nat.gcd u₀ v₀ ∣ p₁ := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← huv_prod, sq]; exact mul_dvd_mul hdu hdv
    exact Nat.eq_one_of_dvd_coprimes hcop.symm hdq (dvd_mul_of_dvd_right hdp₁ 2)
  obtain ⟨u, v, hu_sq, hv_sq⟩ := nat_sq_of_coprime hcop_uv huv_prod
  have hu_pos : 0 < u := pos_of_mul_left_nat hu₀_pos (by rw [hu_sq, sq])
  have hv_pos : 0 < v := pos_of_mul_left_nat hv₀_pos (by rw [hv_sq, sq])
  have hcop' : Nat.Coprime u v := by
    have h2 : Nat.Coprime (u ^ 2) (v ^ 2) := by rwa [← hu_sq, ← hv_sq]
    exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) u _).mp
      ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ v).mp h2)
  have hp₁_eq : u * v = p₁ := Nat.pow_left_injective two_ne_zero
    (calc (u * v) ^ 2 = u₀ * v₀ := by rw [hu_sq, hv_sq]; ring
      _ = p₁ ^ 2 := huv_prod)
  exact ⟨u, v, hu_pos, hv_pos, hcop', by rw [← hu_sq, ← hv_sq]; omega,
    by rw [← hu_sq, ← hv_sq]; omega, hp₁_eq⟩

private theorem split_rel_descent {e h f g : ℕ} (he : 0 < e) (hh : 0 < h) (hf : 0 < f) (hg : 0 < g)
    (hcop_eh : Nat.Coprime e h) (hcop_fg : Nat.Coprime f g) (hg_odd : g % 2 = 1)
    (hh_odd : h % 2 = 1) (hrel : e ^ 2 * (4 * f ^ 2) + h ^ 2 * f ^ 2 = e ^ 2 * g ^ 2 + h ^ 2 * g ^ 2) :
    ∃ a' b' c' d' : ℕ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧ 0 < d' ∧ Nat.Coprime a' b' ∧
      a' ^ 2 + b' ^ 2 = c' ^ 2 ∧ a' ^ 2 + 4 * b' ^ 2 = d' ^ 2 ∧ c' ≤ f := by
  have hf2_le_g2 : f ^ 2 ≤ g ^ 2 := by
    by_contra hlt; push_neg at hlt
    nlinarith [Nat.pow_pos he (n := 2), Nat.pow_pos hh (n := 2)]
  have hg2_le_4f2 : g ^ 2 ≤ 4 * f ^ 2 := by
    by_contra hlt; push_neg at hlt
    nlinarith [Nat.pow_pos he (n := 2), Nat.pow_pos hh (n := 2)]
  have heq : e ^ 2 * (4 * f ^ 2 - g ^ 2) = h ^ 2 * (g ^ 2 - f ^ 2) := by
    zify [hf2_le_g2, hg2_le_4f2] at hrel ⊢; linarith
  obtain ⟨t, ht1⟩ : h ^ 2 ∣ 4 * f ^ 2 - g ^ 2 :=
    (hcop_eh.symm.pow 2 2).dvd_of_dvd_mul_left ⟨g ^ 2 - f ^ 2, heq⟩
  have ht2 : g ^ 2 - f ^ 2 = e ^ 2 * t := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hh (n := 2))
    (calc h ^ 2 * (g ^ 2 - f ^ 2) = e ^ 2 * (h ^ 2 * t) := by rw [← heq, ht1]
      _ = h ^ 2 * (e ^ 2 * t) := by ring)
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exfalso; simp at ht1 ht2; have := Nat.pow_pos hf (n := 2); omega
    · exact hpos
  have hd1_eq : 3 * f ^ 2 = t * (h ^ 2 + e ^ 2) := by
    have : 3 * f ^ 2 = h ^ 2 * t + e ^ 2 * t := by omega
    rw [this]; ring
  have hd2_eq : 3 * g ^ 2 = t * (h ^ 2 + 4 * e ^ 2) := by
    have : 3 * g ^ 2 = h ^ 2 * t + 4 * (e ^ 2 * t) := by omega
    rw [this]; ring
  have ht_dvd_3 : t ∣ 3 := by
    have hgcd3 : Nat.gcd (3 * f ^ 2) (3 * g ^ 2) = 3 := by
      rw [Nat.gcd_mul_left, (hcop_fg.pow 2 2).gcd_eq_one, mul_one]
    exact hgcd3 ▸ Nat.dvd_gcd ⟨h ^ 2 + e ^ 2, hd1_eq⟩ ⟨h ^ 2 + 4 * e ^ 2, hd2_eq⟩
  have ht_le : t ≤ 3 := Nat.le_of_dvd (by norm_num) ht_dvd_3
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht_cases with rfl | rfl | rfl
  · exfalso
    have hg4 : g ^ 2 % 4 = 1 := by
      rcases (show g % 4 = 1 ∨ g % 4 = 3 by omega) with h4 | h4 <;> rw [sq, Nat.mul_mod, h4]
    have hh4 : h ^ 2 % 4 = 1 := by
      rcases (show h % 4 = 1 ∨ h % 4 = 3 by omega) with h4 | h4 <;> rw [sq, Nat.mul_mod, h4]
    omega
  · exfalso; rcases ht_dvd_3 with ⟨k, hk⟩; omega
  · exact ⟨h, e, f, g, hh, he, hf, hg, hcop_eh.symm, by linarith, by linarith, le_rfl⟩

/-- No positive integers `a, b` make both `a ^ 2 + b ^ 2` and `a ^ 2 + 4 * b ^ 2` perfect squares. -/
theorem no_pyth_and_four_mul_sq :
    ¬ ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a ^ 2 + 4 * b ^ 2 = d ^ 2 := by
  suffices hdesc : ∀ c : ℕ, ∀ a b d : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      a ^ 2 + b ^ 2 = c ^ 2 → a ^ 2 + 4 * b ^ 2 = d ^ 2 → False by
    rintro ⟨a, b, c, d, ha, hb, hc_eq, hd_eq⟩
    obtain ⟨g, a₁, b₁, hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
    obtain ⟨c₁, rfl⟩ : g ∣ c := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨a₁ ^ 2 + b₁ ^ 2, by rw [← hc_eq]; ring⟩
    obtain ⟨d₁, rfl⟩ : g ∣ d := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨a₁ ^ 2 + 4 * b₁ ^ 2, by rw [← hd_eq]; ring⟩
    have hg2 : 0 < g ^ 2 := Nat.pow_pos hg
    exact hdesc c₁ a₁ b₁ d₁ (pos_of_mul_left_nat ha rfl) (pos_of_mul_left_nat hb rfl) hcop
      (Nat.eq_of_mul_eq_mul_left hg2 (calc g ^ 2 * (a₁ ^ 2 + b₁ ^ 2) = (a₁ * g) ^ 2 + (b₁ * g) ^ 2 := by ring
        _ = (g * c₁) ^ 2 := hc_eq
        _ = g ^ 2 * c₁ ^ 2 := by ring))
      (Nat.eq_of_mul_eq_mul_left hg2 (calc g ^ 2 * (a₁ ^ 2 + 4 * b₁ ^ 2) = (a₁ * g) ^ 2 + 4 * (b₁ * g) ^ 2 := by ring
        _ = (g * d₁) ^ 2 := hd_eq
        _ = g ^ 2 * d₁ ^ 2 := by ring))
  intro c; induction' c using Nat.strong_induction_on with c ih
  intro a b d ha hb hcop hc_eq hd_eq
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · obtain ⟨a₁, rfl⟩ : ∃ a₁, a = 2 * a₁ := ⟨a / 2, by omega⟩
    have ha₁_pos : 0 < a₁ := by omega
    have hd_mul : d ^ 2 = 2 ^ 2 * (a₁ ^ 2 + b ^ 2) := by
      calc d ^ 2 = (2 * a₁) ^ 2 + 4 * b ^ 2 := hd_eq.symm
        _ = 2 ^ 2 * (a₁ ^ 2 + b ^ 2) := by ring
    obtain ⟨d₁, rfl⟩ : 2 ∣ d := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨a₁ ^ 2 + b ^ 2, hd_mul⟩
    have hd₁_eq : b ^ 2 + a₁ ^ 2 = d₁ ^ 2 := by linarith [show (2 * d₁) ^ 2 = 4 * d₁ ^ 2 by ring]
    have hc_eq' : b ^ 2 + 4 * a₁ ^ 2 = c ^ 2 := by linarith [show (2 * a₁) ^ 2 = 4 * a₁ ^ 2 by ring]
    have hd₁_lt : d₁ < c := lt_of_sq_lt_sq_nat (by have := Nat.pow_pos ha₁_pos (n := 2); linarith)
    exact ih d₁ hd₁_lt b a₁ c hb ha₁_pos (Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hcop).symm hd₁_eq hc_eq'
  · have hb0 : b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exact h0
      · exfalso
        have ha4 : a ^ 2 % 4 = 1 := by
          rcases (show a % 4 = 1 ∨ a % 4 = 3 by omega) with h | h <;> rw [sq, Nat.mul_mod, h]
        have hb4 : b ^ 2 % 4 = 1 := by
          rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with h | h <;> rw [sq, Nat.mul_mod, h]
        have hc4 : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
          rcases (show c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 by omega) with h | h | h | h <;>
            · rw [sq, Nat.mul_mod, h]; omega
        omega
    obtain ⟨b₁, rfl⟩ : ∃ b₁, b = 2 * b₁ := ⟨b / 2, by omega⟩
    have hb₁_pos : 0 < b₁ := by omega
    have hcop_2b1 : Nat.Coprime (2 * b₁) a := hcop.symm
    have hcop_4b1 : Nat.Coprime (2 * (2 * b₁)) a :=
      Nat.Coprime.mul ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega)) hcop_2b1
    obtain ⟨m, n, hm_pos, hn_pos, hcop_mn, hc_mn, hna_m, hmn_b1⟩ :=
      prim_pyth_odd_leg hb₁_pos ha1 hcop_2b1 (by rw [add_comm]; exact hc_eq)
    obtain ⟨r, s, hr_pos, hs_pos, hcop_rs, _hd_rs, hsa_r, hrs_2b1⟩ :=
      prim_pyth_odd_leg (by omega : 0 < 2 * b₁) ha1 hcop_4b1
        (calc (2 * (2 * b₁)) ^ 2 + a ^ 2 = a ^ 2 + 4 * (2 * b₁) ^ 2 := by ring
          _ = d ^ 2 := hd_eq)
    have hrs_mn : r * s = 2 * (m * n) := by rw [hrs_2b1, hmn_b1]
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · obtain ⟨r₁, rfl⟩ : ∃ r₁, r = 2 * r₁ := ⟨r / 2, by omega⟩
      have hr₁_pos : 0 < r₁ := by omega
      have hs_odd : s % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
        · exfalso
          have : 2 ∣ 1 := hcop_rs.gcd_eq_one ▸ Nat.dvd_gcd ⟨r₁, rfl⟩ (Nat.dvd_of_mod_eq_zero hs0)
          omega
        · exact hs1
      have hcop_r1s : Nat.Coprime r₁ s := Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hcop_rs
      obtain ⟨e, h, f, g, he, hh, hf, hg, hcop_fg, hcop_eh, hr₁_fe, hm_ge, hn_fh, hs_gh⟩ :=
        mul_eq_mul_param_nat hr₁_pos hm_pos hn_pos (by linarith) hcop_r1s
      have hg_odd : g % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one g with h0 | h1
        · exfalso; rw [hs_gh, Nat.mul_mod, h0, zero_mul] at hs_odd; omega
        · exact h1
      have hh_odd : h % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one h with h0 | h1
        · exfalso; rw [hs_gh, Nat.mul_mod, h0, mul_zero] at hs_odd; omega
        · exact h1
      have hrel : e ^ 2 * (4 * f ^ 2) + h ^ 2 * f ^ 2 = e ^ 2 * g ^ 2 + h ^ 2 * g ^ 2 := by
        have hsum : (2 * r₁) ^ 2 + n ^ 2 = s ^ 2 + m ^ 2 := by linarith
        rw [hr₁_fe, hn_fh, hs_gh, hm_ge] at hsum
        calc e ^ 2 * (4 * f ^ 2) + h ^ 2 * f ^ 2 = (2 * (f * e)) ^ 2 + (f * h) ^ 2 := by ring
          _ = (g * h) ^ 2 + (g * e) ^ 2 := hsum
          _ = e ^ 2 * g ^ 2 + h ^ 2 * g ^ 2 := by ring
      obtain ⟨a', b', c', d', ha', hb', _hc', _hd', hcop', hpy', h4py', hc'_le⟩ :=
        split_rel_descent he hh hf hg hcop_eh hcop_fg hg_odd hh_odd hrel
      have hc'_lt : c' < c := by
        have hf_le_n : f ≤ n := hn_fh ▸ Nat.le_mul_of_pos_right f hh
        have hn_le_n2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
        have hm2_pos : 0 < m ^ 2 := Nat.pow_pos hm_pos
        linarith
      exact ih c' hc'_lt a' b' d' ha' hb' hcop' hpy' h4py'
    · have hs0 : s % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
        · exact h0
        · exfalso; have : (r * s) % 2 = 1 := by rw [Nat.mul_mod, hr1, h1]
          omega
      obtain ⟨s₁, rfl⟩ : ∃ s₁, s = 2 * s₁ := ⟨s / 2, by omega⟩
      have hs₁_pos : 0 < s₁ := by omega
      have hcop_rs1 : Nat.Coprime r s₁ := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hcop_rs
      obtain ⟨e, h, f, g, he, hh, hf, hg, hcop_fg, hcop_eh, hr_fe, hm_ge, hn_fh, hs₁_gh⟩ :=
        mul_eq_mul_param_nat hr_pos hm_pos hn_pos (by linarith) hcop_rs1
      have hf_odd : f % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one f with h0 | h1
        · exfalso; rw [hr_fe, Nat.mul_mod, h0, zero_mul] at hr1; omega
        · exact h1
      have he_odd : e % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
        · exfalso; rw [hr_fe, Nat.mul_mod, h0, mul_zero] at hr1; omega
        · exact h1
      have hrel : h ^ 2 * (4 * g ^ 2) + e ^ 2 * g ^ 2 = h ^ 2 * f ^ 2 + e ^ 2 * f ^ 2 := by
        have hsum : r ^ 2 + n ^ 2 = (2 * s₁) ^ 2 + m ^ 2 := by linarith
        rw [hr_fe, hn_fh, hs₁_gh, hm_ge] at hsum
        calc h ^ 2 * (4 * g ^ 2) + e ^ 2 * g ^ 2 = (2 * (g * h)) ^ 2 + (g * e) ^ 2 := by ring
          _ = (f * e) ^ 2 + (f * h) ^ 2 := hsum.symm
          _ = h ^ 2 * f ^ 2 + e ^ 2 * f ^ 2 := by ring
      obtain ⟨a', b', c', d', ha', hb', _hc', _hd', hcop', hpy', h4py', hc'_le⟩ :=
        split_rel_descent hh he hg hf hcop_eh.symm hcop_fg.symm hf_odd he_odd hrel
      have hc'_lt : c' < c := by
        have hg_le_m : g ≤ m := hm_ge ▸ Nat.le_mul_of_pos_right g he
        have hm_le_m2 : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
        have hn2_pos : 0 < n ^ 2 := Nat.pow_pos hn_pos
        linarith
      exact ih c' hc'_lt a' b' d' ha' hb' hcop' hpy' h4py'

/-- **Pairwise `Q_{3d, d}` Impossibility**: if `d₂ ≠ 0` and `d₁ ^ 2 = 9 * d₂ ^ 2`, no center `C`
(`C` need not be a square!) admits two antipodal square pairs with steps `d₁, d₂`. -/
theorem no_two_antipodal_pairs_three_mul {C d₁ d₂ x₁ z₁ x₂ z₂ : ℤ} (hd₂ : d₂ ≠ 0)
    (h9 : d₁ ^ 2 = 9 * d₂ ^ 2) (hx₁ : C - d₁ = x₁ ^ 2) (hz₁ : C + d₁ = z₁ ^ 2)
    (hx₂ : C - d₂ = x₂ ^ 2) (hz₂ : C + d₂ = z₂ ^ 2) : False := by
  suffices hcore : ∀ {d x₂' z₂' : ℤ}, d ≠ 0 →
      C - 3 * d = x₁ ^ 2 → C + 3 * d = z₁ ^ 2 → C - d = x₂' ^ 2 → C + d = z₂' ^ 2 → False by
    rcases mul_eq_zero.mp (show (d₁ - 3 * d₂) * (d₁ + 3 * d₂) = 0 by linarith) with hsub | hadd
    · exact @hcore d₂ x₂ z₂ hd₂ (by rw [show 3 * d₂ = d₁ by linarith]; exact hx₁)
        (by rw [show 3 * d₂ = d₁ by linarith]; exact hz₁) hx₂ hz₂
    · exact @hcore (-d₂) z₂ x₂ (neg_ne_zero.mpr hd₂)
        (by rw [show 3 * -d₂ = d₁ by linarith]; exact hx₁)
        (by rw [show 3 * -d₂ = d₁ by linarith]; exact hz₁) (by linarith) (by linarith)
  intro d x₂' z₂' hd e1m e1p e2m e2p
  have hC_pos : 0 < C := by
    by_contra hle; push_neg at hle
    exact hd (by linarith [sq_nonneg x₂', sq_nonneg z₂'])
  obtain ⟨_, _, hs₁, hs₂, h2CX, hp₁, hp₂⟩ := two_ap_pairs_twoDescent_identities e1m e1p e2m e2p
  set s₁ := x₁ * z₂' - z₁ * x₂'
  set s₂ := x₁ * x₂' - z₁ * z₂'
  have hs₁_ne : s₁ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hp₁; exact mul_ne_zero (by omega) (show d - 3 * d ≠ 0 by omega) hp₁.symm
  have hs₂_ne : s₂ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hp₂; exact mul_ne_zero (by omega) (show 3 * d + d ≠ 0 by omega) hp₂.symm
  have hid₁ : (s₁ * s₂) ^ 2 + (4 * C * d) ^ 2 = (2 * C * s₁) ^ 2 := by
    linear_combination -h2CX + (2 * C) ^ 2 * hs₁
  have hid₂ : (s₁ * s₂) ^ 2 + 4 * (4 * C * d) ^ 2 = (2 * C * s₂) ^ 2 := by
    linear_combination -h2CX + (2 * C) ^ 2 * hs₂
  exact no_pyth_and_four_mul_sq ⟨(s₁ * s₂).natAbs, (4 * C * d).natAbs,
    (2 * C * s₁).natAbs, (2 * C * s₂).natAbs,
    Int.natAbs_pos.mpr (mul_ne_zero hs₁_ne hs₂_ne), Int.natAbs_pos.mpr (mul_ne_zero (by omega) hd),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; exact hid₁),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; exact hid₂)⟩

/-- **Euler's Four-Squares-in-AP Theorem (1780)**: no four integer squares form a non-constant
4-term arithmetic progression (`D ≠ 0`). -/
theorem no_four_squares_in_ap {r₀ r₁ r₂ r₃ D : ℤ} (hD : D ≠ 0)
    (h1 : r₁ ^ 2 - r₀ ^ 2 = D) (h2 : r₂ ^ 2 - r₁ ^ 2 = D) (h3 : r₃ ^ 2 - r₂ ^ 2 = D) : False :=
  no_two_antipodal_pairs_three_mul (C := 2 * (r₁ ^ 2 + r₂ ^ 2)) (d₁ := 6 * D) (d₂ := 2 * D)
    (x₁ := 2 * r₀) (z₁ := 2 * r₃) (x₂ := 2 * r₁) (z₂ := 2 * r₂)
    (by omega) (by ring) (by linarith) (by linarith) (by linarith) (by linarith)

/-- **20 Infinite-Family Projective Step-Ratio Exclusions**: for any `lucasSquare C u v` with 8
positive perimeter squares (`C` need **not** be a square and `AllDistinct` is **not** assumed!)
and `(u, v) ≠ (0, 0)`, all 20 rays `dᵢ² = 9 dⱼ²` (including `[u : v] = [3 : 1]`) are impossible. -/
theorem perimeter_twenty_step_ratio_rays_excluded {C u v : ℤ}
    (hp : AllPerimeterPositiveSquares (lucasSquare C u v)) (huv : u ≠ 0 ∨ v ≠ 0) :
    u ≠ 3 * v ∧ u ≠ -3 * v ∧ 3 * u ≠ v ∧ 3 * u ≠ -v ∧
      2 * u ≠ 3 * v ∧ 2 * u ≠ -3 * v ∧ 3 * u ≠ 2 * v ∧ 3 * u ≠ -2 * v ∧
      u ≠ 4 * v ∧ u ≠ -4 * v ∧ 4 * u ≠ v ∧ 4 * u ≠ -v ∧
      4 * u ≠ 3 * v ∧ 4 * u ≠ -3 * v ∧ 3 * u ≠ 4 * v ∧ 3 * u ≠ -4 * v ∧
      u ≠ 2 * v ∧ u ≠ -2 * v ∧ 2 * u ≠ v ∧ 2 * u ≠ -v := by
  rcases hp with ⟨⟨_, x_u, hx_u⟩, ⟨_, z_uv, hz_uv⟩, ⟨_, x_v, hx_v⟩, ⟨_, z_umv, hz_umv⟩,
    ⟨_, x_umv, hx_umv⟩, ⟨_, z_v, hz_v⟩, ⟨_, x_uv, hx_uv⟩, ⟨_, z_u, hz_u⟩⟩
  have eu1 : C - u = x_u ^ 2 := hx_u
  have eu2 : C + u = z_u ^ 2 := hz_u
  have ev1 : C - v = x_v ^ 2 := hx_v
  have ev2 : C + v = z_v ^ 2 := hz_v
  have euv1 : C - (u + v) = x_uv ^ 2 := by dsimp [lucasSquare] at hx_uv; linarith
  have euv2 : C + (u + v) = z_uv ^ 2 := by dsimp [lucasSquare] at hz_uv; linarith
  have eumv1 : C - (u - v) = x_umv ^ 2 := by dsimp [lucasSquare] at hx_umv; linarith
  have eumv2 : C + (u - v) = z_umv ^ 2 := by dsimp [lucasSquare] at hz_umv; linarith
  have kill : ∀ {d₁ d₂ x₁ z₁ x₂ z₂ : ℤ}, d₂ ≠ 0 → (d₁ = 3 * d₂ ∨ d₁ = -3 * d₂) →
      C - d₁ = x₁ ^ 2 → C + d₁ = z₁ ^ 2 → C - d₂ = x₂ ^ 2 → C + d₂ = z₂ ^ 2 → False := by
    intro d₁ d₂ x₁ z₁ x₂ z₂ hd₂ hlin e1m e1p e2m e2p
    exact no_two_antipodal_pairs_three_mul hd₂
      (by rcases hlin with rfl | rfl <;> ring) e1m e1p e2m e2p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl h) eu1 eu2 ev1 ev2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr h) eu1 eu2 ev1 ev2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) ev1 ev2 eu1 eu2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) ev1 ev2 eu1 eu2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) eu1 eu2 eumv1 eumv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) eu1 eu2 euv1 euv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) ev1 ev2 eumv1 eumv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) ev1 ev2 euv1 euv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) eumv1 eumv2 ev1 ev2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) euv1 euv2 ev1 ev2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) eumv1 eumv2 eu1 eu2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) euv1 euv2 eu1 eu2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) eu1 eu2 eumv1 eumv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) eu1 eu2 euv1 euv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) ev1 ev2 eumv1 eumv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) ev1 ev2 euv1 euv2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) euv1 euv2 ev1 ev2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inr (by omega)) eumv1 eumv2 ev1 ev2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) euv1 euv2 eu1 eu2
  · exact kill (by rcases huv with hu | hv <;> omega) (Or.inl (by omega)) eumv1 eumv2 eu1 eu2

/-- Direct 9-of-9 magic-square corollary: all 20 projective step-ratio rays (including the Lo Shu
ratio `u = 3 * v` and all 16 non-degenerate rays `[±3:1], [±3:2], [±4:1], [±4:3]`) are excluded. -/
theorem magicSquare_twenty_step_ratio_rays_excluded {C u v : ℤ}
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 3 * v ∧ u ≠ -3 * v ∧ 3 * u ≠ v ∧ 3 * u ≠ -v ∧
      2 * u ≠ 3 * v ∧ 2 * u ≠ -3 * v ∧ 3 * u ≠ 2 * v ∧ 3 * u ≠ -2 * v ∧
      u ≠ 4 * v ∧ u ≠ -4 * v ∧ 4 * u ≠ v ∧ 4 * u ≠ -v ∧
      4 * u ≠ 3 * v ∧ 4 * u ≠ -3 * v ∧ 3 * u ≠ 4 * v ∧ 3 * u ≠ -4 * v ∧
      u ≠ 2 * v ∧ u ≠ -2 * v ∧ 2 * u ≠ v ∧ 2 * u ≠ -v :=
  perimeter_twenty_step_ratio_rays_excluded
    ((allPositiveSquares_iff_center_and_perimeter _).mp hS.2.2).2
    (Or.inl ((distinct_lucas_iff C u v).mp hS.2.1).1)

end MagicSquared.Elliptic.PairwiseQuarticQuotients
