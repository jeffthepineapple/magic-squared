import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Elliptic.LinkedGenusFiveSystem
import MagicSquared.Geometry.MissingCenterEightSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The 4-Step Master Pencil Elliptic Curve `E_{u,v}` and Moduli-Boundary Discriminant Law

For Lucas step parameters `(u, v)` with step quadruple `(d₁, d₂, d₃, d₄) = (u, v, u + v, u - v)`,
every 8-of-9 perimeter-square magic square `lucasSquare C u v` (and hence every 9-of-9 magic square
of squares with `C = c ^ 2`) satisfies `(r_k * s_k) ^ 2 = C ^ 2 - d_k ^ 2` for `k = 1..4`.
Setting `X := C ^ 2` (`= c ^ 4` on 9-of-9) collapses all four step conditions simultaneously onto
the degree-4 genus-1 **Master Pencil Quartic Curve**:
$$W^2 = (X - u^2)(X - v^2)(X - (u + v)^2)(X - (u - v)^2).$$

Sending the universal rational Weierstrass root `X = u^2` to `∞` yields an explicit two-sided
`ℚ`-birational isomorphism to the cubic **Master Pencil Elliptic Curve** with full rational
2-torsion `(ℤ/2ℤ)^2`:
$$E_{u,v} : V^2 = U (U + L_1(u, v)) (U + L_2(u, v)),$$
where `L₁(u, v) = u * v * (2 * u - v) * (u + 2 * v)` and
`L₂(u, v) = -u * v * (2 * u + v) * (u - 2 * v)`.

Main results:
1. **Perimeter & Magic Square Projection**: every `AllPerimeterPositiveSquares` (8-of-9) grid maps
   to an integral point on `OnMasterPencilQuartic` at `X = C^2`, and every `IsMagicSquareOfSquares`
   (9-of-9) maps to a positive-ordinate integral point with fourth-power abscissa `X = c^4`.
2. **Exact Moduli-Boundary Smoothness Theorem (`pencilDiscriminant_ne_zero_iff_allDistinct`)**:
   `Δ(E_{u,v}) = 256 * u^6 * v^6 * (u^2 - v^2)^2 * (4 * u^2 - v^2)^2 * (u^2 - 4 * v^2)^2` is
   nonzero **if and only if** `AllDistinct (lucasSquare C u v)` — every degenerate Lucas line in
   the `[u : v]` moduli plane is a singular fiber of `E_{u,v}`, and every non-degenerate `[u : v]`
   yields a smooth elliptic curve over `ℚ` with weight-0 projective `j`-invariant `pencilJInvariant`.
3. **Two-Sided `ℚ`-Birational Isomorphism (`quarticToCubic` / `cubicToQuartic`)**: exact mutual
   inverses between `𝒬_{u,v} \ {(u^2, 0)}` and `E_{u,v} \ {P_∞}`.
4. **Universal Basepoint `P_∞` & 2-Selmer Coset Alignment**: `P_∞ = (b * c, a * b * c)` is a
   universal non-2-torsion rational point on `E_{u,v}(ℚ)` (the image of `X = ∞`), and every
   perimeter-square / magic-square point `(C^2, w₁*w₂*w₃*w₄)` maps into the exact 2-descent coset
   `δ(P) = δ(P_∞)` mod `(ℚ^×)^2`.
-/

namespace MagicSquared.Elliptic.MasterPencilEllipticCurve

open MagicSquared.Elliptic.LinkedGenusFiveSystem (LinkedCurveSystem
  exists_linked_system_of_magic_lucas)
open MagicSquared.Geometry.MissingCenterEightSquares (AllPerimeterPositiveSquares
  allPerimeterPositiveSquares_lucas_iff_four_two_mul_center_reps)

/-! ## 1. The 4-Step Master Pencil Quartic `𝒬_{u,v}` and Magic-Square Projections -/

/-- Integral/ring point `(X, W)` on the 4-step master pencil quartic
`W^2 = (X - u^2)(X - v^2)(X - (u + v)^2)(X - (u - v)^2)`. -/
def OnMasterPencilQuartic {R : Type*} [CommRing R] (u v X W : R) : Prop :=
  W ^ 2 = (X - u ^ 2) * (X - v ^ 2) * (X - (u + v) ^ 2) * (X - (u - v) ^ 2)

/-- Every `LinkedCurveSystem` (`c^2 ± d_k = x_k^2, z_k^2`) yields the integral point
`(c^4, x₁*z₁*x₂*z₂*x₃*z₃*x₄*z₄)` on `OnMasterPencilQuartic u v`. -/
theorem linkedSystem_lands_on_quartic (L : LinkedCurveSystem) :
    OnMasterPencilQuartic L.u L.v (L.c ^ 4)
      (L.x₁ * L.z₁ * L.x₂ * L.z₂ * L.x₃ * L.z₃ * L.x₄ * L.z₄) := by
  have h1 : (L.x₁ * L.z₁) ^ 2 = L.c ^ 4 - L.u ^ 2 := by
    calc (L.x₁ * L.z₁) ^ 2 = L.x₁ ^ 2 * L.z₁ ^ 2 := by ring
      _ = (L.c ^ 2 - L.u) * (L.c ^ 2 + L.u) := by rw [L.hx₁, L.hz₁]
      _ = L.c ^ 4 - L.u ^ 2 := by ring
  have h2 : (L.x₂ * L.z₂) ^ 2 = L.c ^ 4 - L.v ^ 2 := by
    calc (L.x₂ * L.z₂) ^ 2 = L.x₂ ^ 2 * L.z₂ ^ 2 := by ring
      _ = (L.c ^ 2 - L.v) * (L.c ^ 2 + L.v) := by rw [L.hx₂, L.hz₂]
      _ = L.c ^ 4 - L.v ^ 2 := by ring
  have h3 : (L.x₃ * L.z₃) ^ 2 = L.c ^ 4 - (L.u + L.v) ^ 2 := by
    calc (L.x₃ * L.z₃) ^ 2 = L.x₃ ^ 2 * L.z₃ ^ 2 := by ring
      _ = (L.c ^ 2 - (L.u + L.v)) * (L.c ^ 2 + (L.u + L.v)) := by rw [L.hx₃, L.hz₃]
      _ = L.c ^ 4 - (L.u + L.v) ^ 2 := by ring
  have h4 : (L.x₄ * L.z₄) ^ 2 = L.c ^ 4 - (L.u - L.v) ^ 2 := by
    calc (L.x₄ * L.z₄) ^ 2 = L.x₄ ^ 2 * L.z₄ ^ 2 := by ring
      _ = (L.c ^ 2 - (L.u - L.v)) * (L.c ^ 2 + (L.u - L.v)) := by rw [L.hx₄, L.hz₄]
      _ = L.c ^ 4 - (L.u - L.v) ^ 2 := by ring
  unfold OnMasterPencilQuartic
  calc
    (L.x₁ * L.z₁ * L.x₂ * L.z₂ * L.x₃ * L.z₃ * L.x₄ * L.z₄) ^ 2
        = (L.x₁ * L.z₁) ^ 2 * (L.x₂ * L.z₂) ^ 2 * (L.x₃ * L.z₃) ^ 2 * (L.x₄ * L.z₄) ^ 2 := by ring
    _ = (L.c ^ 4 - L.u ^ 2) * (L.c ^ 4 - L.v ^ 2) *
          (L.c ^ 4 - (L.u + L.v) ^ 2) * (L.c ^ 4 - (L.u - L.v) ^ 2) := by rw [h1, h2, h3, h4]

/-- Even an 8-of-9 missing-center square (`AllPerimeterPositiveSquares (lucasSquare C u v)`) yields
a positive-ordinate integral point `(C^2, W)` (`0 < W`) on `OnMasterPencilQuartic u v`. -/
theorem perimeterSquares_lands_on_quartic {C u v : ℤ}
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∃ w₁ w₂ w₃ w₄ : ℤ,
      0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ 0 < w₄ ∧
      w₁ ^ 2 = C ^ 2 - u ^ 2 ∧ w₂ ^ 2 = C ^ 2 - v ^ 2 ∧
      w₃ ^ 2 = C ^ 2 - (u + v) ^ 2 ∧ w₄ ^ 2 = C ^ 2 - (u - v) ^ 2 ∧
      OnMasterPencilQuartic u v (C ^ 2) (w₁ * w₂ * w₃ * w₄) := by
  rcases hperim with ⟨ha00, ha01, ha02, ha10, ha12, ha20, ha21, ha22⟩
  dsimp [lucasSquare] at ha00 ha01 ha02 ha10 ha12 ha20 ha21 ha22
  obtain ⟨r₁, hr₁, er₁⟩ := (isPosSquare_iff_exists_pos_root (C - u)).mp ha00
  obtain ⟨s₁, hs₁, es₁⟩ := (isPosSquare_iff_exists_pos_root (C + u)).mp ha22
  obtain ⟨r₂, hr₂, er₂⟩ := (isPosSquare_iff_exists_pos_root (C - v)).mp ha02
  obtain ⟨s₂, hs₂, es₂⟩ := (isPosSquare_iff_exists_pos_root (C + v)).mp ha20
  obtain ⟨r₃, hr₃, er₃⟩ := (isPosSquare_iff_exists_pos_root (C - u - v)).mp ha21
  obtain ⟨s₃, hs₃, es₃⟩ := (isPosSquare_iff_exists_pos_root (C + u + v)).mp ha01
  obtain ⟨r₄, hr₄, er₄⟩ := (isPosSquare_iff_exists_pos_root (C - u + v)).mp ha12
  obtain ⟨s₄, hs₄, es₄⟩ := (isPosSquare_iff_exists_pos_root (C + u - v)).mp ha10
  have hw₁ : (r₁ * s₁) ^ 2 = C ^ 2 - u ^ 2 := by
    calc (r₁ * s₁) ^ 2 = r₁ ^ 2 * s₁ ^ 2 := by ring
      _ = (C - u) * (C + u) := by rw [← er₁, ← es₁]
      _ = C ^ 2 - u ^ 2 := by ring
  have hw₂ : (r₂ * s₂) ^ 2 = C ^ 2 - v ^ 2 := by
    calc (r₂ * s₂) ^ 2 = r₂ ^ 2 * s₂ ^ 2 := by ring
      _ = (C - v) * (C + v) := by rw [← er₂, ← es₂]
      _ = C ^ 2 - v ^ 2 := by ring
  have hw₃ : (r₃ * s₃) ^ 2 = C ^ 2 - (u + v) ^ 2 := by
    calc (r₃ * s₃) ^ 2 = r₃ ^ 2 * s₃ ^ 2 := by ring
      _ = (C - u - v) * (C + u + v) := by rw [← er₃, ← es₃]
      _ = C ^ 2 - (u + v) ^ 2 := by ring
  have hw₄ : (r₄ * s₄) ^ 2 = C ^ 2 - (u - v) ^ 2 := by
    calc (r₄ * s₄) ^ 2 = r₄ ^ 2 * s₄ ^ 2 := by ring
      _ = (C - u + v) * (C + u - v) := by rw [← er₄, ← es₄]
      _ = C ^ 2 - (u - v) ^ 2 := by ring
  refine ⟨r₁ * s₁, r₂ * s₂, r₃ * s₃, r₄ * s₄,
    mul_pos hr₁ hs₁, mul_pos hr₂ hs₂, mul_pos hr₃ hs₃, mul_pos hr₄ hs₄,
    hw₁, hw₂, hw₃, hw₄, ?_⟩
  unfold OnMasterPencilQuartic
  calc
    (r₁ * s₁ * (r₂ * s₂) * (r₃ * s₃) * (r₄ * s₄)) ^ 2
        = (r₁ * s₁) ^ 2 * (r₂ * s₂) ^ 2 * (r₃ * s₃) ^ 2 * (r₄ * s₄) ^ 2 := by ring
    _ = _ := by rw [hw₁, hw₂, hw₃, hw₄]

/-! ## 2. The Weierstrass Master Pencil Cubic `E_{u,v}` and Moduli Discriminant Law -/

/-- Root-difference factors `a = u^2 - v^2`, `b = u^2 - (u+v)^2`, `c = u^2 - (u-v)^2` at `e₁ = u^2`. -/
def gapA {R : Type*} [CommRing R] (u v : R) : R := u ^ 2 - v ^ 2
def gapB {R : Type*} [CommRing R] (u v : R) : R := u ^ 2 - (u + v) ^ 2
def gapC {R : Type*} [CommRing R] (u v : R) : R := u ^ 2 - (u - v) ^ 2

/-- First Weierstrass root shift `L₁(u, v) = u * v * (2 * u - v) * (u + 2 * v)`. -/
def pencilL1 {R : Type*} [CommRing R] (u v : R) : R :=
  u * v * (2 * u - v) * (u + 2 * v)

/-- Second Weierstrass root shift `L₂(u, v) = -u * v * (2 * u + v) * (u - 2 * v)`. -/
def pencilL2 {R : Type*} [CommRing R] (u v : R) : R :=
  -(u * v * (2 * u + v) * (u - 2 * v))

/-- Point `(U, V)` on the Weierstrass master pencil elliptic curve
`E_{u,v} : V^2 = U * (U + L₁(u, v)) * (U + L₂(u, v))`. -/
def OnMasterPencilCubic {R : Type*} [CommRing R] (u v U V : R) : Prop :=
  V ^ 2 = U * (U + pencilL1 u v) * (U + pencilL2 u v)

/-- Discriminant `Δ(E_{u,v}) = 16 * L₁^2 * L₂^2 * (L₁ - L₂)^2` of the cubic `E_{u,v}`. -/
def pencilDiscriminant {R : Type*} [CommRing R] (u v : R) : R :=
  16 * (pencilL1 u v) ^ 2 * (pencilL2 u v) ^ 2 * (pencilL1 u v - pencilL2 u v) ^ 2

theorem pencilL1_L2_gap_identities {R : Type*} [CommRing R] (u v : R) :
    pencilL1 u v = gapC u v * (gapA u v - gapB u v) ∧
      pencilL2 u v = gapB u v * (gapA u v - gapC u v) ∧
      pencilL1 u v - pencilL2 u v = 4 * u * v * (u ^ 2 - v ^ 2) := by
  unfold pencilL1 pencilL2 gapA gapB gapC
  exact ⟨by ring, by ring, by ring⟩

/-- Closed-form polynomial factorization of `Δ(E_{u,v})` along the 8 degenerate Lucas lines. -/
theorem pencilDiscriminant_factored {R : Type*} [CommRing R] (u v : R) :
    pencilDiscriminant u v =
      256 * u ^ 6 * v ^ 6 * (u ^ 2 - v ^ 2) ^ 2 *
        (4 * u ^ 2 - v ^ 2) ^ 2 * (u ^ 2 - 4 * v ^ 2) ^ 2 := by
  unfold pencilDiscriminant pencilL1 pencilL2
  ring

/-- **Exact Moduli-Boundary Smoothness Theorem**: over `ℤ`, the master pencil elliptic curve
`E_{u,v}` is smooth (`pencilDiscriminant u v ≠ 0`) **if and only if** `lucasSquare C u v` has all
nine entries pairwise distinct (`AllDistinct (lucasSquare C u v)`). -/
theorem pencilDiscriminant_ne_zero_iff_allDistinct (C u v : ℤ) :
    pencilDiscriminant u v ≠ 0 ↔ AllDistinct (lucasSquare C u v) := by
  rw [distinct_lucas_iff, pencilDiscriminant_factored]
  have hsq : ∀ x y : ℤ, x ^ 2 - y ^ 2 = (x - y) * (x + y) := fun x y => by ring
  have h4u : 4 * u ^ 2 - v ^ 2 = (2 * u - v) * (2 * u + v) := by ring
  have h4v : u ^ 2 - 4 * v ^ 2 = (u - 2 * v) * (u + 2 * v) := by ring
  constructor
  · intro hne
    have h256 : u ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have hv : v ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have huv1 : u ≠ v := fun h0 => hne (by rw [h0]; ring)
    have huv2 : u ≠ -v := fun h0 => hne (by rw [h0]; ring)
    have hu2v1 : u ≠ 2 * v := fun h0 => hne (by rw [h0]; ring)
    have hu2v2 : u ≠ -2 * v := fun h0 => hne (by rw [h0]; ring)
    have hv2u1 : v ≠ 2 * u := fun h0 => hne (by rw [h0]; ring)
    have hv2u2 : v ≠ -2 * u := fun h0 => hne (by rw [h0]; ring)
    exact ⟨h256, hv, huv1, huv2, hu2v1, hu2v2, hv2u1, hv2u2⟩
  · rintro ⟨hu, hv, huv1, huv2, hu2v1, hu2v2, hv2u1, hv2u2⟩
    have h_uv : u ^ 2 - v ^ 2 ≠ 0 := by
      rw [hsq]; exact mul_ne_zero (by omega) (by omega)
    have h_4u : 4 * u ^ 2 - v ^ 2 ≠ 0 := by
      rw [h4u]; exact mul_ne_zero (by omega) (by omega)
    have h_4v : u ^ 2 - 4 * v ^ 2 ≠ 0 := by
      rw [h4v]; exact mul_ne_zero (by omega) (by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 6 hu)) (pow_ne_zero 6 hv))
      (pow_ne_zero 2 h_uv)) (pow_ne_zero 2 h_4u)) (pow_ne_zero 2 h_4v)

/-- Projective `j`-invariant of `E_{u,v}` over `ℚ`, depending only on the ratio `[u : v] ∈ ℙ¹(ℚ)`. -/
def pencilJInvariant (u v : ℚ) : ℚ :=
  256 * ((pencilL1 u v) ^ 2 - pencilL1 u v * pencilL2 u v + (pencilL2 u v) ^ 2) ^ 3 /
    ((pencilL1 u v) ^ 2 * (pencilL2 u v) ^ 2 * (pencilL1 u v - pencilL2 u v) ^ 2)

/-- Weight-0 projective homogeneity: scaling `(u, v) ↦ (k * u, k * v)` (`k ≠ 0`) leaves
`pencilJInvariant` strictly invariant. -/
theorem pencilJInvariant_scale (k u v : ℚ) (hk : k ≠ 0) :
    pencilJInvariant (k * u) (k * v) = pencilJInvariant u v := by
  have hL1 : pencilL1 (k * u) (k * v) = k ^ 4 * pencilL1 u v := by unfold pencilL1; ring
  have hL2 : pencilL2 (k * u) (k * v) = k ^ 4 * pencilL2 u v := by unfold pencilL2; ring
  unfold pencilJInvariant
  rw [hL1, hL2]
  have hk24 : k ^ 24 ≠ 0 := pow_ne_zero 24 hk
  have hnum : ((k ^ 4 * pencilL1 u v) ^ 2 - k ^ 4 * pencilL1 u v * (k ^ 4 * pencilL2 u v) +
      (k ^ 4 * pencilL2 u v) ^ 2) ^ 3 =
      k ^ 24 * ((pencilL1 u v) ^ 2 - pencilL1 u v * pencilL2 u v + (pencilL2 u v) ^ 2) ^ 3 := by
    ring
  have hden : (k ^ 4 * pencilL1 u v) ^ 2 * (k ^ 4 * pencilL2 u v) ^ 2 *
      (k ^ 4 * pencilL1 u v - k ^ 4 * pencilL2 u v) ^ 2 =
      k ^ 24 * ((pencilL1 u v) ^ 2 * (pencilL2 u v) ^ 2 * (pencilL1 u v - pencilL2 u v) ^ 2) := by
    ring
  rw [hnum, hden, ← mul_assoc, mul_comm 256 (k ^ 24), mul_assoc, mul_div_mul_left _ _ hk24]

/-! ## 3. Universal Basepoint `P_∞`, Two-Sided Birational Isomorphism & 2-Selmer Alignment -/

/-- Abscissa `b * c = -v^2 * (4 * u^2 - v^2)` of the universal rational point `P_∞` (image of `X = ∞`). -/
def pencilUInf {R : Type*} [CommRing R] (u v : R) : R := gapB u v * gapC u v

/-- Ordinate `a * b * c` of the universal rational point `P_∞` on `E_{u,v}`. -/
def pencilVInf {R : Type*} [CommRing R] (u v : R) : R := gapA u v * gapB u v * gapC u v

/-- Forward birational map `𝒬_{u,v} ⇢ E_{u,v}` over `ℚ` (`X ≠ u^2`). -/
def quarticToCubic (u v X W : ℚ) : ℚ × ℚ :=
  (pencilUInf u v * (X - v ^ 2) / (X - u ^ 2),
   pencilVInf u v * W / (X - u ^ 2) ^ 2)

/-- Inverse birational map `E_{u,v} ⇢ 𝒬_{u,v}` over `ℚ` (`U ≠ pencilUInf u v`). -/
def cubicToQuartic (u v U V : ℚ) : ℚ × ℚ :=
  (u ^ 2 + pencilVInf u v / (U - pencilUInf u v),
   pencilVInf u v * V / (U - pencilUInf u v) ^ 2)

/-- Universal basepoint `P_∞ = (pencilUInf u v, pencilVInf u v)` lies on `E_{u,v}` over any ring. -/
theorem pencilInf_on_cubic {R : Type*} [CommRing R] (u v : R) :
    OnMasterPencilCubic u v (pencilUInf u v) (pencilVInf u v) := by
  unfold OnMasterPencilCubic pencilUInf pencilVInf pencilL1 pencilL2 gapA gapB gapC
  ring

/-- `quarticToCubic` maps every point `(X, W)` of `𝒬_{u,v}(ℚ)` with `X ≠ u^2` onto `E_{u,v}(ℚ)`. -/
theorem quarticToCubic_on_cubic {u v X W : ℚ}
    (hq : OnMasterPencilQuartic u v X W) (hX : X ≠ u ^ 2) :
    OnMasterPencilCubic u v (quarticToCubic u v X W).1 (quarticToCubic u v X W).2 := by
  have hsub : X - u ^ 2 ≠ 0 := sub_ne_zero.mpr hX
  obtain ⟨hL1, hL2, _⟩ := pencilL1_L2_gap_identities u v
  unfold OnMasterPencilQuartic at hq
  unfold OnMasterPencilCubic quarticToCubic pencilUInf pencilVInf
  dsimp
  have hf1 : gapB u v * gapC u v * (X - v ^ 2) / (X - u ^ 2) + pencilL1 u v =
      gapA u v * gapC u v * (X - (u + v) ^ 2) / (X - u ^ 2) := by
    rw [hL1]; unfold gapA gapB gapC; field_simp [hsub]; ring
  have hf2 : gapB u v * gapC u v * (X - v ^ 2) / (X - u ^ 2) + pencilL2 u v =
      gapA u v * gapB u v * (X - (u - v) ^ 2) / (X - u ^ 2) := by
    rw [hL2]; unfold gapA gapB gapC; field_simp [hsub]; ring
  rw [hf1, hf2]
  field_simp [hsub]
  rw [mul_pow, hq]; ring

/-- `cubicToQuartic` maps every point `(U, V)` of `E_{u,v}(ℚ)` with `U ≠ pencilUInf u v` back
onto `𝒬_{u,v}(ℚ)`. -/
theorem cubicToQuartic_on_quartic {u v U V : ℚ}
    (hc : OnMasterPencilCubic u v U V) (hU : U ≠ pencilUInf u v) :
    OnMasterPencilQuartic u v (cubicToQuartic u v U V).1 (cubicToQuartic u v U V).2 := by
  have hsub : U - pencilUInf u v ≠ 0 := sub_ne_zero.mpr hU
  obtain ⟨hL1, hL2, _⟩ := pencilL1_L2_gap_identities u v
  unfold OnMasterPencilCubic at hc
  unfold OnMasterPencilQuartic cubicToQuartic
  dsimp
  have hx1 : u ^ 2 + pencilVInf u v / (U - pencilUInf u v) - u ^ 2 =
      pencilVInf u v / (U - pencilUInf u v) := by ring
  have hx2 : u ^ 2 + pencilVInf u v / (U - pencilUInf u v) - v ^ 2 =
      gapA u v * U / (U - pencilUInf u v) := by
    field_simp [hsub]; unfold pencilVInf pencilUInf gapA; ring
  have hx3 : u ^ 2 + pencilVInf u v / (U - pencilUInf u v) - (u + v) ^ 2 =
      gapB u v * (U + pencilL1 u v) / (U - pencilUInf u v) := by
    field_simp [hsub]; rw [hL1]; unfold pencilVInf pencilUInf gapB; ring
  have hx4 : u ^ 2 + pencilVInf u v / (U - pencilUInf u v) - (u - v) ^ 2 =
      gapC u v * (U + pencilL2 u v) / (U - pencilUInf u v) := by
    field_simp [hsub]; rw [hL2]; unfold pencilVInf pencilUInf gapC; ring
  rw [hx1, hx2, hx3, hx4]
  field_simp [hsub]
  rw [mul_pow, hc]; unfold pencilVInf; ring

/-- Two-sided birational inverse theorem between `𝒬_{u,v} \ {(u^2, 0)}` and `E_{u,v} \ {P_∞}`
whenever `pencilVInf u v ≠ 0` (`AllDistinct`). -/
theorem master_pencil_birational_inverse {u v X W U V : ℚ}
    (hVinf : pencilVInf u v ≠ 0) (hX : X ≠ u ^ 2) (hU : U ≠ pencilUInf u v) :
    (quarticToCubic u v X W).1 ≠ pencilUInf u v ∧
      cubicToQuartic u v (quarticToCubic u v X W).1 (quarticToCubic u v X W).2 = (X, W) ∧
      (cubicToQuartic u v U V).1 ≠ u ^ 2 ∧
      quarticToCubic u v (cubicToQuartic u v U V).1 (cubicToQuartic u v U V).2 = (U, V) := by
  have hsubX : X - u ^ 2 ≠ 0 := sub_ne_zero.mpr hX
  have hsubU : U - pencilUInf u v ≠ 0 := sub_ne_zero.mpr hU
  have hdiffU : (quarticToCubic u v X W).1 - pencilUInf u v = pencilVInf u v / (X - u ^ 2) := by
    unfold quarticToCubic pencilUInf pencilVInf gapA; dsimp; field_simp [hsubX]; ring
  have hU_ne : (quarticToCubic u v X W).1 ≠ pencilUInf u v := by
    intro h0; rw [sub_eq_zero.mpr h0] at hdiffU
    exact div_ne_zero hVinf hsubX hdiffU.symm
  have hX_ne : (cubicToQuartic u v U V).1 ≠ u ^ 2 := by
    unfold cubicToQuartic; dsimp
    intro h0
    have : pencilVInf u v / (U - pencilUInf u v) = 0 := by linarith
    exact div_ne_zero hVinf hsubU this
  refine ⟨hU_ne, ?_, hX_ne, ?_⟩
  · unfold cubicToQuartic; rw [hdiffU]; unfold quarticToCubic
    ext
    · dsimp; field_simp [hVinf, hsubX]
    · dsimp; field_simp [hVinf, hsubX]; ring
  · unfold quarticToCubic cubicToQuartic; dsimp
    have h1 : u ^ 2 + pencilVInf u v / (U - pencilUInf u v) - u ^ 2 =
        pencilVInf u v / (U - pencilUInf u v) := by ring
    have h2 : u ^ 2 + pencilVInf u v / (U - pencilUInf u v) - v ^ 2 =
        gapA u v * U / (U - pencilUInf u v) := by
      field_simp [hsubU]; unfold pencilVInf pencilUInf gapA; ring
    rw [h1, h2]
    ext
    · dsimp; field_simp [hVinf, hsubU]; unfold pencilVInf pencilUInf; ring
    · dsimp; field_simp [hVinf, hsubU]; ring

/-- **2-Selmer Coset Alignment Theorem**: whenever `X - u^2 = w₁^2`, `X - v^2 = w₂^2`,
`X - (u + v)^2 = w₃^2`, and `X - (u - v)^2 = w₄^2` (`w₁ ≠ 0`), the image `(U, V) =
quarticToCubic u v X (w₁*w₂*w₃*w₄)` on `E_{u,v}(ℚ)` has the **exact same 2-descent square-classes**
`(U, U + L₁, U + L₂)` as the universal basepoint `P_∞ = (pencilUInf u v, pencilVInf u v)`. -/
theorem quarticToCubic_selmer_coset_alignment {u v X w₁ w₂ w₃ w₄ : ℚ}
    (hw₁ : w₁ ≠ 0)
    (h1 : X - u ^ 2 = w₁ ^ 2) (h2 : X - v ^ 2 = w₂ ^ 2)
    (h3 : X - (u + v) ^ 2 = w₃ ^ 2) (h4 : X - (u - v) ^ 2 = w₄ ^ 2) :
    let P := quarticToCubic u v X (w₁ * w₂ * w₃ * w₄)
    OnMasterPencilCubic u v P.1 P.2 ∧
      P.1 = pencilUInf u v * (w₂ / w₁) ^ 2 ∧
      P.1 + pencilL1 u v = (pencilUInf u v + pencilL1 u v) * (w₃ / w₁) ^ 2 ∧
      P.1 + pencilL2 u v = (pencilUInf u v + pencilL2 u v) * (w₄ / w₁) ^ 2 := by
  intro P
  have hX : X ≠ u ^ 2 := fun h0 => pow_ne_zero 2 hw₁ (by linarith)
  have hq : OnMasterPencilQuartic u v X (w₁ * w₂ * w₃ * w₄) := by
    unfold OnMasterPencilQuartic; rw [h1, h2, h3, h4]; ring
  obtain ⟨hL1, hL2, _⟩ := pencilL1_L2_gap_identities u v
  refine ⟨quarticToCubic_on_cubic hq hX, ?_, ?_, ?_⟩
  · dsimp only [P]; unfold quarticToCubic; dsimp; rw [h1, h2]; field_simp [hw₁]
  · dsimp only [P]; unfold quarticToCubic; dsimp
    have hf1 : pencilUInf u v * (X - v ^ 2) / (X - u ^ 2) + pencilL1 u v =
        (pencilUInf u v + pencilL1 u v) * (X - (u + v) ^ 2) / (X - u ^ 2) := by
      rw [hL1]; unfold pencilUInf gapA gapB gapC; field_simp [sub_ne_zero.mpr hX]; ring
    rw [hf1, h1, h3]; field_simp [hw₁]
  · dsimp only [P]; unfold quarticToCubic; dsimp
    have hf2 : pencilUInf u v * (X - v ^ 2) / (X - u ^ 2) + pencilL2 u v =
        (pencilUInf u v + pencilL2 u v) * (X - (u - v) ^ 2) / (X - u ^ 2) := by
      rw [hL2]; unfold pencilUInf gapA gapB gapC; field_simp [sub_ne_zero.mpr hX]; ring
    rw [hf2, h1, h4]; field_simp [hw₁]

end MagicSquared.Elliptic.MasterPencilEllipticCurve
