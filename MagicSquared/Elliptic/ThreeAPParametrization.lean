import MagicSquared.Core.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial and Rational Parametrization of the 3-AP Quadric and Congruent Curve Section

1. **Polynomial parametrization over `ℤ`**:
   `(m ^ 2 + 2 * m * n - n ^ 2) ^ 2 + (m ^ 2 - 2 * m * n - n ^ 2) ^ 2 = 2 * (m ^ 2 + n ^ 2) ^ 2`,
   with step `(m ^ 2 + 2 * m * n - n ^ 2) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 = 4 * m * n * (m ^ 2 - n ^ 2)`.
2. **Explicit section on `E_{4*t*(t^2 - 1)}`**:
   `t ↦ ((t ^ 2 + 1) ^ 2, (t ^ 2 + 1) * (t ^ 2 + 2 * t - 1) * (t ^ 2 - 2 * t - 1))` satisfies
   `Y(t) ^ 2 = X(t) ^ 3 - d(t) ^ 2 * X(t)` (`d(t) = 4 * t * (t ^ 2 - 1)`) with `Y(t) ≠ 0` over `ℚ`.
3. **Complete rational converse over `ℚ`**:
   Every `(x, y, z) : ℚ × ℚ × ℚ` with `y ≠ 0`, `x + y ≠ 0` (or `z + y ≠ 0`), and
   `x ^ 2 + z ^ 2 = 2 * y ^ 2` arises from a unique `t : ℚ` via `(m, n) = (1, t)`.
-/

namespace MagicSquared.Elliptic.ThreeAPParametrization

/-! ## 1. Homogeneous Polynomial Parametrization over `ℤ` -/

/-- Upper, center, lower root polynomials and step of the 3-AP quadric over `ℤ`. -/
def polyUpper (m n : ℤ) : ℤ := m ^ 2 + 2 * m * n - n ^ 2
def polyCenter (m n : ℤ) : ℤ := m ^ 2 + n ^ 2
def polyLower (m n : ℤ) : ℤ := m ^ 2 - 2 * m * n - n ^ 2
def polyStep (m n : ℤ) : ℤ := 4 * m * n * (m ^ 2 - n ^ 2)

/-- Over any commutative ring `R`, `(m^2 + 2*m*n - n^2, m^2 + n^2, m^2 - 2*m*n - n^2)` satisfies
the 3-AP quadric `X ^ 2 + Z ^ 2 = 2 * Y ^ 2`. -/
theorem three_ap_quadric_poly_ring {R : Type*} [CommRing R] (m n : R) :
    (m ^ 2 + 2 * m * n - n ^ 2) ^ 2 + (m ^ 2 - 2 * m * n - n ^ 2) ^ 2 =
      2 * (m ^ 2 + n ^ 2) ^ 2 := by ring

/-- Over `ℤ`, `(m^2 + 2*m*n - n^2)^2 + (m^2 - 2*m*n - n^2)^2 = 2 * (m^2 + n^2)^2`. -/
theorem three_ap_quadric_poly_int (m n : ℤ) :
    (m ^ 2 + 2 * m * n - n ^ 2) ^ 2 + (m ^ 2 - 2 * m * n - n ^ 2) ^ 2 =
      2 * (m ^ 2 + n ^ 2) ^ 2 := by ring

/-- Exact upper step identity over `ℤ`:
`(m^2 + 2*m*n - n^2)^2 - (m^2 + n^2)^2 = 4 * m * n * (m^2 - n^2)`. -/
theorem three_ap_upper_diff_int (m n : ℤ) :
    (m ^ 2 + 2 * m * n - n ^ 2) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 =
      4 * m * n * (m ^ 2 - n ^ 2) := by ring

/-- Exact lower step identity over `ℤ`:
`(m^2 + n^2)^2 - (m^2 - 2*m*n - n^2)^2 = 4 * m * n * (m^2 - n^2)`. -/
theorem three_ap_lower_diff_int (m n : ℤ) :
    (m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 - 2 * m * n - n ^ 2) ^ 2 =
      4 * m * n * (m ^ 2 - n ^ 2) := by ring

/-- Bundled 3-AP identity over `ℤ` for `(polyLower m n, polyCenter m n, polyUpper m n)` with
common difference `polyStep m n = 4 * m * n * (m ^ 2 - n ^ 2)`. -/
theorem poly_three_ap_summary_int (m n : ℤ) :
    (polyUpper m n) ^ 2 + (polyLower m n) ^ 2 = 2 * (polyCenter m n) ^ 2 ∧
      (polyUpper m n) ^ 2 - (polyCenter m n) ^ 2 = polyStep m n ∧
      (polyCenter m n) ^ 2 - (polyLower m n) ^ 2 = polyStep m n := by
  unfold polyUpper polyCenter polyLower polyStep
  exact ⟨by ring, by ring, by ring⟩

/-! ## 2. Explicit Section `t ↦ (X(t), Y(t))` on `E_{4*t*(t^2 - 1)}` -/

/-- Integral congruent-curve step `d(t) = 4 * t * (t ^ 2 - 1)` and section `(X(t), Y(t))`. -/
def curveStepInt (t : ℤ) : ℤ := 4 * t * (t ^ 2 - 1)
def curveXInt (t : ℤ) : ℤ := (t ^ 2 + 1) ^ 2
def curveYInt (t : ℤ) : ℤ := (t ^ 2 + 1) * (t ^ 2 + 2 * t - 1) * (t ^ 2 - 2 * t - 1)

/-- Over `ℤ`, `(curveXInt t, curveYInt t)` lies on `E_{4*t*(t^2 - 1)}`. -/
theorem curve_section_int (t : ℤ) :
    curveYInt t ^ 2 = curveXInt t ^ 3 - curveStepInt t ^ 2 * curveXInt t := by
  unfold curveYInt curveXInt curveStepInt; ring

/-- Rational congruent-curve step `d(t) = 4 * t * (t ^ 2 - 1)` and section `(X(t), Y(t))`. -/
def curveStep (t : ℚ) : ℚ := 4 * t * (t ^ 2 - 1)
def curveX (t : ℚ) : ℚ := (t ^ 2 + 1) ^ 2
def curveY (t : ℚ) : ℚ := (t ^ 2 + 1) * (t ^ 2 + 2 * t - 1) * (t ^ 2 - 2 * t - 1)

/-- Over `ℚ`, `t ↦ (curveX t, curveY t)` satisfies `Y(t)^2 = X(t)^3 - d(t)^2 * X(t)`
on `E_{4*t*(t^2 - 1)}` (`d(t) = 4 * t * (t ^ 2 - 1)`). -/
theorem curve_section_rat (t : ℚ) :
    curveY t ^ 2 = curveX t ^ 3 - curveStep t ^ 2 * curveX t := by
  unfold curveY curveX curveStep; ring

/-- Inline explicit form of the rational section identity on `E_{4*t*(t^2 - 1)}`. -/
theorem curve_section_rat_explicit (t : ℚ) :
    ((t ^ 2 + 1) * (t ^ 2 + 2 * t - 1) * (t ^ 2 - 2 * t - 1)) ^ 2 =
      ((t ^ 2 + 1) ^ 2) ^ 3 - (4 * t * (t ^ 2 - 1)) ^ 2 * (t ^ 2 + 1) ^ 2 := by ring

private theorem nat_even_of_sq_eq_two_mul {a k : ℕ} (h : a ^ 2 = 2 * k) : a = 2 * (a / 2) := by
  obtain ⟨q, rfl | rfl⟩ : ∃ q, a = 2 * q ∨ a = 2 * q + 1 := ⟨a / 2, by omega⟩
  · omega
  · exfalso
    have hsq : (2 * q + 1) ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by ring
    omega

private theorem int_natAbs_sq (z : ℤ) : (z.natAbs : ℤ) ^ 2 = z ^ 2 := by
  obtain ⟨m, h | h⟩ : ∃ m : ℕ, z = (m : ℤ) ∨ z = -(m : ℤ) := ⟨z.natAbs, Int.natAbs_eq z⟩
  · have hm : z.natAbs = m := by omega
    rw [hm, h]
  · have hm : z.natAbs = m := by omega
    rw [hm, h]; ring

/-- `2` is not the square of any rational number (`∀ r : ℚ, r ^ 2 ≠ 2`). -/
theorem rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro hr
  have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by rw [Rat.num_div_den r, hr]
  have hq_mul : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    field_simp [hden_ne] at hq; linarith
  have hz : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq_mul
  have hnat_z : (r.num.natAbs : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := (int_natAbs_sq r.num).trans hz
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by exact_mod_cast hnat_z
  set a := r.num.natAbs
  set b := r.den
  have ha : a = 2 * (a / 2) := nat_even_of_sq_eq_two_mul hnat
  have hb_sq : b ^ 2 = 2 * (a / 2) ^ 2 := by
    have h4 : 4 * (a / 2) ^ 2 = 2 * b ^ 2 := by
      calc 4 * (a / 2) ^ 2 = (2 * (a / 2)) ^ 2 := by ring
        _ = a ^ 2 := by rw [← ha]
        _ = 2 * b ^ 2 := hnat
    omega
  have hb : b = 2 * (b / 2) := nat_even_of_sq_eq_two_mul hb_sq
  have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨a / 2, ha⟩ ⟨b / 2, hb⟩
  rw [r.reduced] at h2g
  omega

/-- Over `ℚ`, `curveY t ≠ 0` for every `t : ℚ`, so `(curveX t, curveY t)` is always a
non-2-torsion point with positive square abscissa `(t ^ 2 + 1) ^ 2`. -/
theorem curveY_ne_zero (t : ℚ) : curveY t ≠ 0 := by
  unfold curveY
  have h1 : t ^ 2 + 1 ≠ 0 := by have := sq_nonneg t; linarith
  have h2 : t ^ 2 + 2 * t - 1 ≠ 0 := by
    intro h0
    apply rat_sq_ne_two (t + 1)
    have hid : (t + 1) ^ 2 - 2 = t ^ 2 + 2 * t - 1 := by ring
    linarith
  have h3 : t ^ 2 - 2 * t - 1 ≠ 0 := by
    intro h0
    apply rat_sq_ne_two (t - 1)
    have hid : (t - 1) ^ 2 - 2 = t ^ 2 - 2 * t - 1 := by ring
    linarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Pre-duplication generator `P₀(t) = (4 * t * (t + 1) ^ 2, 16 * t ^ 2 * (t + 1) ^ 2)` on
`E_{4*t*(t^2 - 1)}` whose Bachet duplication abscissa equals `curveX t = (t ^ 2 + 1) ^ 2`. -/
def halfPointX (t : ℚ) : ℚ := 4 * t * (t + 1) ^ 2

/-- Ordinate of the pre-duplication generator `P₀(t)` on `E_{4*t*(t^2 - 1)}`. -/
def halfPointY (t : ℚ) : ℚ := 16 * t ^ 2 * (t + 1) ^ 2

/-- `P₀(t) = (halfPointX t, halfPointY t)` lies on `E_{4*t*(t^2 - 1)}`, and for `t ≠ 0`, `t ≠ -1`
its Bachet duplication abscissa `((X₀^2 + d^2) / (2 * Y₀))^2` equals `curveX t = (t^2 + 1)^2`. -/
theorem halfPoint_duplicates_to_curveX (t : ℚ) :
    halfPointY t ^ 2 = halfPointX t ^ 3 - curveStep t ^ 2 * halfPointX t ∧
      (t ≠ 0 → t ≠ -1 →
        ((halfPointX t ^ 2 + curveStep t ^ 2) / (2 * halfPointY t)) ^ 2 = curveX t) := by
  refine ⟨by unfold halfPointY halfPointX curveStep; ring, ?_⟩
  intro ht0 ht1
  unfold halfPointX halfPointY curveStep curveX
  have htp1 : t + 1 ≠ 0 := fun h => ht1 (by linarith)
  have hden : (2 : ℚ) * (16 * t ^ 2 * (t + 1) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0)) (pow_ne_zero 2 htp1))
  field_simp [hden, ht0, htp1]; ring

/-! ## 3. Complete Rational Parametrization and Uniqueness Converse over `ℚ` -/

/-- Rational 3-AP coordinates `x(y, t), z(y, t)` (`(m, n) = (1, t)`) and inverse `t(x, y, z)`. -/
def ratParamX (y t : ℚ) : ℚ := y * (1 + 2 * t - t ^ 2) / (1 + t ^ 2)
def ratParamZ (y t : ℚ) : ℚ := y * (1 - 2 * t - t ^ 2) / (1 + t ^ 2)
def ratParamInv (x y z : ℚ) : ℚ := (x - z) / (x + z + 2 * y)

theorem one_add_sq_pos (t : ℚ) : 0 < 1 + t ^ 2 := by have := sq_nonneg t; linarith
theorem one_add_sq_ne_zero (t : ℚ) : 1 + t ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos t)

/-- Forward rational parametrization: `(ratParamX y t, y, ratParamZ y t)` satisfies `x^2 + z^2 = 2*y^2`. -/
theorem ratParam_quadric (y t : ℚ) : (ratParamX y t) ^ 2 + (ratParamZ y t) ^ 2 = 2 * y ^ 2 := by
  unfold ratParamX ratParamZ; have hden := one_add_sq_ne_zero t; field_simp [hden]; ring

/-- Common difference of the rational 3-AP `((ratParamX y t)^2, y^2, (ratParamZ y t)^2)`. -/
theorem ratParam_common_diff (y t : ℚ) :
    (ratParamZ y t) ^ 2 - y ^ 2 = y ^ 2 * (4 * t * (t ^ 2 - 1)) / (1 + t ^ 2) ^ 2 ∧
      y ^ 2 - (ratParamX y t) ^ 2 = y ^ 2 * (4 * t * (t ^ 2 - 1)) / (1 + t ^ 2) ^ 2 := by
  unfold ratParamX ratParamZ; have hden := one_add_sq_ne_zero t; constructor <;> (field_simp [hden]; ring)

theorem ratParamX_sub_ratParamZ (y t : ℚ) : ratParamX y t - ratParamZ y t = 4 * y * t / (1 + t ^ 2) := by
  unfold ratParamX ratParamZ; have hden := one_add_sq_ne_zero t; field_simp [hden]; ring

theorem ratParamX_add_ratParamZ_add_two (y t : ℚ) :
    ratParamX y t + ratParamZ y t + 2 * y = 4 * y / (1 + t ^ 2) := by
  unfold ratParamX ratParamZ; have hden := one_add_sq_ne_zero t; field_simp [hden]; ring

/-- For `y ≠ 0`, `(ratParamX y t, y, ratParamZ y t)` never hits the missing basepoint `(-y, y, -y)`. -/
theorem ratParam_avoids_basepoint {y : ℚ} (hy : y ≠ 0) (t : ℚ) :
    ratParamX y t + y ≠ 0 ∨ ratParamZ y t + y ≠ 0 := by
  by_contra h
  push_neg at h
  rcases h with ⟨hx, hz⟩
  have hsum : ratParamX y t + ratParamZ y t + 2 * y = 0 := by linarith
  rw [ratParamX_add_ratParamZ_add_two] at hsum
  exact div_ne_zero (mul_ne_zero (by norm_num) hy) (one_add_sq_ne_zero t) hsum

/-- Left-inverse law: for `y ≠ 0`, `ratParamInv` recovers `t` from `(ratParamX y t, y, ratParamZ y t)`. -/
theorem ratParamInv_of_ratParam {y : ℚ} (hy : y ≠ 0) (t : ℚ) :
    ratParamInv (ratParamX y t) y (ratParamZ y t) = t := by
  unfold ratParamInv
  rw [ratParamX_sub_ratParamZ, ratParamX_add_ratParamZ_add_two]
  have hden : 1 + t ^ 2 ≠ 0 := one_add_sq_ne_zero t
  have h4y : 4 * y ≠ 0 := mul_ne_zero (by norm_num) hy
  field_simp [hden, h4y]

/-- Injectivity of `t ↦ (ratParamX y t, ratParamZ y t)` when `y ≠ 0`. -/
theorem ratParam_injective {y t₁ t₂ : ℚ} (hy : y ≠ 0)
    (hx : ratParamX y t₁ = ratParamX y t₂) (hz : ratParamZ y t₁ = ratParamZ y t₂) :
    t₁ = t₂ := by
  calc t₁ = ratParamInv (ratParamX y t₁) y (ratParamZ y t₁) := (ratParamInv_of_ratParam hy t₁).symm
    _ = ratParamInv (ratParamX y t₂) y (ratParamZ y t₂) := by rw [hx, hz]
    _ = t₂ := ratParamInv_of_ratParam hy t₂

/-- Key quadric identity relating the tangent-line denominator `x + z + 2 * y` to `(x + y)^2 + (z + y)^2`. -/
theorem quadric_tangent_denom_eq {x y z : ℚ} (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    2 * y * (x + z + 2 * y) = (x + y) ^ 2 + (z + y) ^ 2 := by
  calc 2 * y * (x + z + 2 * y) = 2 * y ^ 2 + (2 * x * y + 2 * z * y + 2 * y ^ 2) := by ring
    _ = (x ^ 2 + z ^ 2) + (2 * x * y + 2 * z * y + 2 * y ^ 2) := by rw [← hquad]
    _ = (x + y) ^ 2 + (z + y) ^ 2 := by ring

/-- Whenever `x ^ 2 + z ^ 2 = 2 * y ^ 2` and `x + y ≠ 0 ∨ z + y ≠ 0`, `x + z + 2 * y ≠ 0`. -/
theorem quadric_tangent_denom_ne_zero {x y z : ℚ}
    (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) (hne : x + y ≠ 0 ∨ z + y ≠ 0) :
    x + z + 2 * y ≠ 0 := by
  intro hd
  have hsum : (x + y) ^ 2 + (z + y) ^ 2 = 0 := by
    rw [← quadric_tangent_denom_eq hquad, hd, mul_zero]
  have h1 : 0 ≤ (x + y) ^ 2 := sq_nonneg (x + y)
  have h2 : 0 ≤ (z + y) ^ 2 := sq_nonneg (z + y)
  have hx0 : x + y = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz0 : z + y = 0 := sq_eq_zero_iff.mp (by linarith)
  rcases hne with hnx | hnz
  · exact hnx hx0
  · exact hnz hz0

/-- Right-inverse reconstruction: for any `(x, y, z) : ℚ × ℚ × ℚ` with `y ≠ 0`,
`x + y ≠ 0 ∨ z + y ≠ 0`, and `x ^ 2 + z ^ 2 = 2 * y ^ 2`, setting `t = ratParamInv x y z`
reconstructs both `x = ratParamX y t` and `z = ratParamZ y t`. -/
theorem ratParam_of_quadric {x y z : ℚ} (hy : y ≠ 0)
    (hne : x + y ≠ 0 ∨ z + y ≠ 0) (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    x = ratParamX y (ratParamInv x y z) ∧ z = ratParamZ y (ratParamInv x y z) := by
  set D := x + z + 2 * y
  have hD : D ≠ 0 := quadric_tangent_denom_ne_zero hquad hne
  have hden_poly : D ^ 2 + (x - z) ^ 2 = 4 * y * D := by
    have hid : (x + z + 2 * y) ^ 2 + (x - z) ^ 2 - 4 * y * (x + z + 2 * y) =
        2 * (x ^ 2 + z ^ 2 - 2 * y ^ 2) := by ring
    dsimp [D]; linarith
  have hnumX_poly : D ^ 2 + 2 * D * (x - z) - (x - z) ^ 2 = 4 * x * D := by
    have hid : (x + z + 2 * y) ^ 2 + 2 * (x + z + 2 * y) * (x - z) - (x - z) ^ 2 -
        4 * x * (x + z + 2 * y) = -2 * (x ^ 2 + z ^ 2 - 2 * y ^ 2) := by ring
    dsimp [D]; linarith
  have hnumZ_poly : D ^ 2 - 2 * D * (x - z) - (x - z) ^ 2 = 4 * z * D := by
    have hid : (x + z + 2 * y) ^ 2 - 2 * (x + z + 2 * y) * (x - z) - (x - z) ^ 2 -
        4 * z * (x + z + 2 * y) = -2 * (x ^ 2 + z ^ 2 - 2 * y ^ 2) := by ring
    dsimp [D]; linarith
  have hden_div : 1 + ((x - z) / D) ^ 2 = (D ^ 2 + (x - z) ^ 2) / D ^ 2 := by field_simp [hD]
  have hnumX_div : 1 + 2 * ((x - z) / D) - ((x - z) / D) ^ 2 =
      (D ^ 2 + 2 * D * (x - z) - (x - z) ^ 2) / D ^ 2 := by field_simp [hD]; ring
  have hnumZ_div : 1 - 2 * ((x - z) / D) - ((x - z) / D) ^ 2 =
      (D ^ 2 - 2 * D * (x - z) - (x - z) ^ 2) / D ^ 2 := by field_simp [hD]; ring
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have h4yD : 4 * y * D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hy) hD
  constructor
  · unfold ratParamX ratParamInv
    change x = y * (1 + 2 * ((x - z) / D) - ((x - z) / D) ^ 2) / (1 + ((x - z) / D) ^ 2)
    rw [hnumX_div, hden_div, hnumX_poly, hden_poly]
    field_simp [hD, hD2, hy, h4yD]; ring
  · unfold ratParamZ ratParamInv
    change z = y * (1 - 2 * ((x - z) / D) - ((x - z) / D) ^ 2) / (1 + ((x - z) / D) ^ 2)
    rw [hnumZ_div, hden_div, hnumZ_poly, hden_poly]
    field_simp [hD, hD2, hy, h4yD]; ring

/-- **Main Rational Converse (Card 4L)**: Every `(x, y, z) : ℚ × ℚ × ℚ` with `y ≠ 0`,
`x + y ≠ 0 ∨ z + y ≠ 0`, and `x ^ 2 + z ^ 2 = 2 * y ^ 2` arises from a **unique** `t : ℚ`
via `x = ratParamX y t` and `z = ratParamZ y t`. -/
theorem existsUnique_rat_param_of_quadric {x y z : ℚ} (hy : y ≠ 0)
    (hne : x + y ≠ 0 ∨ z + y ≠ 0) (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    ∃! t : ℚ, x = ratParamX y t ∧ z = ratParamZ y t := by
  refine ⟨ratParamInv x y z, ratParam_of_quadric hy hne hquad, ?_⟩
  rintro t ⟨rfl, rfl⟩
  exact (ratParamInv_of_ratParam hy t).symm

/-- Specialization under `x + y ≠ 0`: every `(x, y, z) : ℚ × ℚ × ℚ` with `y ≠ 0`, `x + y ≠ 0`,
and `x ^ 2 + z ^ 2 = 2 * y ^ 2` arises from a unique `t : ℚ` (`t = (y - z) / (x + y)`). -/
theorem existsUnique_rat_param_of_add_left_ne_zero {x y z : ℚ} (hy : y ≠ 0)
    (hx : x + y ≠ 0) (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    (∃! t : ℚ, x = ratParamX y t ∧ z = ratParamZ y t) ∧
      ratParamInv x y z = (y - z) / (x + y) := by
  refine ⟨existsUnique_rat_param_of_quadric hy (Or.inl hx) hquad, ?_⟩
  have hD : x + z + 2 * y ≠ 0 := quadric_tangent_denom_ne_zero hquad (Or.inl hx)
  unfold ratParamInv
  field_simp [hD, hx]
  have hid : (x - z) * (x + y) - (y - z) * (x + z + 2 * y) = x ^ 2 + z ^ 2 - 2 * y ^ 2 := by ring
  linarith

/-- Specialization under `z + y ≠ 0`: every `(x, y, z) : ℚ × ℚ × ℚ` with `y ≠ 0`, `z + y ≠ 0`,
and `x ^ 2 + z ^ 2 = 2 * y ^ 2` arises from a unique `t : ℚ` (`t = (x - y) / (z + y)`). -/
theorem existsUnique_rat_param_of_add_right_ne_zero {x y z : ℚ} (hy : y ≠ 0)
    (hz : z + y ≠ 0) (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    (∃! t : ℚ, x = ratParamX y t ∧ z = ratParamZ y t) ∧
      ratParamInv x y z = (x - y) / (z + y) := by
  refine ⟨existsUnique_rat_param_of_quadric hy (Or.inr hz) hquad, ?_⟩
  have hD : x + z + 2 * y ≠ 0 := quadric_tangent_denom_ne_zero hquad (Or.inr hz)
  unfold ratParamInv
  field_simp [hD, hz]
  have hid : (x - z) * (z + y) - (x - y) * (x + z + 2 * y) =
      -(x ^ 2 + z ^ 2 - 2 * y ^ 2) := by ring
  linarith

/-- Full projective dichotomy on `x ^ 2 + z ^ 2 = 2 * y ^ 2` (`y ≠ 0`): either `(x, z) = (-y, -y)`
(the unique point at infinity `t = ∞`) or `(x, y, z)` arises from a unique `t : ℚ`. -/
theorem quadric_dichotomy_rat {x y z : ℚ} (hy : y ≠ 0) (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    (x = -y ∧ z = -y) ∨ (∃! t : ℚ, x = ratParamX y t ∧ z = ratParamZ y t) := by
  by_cases hx : x + y = 0
  · by_cases hz : z + y = 0
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (existsUnique_rat_param_of_quadric hy (Or.inr hz) hquad)
  · exact Or.inr (existsUnique_rat_param_of_quadric hy (Or.inl hx) hquad)

/-- Homogeneous `ℙ¹(ℚ)` completeness: every rational point `(x, y, z)` on `x ^ 2 + z ^ 2 = 2 * y ^ 2`
with `y ≠ 0` (with zero exceptions) arises from some `(m, n) : ℚ × ℚ` with `m ^ 2 + n ^ 2 ≠ 0`. -/
theorem exists_homogeneous_rat_param_of_quadric {x y z : ℚ} (hy : y ≠ 0)
    (hquad : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    ∃ m n : ℚ, m ^ 2 + n ^ 2 ≠ 0 ∧
      x = y * (m ^ 2 + 2 * m * n - n ^ 2) / (m ^ 2 + n ^ 2) ∧
      z = y * (m ^ 2 - 2 * m * n - n ^ 2) / (m ^ 2 + n ^ 2) := by
  rcases quadric_dichotomy_rat hy hquad with ⟨rfl, rfl⟩ | ⟨t, ⟨rfl, rfl⟩, _⟩
  · exact ⟨0, 1, by norm_num, by ring, by ring⟩
  · refine ⟨1, t, ?_, ?_, ?_⟩
    · have h1 : (1 : ℚ) ^ 2 + t ^ 2 = 1 + t ^ 2 := by ring
      rw [h1]; exact one_add_sq_ne_zero t
    · unfold ratParamX; ring
    · unfold ratParamZ; ring

end MagicSquared.Elliptic.ThreeAPParametrization
