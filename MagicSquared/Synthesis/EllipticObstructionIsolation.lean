import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Elliptic.HomogeneousTwoCover
import MagicSquared.Elliptic.SquareAndDoubleSquareTwists
import MagicSquared.Elliptic.FourTorsionAbsence
import MagicSquared.Descent.NoEqualStepSquarefreeCores
import MagicSquared.Literature.FourCongruentStepsWitness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Elliptic Obstruction Isolation (`EllipticObstructionIsolation`)

This synthesis module unites Divisions 4, 6, and 8 to isolate the exact elliptic-curve obstruction
to a `3 × 3` magic square of 9 distinct positive squares (`IsMagicSquareOfSquares S`):
- **(a)** `(u, v, u + v, u - v)` **can** all 4 be congruent numbers with non-2-torsion
  square-abscissa rational points and doubled points `[2]Q_k` at distinct abscissas
  (`FourCongruentStepsWitness`, `UncoupledDoubledAbscissaRat`).
- **(b)** None of the 4 curves can be `E_{k^2}` or `E_{2*k^2}` (`k ≠ 0`), nor share a quadratic
  twist pattern `(A, A, B, B)` (`SquareAndDoubleSquareTwists`, `NoEqualStepSquarefreeCores`).
- **(c)** `E_d(ℚ)[2^∞] = E_d(ℚ)[2]`: no rational 4-torsion or higher 2-power torsion (`FourTorsionAbsence`).
- **(d)** `IsMagicSquareOfSquares` is obstructed specifically by requiring a **single shared
  abscissa `X = c^2`** across all 4 curves (`exists_magic_iff_shared_doubled_abscissa`,
  `elliptic_obstruction_isolation_theorem`).
-/

namespace MagicSquared.Synthesis.EllipticObstructionIsolation

open MagicSquared.Elliptic.CongruentCurve
  (IsNonTwoTorsionPoint OnCongruentCurveRat IsNonTwoTorsionPointRat
   exists_normalized_four_congruent_curves_of_magic)
open MagicSquared.Elliptic.DuplicationFormula
  (X2 Y2 dupRoot dupSubRoot dupAddRoot X2_eq_sq X2_eq_dupRoot_sq X2_sub_eq_sq X2_add_eq_sq)
open MagicSquared.Elliptic.HomogeneousTwoCover
  (FourCoupledTwoCovers isMagicSquareOfSquares_lucas_iff_four_twoCovers)
open MagicSquared.Elliptic.FourTorsionAbsence
  (iterDup no_rational_four_torsion_on_congruent_curve
   no_higher_two_power_torsion_on_congruent_curve dupSubRoot_ne_zero dupAddRoot_ne_zero)
open MagicSquared.Elliptic.SquareAndDoubleSquareTwists
  (square_twist_no_non_two_torsion_rat double_square_twist_no_non_two_torsion_rat
   no_lucas_step_rat_square_or_double_square)
open MagicSquared.Descent.NoEqualStepSquarefreeCores
  (SameTwistClassRat CurveScalingIsoRat no_twist_pattern_AABB_unsigned no_twist_pattern_AABB_rat)
open MagicSquared.Literature.FourCongruentStepsWitness
  (normalized_lucas_allDistinct alpha6 point6 point6_spec alpha7 point7 point7_spec
   alpha13 point13 point13_spec alpha20 point20 point20_spec four_congruent_steps_13_7)

/-! ## 1. Exact Point-Halving on `E_d(ℚ)` and Denominator Clearing -/

/-- Abscissa `(c + x) * (c + z)` of `Q ∈ E_d(ℚ)` satisfying `[2]Q = (c^2, c*x*z)`. -/
def halveX (c x z : ℚ) : ℚ := (c + x) * (c + z)

/-- Ordinate `(x + z)^2 * (2*c + x + z) / 2` of `Q ∈ E_d(ℚ)` satisfying `[2]Q = (c^2, c*x*z)`. -/
def halveY (c x z : ℚ) : ℚ := (x + z) ^ 2 * (2 * c + x + z) / 2

/-- **2-Descent Point-Halving Lemma**: every positive 3-AP of rational squares `(x^2, c^2, z^2)`
with step `d` arises as the doubled abscissa `X2 d (halveX c x z) (halveY c x z) = c^2` of a
non-2-torsion rational point on `E_d(ℚ)`. -/
theorem halvePoint_spec {d c x z : ℚ}
    (hc : 0 < c) (hx : 0 < x) (hz : 0 < z)
    (hm : c ^ 2 - d = x ^ 2) (hp : c ^ 2 + d = z ^ 2) :
    IsNonTwoTorsionPointRat d (halveX c x z) (halveY c x z) ∧
    X2 d (halveX c x z) (halveY c x z) = c ^ 2 := by
  have hd : d = c ^ 2 - x ^ 2 := by linarith
  have hsum : x ^ 2 + z ^ 2 - 2 * c ^ 2 = 0 := by linarith
  have hY_pos : 0 < halveY c x z := by
    unfold halveY
    exact div_pos (mul_pos (sq_pos_of_pos (add_pos hx hz)) (by linarith)) (by norm_num)
  have hY_ne : halveY c x z ≠ 0 := ne_of_gt hY_pos
  have hcurve : OnCongruentCurveRat d (halveX c x z) (halveY c x z) := by
    unfold OnCongruentCurveRat halveX halveY
    rw [hd]
    linear_combination
      (1 / 4) * (4 * c ^ 3 * x + 10 * c ^ 2 * x ^ 2 + 8 * c * x ^ 3 + x ^ 4 + z ^ 4 +
        z ^ 3 * (4 * c + 6 * x) + z ^ 2 * (6 * c ^ 2 + 20 * c * x + 14 * x ^ 2) +
        z * (4 * c ^ 3 + 16 * c ^ 2 * x + 24 * c * x ^ 2 + 10 * x ^ 3)) * hsum
  have hdup : dupRoot d (halveX c x z) (halveY c x z) = c := by
    unfold dupRoot
    rw [div_eq_iff (mul_ne_zero two_ne_zero hY_ne)]
    unfold halveX halveY
    rw [hd]
    linear_combination (-c ^ 2 - c * x - c * z + x ^ 2) * hsum
  exact ⟨⟨hcurve, hY_ne⟩, by rw [X2_eq_dupRoot_sq, hdup]⟩

private theorem exists_int_eq_mul_of_den_dvd (q : ℚ) {D : ℕ} (hdvd : q.den ∣ D) :
    ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q := by
  rcases hdvd with ⟨m, rfl⟩
  refine ⟨(m : ℤ) * q.num, ?_⟩
  have hnum : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp q.num_div_den
  push_cast
  rw [hnum]
  ring

private theorem clear_rat_twoCover_pair {d : ℤ} {X β γ : ℚ}
    (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hm : X - (d : ℚ) = β ^ 2) (hp : X + (d : ℚ) = γ ^ 2)
    {D : ℕ} (hD : 0 < D) {A : ℤ} (hAX : (A : ℚ) ^ 2 = (D : ℚ) ^ 2 * X)
    (hdB : β.den ∣ D) (hdG : γ.den ∣ D) :
    IsPosSquare (A ^ 2 - (D : ℤ) ^ 2 * d) ∧ IsPosSquare (A ^ 2 + (D : ℤ) ^ 2 * d) := by
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  obtain ⟨B, hB⟩ := exists_int_eq_mul_of_den_dvd β hdB
  obtain ⟨G, hG⟩ := exists_int_eq_mul_of_den_dvd γ hdG
  have hB_ne : B ≠ 0 := fun h0 => mul_ne_zero hDQ hβ (by rw [← hB, h0]; simp)
  have hG_ne : G ≠ 0 := fun h0 => mul_ne_zero hDQ hγ (by rw [← hG, h0]; simp)
  have hmZ : A ^ 2 - (D : ℤ) ^ 2 * d = B ^ 2 := Int.cast_injective (α := ℚ) (by
    push_cast; rw [hAX, hB]; linear_combination (D : ℚ) ^ 2 * hm)
  have hpZ : A ^ 2 + (D : ℤ) ^ 2 * d = G ^ 2 := Int.cast_injective (α := ℚ) (by
    push_cast; rw [hAX, hG]; linear_combination (D : ℚ) ^ 2 * hp)
  exact ⟨⟨by rw [hmZ]; exact sq_pos_of_ne_zero hB_ne, B, hmZ⟩,
         ⟨by rw [hpZ]; exact sq_pos_of_ne_zero hG_ne, G, hpZ⟩⟩

/-! ## 2. Uncoupled vs. Shared-Abscissa Four-Curve Predicates -/

/-- Uncoupled 4-curve doubled-abscissa system at distinct abscissas `[X_1, X_2, X_3, X_4]`. -/
def UncoupledDoubledAbscissaRat : Prop :=
  ∃ (u v : ℤ) (X₁ X₂ X₃ X₄ : ℚ) (Q₁ Q₂ Q₃ Q₄ : ℚ × ℚ),
    0 < v ∧ v < u ∧ u ≠ 2 * v ∧ [X₁, X₂, X₃, X₄].Nodup ∧
    IsNonTwoTorsionPointRat (u : ℚ) Q₁.1 Q₁.2 ∧
    IsNonTwoTorsionPointRat (v : ℚ) Q₂.1 Q₂.2 ∧
    IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2 ∧
    IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2 ∧
    X2 (u : ℚ) Q₁.1 Q₁.2 = X₁ ∧ X2 (v : ℚ) Q₂.1 Q₂.2 = X₂ ∧
    X2 ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2 = X₃ ∧ X2 ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2 = X₄

/-- Shared-abscissa 4-curve doubled system over `ℚ` (zero grid predicates): all four doubled points
`[2]Q_k` on `(E_u, E_v, E_{u+v}, E_{u-v})` (`0 < v < u`, `u ≠ 2*v`) share a single abscissa `X`. -/
def SharedDoubledAbscissaRat : Prop :=
  ∃ (u v : ℤ) (X : ℚ) (Q₁ Q₂ Q₃ Q₄ : ℚ × ℚ),
    0 < v ∧ v < u ∧ u ≠ 2 * v ∧
    IsNonTwoTorsionPointRat (u : ℚ) Q₁.1 Q₁.2 ∧
    IsNonTwoTorsionPointRat (v : ℚ) Q₂.1 Q₂.2 ∧
    IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2 ∧
    IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2 ∧
    X2 (u : ℚ) Q₁.1 Q₁.2 = X ∧ X2 (v : ℚ) Q₂.1 Q₂.2 = X ∧
    X2 ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2 = X ∧ X2 ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2 = X

/-- Shared-abscissa 4-curve 2-covering system over `ℤ` sharing center root `0 < c`. -/
def SharedTwoCoverAbscissaInt : Prop :=
  ∃ (c : ℕ) (u v : ℤ), 0 < c ∧ 0 < v ∧ v < u ∧ u ≠ 2 * v ∧ FourCoupledTwoCovers (c : ℤ) u v

/-- **Unconditional Existence of the Uncoupled System** at `(u, v) = (2880, 2016)` with doubled
square abscissas `[82², 65², 145², 30²]`. -/
theorem uncoupled_doubled_abscissa_exists : UncoupledDoubledAbscissaRat := by
  have h1 := halvePoint_spec (d := 2880) (c := 82) (x := 62) (z := 98)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := halvePoint_spec (d := 2016) (c := 65) (x := 47) (z := 79)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := halvePoint_spec (d := ((2880 + 2016 : ℤ) : ℚ)) (c := 145) (x := 127) (z := 161)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := halvePoint_spec (d := ((2880 - 2016 : ℤ) : ℚ)) (c := 30) (x := 6) (z := 42)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨2880, 2016, 82 ^ 2, 65 ^ 2, 145 ^ 2, 30 ^ 2,
    (halveX 82 62 98, halveY 82 62 98), (halveX 65 47 79, halveY 65 47 79),
    (halveX 145 127 161, halveY 145 127 161), (halveX 30 6 42, halveY 30 6 42),
    by norm_num, by norm_num, by norm_num, by norm_num,
    h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2⟩

/-- Forward reduction from `IsMagicSquareOfSquares S` to `SharedTwoCoverAbscissaInt`. -/
theorem shared_twoCover_int_of_exists_magic
    (hex : ∃ S : Square3x3, IsMagicSquareOfSquares S) : SharedTwoCoverAbscissaInt := by
  rcases hex with ⟨S, hS⟩
  obtain ⟨R, hRpos, _, hRmag, _⟩ := exists_primitive_divisor_of_magic S hS
  obtain ⟨C, u, v, hv, hvu, hu2v, hluc, hcen⟩ :=
    exists_normalized_lucas_of_magic R.toSquare hRmag
  have hC : C = (R.r11 : ℤ) ^ 2 := hcen
  rw [hC] at hluc
  have hc : 0 < R.r11 := hRpos.2.2.2.2.1
  exact ⟨R.r11, u, v, hc, hv, hvu, hu2v,
    (isMagicSquareOfSquares_lucas_iff_four_twoCovers hc u v).mp hluc⟩

/-- Lift from `SharedTwoCoverAbscissaInt` to `SharedDoubledAbscissaRat` at `X = (c : ℚ) ^ 2`. -/
theorem shared_doubled_rat_of_shared_twoCover_int
    (h : SharedTwoCoverAbscissaInt) : SharedDoubledAbscissaRat := by
  rcases h with ⟨c, u, v, hc, hv, hvu, hu2v, _,
    ⟨β₁, γ₁, ⟨hm₁, hp₁⟩, _, _, hβ₁, hγ₁⟩, ⟨β₂, γ₂, ⟨hm₂, hp₂⟩, _, _, hβ₂, hγ₂⟩,
    ⟨β₃, γ₃, ⟨hm₃, hp₃⟩, _, _, hβ₃, hγ₃⟩, ⟨β₄, γ₄, ⟨hm₄, hp₄⟩, _, _, hβ₄, hγ₄⟩⟩
  have hcQ : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
  have lift1 : ∀ (d x z : ℤ), x ≠ 0 → z ≠ 0 →
      (c : ℤ) ^ 2 - d = x ^ 2 → (c : ℤ) ^ 2 + d = z ^ 2 →
      ∃ Q : ℚ × ℚ, IsNonTwoTorsionPointRat (d : ℚ) Q.1 Q.2 ∧ X2 (d : ℚ) Q.1 Q.2 = (c : ℚ) ^ 2 := by
    intro d x z hx hz hm hp
    exact ⟨(halveX (c : ℚ) |(x : ℚ)| |(z : ℚ)|, halveY (c : ℚ) |(x : ℚ)| |(z : ℚ)|),
      halvePoint_spec hcQ (abs_pos.mpr (Int.cast_ne_zero.mpr hx))
        (abs_pos.mpr (Int.cast_ne_zero.mpr hz))
        (by rw [sq_abs]; exact_mod_cast hm) (by rw [sq_abs]; exact_mod_cast hp)⟩
  obtain ⟨Q₁, hQ₁, hX₁⟩ := lift1 u β₁ γ₁ hβ₁ hγ₁ hm₁ hp₁
  obtain ⟨Q₂, hQ₂, hX₂⟩ := lift1 v β₂ γ₂ hβ₂ hγ₂ hm₂ hp₂
  obtain ⟨Q₃, hQ₃, hX₃⟩ := lift1 (u + v) β₃ γ₃ hβ₃ hγ₃ hm₃ hp₃
  obtain ⟨Q₄, hQ₄, hX₄⟩ := lift1 (u - v) β₄ γ₄ hβ₄ hγ₄ hm₄ hp₄
  exact ⟨u, v, (c : ℚ) ^ 2, Q₁, Q₂, Q₃, Q₄, hv, hvu, hu2v, hQ₁, hQ₂, hQ₃, hQ₄, hX₁, hX₂, hX₃, hX₄⟩

/-- Converse reconstruction via `DuplicationFormula`, `FourTorsionAbsence`, and `Nat.lcm` clearing. -/
theorem exists_magic_of_shared_doubled_rat
    (h : SharedDoubledAbscissaRat) : ∃ S : Square3x3, IsMagicSquareOfSquares S := by
  rcases h with ⟨u, v, X, Q₁, Q₂, Q₃, Q₄, hv, hvu, hu2v, hQ₁, hQ₂, hQ₃, hQ₄, hX₁, hX₂, hX₃, hX₄⟩
  have hu0 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hs0 : ((u + v : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hd0 : ((u - v : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  set α := dupRoot (u : ℚ) Q₁.1 Q₁.2
  set β₁ := dupSubRoot (u : ℚ) Q₁.1 Q₁.2; set γ₁ := dupAddRoot (u : ℚ) Q₁.1 Q₁.2
  set β₂ := dupSubRoot (v : ℚ) Q₂.1 Q₂.2; set γ₂ := dupAddRoot (v : ℚ) Q₂.1 Q₂.2
  set β₃ := dupSubRoot ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2
  set γ₃ := dupAddRoot ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2
  set β₄ := dupSubRoot ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2
  set γ₄ := dupAddRoot ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2
  have hXα : X = α ^ 2 := hX₁.symm.trans (X2_eq_dupRoot_sq (u : ℚ) Q₁.1 Q₁.2)
  have hα_ne : α ≠ 0 := fun h0 =>
    (no_rational_four_torsion_on_congruent_curve (u : ℚ) Q₁.1 Q₁.2 hu0 hQ₁.1 hQ₁.2).1
      (by rw [hX₁, hXα, h0]; ring)
  set L₁ := Nat.lcm β₁.den γ₁.den; set L₂ := Nat.lcm β₂.den γ₂.den
  set L₃ := Nat.lcm β₃.den γ₃.den; set L₄ := Nat.lcm β₄.den γ₄.den
  set L₁₂ := Nat.lcm L₁ L₂; set L₃₄ := Nat.lcm L₃ L₄
  set L := Nat.lcm L₁₂ L₃₄; set D := Nat.lcm α.den L
  have hD_pos : 0 < D := Nat.lcm_pos α.den_pos
    (Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos β₁.den_pos γ₁.den_pos) (Nat.lcm_pos β₂.den_pos γ₂.den_pos))
                 (Nat.lcm_pos (Nat.lcm_pos β₃.den_pos γ₃.den_pos) (Nat.lcm_pos β₄.den_pos γ₄.den_pos)))
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  obtain ⟨A, hA⟩ := exists_int_eq_mul_of_den_dvd α (Nat.dvd_lcm_left α.den L)
  have hA_ne : A ≠ 0 := fun h0 => mul_ne_zero hDQ hα_ne (by rw [← hA, h0]; simp)
  have hAX : (A : ℚ) ^ 2 = (D : ℚ) ^ 2 * X := by rw [hA, hXα]; ring
  have hdL : L ∣ D := Nat.dvd_lcm_right α.den L
  have hd12 : L₁₂ ∣ D := dvd_trans (Nat.dvd_lcm_left L₁₂ L₃₄) hdL
  have hd34 : L₃₄ ∣ D := dvd_trans (Nat.dvd_lcm_right L₁₂ L₃₄) hdL
  have hd1 : L₁ ∣ D := dvd_trans (Nat.dvd_lcm_left L₁ L₂) hd12
  have hd2 : L₂ ∣ D := dvd_trans (Nat.dvd_lcm_right L₁ L₂) hd12
  have hd3 : L₃ ∣ D := dvd_trans (Nat.dvd_lcm_left L₃ L₄) hd34
  have hd4 : L₄ ∣ D := dvd_trans (Nat.dvd_lcm_right L₃ L₄) hd34
  obtain ⟨p00, p22⟩ := clear_rat_twoCover_pair
    (dupSubRoot_ne_zero hu0 hQ₁.2) (dupAddRoot_ne_zero hu0 hQ₁.2)
    (by rw [← hX₁]; exact X2_sub_eq_sq (u : ℚ) Q₁.1 Q₁.2 hQ₁.1 hQ₁.2)
    (by rw [← hX₁]; exact X2_add_eq_sq (u : ℚ) Q₁.1 Q₁.2 hQ₁.1 hQ₁.2)
    hD_pos hAX (dvd_trans (Nat.dvd_lcm_left _ _) hd1) (dvd_trans (Nat.dvd_lcm_right _ _) hd1)
  obtain ⟨p02, p20⟩ := clear_rat_twoCover_pair
    (dupSubRoot_ne_zero hv0 hQ₂.2) (dupAddRoot_ne_zero hv0 hQ₂.2)
    (by rw [← hX₂]; exact X2_sub_eq_sq (v : ℚ) Q₂.1 Q₂.2 hQ₂.1 hQ₂.2)
    (by rw [← hX₂]; exact X2_add_eq_sq (v : ℚ) Q₂.1 Q₂.2 hQ₂.1 hQ₂.2)
    hD_pos hAX (dvd_trans (Nat.dvd_lcm_left _ _) hd2) (dvd_trans (Nat.dvd_lcm_right _ _) hd2)
  obtain ⟨p21, p01⟩ := clear_rat_twoCover_pair
    (dupSubRoot_ne_zero hs0 hQ₃.2) (dupAddRoot_ne_zero hs0 hQ₃.2)
    (by rw [← hX₃]; exact X2_sub_eq_sq ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2 hQ₃.1 hQ₃.2)
    (by rw [← hX₃]; exact X2_add_eq_sq ((u + v : ℤ) : ℚ) Q₃.1 Q₃.2 hQ₃.1 hQ₃.2)
    hD_pos hAX (dvd_trans (Nat.dvd_lcm_left _ _) hd3) (dvd_trans (Nat.dvd_lcm_right _ _) hd3)
  obtain ⟨p12, p10⟩ := clear_rat_twoCover_pair
    (dupSubRoot_ne_zero hd0 hQ₄.2) (dupAddRoot_ne_zero hd0 hQ₄.2)
    (by rw [← hX₄]; exact X2_sub_eq_sq ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2 hQ₄.1 hQ₄.2)
    (by rw [← hX₄]; exact X2_add_eq_sq ((u - v : ℤ) : ℚ) Q₄.1 Q₄.2 hQ₄.1 hQ₄.2)
    hD_pos hAX (dvd_trans (Nat.dvd_lcm_left _ _) hd4) (dvd_trans (Nat.dvd_lcm_right _ _) hd4)
  set D2 : ℤ := (D : ℤ) ^ 2
  have hD2_pos : 0 < D2 := sq_pos_of_pos (Int.ofNat_pos.mpr hD_pos)
  have hu2v' : D2 * u ≠ 2 * (D2 * v) := fun heq =>
    hu2v (mul_left_cancel₀ (ne_of_gt hD2_pos) (by linarith))
  refine ⟨lucasSquare (A ^ 2) (D2 * u) (D2 * v), ⟨3 * A ^ 2, lucasSquare_isMagicSum _ _ _⟩,
    (normalized_lucas_allDistinct (mul_pos hD2_pos hv) (mul_lt_mul_of_pos_left hvu hD2_pos) hu2v').1
      (A ^ 2), ?_⟩
  intro entry hentry
  simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p00
  · convert p01 using 1; ring
  · exact p02
  · convert p10 using 1; ring
  · exact ⟨sq_pos_of_ne_zero hA_ne, A, rfl⟩
  · convert p12 using 1; ring
  · exact p20
  · convert p21 using 1; ring
  · exact p22

/-- **Exact Shared-Abscissa Equivalence Theorem**:
`∃ S, IsMagicSquareOfSquares S` holds iff `SharedTwoCoverAbscissaInt`, and iff
`SharedDoubledAbscissaRat`. -/
theorem exists_magic_iff_shared_doubled_abscissa :
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedTwoCoverAbscissaInt) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedDoubledAbscissaRat) := by
  have h12 := shared_twoCover_int_of_exists_magic
  have h23 := shared_doubled_rat_of_shared_twoCover_int
  have h31 := exists_magic_of_shared_doubled_rat
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

/-- Negated form isolating the conjecture directly as absence of a shared doubled abscissa `X`. -/
theorem no_magic_square_iff_no_shared_doubled_abscissa :
    (¬ ∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ ¬ SharedDoubledAbscissaRat :=
  not_congr exists_magic_iff_shared_doubled_abscissa.2

/-! ## 3. Headline Synthesis: `elliptic_obstruction_isolation_theorem` -/

/-- **Master Elliptic Obstruction Isolation Theorem (`elliptic_obstruction_isolation_theorem`)**:
(a) `(u, v, u+v, u-v)` can all 4 be congruent numbers with non-2-torsion square-abscissa rational
points (and doubled points `[2]Q_k`) at distinct abscissas;
(b) none of the 4 curves can be `E_{k^2}` or `E_{2*k^2}` (`k ≠ 0`), nor share twist pattern
`(A, A, B, B)`;
(c) `E_d(ℚ)[2^∞] = E_d(ℚ)[2]` (no rational 4-torsion or higher 2-power torsion);
(d) `IsMagicSquareOfSquares` is obstructed specifically by requiring a **single shared abscissa
`X = c^2`** across all 4 curves (`↔ SharedTwoCoverAbscissaInt ↔ SharedDoubledAbscissaRat`). -/
theorem elliptic_obstruction_isolation_theorem :
    -- (a) Uncoupled 4-curve congruent existence at distinct square abscissas
    ((∃ (u v : ℤ) (α₁ Y₁ α₂ Y₂ α₃ Y₃ α₄ Y₄ : ℚ),
        0 < v ∧ v < u ∧ u ≠ 2 * v ∧
        (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
        [α₁ ^ 2, α₂ ^ 2, α₃ ^ 2, α₄ ^ 2].Nodup ∧
        IsNonTwoTorsionPointRat (u : ℚ) (α₁ ^ 2) Y₁ ∧
        IsNonTwoTorsionPointRat (v : ℚ) (α₂ ^ 2) Y₂ ∧
        IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) (α₃ ^ 2) Y₃ ∧
        IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) (α₄ ^ 2) Y₄) ∧
      UncoupledDoubledAbscissaRat) ∧
    -- (b) E_{k^2}, E_{2*k^2}, and (A, A, B, B) twist-class obstructions
    ((∀ k : ℚ, k ≠ 0 →
        (¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (k ^ 2) X Y) ∧
        (¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (2 * k ^ 2) X Y)) ∧
      (∀ C u v : ℤ, IsMagicSquareOfSquares (lucasSquare C u v) →
        (∀ s ∈ [u, v, u + v, u - v], ∀ k : ℚ,
          (s : ℚ) ≠ k ^ 2 ∧ (s : ℚ) ≠ -(k ^ 2) ∧
          (s : ℚ) ≠ 2 * k ^ 2 ∧ (s : ℚ) ≠ -(2 * k ^ 2)) ∧
        ¬ (∃ A B : ℚ, CurveScalingIsoRat A (u : ℚ) ∧ CurveScalingIsoRat A (v : ℚ) ∧
            CurveScalingIsoRat B ((u : ℚ) + (v : ℚ)) ∧ CurveScalingIsoRat B ((u : ℚ) - (v : ℚ))) ∧
        ¬ (∃ A B : ℚ, SameTwistClassRat A (u : ℚ) ∧ SameTwistClassRat A (v : ℚ) ∧
            SameTwistClassRat B ((u : ℚ) + (v : ℚ)) ∧ SameTwistClassRat B ((u : ℚ) - (v : ℚ))))) ∧
    -- (c) E_d(ℚ)[2^∞] = E_d(ℚ)[2] (absence of rational 4-torsion and higher 2-power torsion)
    (∀ d : ℚ, d ≠ 0 →
      (∀ X Y : ℚ, OnCongruentCurveRat d X Y → Y ≠ 0 →
        X2 d X Y ≠ 0 ∧ X2 d X Y ≠ d ∧ X2 d X Y ≠ -d ∧ Y2 d X Y ≠ 0) ∧
      ¬ ∃ (n : ℕ) (X Y : ℚ), 1 ≤ n ∧ OnCongruentCurveRat d X Y ∧ Y ≠ 0 ∧
        ((iterDup d n (X, Y)).1 = 0 ∨ (iterDup d n (X, Y)).1 = d ∨
         (iterDup d n (X, Y)).1 = -d ∨ (iterDup d n (X, Y)).2 = 0)) ∧
    -- (d) Shared-abscissa X = c^2 isolation vs uncoupled solvability
    ((∀ S : Square3x3, IsMagicSquareOfSquares S →
        ∃ (c : ℕ) (u v Y₁ Y₂ Y₃ Y₄ : ℤ),
          0 < c ∧ 0 < v ∧ v < u ∧ u ≠ 2 * v ∧
          IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
          IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
          IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
          IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄) ∧
      ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedTwoCoverAbscissaInt) ∧
      ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedDoubledAbscissaRat)) := by
  refine ⟨⟨?_, uncoupled_doubled_abscissa_exists⟩, ⟨?_, ?_⟩, ?_,
    ⟨exists_normalized_four_congruent_curves_of_magic,
     exists_magic_iff_shared_doubled_abscissa.1,
     exists_magic_iff_shared_doubled_abscissa.2⟩⟩
  · rcases four_congruent_steps_13_7 with ⟨hv, hvu, hu2v, hdist, h1, h2, h3, h4, hnodup⟩
    refine ⟨13, 7, alpha13, point13.2, alpha7, point7.2, alpha20, point20.2, alpha6, point6.2,
      hv, hvu, hu2v, hdist, ?_, h1, h2, h3, h4⟩
    rw [← point13_spec.2.1, ← point7_spec.2.1, ← point20_spec.2.1, ← point6_spec.2.1]
    exact hnodup
  · intro k hk
    exact ⟨square_twist_no_non_two_torsion_rat hk, double_square_twist_no_non_two_torsion_rat hk⟩
  · intro C u v hS
    exact ⟨fun s hs k => no_lucas_step_rat_square_or_double_square (lucasSquare C u v) C u v hS rfl s hs k,
           no_twist_pattern_AABB_unsigned C u v hS,
           no_twist_pattern_AABB_rat C u v hS⟩
  · intro d hd
    exact ⟨fun X Y hc hY => no_rational_four_torsion_on_congruent_curve d X Y hd hc hY,
           no_higher_two_power_torsion_on_congruent_curve d hd⟩

end MagicSquared.Synthesis.EllipticObstructionIsolation

namespace MagicSquared.Synthesis
export EllipticObstructionIsolation (
  UncoupledDoubledAbscissaRat
  SharedDoubledAbscissaRat
  SharedTwoCoverAbscissaInt
  uncoupled_doubled_abscissa_exists
  exists_magic_iff_shared_doubled_abscissa
  no_magic_square_iff_no_shared_doubled_abscissa
  elliptic_obstruction_isolation_theorem
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.EllipticObstructionIsolation (elliptic_obstruction_isolation_theorem)
