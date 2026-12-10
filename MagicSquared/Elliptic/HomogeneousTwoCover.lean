import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Homogeneous 2-Coverings of Congruent Number Curves and Magic Squares of Squares

For a step parameter `d`, the classical 2-descent / homogeneous 2-covering of the congruent number
elliptic curve `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X` is cut out by the pair of quadrics
`α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2` (homogeneously `α ^ 2 - d * δ ^ 2 = β ^ 2` and
`α ^ 2 + d * δ ^ 2 = γ ^ 2` in `ℙ³`).

This file establishes:
1. The 2-covering system `IsTwoCover` (and specialization `TwoCoverInt`, `TwoCoverRat`, plus
   homogeneous form `IsHomogeneousTwoCover`) and non-degeneracy predicates over `ℤ` and `ℚ`.
2. The forward 2-covering map `(α, β, γ) ↦ (α ^ 2, α * β * γ)` landing on
   `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`, preserving non-degeneracy (`Y ≠ 0`, square abscissa `α ^ 2`).
3. The inverse rational maps:
   - From any non-2-torsion square-abscissa point `(α ^ 2, Y)` on `E_d(ℚ)` when `α ^ 2 - d = β ^ 2`
     via `(α, β, Y) ↦ (α, β, Y / (α * β))` (automatically forcing `α ^ 2 + d` to be a square),
     as well as exact sign-adjusted lifts over `ℤ` and `ℚ` whenever `α ^ 2 ± d` are squares,
     characterizing the exact image of `twoCoverToCurve`.
   - From doubled points `[2]P` of any non-2-torsion `P = (x, y)` on `E_d(ℚ)` via
     `((x ^ 2 + d ^ 2) / (2 * y), (x ^ 2 - 2 * d * x - d ^ 2) / (2 * y),
       (x ^ 2 + 2 * d * x - d ^ 2) / (2 * y))`, recovering Bachet–Fermat duplication on `E_d(ℚ)`.
4. The exact equivalence between `IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)` (`c > 0`)
   and four coupled non-degenerate integer 2-coverings sharing `α = c` with pairwise distinct
   nonzero step magnitudes `u, v, u + v, u - v`.
-/

namespace MagicSquared.Elliptic.HomogeneousTwoCover

/-! ## 1. The 2-Covering System over Commutative Rings, `ℤ`, and `ℚ` -/

/-- Affine 2-covering system `α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2` over a commutative ring. -/
def IsTwoCover {R : Type*} [CommRing R] (d α β γ : R) : Prop :=
  α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2

/-- Projective/homogeneous 2-covering quadric intersection in `(α : β : γ : δ)` coordinates. -/
def IsHomogeneousTwoCover {R : Type*} [CommRing R] (d α β γ δ : R) : Prop :=
  α ^ 2 - d * δ ^ 2 = β ^ 2 ∧ α ^ 2 + d * δ ^ 2 = γ ^ 2

/-- Weierstrass equation `Y ^ 2 = X ^ 3 - d ^ 2 * X` of the congruent number curve `E_d`. -/
def OnCongruentCurve {R : Type*} [CommRing R] (d X Y : R) : Prop :=
  Y ^ 2 = X ^ 3 - d ^ 2 * X

/-- Integer 2-covering system `α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2`. -/
abbrev TwoCoverInt (d α β γ : ℤ) : Prop :=
  IsTwoCover d α β γ

/-- Non-degenerate integer 2-covering (`d ≠ 0` and all three coordinates `α, β, γ` nonzero). -/
def NonDegenerateTwoCoverInt (d α β γ : ℤ) : Prop :=
  TwoCoverInt d α β γ ∧ d ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0

/-- Rational 2-covering system `α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2`. -/
abbrev TwoCoverRat (d α β γ : ℚ) : Prop :=
  IsTwoCover d α β γ

/-- Non-degenerate rational 2-covering (`d ≠ 0` and all three coordinates `α, β, γ` nonzero). -/
def NonDegenerateTwoCoverRat (d α β γ : ℚ) : Prop :=
  TwoCoverRat d α β γ ∧ d ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0

/-- Integer point on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
abbrev OnCongruentCurveInt (d X Y : ℤ) : Prop :=
  OnCongruentCurve d X Y

/-- Rational point on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
abbrev OnCongruentCurveRat (d X Y : ℚ) : Prop :=
  OnCongruentCurve d X Y

/-- Every 2-covering `(α, β, γ)` forms a 3-term arithmetic progression of squares `(β^2, α^2, γ^2)`
with common difference `d`, satisfying `β ^ 2 + γ ^ 2 = 2 * α ^ 2` and `γ ^ 2 - β ^ 2 = 2 * d`. -/
theorem twoCover_three_ap {R : Type*} [CommRing R] {d α β γ : R}
    (h : IsTwoCover d α β γ) :
    β ^ 2 + γ ^ 2 = 2 * α ^ 2 ∧ γ ^ 2 - β ^ 2 = 2 * d := by
  rcases h with ⟨hβ, hγ⟩
  refine ⟨?_, ?_⟩
  · calc
      β ^ 2 + γ ^ 2 = (α ^ 2 - d) + (α ^ 2 + d) := by rw [← hβ, ← hγ]
      _ = 2 * α ^ 2 := by ring
  · calc
      γ ^ 2 - β ^ 2 = (α ^ 2 + d) - (α ^ 2 - d) := by rw [← hβ, ← hγ]
      _ = 2 * d := by ring

/-- Negating the step `d` swaps the two outer roots `β` and `γ` of the 2-covering. -/
theorem isTwoCover_neg_step {R : Type*} [CommRing R] (d α β γ : R) :
    IsTwoCover (-d) α γ β ↔ IsTwoCover d α β γ := by
  unfold IsTwoCover
  have h1 : α ^ 2 - (-d) = α ^ 2 + d := by ring
  have h2 : α ^ 2 + (-d) = α ^ 2 - d := by ring
  rw [h1, h2, and_comm]

/-- Dehomogenizing `IsHomogeneousTwoCover` over `ℚ` at `δ ≠ 0` recovers `TwoCoverRat`. -/
theorem homogeneousTwoCover_iff_rat {d α β γ δ : ℚ} (hδ : δ ≠ 0) :
    IsHomogeneousTwoCover d α β γ δ ↔ TwoCoverRat d (α / δ) (β / δ) (γ / δ) := by
  unfold IsHomogeneousTwoCover TwoCoverRat IsTwoCover
  constructor
  · rintro ⟨hβ, hγ⟩
    refine ⟨?_, ?_⟩ <;> field_simp [hδ] <;> linarith
  · rintro ⟨hβ, hγ⟩
    have hβ' : α ^ 2 - d * δ ^ 2 = β ^ 2 := by
      have := congrArg (fun x => x * δ ^ 2) hβ
      dsimp at this
      field_simp [hδ] at this
      linarith
    have hγ' : α ^ 2 + d * δ ^ 2 = γ ^ 2 := by
      have := congrArg (fun x => x * δ ^ 2) hγ
      dsimp at this
      field_simp [hδ] at this
      linarith
    exact ⟨hβ', hγ'⟩

/-! ## 2. Forward Map `(α, β, γ) ↦ (α ^ 2, α * β * γ)` to `E_d` -/

/-- The 2-covering projection `(α, β, γ) ↦ (α ^ 2, α * β * γ)` onto `E_d`. -/
def twoCoverToCurve {R : Type*} [CommRing R] (α β γ : R) : R × R :=
  (α ^ 2, α * β * γ)

/-- Over any commutative ring, `(α, β, γ) ↦ (α ^ 2, α * β * γ)` maps solutions of
`α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2` onto `Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
theorem twoCover_lands_on_curve {R : Type*} [CommRing R] {d α β γ : R}
    (h : IsTwoCover d α β γ) :
    OnCongruentCurve d (twoCoverToCurve α β γ).1 (twoCoverToCurve α β γ).2 := by
  rcases h with ⟨hβ, hγ⟩
  unfold OnCongruentCurve twoCoverToCurve
  dsimp
  calc
    (α * β * γ) ^ 2 = α ^ 2 * β ^ 2 * γ ^ 2 := by ring
    _ = α ^ 2 * (α ^ 2 - d) * (α ^ 2 + d) := by rw [← hβ, ← hγ]
    _ = (α ^ 2) ^ 3 - d ^ 2 * (α ^ 2) := by ring

/-- Specialization over `ℤ`: `(α ^ 2, α * β * γ)` lies on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
theorem twoCoverInt_lands_on_curve {d α β γ : ℤ} (h : TwoCoverInt d α β γ) :
    OnCongruentCurveInt d (α ^ 2) (α * β * γ) :=
  twoCover_lands_on_curve h

/-- Specialization over `ℚ`: `(α ^ 2, α * β * γ)` lies on `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
theorem twoCoverRat_lands_on_curve {d α β γ : ℚ} (h : TwoCoverRat d α β γ) :
    OnCongruentCurveRat d (α ^ 2) (α * β * γ) :=
  twoCover_lands_on_curve h

/-- Non-degenerate integer 2-coverings map to non-2-torsion integral points with positive square
abscissa `α ^ 2`. -/
theorem nonDegenerateTwoCoverInt_lands_on_nonTwoTorsion {d α β γ : ℤ}
    (h : NonDegenerateTwoCoverInt d α β γ) :
    OnCongruentCurveInt d (α ^ 2) (α * β * γ) ∧ α * β * γ ≠ 0 ∧ 0 < α ^ 2 := by
  rcases h with ⟨hcov, _hd, hα, hβ, hγ⟩
  exact ⟨twoCoverInt_lands_on_curve hcov,
    mul_ne_zero (mul_ne_zero hα hβ) hγ,
    sq_pos_of_ne_zero hα⟩

/-- Non-degenerate rational 2-coverings map to non-2-torsion rational points with positive square
abscissa `α ^ 2`. -/
theorem nonDegenerateTwoCoverRat_lands_on_nonTwoTorsion {d α β γ : ℚ}
    (h : NonDegenerateTwoCoverRat d α β γ) :
    OnCongruentCurveRat d (α ^ 2) (α * β * γ) ∧ α * β * γ ≠ 0 ∧ 0 < α ^ 2 := by
  rcases h with ⟨hcov, _hd, hα, hβ, hγ⟩
  exact ⟨twoCoverRat_lands_on_curve hcov,
    mul_ne_zero (mul_ne_zero hα hβ) hγ,
    sq_pos_of_ne_zero hα⟩

/-! ## 3. Inverse Rational Maps from Square-Abscissa Points and from `[2]P` -/

/-- Explicit rational inverse map `(α, β, Y) ↦ (α, β, Y / (α * β))` lifting a non-2-torsion
square-abscissa point `(α ^ 2, Y)` on `E_d(ℚ)` with `α ^ 2 - d = β ^ 2` back to the 2-covering. -/
def sqAbscissaToTwoCoverRat (α β Y : ℚ) : ℚ × ℚ × ℚ :=
  (α, β, Y / (α * β))

/-- Over `ℚ`, if `(α ^ 2, Y)` lies on `E_d` with `Y ≠ 0` and `α ^ 2 - d = β ^ 2`, then `α ≠ 0`,
`β ≠ 0`, `γ := Y / (α * β)` automatically satisfies `α ^ 2 + d = γ ^ 2`, and `twoCoverToCurve`
maps `(α, β, Y / (α * β))` directly back to `(α ^ 2, Y)`. -/
theorem sqAbscissa_inverse_rat {d α β Y : ℚ}
    (hcurve : OnCongruentCurveRat d (α ^ 2) Y) (hY : Y ≠ 0) (hβ : α ^ 2 - d = β ^ 2) :
    α ≠ 0 ∧ β ≠ 0 ∧ Y / (α * β) ≠ 0 ∧
      TwoCoverRat d α β (Y / (α * β)) ∧
      twoCoverToCurve α β (Y / (α * β)) = (α ^ 2, Y) := by
  have hprod : Y ^ 2 = α ^ 2 * β ^ 2 * (α ^ 2 + d) := by
    calc
      Y ^ 2 = (α ^ 2) ^ 3 - d ^ 2 * (α ^ 2) := hcurve
      _ = α ^ 2 * (α ^ 2 - d) * (α ^ 2 + d) := by ring
      _ = α ^ 2 * β ^ 2 * (α ^ 2 + d) := by rw [hβ]
  have hα : α ≠ 0 := by
    intro h0
    apply hY
    rw [h0] at hprod
    have hzero : (0 : ℚ) ^ 2 * β ^ 2 * ((0 : ℚ) ^ 2 + d) = 0 := by ring
    rw [hzero] at hprod
    exact pow_eq_zero hprod
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hY
    rw [h0] at hprod
    have hzero : α ^ 2 * (0 : ℚ) ^ 2 * (α ^ 2 + d) = 0 := by ring
    rw [hzero] at hprod
    exact pow_eq_zero hprod
  have hγ0 : Y / (α * β) ≠ 0 := div_ne_zero hY (mul_ne_zero hα hβ0)
  refine ⟨hα, hβ0, hγ0, ⟨hβ, ?_⟩, ?_⟩
  · field_simp [hα, hβ0]
    rw [hprod]
    ring
  · unfold twoCoverToCurve
    ext
    · rfl
    · dsimp
      field_simp [hα, hβ0]

/-- Sign-adjusted lift over `ℤ`: any integral point `(α ^ 2, Y)` on `E_d` for which `α ^ 2 - d = β ^ 2`
and `α ^ 2 + d = γ ^ 2` lifts to `(α, β, γ)` or `(α, β, -γ)` on the 2-covering. -/
theorem sqAbscissa_lift_int {d α β γ Y : ℤ}
    (hcurve : OnCongruentCurveInt d (α ^ 2) Y)
    (hβ : α ^ 2 - d = β ^ 2) (hγ : α ^ 2 + d = γ ^ 2) :
    (TwoCoverInt d α β γ ∧ twoCoverToCurve α β γ = (α ^ 2, Y)) ∨
      (TwoCoverInt d α β (-γ) ∧ twoCoverToCurve α β (-γ) = (α ^ 2, Y)) := by
  have hY2 : Y ^ 2 = (α * β * γ) ^ 2 := by
    calc
      Y ^ 2 = (α ^ 2) ^ 3 - d ^ 2 * (α ^ 2) := hcurve
      _ = α ^ 2 * (α ^ 2 - d) * (α ^ 2 + d) := by ring
      _ = α ^ 2 * β ^ 2 * γ ^ 2 := by rw [hβ, hγ]
      _ = (α * β * γ) ^ 2 := by ring
  have hfac : (Y - α * β * γ) * (Y + α * β * γ) = 0 := by
    calc
      (Y - α * β * γ) * (Y + α * β * γ) = Y ^ 2 - (α * β * γ) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hY2
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · left
    refine ⟨⟨hβ, hγ⟩, ?_⟩
    unfold twoCoverToCurve
    ext
    · rfl
    · dsimp
      linarith
  · right
    refine ⟨⟨hβ, by rw [neg_sq]; exact hγ⟩, ?_⟩
    unfold twoCoverToCurve
    ext
    · rfl
    · dsimp
      linarith

/-- Sign-adjusted lift over `ℚ`: any rational point `(α ^ 2, Y)` on `E_d` for which `α ^ 2 - d = β ^ 2`
and `α ^ 2 + d = γ ^ 2` lifts to `(α, β, γ)` or `(α, β, -γ)` on the 2-covering. -/
theorem sqAbscissa_lift_rat {d α β γ Y : ℚ}
    (hcurve : OnCongruentCurveRat d (α ^ 2) Y)
    (hβ : α ^ 2 - d = β ^ 2) (hγ : α ^ 2 + d = γ ^ 2) :
    (TwoCoverRat d α β γ ∧ twoCoverToCurve α β γ = (α ^ 2, Y)) ∨
      (TwoCoverRat d α β (-γ) ∧ twoCoverToCurve α β (-γ) = (α ^ 2, Y)) := by
  have hY2 : Y ^ 2 = (α * β * γ) ^ 2 := by
    calc
      Y ^ 2 = (α ^ 2) ^ 3 - d ^ 2 * (α ^ 2) := hcurve
      _ = α ^ 2 * (α ^ 2 - d) * (α ^ 2 + d) := by ring
      _ = α ^ 2 * β ^ 2 * γ ^ 2 := by rw [hβ, hγ]
      _ = (α * β * γ) ^ 2 := by ring
  have hfac : (Y - α * β * γ) * (Y + α * β * γ) = 0 := by
    calc
      (Y - α * β * γ) * (Y + α * β * γ) = Y ^ 2 - (α * β * γ) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hY2
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · left
    refine ⟨⟨hβ, hγ⟩, ?_⟩
    unfold twoCoverToCurve
    ext
    · rfl
    · dsimp
      linarith
  · right
    refine ⟨⟨hβ, by rw [neg_sq]; exact hγ⟩, ?_⟩
    unfold twoCoverToCurve
    ext
    · rfl
    · dsimp
      linarith

/-- Exact characterization of the image of `twoCoverToCurve` over `ℤ`: a point `(X, Y)` lifts to
`TwoCoverInt d` iff `(X, Y)` lies on `E_d` and `X = α ^ 2` with `α ^ 2 ± d` integer squares. -/
theorem mem_image_twoCoverInt_iff (d X Y : ℤ) :
    (∃ α β γ : ℤ, TwoCoverInt d α β γ ∧ twoCoverToCurve α β γ = (X, Y)) ↔
      OnCongruentCurveInt d X Y ∧
        ∃ α : ℤ, X = α ^ 2 ∧ IsSquareInt (α ^ 2 - d) ∧ IsSquareInt (α ^ 2 + d) := by
  constructor
  · rintro ⟨α, β, γ, hcov, hmap⟩
    have hcurve := twoCover_lands_on_curve hcov
    rw [hmap] at hcurve
    have hX : X = α ^ 2 := (Prod.mk.inj hmap).1.symm
    exact ⟨hcurve, α, hX, ⟨β, hcov.1⟩, ⟨γ, hcov.2⟩⟩
  · rintro ⟨hcurve, α, rfl, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩
    rcases sqAbscissa_lift_int hcurve hβ hγ with ⟨hcov, hmap⟩ | ⟨hcov, hmap⟩
    · exact ⟨α, β, γ, hcov, hmap⟩
    · exact ⟨α, β, -γ, hcov, hmap⟩

/-- Exact characterization of the image of `twoCoverToCurve` over `ℚ`: a point `(X, Y)` lifts to
`TwoCoverRat d` iff `(X, Y)` lies on `E_d` and `X = α ^ 2` with `α ^ 2 ± d` rational squares. -/
theorem mem_image_twoCoverRat_iff (d X Y : ℚ) :
    (∃ α β γ : ℚ, TwoCoverRat d α β γ ∧ twoCoverToCurve α β γ = (X, Y)) ↔
      OnCongruentCurveRat d X Y ∧
        ∃ α β γ : ℚ, X = α ^ 2 ∧ α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2 := by
  constructor
  · rintro ⟨α, β, γ, hcov, hmap⟩
    have hcurve := twoCover_lands_on_curve hcov
    rw [hmap] at hcurve
    have hX : X = α ^ 2 := (Prod.mk.inj hmap).1.symm
    exact ⟨hcurve, α, β, γ, hX, hcov.1, hcov.2⟩
  · rintro ⟨hcurve, α, β, γ, rfl, hβ, hγ⟩
    rcases sqAbscissa_lift_rat hcurve hβ hγ with ⟨hcov, hmap⟩ | ⟨hcov, hmap⟩
    · exact ⟨α, β, γ, hcov, hmap⟩
    · exact ⟨α, β, -γ, hcov, hmap⟩

/-- Canonical `α`-coordinate `(x ^ 2 + d ^ 2) / (2 * y)` of the 2-covering lift of `[2](x, y)`. -/
def dupAlpha (d x y : ℚ) : ℚ :=
  (x ^ 2 + d ^ 2) / (2 * y)

/-- Canonical `β`-coordinate `(x ^ 2 - 2 * d * x - d ^ 2) / (2 * y)` for `[2](x, y)` (`α ^ 2 - d = β ^ 2`). -/
def dupBeta (d x y : ℚ) : ℚ :=
  (x ^ 2 - 2 * d * x - d ^ 2) / (2 * y)

/-- Canonical `γ`-coordinate `(x ^ 2 + 2 * d * x - d ^ 2) / (2 * y)` for `[2](x, y)` (`α ^ 2 + d = γ ^ 2`). -/
def dupGamma (d x y : ℚ) : ℚ :=
  (x ^ 2 + 2 * d * x - d ^ 2) / (2 * y)

/-- Explicit rational lift `P = (x, y) ↦ (dupAlpha, dupBeta, dupGamma)` sending any non-2-torsion
point `P` on `E_d(ℚ)` into the 2-covering over `[2]P`. -/
def doublePointToTwoCover (d x y : ℚ) : ℚ × ℚ × ℚ :=
  (dupAlpha d x y, dupBeta d x y, dupGamma d x y)

/-- Every non-2-torsion rational point `(x, y)` on `E_d(ℚ)` lifts via `doublePointToTwoCover`
to a rational solution `(α, β, γ)` of the 2-covering `α ^ 2 - d = β ^ 2 ∧ α ^ 2 + d = γ ^ 2`
with `α ≠ 0`, whose projection `twoCoverToCurve α β γ` equals the Bachet–Fermat doubled point `[2]P`. -/
theorem doublePoint_lifts_to_twoCover_rat {d x y : ℚ}
    (hcurve : OnCongruentCurveRat d x y) (hy : y ≠ 0) :
    dupAlpha d x y ≠ 0 ∧
      TwoCoverRat d (dupAlpha d x y) (dupBeta d x y) (dupGamma d x y) ∧
      twoCoverToCurve (dupAlpha d x y) (dupBeta d x y) (dupGamma d x y) =
        ((x ^ 2 + d ^ 2) ^ 2 / (4 * y ^ 2),
         (x ^ 2 + d ^ 2) * (x ^ 4 - 6 * d ^ 2 * x ^ 2 + d ^ 4) / (8 * y ^ 3)) := by
  unfold OnCongruentCurveRat OnCongruentCurve at hcurve
  have hx : x ≠ 0 := by
    intro hx0
    apply hy
    rw [hx0] at hcurve
    have hzero : (0 : ℚ) ^ 3 - d ^ 2 * (0 : ℚ) = 0 := by ring
    rw [hzero] at hcurve
    exact pow_eq_zero hcurve
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have hnum_ne : x ^ 2 + d ^ 2 ≠ 0 := by linarith
  have hden_ne : (2 : ℚ) * y ≠ 0 := mul_ne_zero (by norm_num) hy
  refine ⟨div_ne_zero hnum_ne hden_ne, ⟨?_, ?_⟩, ?_⟩
  · unfold dupAlpha dupBeta
    calc
      ((x ^ 2 + d ^ 2) / (2 * y)) ^ 2 - d
        = ((x ^ 2 + d ^ 2) ^ 2 - 4 * d * y ^ 2) / (4 * y ^ 2) := by field_simp [hy]; ring
      _ = ((x ^ 2 + d ^ 2) ^ 2 - 4 * d * (x ^ 3 - d ^ 2 * x)) / (4 * y ^ 2) := by rw [hcurve]
      _ = ((x ^ 2 - 2 * d * x - d ^ 2) / (2 * y)) ^ 2 := by field_simp [hy]; ring
  · unfold dupAlpha dupGamma
    calc
      ((x ^ 2 + d ^ 2) / (2 * y)) ^ 2 + d
        = ((x ^ 2 + d ^ 2) ^ 2 + 4 * d * y ^ 2) / (4 * y ^ 2) := by field_simp [hy]; ring
      _ = ((x ^ 2 + d ^ 2) ^ 2 + 4 * d * (x ^ 3 - d ^ 2 * x)) / (4 * y ^ 2) := by rw [hcurve]
      _ = ((x ^ 2 + 2 * d * x - d ^ 2) / (2 * y)) ^ 2 := by field_simp [hy]; ring
  · unfold twoCoverToCurve dupAlpha dupBeta dupGamma
    ext
    · dsimp
      field_simp [hy]
      ring
    · dsimp
      field_simp [hy]
      ring

/-! ## 4. Equivalence of `lucasSquare (c ^ 2) u v` with Four Coupled Non-Degenerate 2-Coverings -/

private theorem sq_eq_sq_iff_natAbs_eq (a b : ℤ) :
    a ^ 2 = b ^ 2 ↔ a.natAbs = b.natAbs := by
  constructor
  · intro h
    have hfac : (a - b) * (a + b) = 0 := by
      calc
        (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
  · intro h
    have hab : a = b ∨ a = -b := by omega
    rcases hab with rfl | rfl <;> ring

/-- `AllDistinct (lucasSquare C u v)` holds iff the four step magnitudes
`|u|, |v|, |u + v|, |u - v|` are pairwise distinct and all four steps are nonzero. -/
theorem allDistinct_lucasSquare_iff_four_steps_nodup (C u v : ℤ) :
    AllDistinct (lucasSquare C u v) ↔
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
        u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
  constructor
  · exact lucas_four_steps_distinct C u v
  · rintro ⟨hnodup, hu, hv, huv_add, huv_sub⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true] at hnodup
    rcases hnodup with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
    rw [distinct_lucas_iff]
    refine ⟨hu, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Pairwise distinctness of the four step magnitudes `[u.natAbs, v.natAbs, (u+v).natAbs, (u-v).natAbs]`
is equivalent to pairwise distinctness of the four congruent-curve parameters
`[u ^ 2, v ^ 2, (u + v) ^ 2, (u - v) ^ 2]`, and implies `[u, v, u + v, u - v].Nodup`. -/
theorem four_steps_natAbs_nodup_iff_sq_nodup (u v : ℤ) :
    [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ↔
      [u ^ 2, v ^ 2, (u + v) ^ 2, (u - v) ^ 2].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true, sq_eq_sq_iff_natAbs_eq]

/-- Four coupled non-degenerate integer 2-coverings sharing `α = c` across the Lucas step quadruple
`u, v, u + v, u - v` with pairwise distinct step magnitudes. -/
def FourCoupledTwoCovers (c u v : ℤ) : Prop :=
  [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
    (∃ β₁ γ₁ : ℤ, NonDegenerateTwoCoverInt u c β₁ γ₁) ∧
    (∃ β₂ γ₂ : ℤ, NonDegenerateTwoCoverInt v c β₂ γ₂) ∧
    (∃ β₃ γ₃ : ℤ, NonDegenerateTwoCoverInt (u + v) c β₃ γ₃) ∧
    (∃ β₄ γ₄ : ℤ, NonDegenerateTwoCoverInt (u - v) c β₄ γ₄)

private theorem exists_nonDegenerateTwoCover_iff_isPosSquare {c d : ℤ} (hc : c ≠ 0) :
    (∃ β γ : ℤ, NonDegenerateTwoCoverInt d c β γ) ↔
      d ≠ 0 ∧ IsPosSquare (c ^ 2 - d) ∧ IsPosSquare (c ^ 2 + d) := by
  constructor
  · rintro ⟨β, γ, ⟨hβ_eq, hγ_eq⟩, hd, _hc, hβ, hγ⟩
    refine ⟨hd, ⟨?_, β, hβ_eq⟩, ⟨?_, γ, hγ_eq⟩⟩
    · rw [hβ_eq]
      exact sq_pos_of_ne_zero hβ
    · rw [hγ_eq]
      exact sq_pos_of_ne_zero hγ
  · rintro ⟨hd, hminus, hplus⟩
    rw [isPosSquare_iff_exists_pos_root] at hminus hplus
    rcases hminus with ⟨β, hβ_pos, hβ_eq⟩
    rcases hplus with ⟨γ, hγ_pos, hγ_eq⟩
    exact ⟨β, γ, ⟨hβ_eq, hγ_eq⟩, hd, hc, ne_of_gt hβ_pos, ne_of_gt hγ_pos⟩

/-- Main equivalence over `ℤ`: for `0 < c`, `IsMagicSquareOfSquares (lucasSquare (c ^ 2) u v)` holds
if and only if `u, v, u + v, u - v` support four coupled non-degenerate integer 2-coverings
sharing `α = c` with pairwise distinct nonzero step magnitudes. -/
theorem isMagicSquareOfSquares_lucas_int_iff_four_twoCovers {c : ℤ} (hc : 0 < c) (u v : ℤ) :
    IsMagicSquareOfSquares (lucasSquare (c ^ 2) u v) ↔ FourCoupledTwoCovers c u v := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hsub_add : c ^ 2 - (u + v) = c ^ 2 - u - v := by ring
  have hadd_add : c ^ 2 + (u + v) = c ^ 2 + u + v := by ring
  have hsub_sub : c ^ 2 - (u - v) = c ^ 2 - u + v := by ring
  have hadd_sub : c ^ 2 + (u - v) = c ^ 2 + u - v := by ring
  constructor
  · rintro ⟨_hmagic, hdist, hpos⟩
    rcases (allDistinct_lucasSquare_iff_four_steps_nodup (c ^ 2) u v).mp hdist with
      ⟨hnodup, hu, hv, huv_add, huv_sub⟩
    unfold AllPositiveSquares Square3x3.toList lucasSquare at hpos
    have ha00 : IsPosSquare (c ^ 2 - u) := hpos _ (by simp)
    have ha01 : IsPosSquare (c ^ 2 + u + v) := hpos _ (by simp)
    have ha02 : IsPosSquare (c ^ 2 - v) := hpos _ (by simp)
    have ha10 : IsPosSquare (c ^ 2 + u - v) := hpos _ (by simp)
    have ha12 : IsPosSquare (c ^ 2 - u + v) := hpos _ (by simp)
    have ha20 : IsPosSquare (c ^ 2 + v) := hpos _ (by simp)
    have ha21 : IsPosSquare (c ^ 2 - u - v) := hpos _ (by simp)
    have ha22 : IsPosSquare (c ^ 2 + u) := hpos _ (by simp)
    refine ⟨hnodup,
      (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mpr ⟨hu, ha00, ha22⟩,
      (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mpr ⟨hv, ha02, ha20⟩,
      (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mpr
        ⟨huv_add, by rwa [hsub_add], by rwa [hadd_add]⟩,
      (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mpr
        ⟨huv_sub, by rwa [hsub_sub], by rwa [hadd_sub]⟩⟩
  · rintro ⟨hnodup, h1, h2, h3, h4⟩
    rcases (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mp h1 with ⟨hu, ha00, ha22⟩
    rcases (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mp h2 with ⟨hv, ha02, ha20⟩
    rcases (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mp h3 with ⟨huv_add, ha21, ha01⟩
    rcases (exists_nonDegenerateTwoCover_iff_isPosSquare hc_ne).mp h4 with ⟨huv_sub, ha12, ha10⟩
    rw [hsub_add] at ha21
    rw [hadd_add] at ha01
    rw [hsub_sub] at ha12
    rw [hadd_sub] at ha10
    have ha11 : IsPosSquare (c ^ 2) := ⟨sq_pos_of_pos hc, c, rfl⟩
    refine ⟨⟨3 * c ^ 2, lucasSquare_isMagicSum (c ^ 2) u v⟩,
      (allDistinct_lucasSquare_iff_four_steps_nodup (c ^ 2) u v).mpr
        ⟨hnodup, hu, hv, huv_add, huv_sub⟩, ?_⟩
    unfold AllPositiveSquares Square3x3.toList lucasSquare
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Main Card 4E equivalence (`c : ℕ`, `0 < c`): `IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)`
is equivalent to four coupled non-degenerate integer 2-coverings sharing `α = (c : ℤ)` with
distinct nonzero step magnitudes `u, v, u + v, u - v`. -/
theorem isMagicSquareOfSquares_lucas_iff_four_twoCovers {c : ℕ} (hc : 0 < c) (u v : ℤ) :
    IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v) ↔
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
        (∃ β₁ γ₁ : ℤ, NonDegenerateTwoCoverInt u (c : ℤ) β₁ γ₁) ∧
        (∃ β₂ γ₂ : ℤ, NonDegenerateTwoCoverInt v (c : ℤ) β₂ γ₂) ∧
        (∃ β₃ γ₃ : ℤ, NonDegenerateTwoCoverInt (u + v) (c : ℤ) β₃ γ₃) ∧
        (∃ β₄ γ₄ : ℤ, NonDegenerateTwoCoverInt (u - v) (c : ℤ) β₄ γ₄) :=
  isMagicSquareOfSquares_lucas_int_iff_four_twoCovers (Int.ofNat_pos.mpr hc) u v

/-- Normalized-step equivalence (`0 < v < u`, where all four steps `u, v, u + v, u - v` are positive):
`IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)` holds iff `[u, v, u + v, u - v].Nodup`
and `u, v, u + v, u - v` admit four coupled non-degenerate 2-coverings sharing `α = (c : ℤ)`. -/
theorem isMagicSquareOfSquares_normalized_lucas_iff_four_twoCovers
    {c : ℕ} (hc : 0 < c) {u v : ℤ} (hv : 0 < v) (hvu : v < u) :
    IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v) ↔
      [u, v, u + v, u - v].Nodup ∧
        (∃ β₁ γ₁ : ℤ, NonDegenerateTwoCoverInt u (c : ℤ) β₁ γ₁) ∧
        (∃ β₂ γ₂ : ℤ, NonDegenerateTwoCoverInt v (c : ℤ) β₂ γ₂) ∧
        (∃ β₃ γ₃ : ℤ, NonDegenerateTwoCoverInt (u + v) (c : ℤ) β₃ γ₃) ∧
        (∃ β₄ γ₄ : ℤ, NonDegenerateTwoCoverInt (u - v) (c : ℤ) β₄ γ₄) := by
  have hnodup_iff :
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ↔
        [u, v, u + v, u - v].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
  rw [isMagicSquareOfSquares_lucas_iff_four_twoCovers hc u v, hnodup_iff]

/-- Any coupled quadruple `FourCoupledTwoCovers c u v` maps directly to four non-2-torsion integral
points sharing the square abscissa `c ^ 2` across four congruent curves `E_u, E_v, E_{u+v}, E_{u-v}`
with pairwise distinct nonzero curve parameters `u ^ 2, v ^ 2, (u + v) ^ 2, (u - v) ^ 2`. -/
theorem fourCoupledTwoCovers_to_congruent_curves {c u v : ℤ} (h : FourCoupledTwoCovers c u v) :
    [u ^ 2, v ^ 2, (u + v) ^ 2, (u - v) ^ 2].Nodup ∧
      (∃ Y₁ : ℤ, OnCongruentCurveInt u (c ^ 2) Y₁ ∧ Y₁ ≠ 0) ∧
      (∃ Y₂ : ℤ, OnCongruentCurveInt v (c ^ 2) Y₂ ∧ Y₂ ≠ 0) ∧
      (∃ Y₃ : ℤ, OnCongruentCurveInt (u + v) (c ^ 2) Y₃ ∧ Y₃ ≠ 0) ∧
      (∃ Y₄ : ℤ, OnCongruentCurveInt (u - v) (c ^ 2) Y₄ ∧ Y₄ ≠ 0) := by
  rcases h with ⟨hnodup, ⟨β₁, γ₁, h1⟩, ⟨β₂, γ₂, h2⟩, ⟨β₃, γ₃, h3⟩, ⟨β₄, γ₄, h4⟩⟩
  rcases nonDegenerateTwoCoverInt_lands_on_nonTwoTorsion h1 with ⟨hc1, hy1, _⟩
  rcases nonDegenerateTwoCoverInt_lands_on_nonTwoTorsion h2 with ⟨hc2, hy2, _⟩
  rcases nonDegenerateTwoCoverInt_lands_on_nonTwoTorsion h3 with ⟨hc3, hy3, _⟩
  rcases nonDegenerateTwoCoverInt_lands_on_nonTwoTorsion h4 with ⟨hc4, hy4, _⟩
  exact ⟨(four_steps_natAbs_nodup_iff_sq_nodup u v).mp hnodup,
    ⟨c * β₁ * γ₁, hc1, hy1⟩,
    ⟨c * β₂ * γ₂, hc2, hy2⟩,
    ⟨c * β₃ * γ₃, hc3, hy3⟩,
    ⟨c * β₄ * γ₄, hc4, hy4⟩⟩

end MagicSquared.Elliptic.HomogeneousTwoCover
