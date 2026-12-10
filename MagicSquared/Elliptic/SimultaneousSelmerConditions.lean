import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.HomogeneousTwoCover
import MagicSquared.Elliptic.DuplicationFormula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous 2-Selmer Norm Identities and Point-Halving on Magic Square Curves

On `E_d : Y ^ 2 = X ^ 3 - d ^ 2 * X`, complete 2-descent maps `(X, Y)` to `(X, X - d, X + d)` in
`(ℚ^× / (ℚ^×)^2)^3`. Whenever `c ^ 2 - d = x ^ 2` and `c ^ 2 + d = z ^ 2` (`IsTwoCover d c x z`),
`P = (c ^ 2, c * x * z)` has `(X, X - d, X + d) = (c ^ 2, x ^ 2, z ^ 2)` trivial (`(1, 1, 1)`).

1. **2-Selmer norm identities**: `(z ± x) ^ 2 = 2 * (c ^ 2 ± x * z)`, `2 * (c ^ 2 ± Y / c)` are
   squares, and `HasTrivialTwoDescentInt` / `HasTrivialTwoDescentRat` hold at `X = c ^ 2`.
2. **Denominator-free point-halving (`P = [2]Q`) & 2-descent exactness**: `halfPoint c x z =
   ((c + x) * (c + z), (c + x) * (c + z) * (x + z))` lies on `E_d` over any commutative ring, is
   non-2-torsion for `d ≠ 0`, satisfies `[2](halfPoint c x z) = (c ^ 2, c * x * z)` with exact
   sign, is mutually inverse to `(dupRoot, dupSubRoot, dupAddRoot)`, yields all four `[2]`-preimages
   in `E_d(ℤ)`, and proves `HasTrivialTwoDescentRat d X ↔ (X, Y) ∈ [2](E_d(ℚ) \ E_d[2])`.
3. **Magic square simultaneous halving**: every `IsMagicSquareOfSquares (lucasSquare ((c : ℤ)^2) u v)`
   (`c > 0`) lifts each `P_k = (c ^ 2, c * x_k * z_k)` to a positive non-2-torsion **integral**
   `Q_k ∈ E_{d_k}(ℤ)` with `[2]Q_k = P_k` across all four curves `d_k ∈ {u, v, u + v, u - v}`.
-/

namespace MagicSquared.Elliptic.SimultaneousSelmerConditions

open MagicSquared.Elliptic.CongruentCurve
open MagicSquared.Elliptic.HomogeneousTwoCover
open MagicSquared.Elliptic.DuplicationFormula

/-! ## 1. 2-Selmer Norm Identities and Triviality of the Complete 2-Descent Map -/

/-- Positive 2-Selmer norm identity: `(z + x) ^ 2 = 2 * (c ^ 2 + x * z)`. -/
theorem selmer_norm_add_sq {R : Type*} [CommRing R] {d c x z : R}
    (h : IsTwoCover d c x z) :
    (z + x) ^ 2 = 2 * (c ^ 2 + x * z) := by
  rcases h with ⟨hx, hz⟩
  linear_combination -hx - hz

/-- Negative 2-Selmer norm identity: `(z - x) ^ 2 = 2 * (c ^ 2 - x * z)`. -/
theorem selmer_norm_sub_sq {R : Type*} [CommRing R] {d c x z : R}
    (h : IsTwoCover d c x z) :
    (z - x) ^ 2 = 2 * (c ^ 2 - x * z) := by
  rcases h with ⟨hx, hz⟩
  linear_combination -hx - hz

/-- Product of the two 2-Selmer norm identities:
`(z + x) ^ 2 * (z - x) ^ 2 = 4 * d ^ 2` and `4 * (c ^ 4 - x ^ 2 * z ^ 2) = 4 * d ^ 2`. -/
theorem selmer_norm_mul_sq {R : Type*} [CommRing R] {d c x z : R}
    (h : IsTwoCover d c x z) :
    (z + x) ^ 2 * (z - x) ^ 2 = 4 * d ^ 2 ∧
      4 * (c ^ 4 - x ^ 2 * z ^ 2) = 4 * d ^ 2 := by
  rcases h with ⟨hx, hz⟩
  exact ⟨by linear_combination (z ^ 2 - x ^ 2 + 2 * d) * hx + (x ^ 2 - z ^ 2 - 2 * d) * hz,
    by linear_combination 4 * z ^ 2 * hx + 4 * (c ^ 2 - d) * hz⟩

/-- Ordinate form of the 2-Selmer norm identities over `ℚ`: for `P = (c ^ 2, Y)` with
`Y = c * x * z` and `c ≠ 0`, both `2 * (c ^ 2 + Y / c)` and `2 * (c ^ 2 - Y / c)` are squares. -/
theorem selmer_ordinate_norm_rat {d c x z Y : ℚ}
    (h : TwoCoverRat d c x z) (hc : c ≠ 0) (hY : Y = c * x * z) :
    2 * (c ^ 2 + Y / c) = (z + x) ^ 2 ∧
      2 * (c ^ 2 - Y / c) = (z - x) ^ 2 := by
  have hYc : Y / c = x * z := by rw [hY]; field_simp [hc]; ring
  rw [hYc]
  exact ⟨(selmer_norm_add_sq h).symm, (selmer_norm_sub_sq h).symm⟩

/-- Triviality of the complete 2-descent map `(X, X - d, X + d)` over `ℤ`: all three linear
factors of `X ^ 3 - d ^ 2 * X` are integer squares simultaneously. -/
def HasTrivialTwoDescentInt (d X : ℤ) : Prop :=
  IsSquareInt X ∧ IsSquareInt (X - d) ∧ IsSquareInt (X + d)

/-- Triviality of the complete 2-descent map `(X, X - d, X + d)` over `ℚ`: all three linear
factors of `X ^ 3 - d ^ 2 * X` are rational squares simultaneously. -/
def HasTrivialTwoDescentRat (d X : ℚ) : Prop :=
  (∃ r : ℚ, X = r ^ 2) ∧ (∃ r : ℚ, X - d = r ^ 2) ∧ (∃ r : ℚ, X + d = r ^ 2)

/-- Every integer 2-covering trivializes `(X, X - d, X + d) = (c ^ 2, x ^ 2, z ^ 2)` at `X = c ^ 2`. -/
theorem twoCover_trivializes_twoDescent_int {d c x z : ℤ} (h : TwoCoverInt d c x z) :
    HasTrivialTwoDescentInt d (c ^ 2) :=
  ⟨⟨c, rfl⟩, ⟨x, h.1⟩, ⟨z, h.2⟩⟩

/-- Every rational 2-covering trivializes `(X, X - d, X + d) = (c ^ 2, x ^ 2, z ^ 2)` at `X = c ^ 2`. -/
theorem twoCover_trivializes_twoDescent_rat {d c x z : ℚ} (h : TwoCoverRat d c x z) :
    HasTrivialTwoDescentRat d (c ^ 2) :=
  ⟨⟨c, rfl⟩, ⟨x, h.1⟩, ⟨z, h.2⟩⟩

/-! ## 2. Explicit Integral & Rational Point-Halving (`P = [2]Q`) via `DuplicationFormula` -/

/-- Abscissa `(c + x) * (c + z)` of the canonical `[2]`-preimage `Q` of `(c ^ 2, c * x * z)`. -/
def halfPointX {R : Type*} [CommRing R] (c x z : R) : R := (c + x) * (c + z)

/-- Ordinate `(c + x) * (c + z) * (x + z)` of the canonical `[2]`-preimage `Q` of `(c ^ 2, c * x * z)`. -/
def halfPointY {R : Type*} [CommRing R] (c x z : R) : R := (c + x) * (c + z) * (x + z)

/-- Denominator-free half-point `Q = ((c + x) * (c + z), (c + x) * (c + z) * (x + z))` on `E_d`. -/
def halfPoint {R : Type*} [CommRing R] (c x z : R) : R × R := (halfPointX c x z, halfPointY c x z)

/-- Over any commutative ring, `halfPoint c x z` satisfies `Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
theorem halfPoint_on_curve {R : Type*} [CommRing R] {d c x z : R} (h : IsTwoCover d c x z) :
    (halfPointY c x z) ^ 2 = (halfPointX c x z) ^ 3 - d ^ 2 * (halfPointX c x z) := by
  rcases h with ⟨hx, hz⟩
  unfold halfPointX halfPointY
  linear_combination
    (-(c + z) ^ 2 * (-c ^ 2 + c * x + c * z - d + x ^ 2 + x * z + z ^ 2)) * hx +
    (-(c + z) * (2 * c ^ 3 + 2 * c ^ 2 * x + 2 * c ^ 2 * z - 2 * c * d +
      2 * c * x * z - d * x - d * z)) * hz

/-- Denominator-free duplication-root numerator identity: `X_Q ^ 2 + d ^ 2 = 2 * c * Y_Q`. -/
theorem halfPoint_dupRoot_num {R : Type*} [CommRing R] {d c x z : R} (h : IsTwoCover d c x z) :
    (halfPointX c x z) ^ 2 + d ^ 2 = 2 * c * (halfPointY c x z) := by
  rcases h with ⟨hx, hz⟩; unfold halfPointX halfPointY
  linear_combination (c - z) * (c + z) * hx + d * hz

/-- Denominator-free lower 3-AP duplication numerator: `X_Q ^ 2 - 2 * d * X_Q - d ^ 2 = 2 * x * Y_Q`. -/
theorem halfPoint_dupSubRoot_num {R : Type*} [CommRing R] {d c x z : R} (h : IsTwoCover d c x z) :
    (halfPointX c x z) ^ 2 - 2 * d * (halfPointX c x z) - d ^ 2 = 2 * x * (halfPointY c x z) := by
  rcases h with ⟨hx, hz⟩; unfold halfPointX halfPointY
  linear_combination (c + z) * (c + 2 * x + z) * hx - d * hz

/-- Denominator-free upper 3-AP duplication numerator: `X_Q ^ 2 + 2 * d * X_Q - d ^ 2 = 2 * z * Y_Q`. -/
theorem halfPoint_dupAddRoot_num {R : Type*} [CommRing R] {d c x z : R} (h : IsTwoCover d c x z) :
    (halfPointX c x z) ^ 2 + 2 * d * (halfPointX c x z) - d ^ 2 = 2 * z * (halfPointY c x z) := by
  rcases h with ⟨hx, hz⟩; unfold halfPointX halfPointY
  linear_combination (z - c) * (c + z) * hx + (2 * (c + x) * (c + z) - d) * hz

/-- Over `ℤ`, for any `TwoCoverInt d c x z` with `d ≠ 0`, `halfPoint c x z` is non-2-torsion. -/
theorem halfPoint_nonTwoTorsion_int {d c x z : ℤ} (h : TwoCoverInt d c x z) (hd : d ≠ 0) :
    IsNonTwoTorsionPoint d (halfPointX c x z) (halfPointY c x z) := by
  refine ⟨halfPoint_on_curve h, ?_⟩
  rcases h with ⟨hx, hz⟩; unfold halfPointY
  have hcx : c + x ≠ 0 := fun h0 => hd (by linear_combination -hx + (c - x) * h0)
  have hcz : c + z ≠ 0 := fun h0 => hd (by linear_combination hz - (c - z) * h0)
  have hxz : x + z ≠ 0 := fun h0 => hd (by
    have h2 : 2 * d = 0 := by linear_combination hz - hx - (x - z) * h0
    linarith)
  exact mul_ne_zero (mul_ne_zero hcx hcz) hxz

/-- Over `ℚ`, for any `TwoCoverRat d c x z` with `d ≠ 0`, `halfPoint c x z` is non-2-torsion. -/
theorem halfPoint_nonTwoTorsion_rat {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    CongruentCurve.IsNonTwoTorsionPointRat d (halfPointX c x z) (halfPointY c x z) := by
  refine ⟨halfPoint_on_curve h, ?_⟩
  rcases h with ⟨hx, hz⟩; unfold halfPointY
  have hcx : c + x ≠ 0 := fun h0 => hd (by linear_combination -hx + (c - x) * h0)
  have hcz : c + z ≠ 0 := fun h0 => hd (by linear_combination hz - (c - z) * h0)
  have hxz : x + z ≠ 0 := fun h0 => hd (by
    have h2 : 2 * d = 0 := by linear_combination hz - hx - (x - z) * h0
    linarith)
  exact mul_ne_zero (mul_ne_zero hcx hcz) hxz

/-- **Exact Duplication Recovery (`[2]Q = P`)**: for any rational 2-covering `(c, x, z)` with
`d ≠ 0`, `Q = halfPoint c x z` satisfies `(dupRoot, dupSubRoot, dupAddRoot) = (c, x, z)`, and
therefore `[2]Q = (X2, Y2) = (c ^ 2, c * x * z)` with exact sign. -/
theorem halfPoint_doubles_to_point_rat {d c x z : ℚ} (h : TwoCoverRat d c x z) (hd : d ≠ 0) :
    dupRoot d (halfPointX c x z) (halfPointY c x z) = c ∧
      dupSubRoot d (halfPointX c x z) (halfPointY c x z) = x ∧
      dupAddRoot d (halfPointX c x z) (halfPointY c x z) = z ∧
      X2 d (halfPointX c x z) (halfPointY c x z) = c ^ 2 ∧
      Y2 d (halfPointX c x z) (halfPointY c x z) = c * x * z := by
  have hY : halfPointY c x z ≠ 0 := (halfPoint_nonTwoTorsion_rat h hd).2
  have h2Y : (2 : ℚ) * halfPointY c x z ≠ 0 := mul_ne_zero two_ne_zero hY
  have hroot : dupRoot d (halfPointX c x z) (halfPointY c x z) = c := by
    unfold dupRoot; rw [halfPoint_dupRoot_num h]; field_simp [h2Y]; ring
  have hsub : dupSubRoot d (halfPointX c x z) (halfPointY c x z) = x := by
    unfold dupSubRoot; rw [halfPoint_dupSubRoot_num h]; field_simp [h2Y]; ring
  have hadd : dupAddRoot d (halfPointX c x z) (halfPointY c x z) = z := by
    unfold dupAddRoot; rw [halfPoint_dupAddRoot_num h]; field_simp [h2Y]; ring
  exact ⟨hroot, hsub, hadd, by rw [X2_eq_dupRoot_sq, hroot],
    by rw [Y2_eq_prod_roots _ _ _ hY, hroot, hsub, hadd]⟩

/-- Two-sided birational inverse identity: applying `halfPoint` to `(dupRoot, dupSubRoot, dupAddRoot)`
of any non-2-torsion point `(X, Y)` on `E_d(ℚ)` recovers `(X, Y)` identically. -/
theorem halfPoint_of_dupRoots_eq_self {d X Y : ℚ}
    (hcurve : CongruentCurve.OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    halfPoint (dupRoot d X Y) (dupSubRoot d X Y) (dupAddRoot d X Y) = (X, Y) := by
  unfold CongruentCurve.OnCongruentCurveRat at hcurve
  unfold halfPoint halfPointX halfPointY dupRoot dupSubRoot dupAddRoot
  ext
  · dsimp; field_simp [hY]; linear_combination -4 * X * hcurve
  · dsimp; field_simp [hY]; linear_combination (-8 * Y ^ 2 - 8 * (X ^ 3 - d ^ 2 * X)) * hcurve

/-- Integer specialization of `halfPoint_doubles_to_point_rat`: `halfPoint a b g` is a non-2-torsion
integral point on `E_d(ℤ)` whose rational double `[2]Q` equals `((a : ℚ) ^ 2, a * b * g)`. -/
theorem halfPointInt_doubles {d : ℤ} (a b g : ℤ) (h : TwoCoverInt d a b g) (hd : d ≠ 0) :
    IsNonTwoTorsionPoint d (halfPointX a b g) (halfPointY a b g) ∧
      X2 (d : ℚ) (Int.cast (halfPointX a b g)) (Int.cast (halfPointY a b g)) = (a : ℚ) ^ 2 ∧
      Y2 (d : ℚ) (Int.cast (halfPointX a b g)) (Int.cast (halfPointY a b g)) =
        (a : ℚ) * (b : ℚ) * (g : ℚ) := by
  have hQ : TwoCoverRat (d : ℚ) (a : ℚ) (b : ℚ) (g : ℚ) :=
    ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨_, _, _, hX2, hY2⟩ := halfPoint_doubles_to_point_rat hQ (by exact_mod_cast hd)
  exact ⟨halfPoint_nonTwoTorsion_int h hd,
    by simpa [halfPointX, halfPointY] using hX2, by simpa [halfPointX, halfPointY] using hY2⟩

/-- **All Four `[2]`-Preimages Are Integral**: for any integer 2-covering `c ^ 2 - d = x ^ 2 ∧
c ^ 2 + d = z ^ 2` (`d ≠ 0`), all four sign-even lifts `(c, x, z)`, `(c, -x, -z)`, `(-c, -x, z)`,
and `(-c, x, -z)` give non-2-torsion **integral** points on `E_d(ℤ)` doubling to `(c ^ 2, c * x * z)`. -/
theorem all_four_integral_halfPoints {d c x z : ℤ} (h : TwoCoverInt d c x z) (hd : d ≠ 0) :
    ∀ t ∈ ([(c, x, z), (c, -x, -z), (-c, -x, z), (-c, x, -z)] : List (ℤ × ℤ × ℤ)),
      IsNonTwoTorsionPoint d (halfPointX t.1 t.2.1 t.2.2) (halfPointY t.1 t.2.1 t.2.2) ∧
        X2 (d : ℚ) (Int.cast (halfPointX t.1 t.2.1 t.2.2)) (Int.cast (halfPointY t.1 t.2.1 t.2.2)) =
          (c : ℚ) ^ 2 ∧
        Y2 (d : ℚ) (Int.cast (halfPointX t.1 t.2.1 t.2.2)) (Int.cast (halfPointY t.1 t.2.1 t.2.2)) =
          (c : ℚ) * (x : ℚ) * (z : ℚ) := by
  rcases h with ⟨hx, hz⟩
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> dsimp only
  · exact halfPointInt_doubles c x z ⟨hx, hz⟩ hd
  · obtain ⟨hpt, hX2, hY2⟩ :=
      halfPointInt_doubles c (-x) (-z) ⟨by rw [neg_sq]; exact hx, by rw [neg_sq]; exact hz⟩ hd
    exact ⟨hpt, hX2, by rw [hY2]; push_cast; ring⟩
  · obtain ⟨hpt, hX2, hY2⟩ :=
      halfPointInt_doubles (-c) (-x) z ⟨by rw [neg_sq, neg_sq]; exact hx, by rw [neg_sq]; exact hz⟩ hd
    exact ⟨hpt, by rw [hX2]; push_cast; ring, by rw [hY2]; push_cast; ring⟩
  · obtain ⟨hpt, hX2, hY2⟩ :=
      halfPointInt_doubles (-c) x (-z) ⟨by rw [neg_sq]; exact hx, by rw [neg_sq, neg_sq]; exact hz⟩ hd
    exact ⟨hpt, by rw [hX2]; push_cast; ring, by rw [hY2]; push_cast; ring⟩

/-- **Fundamental Complete 2-Descent Exactness on `E_d(ℚ)` (`d ≠ 0`)**: a non-2-torsion rational
point `(X, Y)` on `E_d` has `HasTrivialTwoDescentRat d X` (`X`, `X - d`, `X + d` all rational
squares) **if and only if** `(X, Y) = [2]Q` for some non-2-torsion `Q = (Qx, Qy)` on `E_d(ℚ)`. -/
theorem hasTrivialTwoDescentRat_iff_exists_halfPoint {d X Y : ℚ}
    (hd : d ≠ 0) (hpt : CongruentCurve.IsNonTwoTorsionPointRat d X Y) :
    HasTrivialTwoDescentRat d X ↔
      ∃ Qx Qy : ℚ,
        CongruentCurve.IsNonTwoTorsionPointRat d Qx Qy ∧ X2 d Qx Qy = X ∧ Y2 d Qx Qy = Y := by
  rcases hpt with ⟨hcurve, _hY⟩
  constructor
  · rintro ⟨⟨c, rfl⟩, ⟨x, hx⟩, ⟨z, hz⟩⟩
    rcases sqAbscissa_lift_rat hcurve hx hz with ⟨hcov, hmap⟩ | ⟨hcov, hmap⟩
    · have hYeq : Y = c * x * z := (Prod.mk.inj hmap).2.symm
      obtain ⟨_, _, _, hX2, hY2⟩ := halfPoint_doubles_to_point_rat hcov hd
      exact ⟨halfPointX c x z, halfPointY c x z,
        halfPoint_nonTwoTorsion_rat hcov hd, hX2, hY2.trans hYeq.symm⟩
    · have hYeq : Y = c * x * (-z) := (Prod.mk.inj hmap).2.symm
      obtain ⟨_, _, _, hX2, hY2⟩ := halfPoint_doubles_to_point_rat hcov hd
      exact ⟨halfPointX c x (-z), halfPointY c x (-z),
        halfPoint_nonTwoTorsion_rat hcov hd, hX2, hY2.trans hYeq.symm⟩
  · rintro ⟨Qx, Qy, ⟨hQcurve, hQy⟩, rfl, rfl⟩
    exact ⟨⟨dupRoot d Qx Qy, X2_eq_dupRoot_sq d Qx Qy⟩,
      ⟨dupSubRoot d Qx Qy, X2_sub_eq_sq d Qx Qy hQcurve hQy⟩,
      ⟨dupAddRoot d Qx Qy, X2_add_eq_sq d Qx Qy hQcurve hQy⟩⟩

/-! ## 3. Simultaneous 2-Selmer Norms and `[2]`-Halving Across a Magic Square of Squares -/

/-- Simultaneous 2-Selmer norm identities across all four antipodal root pairs of any root grid
`R : RootSquare3x3` with `R.toSquare = lucasSquare C u v`: `(z_k ± x_k) ^ 2 = 2 * (c ^ 2 ± x_k * z_k)`. -/
theorem rootSquare_simultaneous_selmer_norms (R : RootSquare3x3) (C u v : ℤ)
    (hluc : R.toSquare = lucasSquare C u v) :
    ((R.r22 : ℤ) + R.r00) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 + (R.r00 : ℤ) * R.r22) ∧
      ((R.r22 : ℤ) - R.r00) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 - (R.r00 : ℤ) * R.r22) ∧
      ((R.r20 : ℤ) + R.r02) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 + (R.r02 : ℤ) * R.r20) ∧
      ((R.r20 : ℤ) - R.r02) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 - (R.r02 : ℤ) * R.r20) ∧
      ((R.r01 : ℤ) + R.r21) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 + (R.r21 : ℤ) * R.r01) ∧
      ((R.r01 : ℤ) - R.r21) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 - (R.r21 : ℤ) * R.r01) ∧
      ((R.r10 : ℤ) + R.r12) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 + (R.r12 : ℤ) * R.r10) ∧
      ((R.r10 : ℤ) - R.r12) ^ 2 = 2 * ((R.r11 : ℤ) ^ 2 - (R.r12 : ℤ) * R.r10) := by
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := congrArg Square3x3.a00 hluc
  have e01 : (R.r01 : ℤ) ^ 2 = C + u + v := congrArg Square3x3.a01 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := congrArg Square3x3.a02 hluc
  have e10 : (R.r10 : ℤ) ^ 2 = C + u - v := congrArg Square3x3.a10 hluc
  have e11 : (R.r11 : ℤ) ^ 2 = C := congrArg Square3x3.a11 hluc
  have e12 : (R.r12 : ℤ) ^ 2 = C - u + v := congrArg Square3x3.a12 hluc
  have e20 : (R.r20 : ℤ) ^ 2 = C + v := congrArg Square3x3.a20 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = C - u - v := congrArg Square3x3.a21 hluc
  have e22 : (R.r22 : ℤ) ^ 2 = C + u := congrArg Square3x3.a22 hluc
  have hc1 : TwoCoverInt u (R.r11 : ℤ) (R.r00 : ℤ) (R.r22 : ℤ) := ⟨by linarith, by linarith⟩
  have hc2 : TwoCoverInt v (R.r11 : ℤ) (R.r02 : ℤ) (R.r20 : ℤ) := ⟨by linarith, by linarith⟩
  have hc3 : TwoCoverInt (u + v) (R.r11 : ℤ) (R.r21 : ℤ) (R.r01 : ℤ) := ⟨by linarith, by linarith⟩
  have hc4 : TwoCoverInt (u - v) (R.r11 : ℤ) (R.r12 : ℤ) (R.r10 : ℤ) := ⟨by linarith, by linarith⟩
  exact ⟨selmer_norm_add_sq hc1, selmer_norm_sub_sq hc1, selmer_norm_add_sq hc2,
    selmer_norm_sub_sq hc2, selmer_norm_add_sq hc3, selmer_norm_sub_sq hc3,
    selmer_norm_add_sq hc4, selmer_norm_sub_sq hc4⟩

/-- Single-step Selmer triviality and integral halving when `0 < c`, `d ≠ 0`, and `c ^ 2 ± d` are
positive squares. -/
theorem pos_squares_step_is_double {c d : ℤ} (hc : 0 < c) (hd : d ≠ 0)
    (hsub : IsPosSquare (c ^ 2 - d)) (hadd : IsPosSquare (c ^ 2 + d)) :
    HasTrivialTwoDescentInt d (c ^ 2) ∧ HasTrivialTwoDescentRat (d : ℚ) ((c : ℚ) ^ 2) ∧
      ∃ x z : ℤ,
        0 < x ∧ 0 < z ∧ TwoCoverInt d c x z ∧
        (z + x) ^ 2 = 2 * (c ^ 2 + x * z) ∧ (z - x) ^ 2 = 2 * (c ^ 2 - x * z) ∧
        0 < halfPointX c x z ∧ 0 < halfPointY c x z ∧
        IsNonTwoTorsionPoint d (halfPointX c x z) (halfPointY c x z) ∧
        X2 (d : ℚ) (Int.cast (halfPointX c x z)) (Int.cast (halfPointY c x z)) = (c : ℚ) ^ 2 ∧
        Y2 (d : ℚ) (Int.cast (halfPointX c x z)) (Int.cast (halfPointY c x z)) =
          (c : ℚ) * (x : ℚ) * (z : ℚ) := by
  obtain ⟨x, hx_pos, hx_eq⟩ := (isPosSquare_iff_exists_pos_root (c ^ 2 - d)).mp hsub
  obtain ⟨z, hz_pos, hz_eq⟩ := (isPosSquare_iff_exists_pos_root (c ^ 2 + d)).mp hadd
  have hcov : TwoCoverInt d c x z := ⟨hx_eq, hz_eq⟩
  have hcovQ : TwoCoverRat (d : ℚ) (c : ℚ) (x : ℚ) (z : ℚ) :=
    ⟨by exact_mod_cast hx_eq, by exact_mod_cast hz_eq⟩
  obtain ⟨hnt, hX2, hY2⟩ := halfPointInt_doubles c x z hcov hd
  have hXpos : 0 < halfPointX c x z := mul_pos (by linarith) (by linarith)
  exact ⟨twoCover_trivializes_twoDescent_int hcov,
    by simpa using twoCover_trivializes_twoDescent_rat hcovQ,
    x, z, hx_pos, hz_pos, hcov, selmer_norm_add_sq hcov, selmer_norm_sub_sq hcov,
    hXpos, mul_pos hXpos (by linarith), hnt, hX2, hY2⟩

/-- **Main Theorem (`magic_square_points_are_doubles_on_four_curves`)**: for any `3 × 3` magic
square of squares `lucasSquare ((c : ℤ) ^ 2) u v` (`0 < c`), across all four pairwise-distinct
nonzero steps `d ∈ [u, v, u + v, u - v]`, the shared abscissa `X = (c : ℤ) ^ 2` trivializes the
complete 2-descent map `(X, X - d, X + d)` and every associated curve point
`P_d = (c ^ 2, c * x_d * z_d) ∈ E_d(ℤ)` is the exact Bachet–Fermat double `[2]Q_d` of the
strictly positive non-2-torsion **integral** point
`Q_d = ((c + x_d) * (c + z_d), (c + x_d) * (c + z_d) * (x_d + z_d)) ∈ E_d(ℤ)`. -/
theorem magic_square_points_are_doubles_on_four_curves {c : ℕ} (hc : 0 < c) (u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
      ∀ d ∈ [u, v, u + v, u - v],
        d ≠ 0 ∧ HasTrivialTwoDescentInt d ((c : ℤ) ^ 2) ∧
        HasTrivialTwoDescentRat (d : ℚ) ((c : ℚ) ^ 2) ∧
        ∃ x z : ℤ,
          0 < x ∧ 0 < z ∧ TwoCoverInt d (c : ℤ) x z ∧
          (z + x) ^ 2 = 2 * ((c : ℤ) ^ 2 + x * z) ∧ (z - x) ^ 2 = 2 * ((c : ℤ) ^ 2 - x * z) ∧
          0 < halfPointX (c : ℤ) x z ∧ 0 < halfPointY (c : ℤ) x z ∧
          IsNonTwoTorsionPoint d (halfPointX (c : ℤ) x z) (halfPointY (c : ℤ) x z) ∧
          X2 (d : ℚ) (Int.cast (halfPointX (c : ℤ) x z)) (Int.cast (halfPointY (c : ℤ) x z)) =
            (c : ℚ) ^ 2 ∧
          Y2 (d : ℚ) (Int.cast (halfPointX (c : ℤ) x z)) (Int.cast (halfPointY (c : ℤ) x z)) =
            (c : ℚ) * (x : ℚ) * (z : ℚ) := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Int.ofNat_pos.mpr hc
  rcases h with ⟨_hmagic, hdist, hpos⟩
  obtain ⟨hnodup, hu, hv, huv_add, huv_sub⟩ := lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hdist
  unfold AllPositiveSquares Square3x3.toList lucasSquare at hpos
  have ha00 : IsPosSquare ((c : ℤ) ^ 2 - u) := hpos _ (by simp)
  have ha22 : IsPosSquare ((c : ℤ) ^ 2 + u) := hpos _ (by simp)
  have ha02 : IsPosSquare ((c : ℤ) ^ 2 - v) := hpos _ (by simp)
  have ha20 : IsPosSquare ((c : ℤ) ^ 2 + v) := hpos _ (by simp)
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
  · exact ⟨hu, pos_squares_step_is_double hcZ hu ha00 ha22⟩
  · exact ⟨hv, pos_squares_step_is_double hcZ hv ha02 ha20⟩
  · exact ⟨huv_add, pos_squares_step_is_double hcZ huv_add ha21 ha01⟩
  · exact ⟨huv_sub, pos_squares_step_is_double hcZ huv_sub ha12 ha10⟩

end MagicSquared.Elliptic.SimultaneousSelmerConditions
