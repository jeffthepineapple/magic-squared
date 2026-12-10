import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Six-Quadrics Variety in `ℙ⁸` (`MagicSquared.Geometry.SixQuadricsVariety`)

A `3×3` grid of squares `R.toSquare` (with root coordinates `R : RootSquare3x3`) has equal
magic sums along all 3 rows, 3 columns, and 2 main diagonals if and only if its 9 root
coordinates satisfy 6 homogeneous quadratic equations:
- 4 antipodal quadrics (`r00^2 + r22^2 = 2*r11^2`, `r02^2 + r20^2 = 2*r11^2`,
  `r01^2 + r21^2 = 2*r11^2`, `r10^2 + r12^2 = 2*r11^2`),
- Row 0 quadric (`r00^2 + r01^2 + r02^2 = 3*r11^2`),
- Column 0 quadric (`r00^2 + r10^2 + r20^2 = 3*r11^2`).

Geometrically, these 6 linearly independent homogeneous quadrics define the complete-intersection
surface `V ⊂ ℙ⁸` (of degree `2⁶ = 64` as a `(ℤ/2ℤ)⁶`-branched cover of `ℙ²` in the free square
coordinates `[r11² : r22² : r20²]`) whose non-degenerate rational points correspond to `3×3`
magic squares of squares.

## Main Definitions & Results
- `SixQuadricsSystem`: the 6 homogeneous quadrics on `RootSquare3x3` over `ℕ`.
- `SixQuadricsSystemInt` / `SixQuadricsHomogeneous`: `ℤ`-homogeneous formulations.
- `isMagicSum_roots_iff_sixQuadrics`: `(∃ M, IsMagicSum R.toSquare M) ↔ SixQuadricsSystem R`.
- `isMagicSquareOfSquares_roots_iff_sixQuadrics`: characterizes `IsMagicSquareOfSquares R.toSquare`
  via `SixQuadricsSystem R ∧ AllDistinct R.toSquare ∧ R.AllPos`.
- `sixQuadricsSystem_iff_eliminated`: triangular elimination of 6 squares in terms of
  `(r11², r22², r20²)`, exhibiting the branched cover over `ℙ²`.
- `sixQuadrics_linear_independent`: linear independence of the 6 defining quadratic forms.
- `sixQuadricsSystem_scale_iff` & `sixQuadricsSystem_divBy`: projective scaling invariance.
- `sixQuadricsSystem_sphere_identity` & `sixQuadricsSystem_center_zero_iff`: total norm identity
  `∑ r_ij² = 9 * r11²` and emptiness of the real/natural locus on the hyperplane `r11 = 0`
  away from the origin.
-/

namespace MagicSquared.Geometry.SixQuadricsVariety

/-- The system of 6 homogeneous quadrics over `ℕ` cutting out the magic-square-of-squares
variety on a root grid `R : RootSquare3x3`: the 4 antipodal equations together with Row 0
and Column 0. -/
def SixQuadricsSystem (R : RootSquare3x3) : Prop :=
  R.r00 ^ 2 + R.r22 ^ 2 = 2 * R.r11 ^ 2 ∧
  R.r02 ^ 2 + R.r20 ^ 2 = 2 * R.r11 ^ 2 ∧
  R.r01 ^ 2 + R.r21 ^ 2 = 2 * R.r11 ^ 2 ∧
  R.r10 ^ 2 + R.r12 ^ 2 = 2 * R.r11 ^ 2 ∧
  R.r00 ^ 2 + R.r01 ^ 2 + R.r02 ^ 2 = 3 * R.r11 ^ 2 ∧
  R.r00 ^ 2 + R.r10 ^ 2 + R.r20 ^ 2 = 3 * R.r11 ^ 2

instance (R : RootSquare3x3) : Decidable (SixQuadricsSystem R) := by
  unfold SixQuadricsSystem
  infer_instance

/-- Integer-cast formulation of the 6 homogeneous quadrics on `RootSquare3x3`. -/
def SixQuadricsSystemInt (R : RootSquare3x3) : Prop :=
  (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
  (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
  (R.r01 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
  (R.r10 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
  (R.r00 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 + (R.r02 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 ∧
  (R.r00 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2

/-- Homogeneous system of 6 quadrics in signed projective coordinates `[x00 : ... : x22]` over `ℤ`. -/
def SixQuadricsHomogeneous (x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℤ) : Prop :=
  x00 ^ 2 + x22 ^ 2 = 2 * x11 ^ 2 ∧
  x02 ^ 2 + x20 ^ 2 = 2 * x11 ^ 2 ∧
  x01 ^ 2 + x21 ^ 2 = 2 * x11 ^ 2 ∧
  x10 ^ 2 + x12 ^ 2 = 2 * x11 ^ 2 ∧
  x00 ^ 2 + x01 ^ 2 + x02 ^ 2 = 3 * x11 ^ 2 ∧
  x00 ^ 2 + x10 ^ 2 + x20 ^ 2 = 3 * x11 ^ 2

/-- The `ℕ` and `ℤ` formulations of `SixQuadricsSystem` are equivalent. -/
theorem sixQuadricsSystem_iff_int (R : RootSquare3x3) :
    SixQuadricsSystem R ↔ SixQuadricsSystemInt R := by
  unfold SixQuadricsSystem SixQuadricsSystemInt
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5, by exact_mod_cast h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4, by exact_mod_cast h5, by exact_mod_cast h6⟩

/-- `SixQuadricsSystemInt` agrees with `SixQuadricsHomogeneous` on cast roots. -/
theorem sixQuadricsSystemInt_iff_homogeneous (R : RootSquare3x3) :
    SixQuadricsSystemInt R ↔
      SixQuadricsHomogeneous R.r00 R.r01 R.r02 R.r10 R.r11 R.r12 R.r20 R.r21 R.r22 :=
  Iff.rfl

/-- Explicit magic sum `3 * r11²` on `R.toSquare` is equivalent to `SixQuadricsSystem R`. -/
theorem isMagicSum_three_center_roots_iff_sixQuadrics (R : RootSquare3x3) :
    IsMagicSum R.toSquare (3 * (R.r11 : ℤ) ^ 2) ↔ SixQuadricsSystem R := by
  rw [sixQuadricsSystem_iff_int]
  unfold IsMagicSum RootSquare3x3.toSquare SixQuadricsSystemInt
  dsimp only
  constructor
  · rintro ⟨hr0, hr1, _hr2, hc0, hc1, _hc2, hd0, hd1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨he1, he2, he3, he4, hr0, hc0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Main Theorem (Card 5E)**: `R.toSquare` is a magic square (for some magic sum `M`)
if and only if `R` lies on the 6-quadric variety `SixQuadricsSystem R`. -/
theorem isMagicSum_roots_iff_sixQuadrics (R : RootSquare3x3) :
    (∃ M : ℤ, IsMagicSum R.toSquare M) ↔ SixQuadricsSystem R := by
  constructor
  · rintro ⟨M, hM⟩
    have hMc := magic_sum_eq_three_center R.toSquare M hM
    simp only [RootSquare3x3.toSquare] at hMc
    rw [hMc] at hM
    exact (isMagicSum_three_center_roots_iff_sixQuadrics R).mp hM
  · intro hQ
    exact ⟨3 * (R.r11 : ℤ) ^ 2, (isMagicSum_three_center_roots_iff_sixQuadrics R).mpr hQ⟩

/-- Over arbitrary signed integer coordinates, `SixQuadricsHomogeneous` characterizes when the
grid of squares has a magic sum. -/
theorem sixQuadricsHomogeneous_iff_isMagicSum (x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℤ) :
    (∃ M : ℤ, IsMagicSum ⟨x00 ^ 2, x01 ^ 2, x02 ^ 2, x10 ^ 2, x11 ^ 2, x12 ^ 2,
      x20 ^ 2, x21 ^ 2, x22 ^ 2⟩ M) ↔
      SixQuadricsHomogeneous x00 x01 x02 x10 x11 x12 x20 x21 x22 := by
  constructor
  · rintro ⟨M, hM⟩
    have hMc := magic_sum_eq_three_center _ M hM
    dsimp only at hMc
    rw [hMc] at hM
    rcases hM with ⟨hr0, hr1, _hr2, hc0, hc1, _hc2, hd0, hd1⟩
    dsimp only at hr0 hr1 hc0 hc1 hd0 hd1
    unfold SixQuadricsHomogeneous
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨he1, he2, he3, he4, hr0, hc0⟩
    refine ⟨3 * x11 ^ 2, ?_⟩
    unfold IsMagicSum
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- For a natural-number root grid `R`, `AllPositiveSquares R.toSquare` holds iff `R.AllPos`. -/
theorem allPositiveSquares_toSquare_iff_allPos (R : RootSquare3x3) :
    AllPositiveSquares R.toSquare ↔ R.AllPos := by
  constructor
  · intro h
    have pos_of_sq : ∀ r : ℕ, IsPosSquare ((r : ℤ) ^ 2) → 0 < r := by
      intro r ⟨hpos, _⟩
      by_contra hr
      have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
      subst hr0
      norm_num at hpos
    exact ⟨pos_of_sq R.r00 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r01 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r02 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r10 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r11 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r12 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r20 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r21 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])),
      pos_of_sq R.r22 (h _ (by simp [RootSquare3x3.toSquare, Square3x3.toList]))⟩
  · exact RootSquare3x3.allPositiveSquares_toSquare

/-- Full characterization of `IsMagicSquareOfSquares R.toSquare` on the 6-quadric variety. -/
theorem isMagicSquareOfSquares_roots_iff_sixQuadrics (R : RootSquare3x3) :
    IsMagicSquareOfSquares R.toSquare ↔
      SixQuadricsSystem R ∧ AllDistinct R.toSquare ∧ R.AllPos := by
  unfold IsMagicSquareOfSquares
  rw [isMagicSum_roots_iff_sixQuadrics, allPositiveSquares_toSquare_iff_allPos]

/-! ### Branched-cover elimination & linear independence of the 6 quadrics -/

/-- Triangular elimination: `SixQuadricsSystem R` is equivalent to expressing the 6 remaining
squared coordinates uniquely as `ℤ`-linear combinations of `(r11², r22², r20²)`, exhibiting
the 6-quadric surface as an iterated double cover of `ℙ²`. -/
theorem sixQuadricsSystem_iff_eliminated (R : RootSquare3x3) :
    SixQuadricsSystem R ↔
      (R.r00 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 - (R.r22 : ℤ) ^ 2 ∧
      (R.r02 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 - (R.r20 : ℤ) ^ 2 ∧
      (R.r01 : ℤ) ^ 2 = (R.r22 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2 ∧
      (R.r21 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 - (R.r22 : ℤ) ^ 2 - (R.r20 : ℤ) ^ 2 ∧
      (R.r10 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 - (R.r20 : ℤ) ^ 2 ∧
      (R.r12 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 - (R.r22 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 := by
  rw [sixQuadricsSystem_iff_int]
  unfold SixQuadricsSystemInt
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The 6 defining homogeneous quadratic polynomials `q1 .. q6` on `RootSquare3x3`. -/
def quadric1 (R : RootSquare3x3) : ℤ := (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2
def quadric2 (R : RootSquare3x3) : ℤ := (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2
def quadric3 (R : RootSquare3x3) : ℤ := (R.r01 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2
def quadric4 (R : RootSquare3x3) : ℤ := (R.r10 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2
def quadric5 (R : RootSquare3x3) : ℤ :=
  (R.r00 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 + (R.r02 : ℤ) ^ 2 - 3 * (R.r11 : ℤ) ^ 2
def quadric6 (R : RootSquare3x3) : ℤ :=
  (R.r00 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 - 3 * (R.r11 : ℤ) ^ 2

/-- `SixQuadricsSystem R` holds iff all 6 quadratic forms vanish at `R`. -/
theorem sixQuadricsSystem_iff_quadrics_eq_zero (R : RootSquare3x3) :
    SixQuadricsSystem R ↔
      quadric1 R = 0 ∧ quadric2 R = 0 ∧ quadric3 R = 0 ∧
      quadric4 R = 0 ∧ quadric5 R = 0 ∧ quadric6 R = 0 := by
  rw [sixQuadricsSystem_iff_int]
  unfold SixQuadricsSystemInt quadric1 quadric2 quadric3 quadric4 quadric5 quadric6
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The 6 defining quadrics `quadric1 .. quadric6` are linearly independent over `ℤ`:
no nontrivial linear combination vanishes on all `RootSquare3x3`. -/
theorem sixQuadrics_linear_independent (c1 c2 c3 c4 c5 c6 : ℤ)
    (h : ∀ R : RootSquare3x3,
      c1 * quadric1 R + c2 * quadric2 R + c3 * quadric3 R +
      c4 * quadric4 R + c5 * quadric5 R + c6 * quadric6 R = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 := by
  have e22 := h ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩
  have e21 := h ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩
  have e12 := h ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  have e01 := h ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  have e10 := h ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  have e02 := h ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  simp only [quadric1, quadric2, quadric3, quadric4, quadric5, quadric6] at e22 e21 e12 e01 e10 e02
  norm_num at e22 e21 e12 e01 e10 e02
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Projective scaling, norm sphere, and base locus -/

/-- Entry-wise scaling of a `RootSquare3x3` by `k : ℕ` (projective rescaling in `ℙ⁸`). -/
def scaleRoots (k : ℕ) (R : RootSquare3x3) : RootSquare3x3 :=
  ⟨k * R.r00, k * R.r01, k * R.r02, k * R.r10, k * R.r11, k * R.r12,
   k * R.r20, k * R.r21, k * R.r22⟩

/-- `SixQuadricsSystem` is homogeneous: scaling all 9 roots by `k` preserves the system. -/
theorem sixQuadricsSystem_scale (k : ℕ) (R : RootSquare3x3) (h : SixQuadricsSystem R) :
    SixQuadricsSystem (scaleRoots k R) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold SixQuadricsSystem scaleRoots
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (k * R.r00) ^ 2 + (k * R.r22) ^ 2
        = k ^ 2 * (R.r00 ^ 2 + R.r22 ^ 2) := by ring
      _ = k ^ 2 * (2 * R.r11 ^ 2) := by rw [h1]
      _ = 2 * (k * R.r11) ^ 2 := by ring
  · calc (k * R.r02) ^ 2 + (k * R.r20) ^ 2
        = k ^ 2 * (R.r02 ^ 2 + R.r20 ^ 2) := by ring
      _ = k ^ 2 * (2 * R.r11 ^ 2) := by rw [h2]
      _ = 2 * (k * R.r11) ^ 2 := by ring
  · calc (k * R.r01) ^ 2 + (k * R.r21) ^ 2
        = k ^ 2 * (R.r01 ^ 2 + R.r21 ^ 2) := by ring
      _ = k ^ 2 * (2 * R.r11 ^ 2) := by rw [h3]
      _ = 2 * (k * R.r11) ^ 2 := by ring
  · calc (k * R.r10) ^ 2 + (k * R.r12) ^ 2
        = k ^ 2 * (R.r10 ^ 2 + R.r12 ^ 2) := by ring
      _ = k ^ 2 * (2 * R.r11 ^ 2) := by rw [h4]
      _ = 2 * (k * R.r11) ^ 2 := by ring
  · calc (k * R.r00) ^ 2 + (k * R.r01) ^ 2 + (k * R.r02) ^ 2
        = k ^ 2 * (R.r00 ^ 2 + R.r01 ^ 2 + R.r02 ^ 2) := by ring
      _ = k ^ 2 * (3 * R.r11 ^ 2) := by rw [h5]
      _ = 3 * (k * R.r11) ^ 2 := by ring
  · calc (k * R.r00) ^ 2 + (k * R.r10) ^ 2 + (k * R.r20) ^ 2
        = k ^ 2 * (R.r00 ^ 2 + R.r10 ^ 2 + R.r20 ^ 2) := by ring
      _ = k ^ 2 * (3 * R.r11 ^ 2) := by rw [h6]
      _ = 3 * (k * R.r11) ^ 2 := by ring

/-- Projective scaling equivalence: for `0 < k`, `scaleRoots k R` satisfies the 6 quadrics
iff `R` does. -/
theorem sixQuadricsSystem_scale_iff {k : ℕ} (hk : 0 < k) (R : RootSquare3x3) :
    SixQuadricsSystem (scaleRoots k R) ↔ SixQuadricsSystem R := by
  constructor
  · intro h
    have hk2 : 0 < k ^ 2 := pow_pos hk 2
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    unfold SixQuadricsSystem scaleRoots at *
    dsimp only at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Nat.eq_of_mul_eq_mul_left hk2
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
    · linear_combination h5
    · linear_combination h6
  · exact sixQuadricsSystem_scale k R

/-- Dividing all roots by a positive common divisor preserves `SixQuadricsSystem`. -/
theorem sixQuadricsSystem_divBy {g : ℕ} {R : RootSquare3x3} (hg : 0 < g)
    (hd : RootSquare3x3.DvdAll g R) (h : SixQuadricsSystem R) :
    SixQuadricsSystem (R.divBy g) := by
  obtain ⟨M, hM⟩ := (isMagicSum_roots_iff_sixQuadrics R).mpr h
  exact (isMagicSum_roots_iff_sixQuadrics (R.divBy g)).mp
    ⟨_, RootSquare3x3.isMagicSum_divBy hg hd hM⟩

/-- Sphere identity on the 6-quadric variety: the sum of all 9 squared roots equals `9 * r11²`. -/
theorem sixQuadricsSystem_sphere_identity (R : RootSquare3x3) (h : SixQuadricsSystem R) :
    R.r00 ^ 2 + R.r01 ^ 2 + R.r02 ^ 2 + R.r10 ^ 2 + R.r11 ^ 2 + R.r12 ^ 2 +
      R.r20 ^ 2 + R.r21 ^ 2 + R.r22 ^ 2 = 9 * R.r11 ^ 2 := by
  rcases h with ⟨h1, h2, h3, h4, _, _⟩
  linarith

/-- The constant root square `⟨c, ..., c⟩`, representing the trivial projective point
`[1 : 1 : 1 : 1 : 1 : 1 : 1 : 1 : 1] ∈ V(ℚ) ⊂ ℙ⁸`. -/
def constantRoots (c : ℕ) : RootSquare3x3 :=
  ⟨c, c, c, c, c, c, c, c, c⟩

/-- Every constant root square lies on `SixQuadricsSystem`. -/
theorem sixQuadricsSystem_constantRoots (c : ℕ) :
    SixQuadricsSystem (constantRoots c) := by
  unfold SixQuadricsSystem constantRoots
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- On the hyperplane `r11 = 0`, the only natural-number solution to `SixQuadricsSystem` is the
origin `constantRoots 0` (so the real/rational affine chart `r11 ≠ 0` misses no projective points
with real coordinates). -/
theorem sixQuadricsSystem_center_zero_iff (R : RootSquare3x3) :
    SixQuadricsSystem R ∧ R.r11 = 0 ↔ R = constantRoots 0 := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, _, _⟩, hr11⟩
    rw [hr11] at h1 h2 h3 h4
    have z_of_sq : ∀ a b : ℕ, a ^ 2 + b ^ 2 = 2 * 0 ^ 2 → a = 0 ∧ b = 0 := by
      intro a b hab
      obtain ⟨ha2, hb2⟩ := Nat.add_eq_zero.mp hab
      exact ⟨pow_eq_zero ha2, pow_eq_zero hb2⟩
    obtain ⟨z00, z22⟩ := z_of_sq _ _ h1
    obtain ⟨z02, z20⟩ := z_of_sq _ _ h2
    obtain ⟨z01, z21⟩ := z_of_sq _ _ h3
    obtain ⟨z10, z12⟩ := z_of_sq _ _ h4
    cases R
    dsimp only at *
    subst z00 z01 z02 z10 hr11 z12 z20 z21 z22
    rfl
  · rintro rfl
    exact ⟨sixQuadricsSystem_constantRoots 0, rfl⟩

end MagicSquared.Geometry.SixQuadricsVariety
