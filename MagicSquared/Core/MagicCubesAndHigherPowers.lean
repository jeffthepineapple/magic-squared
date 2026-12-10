import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.AffineInvariance
import MagicSquared.Descent.EulerCubicThreeAP
import MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Magic Squares of Cubes and Higher Powers (`3 ∣ m` and `3 ∣ m ∨ 4 ∣ m`)

This module develops the structural theory and unconditional impossibility of `3 × 3` magic squares
of cubes and higher powers divisible by `3`:

1. **Core Definitions & Symmetries**: `IsPosCube`, `AllPositiveCubes`, `IsMagicSquareOfCubes`,
   `D₄` dihedral symmetry invariance, and `k ^ 3` positive scaling invariance.
2. **Primitive Cube-Root Reduction (`CubeRootSquare3x3`)**: every `IsMagicSquareOfCubes S` factors
   as `R.toCubeSquare.scale (g ^ 3)` for a primitive positive root grid `R : CubeRootSquare3x3`.
3. **Algebraic Reduction to Four Euler Cubic 3-APs**: purely by Lucas linear algebra and strict cube
   monotonicity (without invoking descent), any `IsMagicSquareOfCubes S` yields a positive integer
   `c` (`S.a11 = c ^ 3`) and 4 pairwise distinct solutions `(x_i, c, z_i)` (`0 < x_i < c < z_i`) to
   Euler's cubic 3-AP equation `x_i ^ 3 + z_i ^ 3 = 2 * c ^ 3`.
4. **Unconditional Impossibility (`EulerCubicThreeAP`)**: combining with Euler's Eisenstein-descent
   theorem `euler_cubic_three_ap_eq` proves `no_magic_square_of_cubes`, signed/zero cube
   impossibility `no_magic_square_of_int_cubes`, general `3 ∣ m` impossibility
   `no_magic_square_of_three_dvd_powers` (closing `m = 6` sixth powers unconditionally), and unified
   `3 ∣ m ∨ 4 ∣ m` impossibility.
-/

namespace MagicSquared.Core.MagicCubesAndHigherPowers

open MagicSquared.Descent.MagicSquareOfFourthPowersImpossible

/-! ## 1. Cube Predicates, Symmetries, and `k ^ 3` Scaling -/

/-- An integer is a positive cube (`n = r ^ 3` for some `0 < r`). -/
def IsPosCube (n : ℤ) : Prop :=
  ∃ r : ℤ, 0 < r ∧ n = r ^ 3

/-- All 9 entries of `S` are positive integer cubes. -/
def AllPositiveCubes (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, IsPosCube x

/-- A `3 × 3` magic square of 9 pairwise distinct positive integer cubes. -/
def IsMagicSquareOfCubes (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveCubes S

theorem isPosCube_iff_isPosPower_three (n : ℤ) : IsPosCube n ↔ IsPosPower 3 n := Iff.rfl

theorem allPositiveCubes_iff_allPositivePowers_three (S : Square3x3) :
    AllPositiveCubes S ↔ AllPositivePowers 3 S := Iff.rfl

theorem isMagicSquareOfCubes_iff_powers_three (S : Square3x3) :
    IsMagicSquareOfCubes S ↔
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 3 S := Iff.rfl

theorem isPosCube_pos {n : ℤ} (h : IsPosCube n) : 0 < n := by
  rcases h with ⟨r, hr, rfl⟩; positivity

theorem isPosCube_mul_cube {k x : ℤ} (hk : 0 < k) (hx : IsPosCube x) :
    IsPosCube (k ^ 3 * x) := by
  rcases hx with ⟨r, hr, rfl⟩
  exact ⟨k * r, mul_pos hk hr, by ring⟩

/-- Horizontal reflection preserves `IsMagicSquareOfCubes`. -/
theorem reflectH_preserves_cubes (S : Square3x3) (h : IsMagicSquareOfCubes S) :
    IsMagicSquareOfCubes S.reflectH := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hp := reflectH_toList_perm S
  exact ⟨⟨M, reflectH_preserves_magicSum S M hM⟩, hp.nodup_iff.mpr hdist,
    fun x hx => hpos x (hp.subset hx)⟩

/-- Matrix transpose preserves `IsMagicSquareOfCubes`. -/
theorem transpose_preserves_cubes (S : Square3x3) (h : IsMagicSquareOfCubes S) :
    IsMagicSquareOfCubes S.transpose := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hp := transpose_toList_perm S
  exact ⟨⟨M, transpose_preserves_magicSum S M hM⟩, hp.nodup_iff.mpr hdist,
    fun x hx => hpos x (hp.subset hx)⟩

/-- `90°` clockwise rotation preserves `IsMagicSquareOfCubes`. -/
theorem rot90_preserves_cubes (S : Square3x3) (h : IsMagicSquareOfCubes S) :
    IsMagicSquareOfCubes S.rot90 := by
  rw [Square3x3.rot90_eq_reflectH_transpose]
  exact reflectH_preserves_cubes _ (transpose_preserves_cubes S h)

/-- Vertical reflection preserves `IsMagicSquareOfCubes`. -/
theorem reflectV_preserves_cubes (S : Square3x3) (h : IsMagicSquareOfCubes S) :
    IsMagicSquareOfCubes S.reflectV := by
  rw [Square3x3.reflectV_eq_rot90_rot90_reflectH]
  exact rot90_preserves_cubes _ (rot90_preserves_cubes _ (reflectH_preserves_cubes S h))

/-- Scaling every entry by `k ^ 3` (`0 < k`) preserves `IsMagicSquareOfCubes`. -/
theorem scale_cube_preserves_cubes {k : ℤ} (hk : 0 < k) (S : Square3x3)
    (h : IsMagicSquareOfCubes S) :
    IsMagicSquareOfCubes (S.scale (k ^ 3)) := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hk3 : k ^ 3 ≠ 0 := by positivity
  refine ⟨⟨k ^ 3 * M, isMagicSum_scale (k ^ 3) S M hM⟩, allDistinct_scale hk3 S hdist, ?_⟩
  intro x hx
  rw [Square3x3.scale_toList, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact isPosCube_mul_cube hk (hpos y hy)

/-! ## 2. Primitive Root-Cube Reduction (`CubeRootSquare3x3`) -/

/-- A `3 × 3` grid of natural-number cube roots. -/
structure CubeRootSquare3x3 where
  r00 : ℕ
  r01 : ℕ
  r02 : ℕ
  r10 : ℕ
  r11 : ℕ
  r12 : ℕ
  r20 : ℕ
  r21 : ℕ
  r22 : ℕ
  deriving DecidableEq, Repr

namespace CubeRootSquare3x3

/-- Underlying `RootSquare3x3` tuple of natural roots. -/
def toRootGrid (R : CubeRootSquare3x3) : RootSquare3x3 :=
  ⟨R.r00, R.r01, R.r02, R.r10, R.r11, R.r12, R.r20, R.r21, R.r22⟩

/-- Reconstruct a `CubeRootSquare3x3` from a `RootSquare3x3`. -/
def ofRootGrid (R : RootSquare3x3) : CubeRootSquare3x3 :=
  ⟨R.r00, R.r01, R.r02, R.r10, R.r11, R.r12, R.r20, R.r21, R.r22⟩

/-- The `3 × 3` integer grid of cubes `(r_ij : ℤ) ^ 3`. -/
def toCubeSquare (R : CubeRootSquare3x3) : Square3x3 :=
  ⟨(R.r00 : ℤ) ^ 3, (R.r01 : ℤ) ^ 3, (R.r02 : ℤ) ^ 3,
   (R.r10 : ℤ) ^ 3, (R.r11 : ℤ) ^ 3, (R.r12 : ℤ) ^ 3,
   (R.r20 : ℤ) ^ 3, (R.r21 : ℤ) ^ 3, (R.r22 : ℤ) ^ 3⟩

/-- All 9 cube roots are positive. -/
def AllPos (R : CubeRootSquare3x3) : Prop := R.toRootGrid.AllPos

/-- No prime divides all 9 cube roots. -/
def IsPrimitive (R : CubeRootSquare3x3) : Prop := R.toRootGrid.IsPrimitive

/-- GCD of all 9 cube roots. -/
def gcd9 (R : CubeRootSquare3x3) : ℕ := RootSquare3x3.gcd9 R.toRootGrid

/-- Divide all 9 cube roots by `g`. -/
def divBy (R : CubeRootSquare3x3) (g : ℕ) : CubeRootSquare3x3 :=
  ofRootGrid (R.toRootGrid.divBy g)

theorem allPositiveCubes_toCubeSquare {R : CubeRootSquare3x3} (h : R.AllPos) :
    AllPositiveCubes R.toCubeSquare := by
  have key : ∀ r : ℕ, 0 < r → IsPosCube ((r : ℤ) ^ 3) :=
    fun r hr => ⟨r, by exact_mod_cast hr, rfl⟩
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h
  intro x hx
  simp only [toCubeSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply key <;> assumption

theorem toCubeSquare_eq_scale_divBy {g : ℕ} {R : CubeRootSquare3x3}
    (hd : RootSquare3x3.DvdAll g R.toRootGrid) :
    R.toCubeSquare = (R.divBy g).toCubeSquare.scale ((g : ℤ) ^ 3) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := hd
  have key : ∀ r : ℕ, g ∣ r → (r : ℤ) ^ 3 = (g : ℤ) ^ 3 * ((r / g : ℕ) : ℤ) ^ 3 := by
    intro r hr; rw [← mul_pow]; congr 1; exact_mod_cast (Nat.mul_div_cancel' hr).symm
  simp only [toCubeSquare, Square3x3.scale, divBy, ofRootGrid, RootSquare3x3.divBy, toRootGrid]
  congr 1
  · exact key _ h00
  · exact key _ h01
  · exact key _ h02
  · exact key _ h10
  · exact key _ h11
  · exact key _ h12
  · exact key _ h20
  · exact key _ h21
  · exact key _ h22

end CubeRootSquare3x3

private theorem exists_nat_cube_root {n : ℤ} (h : IsPosCube n) :
    ∃ m : ℕ, 0 < m ∧ n = (m : ℤ) ^ 3 := by
  rcases h with ⟨r, hr, rfl⟩
  exact ⟨r.toNat, by omega, by rw [Int.toNat_of_nonneg hr.le]⟩

/-- Every `IsMagicSquareOfCubes S` arises from a positive `CubeRootSquare3x3` and reduces by
dividing out `g = gcd9` to a primitive `IsMagicSquareOfCubes`. -/
theorem exists_primitive_cubeRootSquare_of_magic_cubes (S : Square3x3)
    (h : IsMagicSquareOfCubes S) :
    ∃ (R : CubeRootSquare3x3) (g : ℕ),
      0 < g ∧ R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfCubes R.toCubeSquare ∧
      S = R.toCubeSquare.scale ((g : ℤ) ^ 3) := by
  have hpos := h.2.2
  obtain ⟨m00, h00, e00⟩ := exists_nat_cube_root (hpos S.a00 (by simp [Square3x3.toList]))
  obtain ⟨m01, h01, e01⟩ := exists_nat_cube_root (hpos S.a01 (by simp [Square3x3.toList]))
  obtain ⟨m02, h02, e02⟩ := exists_nat_cube_root (hpos S.a02 (by simp [Square3x3.toList]))
  obtain ⟨m10, h10, e10⟩ := exists_nat_cube_root (hpos S.a10 (by simp [Square3x3.toList]))
  obtain ⟨m11, h11, e11⟩ := exists_nat_cube_root (hpos S.a11 (by simp [Square3x3.toList]))
  obtain ⟨m12, h12, e12⟩ := exists_nat_cube_root (hpos S.a12 (by simp [Square3x3.toList]))
  obtain ⟨m20, h20, e20⟩ := exists_nat_cube_root (hpos S.a20 (by simp [Square3x3.toList]))
  obtain ⟨m21, h21, e21⟩ := exists_nat_cube_root (hpos S.a21 (by simp [Square3x3.toList]))
  obtain ⟨m22, h22, e22⟩ := exists_nat_cube_root (hpos S.a22 (by simp [Square3x3.toList]))
  set R₀ : CubeRootSquare3x3 := ⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩
  have hR0_pos : R₀.AllPos := ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  have hR0_eq : R₀.toCubeSquare = S := by
    cases S; simp only [CubeRootSquare3x3.toCubeSquare, R₀] at *
    subst e00 e01 e02 e10 e11 e12 e20 e21 e22; rfl
  set g := R₀.gcd9
  have hg : 0 < g := RootSquare3x3.gcd9_pos R₀.toRootGrid hR0_pos
  have hd : RootSquare3x3.DvdAll g R₀.toRootGrid := RootSquare3x3.gcd9_dvdAll R₀.toRootGrid
  have hscale := CubeRootSquare3x3.toCubeSquare_eq_scale_divBy hd
  set R := R₀.divBy g
  have hR_pos : R.AllPos := RootSquare3x3.allPos_divBy hg hd hR0_pos
  have hR_prim : R.IsPrimitive := RootSquare3x3.isPrimitive_divBy_gcd9 hR0_pos
  rcases h with ⟨⟨M, hM⟩, hdist, _⟩
  rw [← hR0_eq, hscale] at hM hdist
  have hk3 : ((g : ℤ) ^ 3) ≠ 0 := by positivity
  refine ⟨R, g, hg, hR_pos, hR_prim,
    ⟨⟨_, Square3x3.isMagicSum_of_scale hk3 _ _ hM⟩,
     Square3x3.allDistinct_of_scale _ _ hdist,
     CubeRootSquare3x3.allPositiveCubes_toCubeSquare hR_pos⟩,
    hR0_eq.symm.trans hscale⟩

/-! ## 3. Algebraic Reduction of `IsMagicSquareOfCubes` to Four Euler Cubic 3-APs -/

private theorem int_cube_strictMono {a b : ℤ} (hab : a < b) : a ^ 3 < b ^ 3 := by
  have hfac : 4 * (b ^ 3 - a ^ 3) = (b - a) * ((2 * b + a) ^ 2 + 3 * a ^ 2) := by ring
  have hpos_sq : 0 < (2 * b + a) ^ 2 + 3 * a ^ 2 := by
    by_cases ha : a = 0
    · subst ha; have hb : 0 < b := hab; positivity
    · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg (2 * b + a)]
  nlinarith

private theorem ordered_cubic_ap_of_antipodal {r s c : ℤ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hne : r ^ 3 ≠ s ^ 3)
    (hap : r ^ 3 + s ^ 3 = 2 * c ^ 3) :
    ∃ x z : ℤ, 0 < x ∧ x < c ∧ c < z ∧ x ^ 3 + z ^ 3 = 2 * c ^ 3 ∧
      (x ^ 3 = r ^ 3 ∨ x ^ 3 = s ^ 3) ∧ (z ^ 3 = r ^ 3 ∨ z ^ 3 = s ^ 3) := by
  have hrs_ne : r ≠ s := fun h => hne (h ▸ rfl)
  obtain ⟨x, z, hx_pos, hxz, hap_xz, hmem_x, hmem_z⟩ :
      ∃ x z : ℤ, 0 < x ∧ x < z ∧ x ^ 3 + z ^ 3 = 2 * c ^ 3 ∧
        (x ^ 3 = r ^ 3 ∨ x ^ 3 = s ^ 3) ∧ (z ^ 3 = r ^ 3 ∨ z ^ 3 = s ^ 3) := by
    rcases lt_or_gt_of_ne hrs_ne with hlt | hgt
    · exact ⟨r, s, hr, hlt, hap, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨s, r, hs, hgt, by linarith, Or.inr rfl, Or.inl rfl⟩
  have hxc : x < c := by
    by_contra hge
    have hcx : c ^ 3 ≤ x ^ 3 := by
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · exact le_rfl
      · exact (int_cube_strictMono hlt).le
    have hcz : c ^ 3 < z ^ 3 := lt_of_le_of_lt hcx (int_cube_strictMono hxz)
    linarith
  have hcz : c < z := by
    by_contra hle
    have hzc : z ^ 3 ≤ c ^ 3 := by
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
      · exact le_rfl
      · exact (int_cube_strictMono hlt).le
    have hxc3 : x ^ 3 < c ^ 3 := int_cube_strictMono hxc
    linarith
  exact ⟨x, z, hx_pos, hxc, hcz, hap_xz, hmem_x, hmem_z⟩

/-- **Algebraic Four-3-AP Reduction**: every `IsMagicSquareOfCubes S` algebraically produces a
positive integer `c` (`S.a11 = c ^ 3`) and 4 pairwise distinct nontrivial integer solutions
`(x_i, c, z_i)` (`0 < x_i < c < z_i`) to Euler's cubic 3-AP equation `x_i ^ 3 + z_i ^ 3 = 2 * c ^ 3`. -/
theorem magic_cubes_to_four_euler_cubic_three_aps (S : Square3x3)
    (h : IsMagicSquareOfCubes S) :
    ∃ (c x₁ z₁ x₂ z₂ x₃ z₃ x₄ z₄ : ℤ),
      0 < c ∧ S.a11 = c ^ 3 ∧
      (0 < x₁ ∧ x₁ < c ∧ c < z₁ ∧ x₁ ^ 3 + z₁ ^ 3 = 2 * c ^ 3) ∧
      (0 < x₂ ∧ x₂ < c ∧ c < z₂ ∧ x₂ ^ 3 + z₂ ^ 3 = 2 * c ^ 3) ∧
      (0 < x₃ ∧ x₃ < c ∧ c < z₃ ∧ x₃ ^ 3 + z₃ ^ 3 = 2 * c ^ 3) ∧
      (0 < x₄ ∧ x₄ < c ∧ c < z₄ ∧ x₄ ^ 3 + z₄ ^ 3 = 2 * c ^ 3) ∧
      [x₁, x₂, x₃, x₄].Nodup ∧ [z₁, z₂, z₃, z₄].Nodup := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  have haps := lucas_arithmetic_progressions S.a11 (S.a22 - S.a11) (S.a20 - S.a11)
  rw [← hS] at haps
  rcases haps with ⟨hap1, hap2, hap3, hap4⟩
  obtain ⟨c, hc, ec⟩ := hpos S.a11 (by simp [Square3x3.toList])
  obtain ⟨r00, hr00, e00⟩ := hpos S.a00 (by simp [Square3x3.toList])
  obtain ⟨r22, hr22, e22⟩ := hpos S.a22 (by simp [Square3x3.toList])
  obtain ⟨r02, hr02, e02⟩ := hpos S.a02 (by simp [Square3x3.toList])
  obtain ⟨r20, hr20, e20⟩ := hpos S.a20 (by simp [Square3x3.toList])
  obtain ⟨r21, hr21, e21⟩ := hpos S.a21 (by simp [Square3x3.toList])
  obtain ⟨r01, hr01, e01⟩ := hpos S.a01 (by simp [Square3x3.toList])
  obtain ⟨r12, hr12, e12⟩ := hpos S.a12 (by simp [Square3x3.toList])
  obtain ⟨r10, hr10, e10⟩ := hpos S.a10 (by simp [Square3x3.toList])
  have hnodup := hdist
  unfold AllDistinct Square3x3.toList at hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnodup
  obtain ⟨x₁, z₁, hx1, hxc1, hcz1, eq1, mx1, mz1⟩ := ordered_cubic_ap_of_antipodal hr00 hr22 hc
    (by rw [← e00, ← e22]; exact hnodup.1.2.2.2.2.2.2.2) (by linarith)
  obtain ⟨x₂, z₂, hx2, hxc2, hcz2, eq2, mx2, mz2⟩ := ordered_cubic_ap_of_antipodal hr02 hr20 hc
    (by rw [← e02, ← e20]; exact hnodup.2.2.1.2.2.2.1) (by linarith)
  obtain ⟨x₃, z₃, hx3, hxc3, hcz3, eq3, mx3, mz3⟩ := ordered_cubic_ap_of_antipodal hr21 hr01 hc
    (by rw [← e21, ← e01]; exact Ne.symm hnodup.2.1.2.2.2.2.2.1) (by linarith)
  obtain ⟨x₄, z₄, hx4, hxc4, hcz4, eq4, mx4, mz4⟩ := ordered_cubic_ap_of_antipodal hr12 hr10 hc
    (by rw [← e12, ← e10]; exact Ne.symm hnodup.2.2.2.1.2.1) (by linarith)
  refine ⟨c, x₁, z₁, x₂, z₂, x₃, z₃, x₄, z₄, hc, ec,
    ⟨hx1, hxc1, hcz1, eq1⟩, ⟨hx2, hxc2, hcz2, eq2⟩,
    ⟨hx3, hxc3, hcz3, eq3⟩, ⟨hx4, hxc4, hcz4, eq4⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    have ne_cube : ∀ {u v : ℤ}, u ^ 3 ≠ v ^ 3 → u ≠ v := fun h heq => h (heq ▸ rfl)
    refine ⟨⟨ne_cube ?_, ne_cube ?_, ne_cube ?_⟩, ⟨ne_cube ?_, ne_cube ?_⟩, ne_cube ?_⟩
    · rcases mx1 with h1 | h1 <;> rcases mx2 with h2 | h2 <;> rw [h1, h2]
      · rw [← e00, ← e02]; exact hnodup.1.2.1
      · rw [← e00, ← e20]; exact hnodup.1.2.2.2.2.2.1
      · rw [← e22, ← e02]; exact Ne.symm hnodup.2.2.1.2.2.2.2.2
      · rw [← e22, ← e20]; exact Ne.symm hnodup.2.2.2.2.2.2.1.2
    · rcases mx1 with h1 | h1 <;> rcases mx3 with h3 | h3 <;> rw [h1, h3]
      · rw [← e00, ← e21]; exact hnodup.1.2.2.2.2.2.2.1
      · rw [← e00, ← e01]; exact hnodup.1.1
      · rw [← e22, ← e21]; exact Ne.symm hnodup.2.2.2.2.2.2.2
      · rw [← e22, ← e01]; exact Ne.symm hnodup.2.1.2.2.2.2.2.2
    · rcases mx1 with h1 | h1 <;> rcases mx4 with h4 | h4 <;> rw [h1, h4]
      · rw [← e00, ← e12]; exact hnodup.1.2.2.2.2.1
      · rw [← e00, ← e10]; exact hnodup.1.2.2.1
      · rw [← e22, ← e12]; exact Ne.symm hnodup.2.2.2.2.2.1.2.2
      · rw [← e22, ← e10]; exact Ne.symm hnodup.2.2.2.1.2.2.2.2
    · rcases mx2 with h2 | h2 <;> rcases mx3 with h3 | h3 <;> rw [h2, h3]
      · rw [← e02, ← e21]; exact hnodup.2.2.1.2.2.2.2.1
      · rw [← e02, ← e01]; exact Ne.symm hnodup.2.1.1
      · rw [← e20, ← e21]; exact hnodup.2.2.2.2.2.2.1.1
      · rw [← e20, ← e01]; exact Ne.symm hnodup.2.1.2.2.2.2.1
    · rcases mx2 with h2 | h2 <;> rcases mx4 with h4 | h4 <;> rw [h2, h4]
      · rw [← e02, ← e12]; exact hnodup.2.2.1.2.2.1
      · rw [← e02, ← e10]; exact hnodup.2.2.1.1
      · rw [← e20, ← e12]; exact Ne.symm hnodup.2.2.2.2.2.1.1
      · rw [← e20, ← e10]; exact Ne.symm hnodup.2.2.2.1.2.2.1
    · rcases mx3 with h3 | h3 <;> rcases mx4 with h4 | h4 <;> rw [h3, h4]
      · rw [← e21, ← e12]; exact Ne.symm hnodup.2.2.2.2.2.1.2.1
      · rw [← e21, ← e10]; exact Ne.symm hnodup.2.2.2.1.2.2.2.1
      · rw [← e01, ← e12]; exact hnodup.2.1.2.2.2.1
      · rw [← e01, ← e10]; exact hnodup.2.1.2.1
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    have ne_cube : ∀ {u v : ℤ}, u ^ 3 ≠ v ^ 3 → u ≠ v := fun h heq => h (heq ▸ rfl)
    refine ⟨⟨ne_cube ?_, ne_cube ?_, ne_cube ?_⟩, ⟨ne_cube ?_, ne_cube ?_⟩, ne_cube ?_⟩
    · rcases mz1 with h1 | h1 <;> rcases mz2 with h2 | h2 <;> rw [h1, h2]
      · rw [← e00, ← e02]; exact hnodup.1.2.1
      · rw [← e00, ← e20]; exact hnodup.1.2.2.2.2.2.1
      · rw [← e22, ← e02]; exact Ne.symm hnodup.2.2.1.2.2.2.2.2
      · rw [← e22, ← e20]; exact Ne.symm hnodup.2.2.2.2.2.2.1.2
    · rcases mz1 with h1 | h1 <;> rcases mz3 with h3 | h3 <;> rw [h1, h3]
      · rw [← e00, ← e21]; exact hnodup.1.2.2.2.2.2.2.1
      · rw [← e00, ← e01]; exact hnodup.1.1
      · rw [← e22, ← e21]; exact Ne.symm hnodup.2.2.2.2.2.2.2
      · rw [← e22, ← e01]; exact Ne.symm hnodup.2.1.2.2.2.2.2.2
    · rcases mz1 with h1 | h1 <;> rcases mz4 with h4 | h4 <;> rw [h1, h4]
      · rw [← e00, ← e12]; exact hnodup.1.2.2.2.2.1
      · rw [← e00, ← e10]; exact hnodup.1.2.2.1
      · rw [← e22, ← e12]; exact Ne.symm hnodup.2.2.2.2.2.1.2.2
      · rw [← e22, ← e10]; exact Ne.symm hnodup.2.2.2.1.2.2.2.2
    · rcases mz2 with h2 | h2 <;> rcases mz3 with h3 | h3 <;> rw [h2, h3]
      · rw [← e02, ← e21]; exact hnodup.2.2.1.2.2.2.2.1
      · rw [← e02, ← e01]; exact Ne.symm hnodup.2.1.1
      · rw [← e20, ← e21]; exact hnodup.2.2.2.2.2.2.1.1
      · rw [← e20, ← e01]; exact Ne.symm hnodup.2.1.2.2.2.2.1
    · rcases mz2 with h2 | h2 <;> rcases mz4 with h4 | h4 <;> rw [h2, h4]
      · rw [← e02, ← e12]; exact hnodup.2.2.1.2.2.1
      · rw [← e02, ← e10]; exact hnodup.2.2.1.1
      · rw [← e20, ← e12]; exact Ne.symm hnodup.2.2.2.2.2.1.1
      · rw [← e20, ← e10]; exact Ne.symm hnodup.2.2.2.1.2.2.1
    · rcases mz3 with h3 | h3 <;> rcases mz4 with h4 | h4 <;> rw [h3, h4]
      · rw [← e21, ← e12]; exact Ne.symm hnodup.2.2.2.2.2.1.2.1
      · rw [← e21, ← e10]; exact Ne.symm hnodup.2.2.2.1.2.2.2.1
      · rw [← e01, ← e12]; exact hnodup.2.1.2.2.2.1
      · rw [← e01, ← e10]; exact hnodup.2.1.2.1

/-! ## 4. Unconditional Impossibility of Cubes and `3 ∣ m` Powers -/

/-- Re-export of Euler's 1770 cubic 3-AP theorem (`c ≠ 0 → x³ + z³ = 2 c³ → x = z`). -/
theorem euler_cubic_three_ap_eq {x z c : ℤ} (hc : c ≠ 0) (hap : x ^ 3 + z ^ 3 = 2 * c ^ 3) :
    x = z :=
  MagicSquared.Descent.EulerCubicThreeAP.euler_cubic_three_ap_eq hc hap

/-- **Impossibility of a `3 × 3` Magic Square of Positive Cubes**:
no `S : Square3x3` satisfies `IsMagicSquareOfCubes S`. -/
theorem no_magic_square_of_cubes : ¬ ∃ S : Square3x3, IsMagicSquareOfCubes S := by
  rintro ⟨S, hS⟩
  obtain ⟨c, x₁, z₁, _, _, _, _, _, _, hc, _, ⟨_, hxc1, hcz1, hap1⟩, _⟩ :=
    magic_cubes_to_four_euler_cubic_three_aps S hS
  have hxz : x₁ = z₁ := euler_cubic_three_ap_eq hc.ne' hap1
  omega

/-- Unbundled form of `no_magic_square_of_cubes`. -/
theorem no_magic_square_of_pos_cubes_raw :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveCubes S :=
  no_magic_square_of_cubes

/-- **Signed & Zero Integer Cubes Impossibility**: even allowing negative and zero integer cubes,
no `3 × 3` magic square of 9 distinct integer cubes exists (using the main diagonal when
`S.a11 ≠ 0` and the knight's-move 3-AP `S.a01 + S.a10 = 2 * S.a22` when `S.a11 = 0`). -/
theorem no_magic_square_of_int_cubes :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ ∀ x ∈ S.toList, ∃ r : ℤ, x = r ^ 3 := by
  rintro ⟨S, ⟨M, hmag⟩, hdist, hcubes⟩
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hmag
  have hdiag : S.a00 + S.a22 = 2 * S.a11 := by
    conv_lhs => rw [hS]
    conv_rhs => rw [hS]
    dsimp [lucasSquare]; ring
  have hknight : S.a01 + S.a10 = 2 * S.a22 := by
    conv_lhs => rw [hS]
    conv_rhs => rw [hS]
    dsimp [lucasSquare]; ring
  unfold AllDistinct Square3x3.toList at hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or] at hdist
  by_cases ha11 : S.a11 = 0
  · have ha22_ne : S.a22 ≠ 0 := fun h22 => hdist.2.2.2.2.1.2.2.2 (ha11.trans h22.symm)
    obtain ⟨x, hx⟩ := hcubes S.a01 (by simp [Square3x3.toList])
    obtain ⟨z, hz⟩ := hcubes S.a10 (by simp [Square3x3.toList])
    obtain ⟨c, hc⟩ := hcubes S.a22 (by simp [Square3x3.toList])
    have hc_ne : c ≠ 0 := fun hc0 => ha22_ne (by rw [hc, hc0]; ring)
    have hxz : x = z := euler_cubic_three_ap_eq hc_ne (by linarith)
    exact hdist.2.1.2.1 (by rw [hx, hz, hxz])
  · obtain ⟨x, hx⟩ := hcubes S.a00 (by simp [Square3x3.toList])
    obtain ⟨z, hz⟩ := hcubes S.a22 (by simp [Square3x3.toList])
    obtain ⟨c, hc⟩ := hcubes S.a11 (by simp [Square3x3.toList])
    have hc_ne : c ≠ 0 := fun hc0 => ha11 (by rw [hc, hc0]; ring)
    have hxz : x = z := euler_cubic_three_ap_eq hc_ne (by linarith)
    exact hdist.1.2.2.2.2.2.2.2 (by rw [hx, hz, hxz])

/-- Every positive `(3 * k)`-th power (`1 ≤ k`) is a positive cube (`r ^ (3 * k) = (r ^ k) ^ 3`). -/
theorem isPosPower_three_mul_imp_isPosCube (k : ℕ) {n : ℤ}
    (h : IsPosPower (3 * k) n) : IsPosCube n := by
  rcases h with ⟨r, hr, rfl⟩
  refine ⟨r ^ k, pow_pos hr k, ?_⟩
  rw [mul_comm, pow_mul]

/-- **Impossibility of a `3 × 3` Magic Square of `(3 * k)`-th Powers (`1 ≤ k`).** -/
theorem no_magic_square_of_three_mul_powers (k : ℕ) (_hk : 1 ≤ k) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (3 * k) S := by
  rintro ⟨S, hM, hdist, hall⟩
  exact no_magic_square_of_cubes
    ⟨S, hM, hdist, fun x hx => isPosPower_three_mul_imp_isPosCube k (hall x hx)⟩

/-- **Impossibility of a `3 × 3` Magic Square of `m`-th Powers for Every `3 ∣ m`**
(`m = 0, 3, 6, 9, 12, 15, 18, ...`, including signed/zero integer powers). -/
theorem no_magic_square_of_three_dvd_powers {m : ℕ} (hdvd : 3 ∣ m) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S := by
  rcases hdvd with ⟨k, rfl⟩
  rintro ⟨S, hM, hdist, hall⟩
  refine no_magic_square_of_int_cubes ⟨S, hM, hdist, fun x hx => ?_⟩
  rcases hall x hx with ⟨r, _, rfl⟩
  exact ⟨r ^ k, by rw [mul_comm, pow_mul]⟩

/-- **Unconditional Impossibility of a `3 × 3` Magic Square of Sixth Powers (`m = 6`).** -/
theorem no_magic_square_of_sixth_powers :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 6 S :=
  no_magic_square_of_three_dvd_powers ⟨2, rfl⟩

/-- **Unified `3 ∣ m ∨ 4 ∣ m` Impossibility**: for every exponent `m` divisible by `3` or by `4`,
no `3 × 3` magic square of 9 distinct positive `m`-th powers exists. -/
theorem no_magic_square_of_three_or_four_dvd_powers {m : ℕ} (h : 3 ∣ m ∨ 4 ∣ m) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S := by
  rcases h with h3 | h4
  · exact no_magic_square_of_three_dvd_powers h3
  · exact no_magic_square_of_four_dvd_powers h4

end MagicSquared.Core.MagicCubesAndHigherPowers

export MagicSquared.Core.MagicCubesAndHigherPowers
  (IsPosCube AllPositiveCubes IsMagicSquareOfCubes CubeRootSquare3x3
   no_magic_square_of_cubes no_magic_square_of_three_mul_powers
   no_magic_square_of_three_dvd_powers no_magic_square_of_sixth_powers)
