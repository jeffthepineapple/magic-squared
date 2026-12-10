import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Literature.EulerSemiMagic
import MagicSquared.Descent.EulerCubicThreeAP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Magic Squares of Cubes, Degenerate `v = 0` Rigidity, and Mordell Curve Reductions

While `3 × 3` magic squares of positive squares remain open in the `9`-distinct case
(`IsMagicSquareOfSquares`) and admit infinite families in both the repeated-entry `8/8`-line
relaxation (`RepeatedEightLines`, on `v = 0`) and the `9`-distinct `6/8`-line semi-magic relaxation
(`EulerSemiMagic`, via `SO(3)` matrices), raising the exponent from `2` to `3` dramatically alters
the landscape:

1. **Degenerate `v = 0` & Non-Constant `8/8`-Line Rigidity**:
   - Even on the degenerate Latin-circulant locus `v = 0` (`lucasSquare C u 0`), any non-constant
     positive-cube grid (`u ≠ 0`) forces a non-constant cubic 3-AP `x³ + z³ = 2 y³` with `x ≠ z`
     (`degenerate_v_zero_cubes_requires_cubic_ap`), and so does *any* non-constant `8/8`-line magic
     square of positive cubes (`nonconstant_magic_cubes_requires_cubic_ap`).
   - Combining this with Euler's 1770 infinite-descent theorem (`EulerCubicThreeAP`) proves
     **`magic_square_of_pos_cubes_iff_constant`** (every `8/8`-line magic square of positive cubes,
     even with arbitrary repeated entries, is constant `lucasSquare (r³) 0 0`),
     **`no_magic_square_of_cubes`**, **`no_four_center_lines_distinct_pos_cubes`**, and
     **`no_magic_square_of_three_mul_powers`** (`3 ∣ m`).

2. **Exact Weierstrass Birational Isomorphisms over `ℚ` & Rational Points**:
   - `euler_cubic_ap_birational_mordell_neg27`: two-sided birational equivalence between
     `X³ + Z³ = 2 Y³` (`X + Z ≠ 0`) over `ℚ` and the Mordell curve `E_{-27} : V² = U³ - 27`
     via `U = 6 Y / (X + Z)`, `V = 9 (X - Z) / (X + Z)` and inverse `(9 + V, 3 U, 9 - V)`.
   - `mordell_neg27_rat_points_iff`: unconditional determination `V² = U³ - 27 ↔ U = 3 ∧ V = 0`
     (`E_{-27}(ℚ) = {O, (3, 0)}`), deduced over `ℚ` by denominator clearing onto `euler_cubic_three_ap_eq`.
   - `fermat_cubic_birational_mordell_neg432`: exact comparison identity for Fermat's cubic
     `A³ + B³ = C³` (`A + B ≠ 0`) onto `E_{-432} : V² = U³ - 432` at `U = 12 C / (A + B)`,
     `V = 36 (A - B) / (A + B)`, alongside the `(4, 8)`-scaled 3-AP twist `E_{-1728} : V'² = U'³ - 1728`.

3. **Semi-Magic Squares of Positive Cubes (`6/8` Lines vs `8/8` Lines)**:
   - Unlike `8/8` lines, non-constant `3 × 3` semi-magic squares of positive cubes *do* exist:
     we exhibit both the 3-distinct Latin witness `latinThreeCubesSemiMagic` (`M = 36`) and the
     maximal **6-distinct** symmetric witness `symmetricSixCubesSemiMagic` (`M = 40041`, built from
     `15³ - 2³ = 16³ - 9³ = 34³ - 33³ = 3367`).
   - `semiMagic_skew_diff_and_diagonal_reduction`: proves that any `3 × 3` semi-magic square of
     `9` distinct positive cubes (Boyer's open *Main Enigma #3*) must be strictly non-symmetric
     with equal nonzero transpose differences `a10 - a01 = a02 - a20 = a21 - a12 ≠ 0`, whereas
     restoring the two diagonal sums collapses `IsSemiMagicSum` onto `E_{-27}` (`V ≠ 0`).
-/

namespace MagicSquared.Literature.MagicCubesEulerReduction

open MagicSquared.Literature.EulerSemiMagic
open MagicSquared.Descent.EulerCubicThreeAP

/-! ## 1. Cubes Predicates, Degenerate `v = 0` Reduction, and Full Magic Impossibility -/

/-- An integer is a positive perfect cube (`n = r ^ 3` for some `0 < r`). -/
def IsPosCube (n : ℤ) : Prop :=
  ∃ r : ℤ, 0 < r ∧ n = r ^ 3

/-- All 9 entries of `S` are positive perfect cubes. -/
def AllPositiveCubes (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, IsPosCube x

/-- A `3 × 3` magic square of 9 pairwise distinct positive cubes. -/
def IsMagicSquareOfCubes (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveCubes S

/-- **(a.1)** Even a degenerate `v = 0` non-constant Lucas square of positive cubes
(`lucasSquare C u 0` with `u ≠ 0`) requires a non-constant 3-term arithmetic progression of
positive cubes `x ^ 3 + z ^ 3 = 2 * y ^ 3` with `x ≠ z`. -/
theorem degenerate_v_zero_cubes_requires_cubic_ap {C u : ℤ}
    (hu : u ≠ 0) (hall : AllPositiveCubes (lucasSquare C u 0)) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ z ∧ x ^ 3 + z ^ 3 = 2 * y ^ 3 := by
  obtain ⟨x, hx, hx3⟩ := hall (lucasSquare C u 0).a00 (by simp [Square3x3.toList])
  obtain ⟨y, hy, hy3⟩ := hall (lucasSquare C u 0).a11 (by simp [Square3x3.toList])
  obtain ⟨z, hz, hz3⟩ := hall (lucasSquare C u 0).a22 (by simp [Square3x3.toList])
  dsimp [lucasSquare] at hx3 hy3 hz3
  refine ⟨x, y, z, hx, hy, hz, ?_, by linarith⟩
  intro hxz
  apply hu
  rw [hxz] at hx3
  linarith

/-- **(a.2)** More generally, any non-constant `8/8`-line magic square of positive cubes
(`S ≠ lucasSquare S.a11 0 0`, even with repeated entries) requires `x ^ 3 + z ^ 3 = 2 * y ^ 3`
with `0 < x`, `0 < y`, `0 < z`, and `x ≠ z`. -/
theorem nonconstant_magic_cubes_requires_cubic_ap {S : Square3x3} {M : ℤ}
    (hM : IsMagicSum S M) (hall : AllPositiveCubes S) (hnonconst : S ≠ lucasSquare S.a11 0 0) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ z ∧ x ^ 3 + z ^ 3 = 2 * y ^ 3 := by
  obtain ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hM
  set u := S.a22 - S.a11
  set v := S.a20 - S.a11
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h0
    push_neg at h0
    rw [h0.1, h0.2] at hS
    exact hnonconst hS
  obtain ⟨y, hy, hy3⟩ := hall S.a11 (by simp [Square3x3.toList])
  rcases huv with hu | hv
  · obtain ⟨x, hx, hx3⟩ := hall S.a00 (by simp [Square3x3.toList])
    obtain ⟨z, hz, hz3⟩ := hall S.a22 (by simp [Square3x3.toList])
    have hap : S.a00 + S.a22 = 2 * S.a11 := by
      have h := congr_arg Square3x3.a00 hS
      dsimp [lucasSquare, u] at h
      linarith
    refine ⟨x, y, z, hx, hy, hz, ?_, by linarith⟩
    intro hxz; apply hu; rw [hxz] at hx3; dsimp [u]; linarith
  · obtain ⟨x, hx, hx3⟩ := hall S.a02 (by simp [Square3x3.toList])
    obtain ⟨z, hz, hz3⟩ := hall S.a20 (by simp [Square3x3.toList])
    have hap : S.a02 + S.a20 = 2 * S.a11 := by
      have h := congr_arg Square3x3.a02 hS
      dsimp [lucasSquare, v] at h
      linarith
    refine ⟨x, y, z, hx, hy, hz, ?_, by linarith⟩
    intro hxz; apply hv; rw [hxz] at hx3; dsimp [v]; linarith

/-- **Constant Rigidity of `8/8`-Line Magic Squares of Positive Cubes**: even without requiring
`AllDistinct`, every `3 × 3` full magic square of positive cubes is constant
(`lucasSquare (r ^ 3) 0 0`), contrasting `RepeatedEightLines` for positive squares. -/
theorem magic_square_of_pos_cubes_iff_constant (S : Square3x3) (M : ℤ) :
    (IsMagicSum S M ∧ AllPositiveCubes S) ↔
      ∃ r : ℤ, 0 < r ∧ M = 3 * r ^ 3 ∧ S = lucasSquare (r ^ 3) 0 0 := by
  constructor
  · rintro ⟨hM, hall⟩
    by_cases hconst : S = lucasSquare S.a11 0 0
    · obtain ⟨r, hr, hr3⟩ := hall S.a11 (by simp [Square3x3.toList])
      have hM3 := magic_sum_eq_three_center S M hM
      exact ⟨r, hr, by rw [hM3, hr3], by rw [← hr3]; exact hconst⟩
    · exfalso
      obtain ⟨x, y, z, _, hy, _, hxz, hap⟩ :=
        nonconstant_magic_cubes_requires_cubic_ap hM hall hconst
      exact hxz (euler_cubic_three_ap_eq (ne_of_gt hy) hap)
  · rintro ⟨r, hr, rfl, rfl⟩
    refine ⟨lucasSquare_isMagicSum (r ^ 3) 0 0, ?_⟩
    intro x hx
    unfold lucasSquare Square3x3.toList at hx
    simp only [sub_zero, add_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨r, hr, rfl⟩

/-- **Unconditional Impossibility of a `3 × 3` Magic Square of Distinct Positive Cubes.** -/
theorem no_magic_square_of_cubes :
    ¬ ∃ S : Square3x3, IsMagicSquareOfCubes S := by
  rintro ⟨S, ⟨M, hM⟩, hdist, hall⟩
  obtain ⟨r, _, _, hS⟩ := (magic_square_of_pos_cubes_iff_constant S M).mp ⟨hM, hall⟩
  rw [hS, distinct_lucas_iff] at hdist
  exact hdist.1 rfl

/-- Even a single centered 3-AP diagonal (`a00 + a11 + a22 = 3 * a11`, hence in particular any
4-center-line configuration) of 9 distinct positive cubes is unconditionally impossible. -/
theorem no_four_center_lines_distinct_pos_cubes :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ AllPositiveCubes S ∧
      S.a00 + S.a11 + S.a22 = 3 * S.a11 := by
  rintro ⟨S, hdist, hall, hd0⟩
  obtain ⟨x, _, hx3⟩ := hall S.a00 (by simp [Square3x3.toList])
  obtain ⟨y, hy, hy3⟩ := hall S.a11 (by simp [Square3x3.toList])
  obtain ⟨z, _, hz3⟩ := hall S.a22 (by simp [Square3x3.toList])
  have hap : x ^ 3 + z ^ 3 = 2 * y ^ 3 := by linarith
  have hxz : x = z := euler_cubic_three_ap_eq (ne_of_gt hy) hap
  have ha_eq : S.a00 = S.a22 := by rw [hx3, hz3, hxz]
  unfold AllDistinct Square3x3.toList at hdist
  rw [List.nodup_cons] at hdist
  exact hdist.1 (by simp [ha_eq])

/-- **Unconditional Impossibility of `3 × 3` Magic Squares of `(3 * k)`-th Powers (`1 ≤ k`)**,
including cubes (`k = 1`), sixth powers (`k = 2`), ninth powers (`k = 3`), and twelfth powers. -/
theorem no_magic_square_of_three_mul_powers (k : ℕ) (_hk : 1 ≤ k) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧
        ∀ x ∈ S.toList, ∃ r : ℤ, 0 < r ∧ x = r ^ (3 * k) := by
  rintro ⟨S, hM, hdist, hall⟩
  apply no_magic_square_of_cubes
  refine ⟨S, hM, hdist, fun x hx => ?_⟩
  obtain ⟨r, hr, rfl⟩ := hall x hx
  exact ⟨r ^ k, pow_pos hr k, by rw [mul_comm, pow_mul]⟩

/-! ## 2. Exact Weierstrass Birational Isomorphisms over `ℚ` (`E_{-27}`, `E_{-432}`, `E_{-1728}`) -/

/-- Forward rational syzygy from `X ^ 3 + Z ^ 3 = 2 * Y ^ 3` (`X + Z ≠ 0`) to the Mordell curve
`E_{-27} : V ^ 2 = U ^ 3 - 27` via `U = 6 * Y / (X + Z)` and `V = 9 * (X - Z) / (X + Z)`. -/
theorem euler_cubic_ap_to_mordell_neg27_syzygy (X Y Z : ℚ) (hXZ : X + Z ≠ 0) :
    (9 * (X - Z) / (X + Z)) ^ 2 - ((6 * Y / (X + Z)) ^ 3 - 27) =
      108 * (X ^ 3 + Z ^ 3 - 2 * Y ^ 3) / (X + Z) ^ 3 := by
  field_simp [hXZ]
  ring

/-- Inverse polynomial syzygy from `E_{-27} : V ^ 2 = U ^ 3 - 27` to `X ^ 3 + Z ^ 3 = 2 * Y ^ 3`
via `(X, Y, Z) = (9 + V, 3 * U, 9 - V)`. -/
theorem mordell_neg27_to_euler_cubic_ap_syzygy (U V : ℚ) :
    (9 + V) ^ 3 + (9 - V) ^ 3 - 2 * (3 * U) ^ 3 = 54 * (V ^ 2 - (U ^ 3 - 27)) := by
  ring

/-- **(b.1)** Two-sided birational isomorphism over `ℚ` between `X ^ 3 + Z ^ 3 = 2 * Y ^ 3`
(`X + Z ≠ 0`) and `E_{-27} : V ^ 2 = U ^ 3 - 27`, sending the constant 3-AP `X = Z = Y ≠ 0` to
the unique rational 2-torsion point `(U, V) = (3, 0)`. -/
theorem euler_cubic_ap_birational_mordell_neg27 :
    (∀ X Y Z : ℚ, X + Z ≠ 0 → X ^ 3 + Z ^ 3 = 2 * Y ^ 3 →
      let U := 6 * Y / (X + Z)
      let V := 9 * (X - Z) / (X + Z)
      V ^ 2 = U ^ 3 - 27 ∧ (V = 0 ↔ X = Z) ∧ (U = 0 ↔ Y = 0)) ∧
    (∀ U V : ℚ, V ^ 2 = U ^ 3 - 27 →
      let X := 9 + V
      let Y := 3 * U
      let Z := 9 - V
      X + Z = 18 ∧ X ^ 3 + Z ^ 3 = 2 * Y ^ 3 ∧
        6 * Y / (X + Z) = U ∧ 9 * (X - Z) / (X + Z) = V) := by
  refine ⟨?_, ?_⟩
  · intro X Y Z hXZ hap U V
    have hsyz := euler_cubic_ap_to_mordell_neg27_syzygy X Y Z hXZ
    have hzero : X ^ 3 + Z ^ 3 - 2 * Y ^ 3 = 0 := by linarith
    rw [hzero, mul_zero, zero_div] at hsyz
    have hcurve : V ^ 2 = U ^ 3 - 27 := by dsimp [U, V]; linarith
    refine ⟨hcurve, ?_, ?_⟩
    · dsimp [V]
      rw [div_eq_zero_iff, or_iff_left hXZ, mul_eq_zero,
        or_iff_right (by norm_num : (9 : ℚ) ≠ 0), sub_eq_zero]
    · dsimp [U]
      rw [div_eq_zero_iff, or_iff_left hXZ, mul_eq_zero,
        or_iff_right (by norm_num : (6 : ℚ) ≠ 0)]
  · intro U V hUV X Y Z
    have hsyz := mordell_neg27_to_euler_cubic_ap_syzygy U V
    have hzero : V ^ 2 - (U ^ 3 - 27) = 0 := by linarith
    rw [hzero, mul_zero] at hsyz
    refine ⟨by dsimp [X, Z]; ring, by dsimp [X, Y, Z]; linarith, ?_, ?_⟩
    · dsimp [X, Y, Z]; ring
    · dsimp [X, Z]; ring

/-- **(b.2) Unconditional Rational Point Classification on `E_{-27}` (`E_{-27}(ℚ) = {O, (3, 0)}`)**:
the affine Mordell curve `V ^ 2 = U ^ 3 - 27` over `ℚ` has `(U, V) = (3, 0)` as its unique
rational point. -/
theorem mordell_neg27_rat_points_iff (U V : ℚ) :
    V ^ 2 = U ^ 3 - 27 ↔ U = 3 ∧ V = 0 := by
  constructor
  · intro hUV
    have hU0 : U ≠ 0 := by
      rintro rfl
      have hnn : (0 : ℚ) ≤ V ^ 2 := sq_nonneg V
      linarith
    have h3 : (9 + V) ^ 3 + (9 - V) ^ 3 = 2 * (3 * U) ^ 3 :=
      (euler_cubic_ap_birational_mordell_neg27.2 U V hUV).2.1
    set ud : ℤ := (U.den : ℤ)
    set vd : ℤ := (V.den : ℤ)
    have hud_pos : (0 : ℤ) < ud := Nat.cast_pos.mpr U.pos
    have hvd_pos : (0 : ℤ) < vd := Nat.cast_pos.mpr V.pos
    have hud_q : (ud : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hud_pos)
    have hvd_q : (vd : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hvd_pos)
    have hUq : U = (U.num : ℚ) / (ud : ℚ) := by simpa [ud] using (Rat.num_div_den U).symm
    have hVq : V = (V.num : ℚ) / (vd : ℚ) := by simpa [vd] using (Rat.num_div_den V).symm
    set x : ℤ := (9 * vd + V.num) * ud
    set z : ℤ := (9 * vd - V.num) * ud
    set y : ℤ := 3 * U.num * vd
    have hy0 : y ≠ 0 := by
      have hun0 : U.num ≠ 0 := fun h0 => hU0 (by rw [hUq, h0, Int.cast_zero, zero_div])
      exact mul_ne_zero (mul_ne_zero (by decide) hun0) (ne_of_gt hvd_pos)
    have hapZ_q : (x : ℚ) ^ 3 + (z : ℚ) ^ 3 = 2 * (y : ℚ) ^ 3 := by
      have hx_q : (x : ℚ) = (9 + V) * ((ud : ℚ) * (vd : ℚ)) := by
        rw [hVq]; push_cast [x]; field_simp [hvd_q]; ring
      have hz_q : (z : ℚ) = (9 - V) * ((ud : ℚ) * (vd : ℚ)) := by
        rw [hVq]; push_cast [z]; field_simp [hvd_q]; ring
      have hy_q : (y : ℚ) = (3 * U) * ((ud : ℚ) * (vd : ℚ)) := by
        rw [hUq]; push_cast [y]; field_simp [hud_q]; ring
      rw [hx_q, hz_q, hy_q]
      linear_combination ((ud : ℚ) * (vd : ℚ)) ^ 3 * h3
    have hapZ : x ^ 3 + z ^ 3 = 2 * y ^ 3 := by exact_mod_cast hapZ_q
    have hxz : x = z := euler_cubic_three_ap_eq hy0 hapZ
    have hvn0 : V.num = 0 := by
      have : 2 * V.num * ud = 0 := by dsimp [x, z] at hxz; nlinarith
      rcases mul_eq_zero.mp this with h2v | hud0 <;> omega
    have hV0 : V = 0 := by rw [hVq, hvn0, Int.cast_zero, zero_div]
    refine ⟨?_, hV0⟩
    rw [hV0] at hUV
    have hfac : (U - 3) * ((2 * U + 3) ^ 2 + 27) = 0 := by linear_combination -4 * hUV
    rcases mul_eq_zero.mp hfac with hU3 | hpos
    · linarith
    · exfalso; nlinarith [sq_nonneg (2 * U + 3)]
  · rintro ⟨rfl, rfl⟩; norm_num

/-- **(b.3)** Exact Weierstrass comparison between Fermat's cubic `A³ + B³ = C³` (`E_{-432}` at
`U = 12 * C / (A + B)`, `V = 36 * (A - B) / (A + B)`) and the `(4, 8)`-scaled cubic 3-AP model
`E_{-1728} : V'² = U'³ - 1728` (`U' = 24 * Y / (X + Z)`, `V' = 72 * (X - Z) / (X + Z)`). -/
theorem fermat_cubic_birational_mordell_neg432 :
    (∀ A B C : ℚ, A + B ≠ 0 →
      (36 * (A - B) / (A + B)) ^ 2 - ((12 * C / (A + B)) ^ 3 - 432) =
        1728 * (A ^ 3 + B ^ 3 - C ^ 3) / (A + B) ^ 3) ∧
    (∀ U V : ℚ, (36 + V) ^ 3 + (36 - V) ^ 3 - (6 * U) ^ 3 = 216 * (V ^ 2 - (U ^ 3 - 432))) ∧
    (∀ X Y Z : ℚ, X + Z ≠ 0 →
      (72 * (X - Z) / (X + Z)) ^ 2 - ((24 * Y / (X + Z)) ^ 3 - 1728) =
        6912 * (X ^ 3 + Z ^ 3 - 2 * Y ^ 3) / (X + Z) ^ 3) := by
  refine ⟨?_, fun U V => by ring, ?_⟩
  · intro A B C hAB; field_simp [hAB]; ring
  · intro X Y Z hXZ; field_simp [hXZ]; ring

/-! ## 3. Semi-Magic Squares of Positive Cubes: Explicit Witnesses and Skew-Difference Law -/

/-- Cyclic `3 × 3` Latin semi-magic square of 3 distinct positive cubes `{1³, 2³, 3³}` (`M = 36`),
demonstrating that `IsSemiMagicSum` admits non-constant positive-cube solutions while `IsMagicSum`
does not. -/
def latinThreeCubesSemiMagic : Square3x3 :=
  ⟨1, 8, 27, 8, 27, 1, 27, 1, 8⟩

/-- Full specification of `latinThreeCubesSemiMagic`. -/
theorem latinThreeCubesSemiMagic_spec :
    IsSemiMagicSum latinThreeCubesSemiMagic 36 ∧
    AllPositiveCubes latinThreeCubesSemiMagic ∧
    latinThreeCubesSemiMagic ≠ lucasSquare latinThreeCubesSemiMagic.a11 0 0 ∧
    ¬ ∃ M : ℤ, IsMagicSum latinThreeCubesSemiMagic M := by
  refine ⟨by unfold IsSemiMagicSum latinThreeCubesSemiMagic; norm_num, ?_, by decide, ?_⟩
  · intro x hx
    unfold latinThreeCubesSemiMagic Square3x3.toList at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
  · rintro ⟨M, hM⟩
    have h36 : M = 36 :=
      semiMagicSum_unique (isSemiMagicSum_of_isMagicSum hM)
        (by unfold IsSemiMagicSum latinThreeCubesSemiMagic; norm_num)
    subst h36
    have hd1 := hM.2.2.2.2.2.2.2
    norm_num [latinThreeCubesSemiMagic] at hd1

/-- Symmetric `3 × 3` semi-magic square of **6 distinct positive cubes** (`M = 40041`),
constructed from the minimal 3-way cube-difference identity
`15³ - 2³ = 16³ - 9³ = 34³ - 33³ = 3367`:
`[[15³, 33³, 9³], [33³, 16³, 2³], [9³, 2³, 34³]]`. -/
def symmetricSixCubesSemiMagic : Square3x3 :=
  ⟨3375, 35937, 729, 35937, 4096, 8, 729, 8, 39304⟩

/-- **(c.1)** Full specification of `symmetricSixCubesSemiMagic` (6 distinct positive cubes,
attaining the maximum distinct-entry count among all symmetric `3 × 3` matrices). -/
theorem symmetricSixCubesSemiMagic_spec :
    IsSemiMagicSum symmetricSixCubesSemiMagic 40041 ∧
    AllPositiveCubes symmetricSixCubesSemiMagic ∧
    symmetricSixCubesSemiMagic.transpose = symmetricSixCubesSemiMagic ∧
    ([8, 729, 3375, 4096, 35937, 39304] : List ℤ).Nodup ∧
    (∀ x ∈ symmetricSixCubesSemiMagic.toList,
      x ∈ ([8, 729, 3375, 4096, 35937, 39304] : List ℤ)) ∧
    ¬ ∃ M : ℤ, IsMagicSum symmetricSixCubesSemiMagic M := by
  refine ⟨by unfold IsSemiMagicSum symmetricSixCubesSemiMagic; norm_num,
    ?_, rfl, by decide, ?_, ?_⟩
  · intro x hx
    unfold symmetricSixCubesSemiMagic Square3x3.toList at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨15, by norm_num, by norm_num⟩
    · exact ⟨33, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num⟩
    · exact ⟨33, by norm_num, by norm_num⟩
    · exact ⟨16, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨34, by norm_num, by norm_num⟩
  · intro x hx
    unfold symmetricSixCubesSemiMagic Square3x3.toList at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  · rintro ⟨M, hM⟩
    have h40041 : M = 40041 :=
      semiMagicSum_unique (isSemiMagicSum_of_isMagicSum hM)
        (by unfold IsSemiMagicSum symmetricSixCubesSemiMagic; norm_num)
    subst h40041
    have hd := hM.2.2.2.2.2.2.1
    norm_num [symmetricSixCubesSemiMagic] at hd

/-- **(c.2) Skew-Difference Rigidity & Diagonal Reduction**: every `3 × 3` semi-magic square has
equal transpose differences `a10 - a01 = a02 - a20 = a21 - a12`, forcing non-symmetry and a 3-way
common cube difference on any `9`-distinct semi-magic square of cubes, while adding the two
diagonal conditions forces `a00 = a22` via `mordell_neg27_rat_points_iff`. -/
theorem semiMagic_skew_diff_and_diagonal_reduction (S : Square3x3) (M : ℤ)
    (hsemi : IsSemiMagicSum S M) :
    (S.a10 - S.a01 = S.a02 - S.a20 ∧ S.a02 - S.a20 = S.a21 - S.a12) ∧
    (AllDistinct S → S.a10 - S.a01 ≠ 0 ∧ S.transpose ≠ S) ∧
    (S.a00 + S.a11 + S.a22 = M → S.a02 + S.a11 + S.a20 = M →
      AllPositiveCubes S → S.a00 = S.a22) := by
  rcases hsemi with ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro hdist
    have hne : S.a10 ≠ S.a01 := by
      unfold AllDistinct Square3x3.toList at hdist
      simp only [List.nodup_cons, List.mem_cons] at hdist
      intro heq
      exact hdist.2.1 (Or.inr (Or.inl heq.symm))
    refine ⟨sub_ne_zero.mpr hne, fun htr => hne ?_⟩
    have := congr_arg Square3x3.a01 htr
    simpa [Square3x3.transpose] using this
  · intro hd0 hd1 hcub
    by_contra hne022
    have hM3 : M = 3 * S.a11 := by linarith
    have hap : S.a00 + S.a22 = 2 * S.a11 := by linarith
    obtain ⟨x, hx, hx3⟩ := hcub S.a00 (by simp [Square3x3.toList])
    obtain ⟨y, hy, hy3⟩ := hcub S.a11 (by simp [Square3x3.toList])
    obtain ⟨z, hz, hz3⟩ := hcub S.a22 (by simp [Square3x3.toList])
    have hxz_ne : x ≠ z := fun h => hne022 (by rw [hx3, hz3, h])
    have hapQ : (x : ℚ) ^ 3 + (z : ℚ) ^ 3 = 2 * (y : ℚ) ^ 3 := by
      exact_mod_cast (by rw [← hx3, ← hz3, ← hy3]; exact hap : x ^ 3 + z ^ 3 = 2 * y ^ 3)
    have hXZ_pos : (0 : ℚ) < (x : ℚ) + (z : ℚ) := by positivity
    obtain ⟨hcurve, hV0, _⟩ :=
      euler_cubic_ap_birational_mordell_neg27.1 x y z (ne_of_gt hXZ_pos) hapQ
    have hV_zero : 9 * ((x : ℚ) - (z : ℚ)) / ((x : ℚ) + (z : ℚ)) = 0 :=
      ((mordell_neg27_rat_points_iff _ _).mp hcurve).2
    exact hxz_ne (Int.cast_inj.mp (hV0.mp hV_zero))

end MagicSquared.Literature.MagicCubesEulerReduction

export MagicSquared.Literature.MagicCubesEulerReduction
  (IsPosCube AllPositiveCubes IsMagicSquareOfCubes
   magic_square_of_pos_cubes_iff_constant no_magic_square_of_cubes
   no_magic_square_of_three_mul_powers euler_cubic_ap_birational_mordell_neg27
   mordell_neg27_rat_points_iff symmetricSixCubesSemiMagic)
