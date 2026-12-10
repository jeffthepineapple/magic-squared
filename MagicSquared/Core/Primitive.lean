import MagicSquared.Core.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Nodup

/-!
# Primitive reduction for 3×3 magic squares of squares

We represent a square of squares by its 9 natural-number roots (`RootSquare3x3`), define
primitivity (no prime divides all 9 roots, equivalently `gcd9 R = 1`), show that dividing
all roots by a common divisor preserves the magic-square-of-squares property, and conclude
that any magic square of squares yields a primitive one whose center relates to the original
center by a factor `g ^ 2`.
-/

/-- A 3×3 grid of natural-number roots. -/
structure RootSquare3x3 where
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

/-- Entry-wise scaling of a `Square3x3` by an integer `k`. -/
def Square3x3.scale (k : ℤ) (T : Square3x3) : Square3x3 where
  a00 := k * T.a00
  a01 := k * T.a01
  a02 := k * T.a02
  a10 := k * T.a10
  a11 := k * T.a11
  a12 := k * T.a12
  a20 := k * T.a20
  a21 := k * T.a21
  a22 := k * T.a22

namespace Square3x3

theorem scale_toList (k : ℤ) (T : Square3x3) :
    (T.scale k).toList = T.toList.map (fun x => k * x) := rfl

/-- If `k • T` is magic (with any sum) and `k ≠ 0`, then `T` is magic with sum `3 * T.a11`. -/
theorem isMagicSum_of_scale {k : ℤ} (hk : k ≠ 0) (T : Square3x3) (M : ℤ)
    (h : IsMagicSum (T.scale k) M) : IsMagicSum T (3 * T.a11) := by
  have hM := magic_sum_eq_three_center _ _ h
  subst hM
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [scale] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hk
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination h6
  · linear_combination h7
  · linear_combination h8

/-- Distinctness descends from `k • T` to `T`. -/
theorem allDistinct_of_scale (k : ℤ) (T : Square3x3) (h : AllDistinct (T.scale k)) :
    AllDistinct T := by
  unfold AllDistinct at *
  rw [scale_toList] at h
  exact List.Nodup.of_map _ h

end Square3x3

namespace RootSquare3x3

/-- The square of squares associated to a root grid. -/
def toSquare (R : RootSquare3x3) : Square3x3 where
  a00 := (R.r00 : ℤ) ^ 2
  a01 := (R.r01 : ℤ) ^ 2
  a02 := (R.r02 : ℤ) ^ 2
  a10 := (R.r10 : ℤ) ^ 2
  a11 := (R.r11 : ℤ) ^ 2
  a12 := (R.r12 : ℤ) ^ 2
  a20 := (R.r20 : ℤ) ^ 2
  a21 := (R.r21 : ℤ) ^ 2
  a22 := (R.r22 : ℤ) ^ 2

/-- All 9 roots are positive. -/
def AllPos (R : RootSquare3x3) : Prop :=
  0 < R.r00 ∧ 0 < R.r01 ∧ 0 < R.r02 ∧ 0 < R.r10 ∧ 0 < R.r11 ∧ 0 < R.r12 ∧
    0 < R.r20 ∧ 0 < R.r21 ∧ 0 < R.r22

/-- No prime divides all 9 roots. -/
def IsPrimitive (R : RootSquare3x3) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ R.r00 ∧ p ∣ R.r01 ∧ p ∣ R.r02 ∧ p ∣ R.r10 ∧ p ∣ R.r11 ∧
    p ∣ R.r12 ∧ p ∣ R.r20 ∧ p ∣ R.r21 ∧ p ∣ R.r22)

/-- `d` divides all 9 roots. -/
def DvdAll (d : ℕ) (R : RootSquare3x3) : Prop :=
  d ∣ R.r00 ∧ d ∣ R.r01 ∧ d ∣ R.r02 ∧ d ∣ R.r10 ∧ d ∣ R.r11 ∧ d ∣ R.r12 ∧
    d ∣ R.r20 ∧ d ∣ R.r21 ∧ d ∣ R.r22

/-- The gcd of all 9 roots. -/
def gcd9 (R : RootSquare3x3) : ℕ :=
  Nat.gcd R.r00 (Nat.gcd R.r01 (Nat.gcd R.r02 (Nat.gcd R.r10 (Nat.gcd R.r11
    (Nat.gcd R.r12 (Nat.gcd R.r20 (Nat.gcd R.r21 R.r22)))))))

theorem dvd_gcd9_iff (R : RootSquare3x3) (d : ℕ) : d ∣ gcd9 R ↔ DvdAll d R := by
  simp only [gcd9, DvdAll, Nat.dvd_gcd_iff]

theorem gcd9_dvdAll (R : RootSquare3x3) : DvdAll (gcd9 R) R :=
  (dvd_gcd9_iff R _).1 dvd_rfl

theorem isPrimitive_iff_gcd9_eq_one (R : RootSquare3x3) : R.IsPrimitive ↔ gcd9 R = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  simp only [IsPrimitive, dvd_gcd9_iff, DvdAll]

theorem gcd9_pos (R : RootSquare3x3) (h : R.AllPos) : 0 < gcd9 R :=
  Nat.pos_of_dvd_of_pos (gcd9_dvdAll R).1 h.1

/-- Divide all 9 roots by `g`. -/
def divBy (R : RootSquare3x3) (g : ℕ) : RootSquare3x3 :=
  ⟨R.r00 / g, R.r01 / g, R.r02 / g, R.r10 / g, R.r11 / g, R.r12 / g,
    R.r20 / g, R.r21 / g, R.r22 / g⟩

/-- If `g` divides all roots, the square is `g ^ 2` times the square of the divided roots. -/
theorem toSquare_eq_scale_divBy {g : ℕ} {R : RootSquare3x3} (h : DvdAll g R) :
    R.toSquare = (R.divBy g).toSquare.scale ((g : ℤ) ^ 2) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h
  have key : ∀ r : ℕ, g ∣ r → (r : ℤ) ^ 2 = (g : ℤ) ^ 2 * ((r / g : ℕ) : ℤ) ^ 2 := by
    intro r hr
    rw [← mul_pow]
    congr 1
    exact_mod_cast (Nat.mul_div_cancel' hr).symm
  simp only [toSquare, Square3x3.scale, divBy]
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

theorem allPositiveSquares_toSquare {R : RootSquare3x3} (h : R.AllPos) :
    AllPositiveSquares R.toSquare := by
  have key : ∀ r : ℕ, 0 < r → IsPosSquare ((r : ℤ) ^ 2) := fun r hr =>
    (isPosSquare_iff_exists_pos_root _).2 ⟨r, by exact_mod_cast hr, rfl⟩
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h
  intro x hx
  simp only [toSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply key <;> assumption

/-! ### Scaling lemmas: dividing by a common divisor `g > 0` -/

theorem allPos_divBy {g : ℕ} {R : RootSquare3x3} (hg : 0 < g) (hd : DvdAll g R)
    (h : R.AllPos) : (R.divBy g).AllPos := by
  obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := hd
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h
  exact ⟨Nat.div_pos (Nat.le_of_dvd h00 d00) hg, Nat.div_pos (Nat.le_of_dvd h01 d01) hg,
    Nat.div_pos (Nat.le_of_dvd h02 d02) hg, Nat.div_pos (Nat.le_of_dvd h10 d10) hg,
    Nat.div_pos (Nat.le_of_dvd h11 d11) hg, Nat.div_pos (Nat.le_of_dvd h12 d12) hg,
    Nat.div_pos (Nat.le_of_dvd h20 d20) hg, Nat.div_pos (Nat.le_of_dvd h21 d21) hg,
    Nat.div_pos (Nat.le_of_dvd h22 d22) hg⟩

theorem allDistinct_divBy {g : ℕ} {R : RootSquare3x3} (hd : DvdAll g R)
    (h : AllDistinct R.toSquare) : AllDistinct (R.divBy g).toSquare := by
  rw [toSquare_eq_scale_divBy hd] at h
  exact Square3x3.allDistinct_of_scale _ _ h

theorem isMagicSum_divBy {g : ℕ} {R : RootSquare3x3} (hg : 0 < g) (hd : DvdAll g R)
    {M : ℤ} (h : IsMagicSum R.toSquare M) :
    IsMagicSum (R.divBy g).toSquare (3 * (R.divBy g).toSquare.a11) := by
  rw [toSquare_eq_scale_divBy hd] at h
  have hk : ((g : ℤ) ^ 2) ≠ 0 := by positivity
  exact Square3x3.isMagicSum_of_scale hk _ _ h

/-- The magic sum scales by exactly `g ^ 2`. -/
theorem isMagicSum_divBy' {g : ℕ} {R : RootSquare3x3} (hg : 0 < g) (hd : DvdAll g R)
    {M : ℤ} (h : IsMagicSum R.toSquare M) :
    ∃ M' : ℤ, M = (g : ℤ) ^ 2 * M' ∧ IsMagicSum (R.divBy g).toSquare M' := by
  refine ⟨3 * (R.divBy g).toSquare.a11, ?_, isMagicSum_divBy hg hd h⟩
  have hM := magic_sum_eq_three_center _ _ h
  rw [hM, toSquare_eq_scale_divBy hd]
  simp only [Square3x3.scale]
  ring

theorem isMagicSquareOfSquares_divBy {g : ℕ} {R : RootSquare3x3} (hg : 0 < g)
    (hd : DvdAll g R) (hpos : R.AllPos) (h : IsMagicSquareOfSquares R.toSquare) :
    IsMagicSquareOfSquares (R.divBy g).toSquare := by
  obtain ⟨⟨M, hM⟩, hdist, _⟩ := h
  exact ⟨⟨_, isMagicSum_divBy hg hd hM⟩, allDistinct_divBy hd hdist,
    allPositiveSquares_toSquare (allPos_divBy hg hd hpos)⟩

/-- Dividing by the gcd of the roots gives a primitive root grid. -/
theorem isPrimitive_divBy_gcd9 {R : RootSquare3x3} (h : R.AllPos) :
    (R.divBy (gcd9 R)).IsPrimitive := by
  intro p hp hall
  have hg := gcd9_pos R h
  obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := gcd9_dvdAll R
  obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := hall
  have f : ∀ r : ℕ, gcd9 R ∣ r → p ∣ r / gcd9 R → gcd9 R * p ∣ r := by
    intro r h1 h2
    have := Nat.mul_dvd_mul_left (gcd9 R) h2
    rwa [Nat.mul_div_cancel' h1] at this
  have hdiv : gcd9 R * p ∣ gcd9 R * 1 := by
    rw [mul_one, dvd_gcd9_iff]
    exact ⟨f _ d00 p00, f _ d01 p01, f _ d02 p02, f _ d10 p10, f _ d11 p11, f _ d12 p12,
      f _ d20 p20, f _ d21 p21, f _ d22 p22⟩
  exact hp.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hg hdiv)

end RootSquare3x3

open RootSquare3x3

private theorem exists_nat_root_of_isPosSquare {n : ℤ} (h : IsPosSquare n) :
    ∃ m : ℕ, 0 < m ∧ n = (m : ℤ) ^ 2 := by
  obtain ⟨r, hr, rfl⟩ := (isPosSquare_iff_exists_pos_root n).1 h
  refine ⟨r.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hr.le]

/-- Every magic square of squares comes from a positive root grid. -/
theorem exists_roots_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    ∃ R : RootSquare3x3, R.AllPos ∧ R.toSquare = S ∧ IsMagicSquareOfSquares R.toSquare := by
  have hpos := h.2.2
  obtain ⟨m00, h00, e00⟩ := exists_nat_root_of_isPosSquare (hpos S.a00 (by simp [Square3x3.toList]))
  obtain ⟨m01, h01, e01⟩ := exists_nat_root_of_isPosSquare (hpos S.a01 (by simp [Square3x3.toList]))
  obtain ⟨m02, h02, e02⟩ := exists_nat_root_of_isPosSquare (hpos S.a02 (by simp [Square3x3.toList]))
  obtain ⟨m10, h10, e10⟩ := exists_nat_root_of_isPosSquare (hpos S.a10 (by simp [Square3x3.toList]))
  obtain ⟨m11, h11, e11⟩ := exists_nat_root_of_isPosSquare (hpos S.a11 (by simp [Square3x3.toList]))
  obtain ⟨m12, h12, e12⟩ := exists_nat_root_of_isPosSquare (hpos S.a12 (by simp [Square3x3.toList]))
  obtain ⟨m20, h20, e20⟩ := exists_nat_root_of_isPosSquare (hpos S.a20 (by simp [Square3x3.toList]))
  obtain ⟨m21, h21, e21⟩ := exists_nat_root_of_isPosSquare (hpos S.a21 (by simp [Square3x3.toList]))
  obtain ⟨m22, h22, e22⟩ := exists_nat_root_of_isPosSquare (hpos S.a22 (by simp [Square3x3.toList]))
  have hS : (⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩ : RootSquare3x3).toSquare = S := by
    cases S
    simp only [toSquare] at *
    subst e00 e01 e02 e10 e11 e12 e20 e21 e22
    rfl
  exact ⟨⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩,
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩, hS, hS ▸ h⟩

/-- Explicit primitive reduction: from a magic square of squares `S`, produce its root grid
`R₀`, a primitive root grid `R`, and the scale `g` with `R₀ = g • R` (entry-wise), so that
in particular the center root satisfies `c = g * c'` with `c' ≤ c`. -/
theorem exists_primitive_of_magic_explicit (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    ∃ R₀ R : RootSquare3x3, ∃ g : ℕ,
      R₀.AllPos ∧ R₀.toSquare = S ∧
      R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      0 < g ∧ g = gcd9 R₀ ∧ R = R₀.divBy g ∧ DvdAll g R₀ ∧
      g ∣ R₀.r11 ∧ R₀.r11 = g * R.r11 ∧ R.r11 ≤ R₀.r11 ∧
      S = R.toSquare.scale ((g : ℤ) ^ 2) ∧
      (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 := by
  obtain ⟨R₀, hpos, hS, hmagic⟩ := exists_roots_of_magic S h
  have hg := gcd9_pos R₀ hpos
  have hd := gcd9_dvdAll R₀
  have hscale := toSquare_eq_scale_divBy hd
  refine ⟨R₀, R₀.divBy (gcd9 R₀), gcd9 R₀, hpos, hS, allPos_divBy hg hd hpos,
    isPrimitive_divBy_gcd9 hpos, isMagicSquareOfSquares_divBy hg hd hpos hmagic,
    hg, rfl, rfl, hd, hd.2.2.2.2.1, (Nat.mul_div_cancel' hd.2.2.2.2.1).symm,
    Nat.div_le_self _ _, hS ▸ hscale, ?_⟩
  rw [← hS, hscale]
  rfl

/-- Primitive reduction with the center relation `g ^ 2 * c'^2 = c^2`. -/
theorem exists_primitive_divisor_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    ∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      ∃ g : ℕ, 0 < g ∧ (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagic, hg, _, _, _, _, _, _, _, hc⟩ :=
    exists_primitive_of_magic_explicit S h
  exact ⟨R, hpos, hprim, hmagic, g, hg, hc⟩

/-- Root-grid form: existence of a magic square of squares implies a primitive one. -/
theorem exists_primitive_of_exists (h : ∃ S : Square3x3, IsMagicSquareOfSquares S) :
    ∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨R, hpos, hprim, hmagic, _⟩ := exists_primitive_divisor_of_magic S hS
  exact ⟨R, hpos, hprim, hmagic⟩

/-- `Square3x3` form: existence of a magic square of squares implies one whose roots are
primitive. -/
theorem exists_primitive_square_of_exists (h : ∃ S : Square3x3, IsMagicSquareOfSquares S) :
    ∃ T : Square3x3, IsMagicSquareOfSquares T ∧
      ∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ R.toSquare = T := by
  obtain ⟨R, hpos, hprim, hmagic⟩ := exists_primitive_of_exists h
  exact ⟨R.toSquare, hmagic, R, hpos, hprim, rfl⟩
