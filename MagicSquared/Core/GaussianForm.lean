import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Gaussian Integer Formulation of 3×3 Magic Squares of Squares

A Pythagorean pair `p² + q² = c²` with `0 < p < q` corresponds to the first-octant Gaussian
integer `z = q + p i` (`z = ⟨q, p⟩ : GaussianInt`) of norm `z.norm = q² + p² = c²`. Squaring `z`
encodes the classical parametrization of Pythagorean triples and 3-term arithmetic progressions
of squares:
- `(z ^ 2).re = q ^ 2 - p ^ 2`,
- `(z ^ 2).im = 2 * p * q` (the common difference of the 3-AP `(q - p)², c², (q + p)²`),
- `(z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = z.norm ^ 2`,
- `(q - p) ^ 2 = z.norm - (z ^ 2).im` and `(q + p) ^ 2 = z.norm + (z ^ 2).im`.

Consequently, the existence of a `3×3` magic square of distinct positive squares with center `c²`
(`0 < c`) is equivalent to the existence of four Gaussian integers `z₁, z₂, z₃, z₄` satisfying
`0 < zₖ.im < zₖ.re`, `zₖ.norm = c²`, pairwise distinct imaginary parts `(zₖ ^ 2).im`,
`(z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im`, and `(z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im`.
-/

namespace MagicSquared.Core.GaussianForm

/-! ## Algebraic identities on `GaussianInt` -/

/-- The real part of the square of a Gaussian integer `z` is `z.re ^ 2 - z.im ^ 2`. -/
theorem gaussian_sq_re (z : GaussianInt) :
    (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  rw [sq, Zsqrtd.mul_re]
  ring

/-- For `z = ⟨q, p⟩ : GaussianInt`, `(z ^ 2).re = q ^ 2 - p ^ 2`. -/
theorem gaussian_sq_re_mk (q p : ℤ) :
    ((⟨q, p⟩ : GaussianInt) ^ 2).re = q ^ 2 - p ^ 2 :=
  gaussian_sq_re ⟨q, p⟩

/-- The imaginary part of the square of a Gaussian integer `z` is `2 * z.im * z.re`. -/
theorem gaussian_sq_im (z : GaussianInt) :
    (z ^ 2).im = 2 * z.im * z.re := by
  rw [sq, Zsqrtd.mul_im]
  ring

/-- For `z = ⟨q, p⟩ : GaussianInt`, `(z ^ 2).im = 2 * p * q`. -/
theorem gaussian_sq_im_mk (q p : ℤ) :
    ((⟨q, p⟩ : GaussianInt) ^ 2).im = 2 * p * q :=
  gaussian_sq_im ⟨q, p⟩

/-- The norm of a Gaussian integer `z` is `z.re ^ 2 + z.im ^ 2`. -/
theorem gaussian_norm_eq (z : GaussianInt) :
    z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

/-- For `z = ⟨q, p⟩ : GaussianInt`, `z.norm = q ^ 2 + p ^ 2`. -/
theorem gaussian_norm_mk (q p : ℤ) :
    (⟨q, p⟩ : GaussianInt).norm = q ^ 2 + p ^ 2 :=
  gaussian_norm_eq ⟨q, p⟩

/-- Brahmagupta identity on `z ^ 2`: `(z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = z.norm ^ 2`. -/
theorem gaussian_sq_re_sq_add_im_sq (z : GaussianInt) :
    (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = z.norm ^ 2 := by
  rw [gaussian_sq_re, gaussian_sq_im, gaussian_norm_eq]
  ring

/-- For `z = ⟨q, p⟩ : GaussianInt`, `(z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = z.norm ^ 2`. -/
theorem gaussian_sq_re_sq_add_im_sq_mk (q p : ℤ) :
    ((⟨q, p⟩ : GaussianInt) ^ 2).re ^ 2 + ((⟨q, p⟩ : GaussianInt) ^ 2).im ^ 2 =
      (⟨q, p⟩ : GaussianInt).norm ^ 2 :=
  gaussian_sq_re_sq_add_im_sq ⟨q, p⟩

/-- Lower 3-AP square identity: `(z.re - z.im) ^ 2 = z.norm - (z ^ 2).im`. -/
theorem sub_sq_eq_norm_sub_sq_im (z : GaussianInt) :
    (z.re - z.im) ^ 2 = z.norm - (z ^ 2).im := by
  rw [gaussian_norm_eq, gaussian_sq_im]
  ring

/-- For `z = ⟨q, p⟩ : GaussianInt`, `(q - p) ^ 2 = z.norm - (z ^ 2).im`. -/
theorem sub_sq_eq_norm_sub_sq_im_mk (q p : ℤ) :
    (q - p) ^ 2 = (⟨q, p⟩ : GaussianInt).norm - ((⟨q, p⟩ : GaussianInt) ^ 2).im :=
  sub_sq_eq_norm_sub_sq_im ⟨q, p⟩

/-- Upper 3-AP square identity: `(z.re + z.im) ^ 2 = z.norm + (z ^ 2).im`. -/
theorem add_sq_eq_norm_add_sq_im (z : GaussianInt) :
    (z.re + z.im) ^ 2 = z.norm + (z ^ 2).im := by
  rw [gaussian_norm_eq, gaussian_sq_im]
  ring

/-- For `z = ⟨q, p⟩ : GaussianInt`, `(q + p) ^ 2 = z.norm + (z ^ 2).im`. -/
theorem add_sq_eq_norm_add_sq_im_mk (q p : ℤ) :
    (q + p) ^ 2 = (⟨q, p⟩ : GaussianInt).norm + ((⟨q, p⟩ : GaussianInt) ^ 2).im :=
  add_sq_eq_norm_add_sq_im ⟨q, p⟩

/-! ## Positivity and 3-AP square helpers for first-octant Gaussian integers -/

/-- A first-octant Gaussian integer (`0 < z.im < z.re`) has strictly positive `(z ^ 2).im`. -/
theorem sq_im_pos_of_first_octant {z : GaussianInt} (him : 0 < z.im) (hlt : z.im < z.re) :
    0 < (z ^ 2).im := by
  rw [gaussian_sq_im]
  have hre : 0 < z.re := lt_trans him hlt
  exact mul_pos (mul_pos (by norm_num) him) hre

/-- When `z.im < z.re`, `z.norm - (z ^ 2).im` is a positive integer square. -/
theorem isPosSquare_norm_sub_sq_im {z : GaussianInt} (hlt : z.im < z.re) :
    IsPosSquare (z.norm - (z ^ 2).im) := by
  rw [isPosSquare_iff_exists_pos_root]
  exact ⟨z.re - z.im, by linarith, (sub_sq_eq_norm_sub_sq_im z).symm⟩

/-- When `0 < z.im < z.re`, `z.norm + (z ^ 2).im` is a positive integer square. -/
theorem isPosSquare_norm_add_sq_im {z : GaussianInt} (him : 0 < z.im) (hlt : z.im < z.re) :
    IsPosSquare (z.norm + (z ^ 2).im) := by
  rw [isPosSquare_iff_exists_pos_root]
  exact ⟨z.re + z.im, by linarith, (add_sq_eq_norm_add_sq_im z).symm⟩

/-- First-octant Gaussian integers are determined by their norm and `(z ^ 2).im`, so distinct
`(z ^ 2).im` values immediately imply distinct Gaussian integers. -/
theorem ne_of_sq_im_ne {z w : GaussianInt} (h : (z ^ 2).im ≠ (w ^ 2).im) : z ≠ w := by
  rintro rfl
  exact h rfl

/-! ## Equivalence between Magic Squares of Squares and Four Gaussian Integers -/

/-- **Magic square to four Gaussian integers.**
Any `3×3` magic square of distinct positive squares `S` with center `S.a11 = c²` (`0 < c`) yields
four first-octant Gaussian integers `z₁, z₂, z₃, z₄` (`0 < zₖ.im < zₖ.re`) of norm `c²` whose
squared imaginary parts `(zₖ ^ 2).im` are pairwise distinct and satisfy
`(z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im` and `(z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im`. -/
theorem magic_to_four_gaussian_ints (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ z₁ z₂ z₃ z₄ : GaussianInt,
      (0 < z₁.im ∧ z₁.im < z₁.re ∧ z₁.norm = (c : ℤ) ^ 2) ∧
      (0 < z₂.im ∧ z₂.im < z₂.re ∧ z₂.norm = (c : ℤ) ^ 2) ∧
      (0 < z₃.im ∧ z₃.im < z₃.re ∧ z₃.norm = (c : ℤ) ^ 2) ∧
      (0 < z₄.im ∧ z₄.im < z₄.re ∧ z₄.norm = (c : ℤ) ^ 2) ∧
      ((z₁ ^ 2).im ≠ (z₂ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₄ ^ 2).im ∧
        (z₂ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₂ ^ 2).im ≠ (z₄ ^ 2).im ∧ (z₃ ^ 2).im ≠ (z₄ ^ 2).im) ∧
      (z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im ∧
      (z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im := by
  obtain ⟨C, u, v, hv, hvu, hu2v, hL, hCa11⟩ := exists_normalized_lucas_of_magic S hS
  have hC : C = (c : ℤ) ^ 2 := by
    have : (lucasSquare C u v).a11 = C := rfl
    linarith
  have hpos : AllPositiveSquares (lucasSquare C u v) := hL.2.2
  have P00 : IsPosSquare (C - u) := hpos (C - u) (by simp [Square3x3.toList, lucasSquare])
  have P22 : IsPosSquare (C + u) := hpos (C + u) (by simp [Square3x3.toList, lucasSquare])
  have P02 : IsPosSquare (C - v) := hpos (C - v) (by simp [Square3x3.toList, lucasSquare])
  have P20 : IsPosSquare (C + v) := hpos (C + v) (by simp [Square3x3.toList, lucasSquare])
  have P21 : IsPosSquare (C - u - v) := hpos (C - u - v) (by simp [Square3x3.toList, lucasSquare])
  have P01 : IsPosSquare (C + u + v) := hpos (C + u + v) (by simp [Square3x3.toList, lucasSquare])
  have P12 : IsPosSquare (C - u + v) := hpos (C - u + v) (by simp [Square3x3.toList, lucasSquare])
  have P10 : IsPosSquare (C + u - v) := hpos (C + u - v) (by simp [Square3x3.toList, lucasSquare])
  obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s⟩ :=
    pythagorean_of_pair_lt c hc (C - u) (C + u) (by linarith) P00 P22 (by linarith)
  obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s⟩ :=
    pythagorean_of_pair_lt c hc (C - v) (C + v) (by linarith) P02 P20 (by linarith)
  obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s⟩ :=
    pythagorean_of_pair_lt c hc (C - u - v) (C + u + v) (by linarith) P21 P01 (by linarith)
  obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s⟩ :=
    pythagorean_of_pair_lt c hc (C - u + v) (C + u - v) (by linarith) P12 P10 (by linarith)
  let z₁ : GaussianInt := ⟨(q₁ : ℤ), (p₁ : ℤ)⟩
  let z₂ : GaussianInt := ⟨(q₂ : ℤ), (p₂ : ℤ)⟩
  let z₃ : GaussianInt := ⟨(q₃ : ℤ), (p₃ : ℤ)⟩
  let z₄ : GaussianInt := ⟨(q₄ : ℤ), (p₄ : ℤ)⟩
  have hz1_im : (z₁ ^ 2).im = u := by
    rw [gaussian_sq_im_mk]
    linarith
  have hz2_im : (z₂ ^ 2).im = v := by
    rw [gaussian_sq_im_mk]
    linarith
  have hz3_im : (z₃ ^ 2).im = u + v := by
    rw [gaussian_sq_im_mk]
    linarith
  have hz4_im : (z₄ ^ 2).im = u - v := by
    rw [gaussian_sq_im_mk]
    linarith
  have hnorm_of_pyth : ∀ {p q : ℕ}, p ^ 2 + q ^ 2 = c ^ 2 →
      (⟨(q : ℤ), (p : ℤ)⟩ : GaussianInt).norm = (c : ℤ) ^ 2 := by
    intro p q hpq
    rw [gaussian_norm_mk]
    have hcast : ((p ^ 2 + q ^ 2 : ℕ) : ℤ) = ((c ^ 2 : ℕ) : ℤ) := congrArg Nat.cast hpq
    push_cast at hcast
    linarith
  refine ⟨z₁, z₂, z₃, z₄,
    ⟨by dsimp [z₁]; omega, by dsimp [z₁]; omega, hnorm_of_pyth h1c⟩,
    ⟨by dsimp [z₂]; omega, by dsimp [z₂]; omega, hnorm_of_pyth h2c⟩,
    ⟨by dsimp [z₃]; omega, by dsimp [z₃]; omega, hnorm_of_pyth h3c⟩,
    ⟨by dsimp [z₄]; omega, by dsimp [z₄]; omega, hnorm_of_pyth h4c⟩,
    ?_, ?_, ?_⟩
  · rw [hz1_im, hz2_im, hz3_im, hz4_im]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · linarith
  · linarith

/-- Explicit Lucas square construction from four first-octant Gaussian integers of norm `c²`
satisfying the step sum/difference relations. -/
theorem lucasSquare_of_four_gaussian_ints (c : ℕ) (hc : 0 < c)
    (z₁ z₂ z₃ z₄ : GaussianInt)
    (h1 : 0 < z₁.im ∧ z₁.im < z₁.re ∧ z₁.norm = (c : ℤ) ^ 2)
    (h2 : 0 < z₂.im ∧ z₂.im < z₂.re ∧ z₂.norm = (c : ℤ) ^ 2)
    (h3 : 0 < z₃.im ∧ z₃.im < z₃.re ∧ z₃.norm = (c : ℤ) ^ 2)
    (h4 : 0 < z₄.im ∧ z₄.im < z₄.re ∧ z₄.norm = (c : ℤ) ^ 2)
    (hdist : (z₁ ^ 2).im ≠ (z₂ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₄ ^ 2).im ∧
      (z₂ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₂ ^ 2).im ≠ (z₄ ^ 2).im ∧ (z₃ ^ 2).im ≠ (z₄ ^ 2).im)
    (hsum : (z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im)
    (hdiff : (z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im) :
    IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) (z₁ ^ 2).im (z₂ ^ 2).im) ∧
      (lucasSquare ((c : ℤ) ^ 2) (z₁ ^ 2).im (z₂ ^ 2).im).a11 = (c : ℤ) ^ 2 := by
  set C : ℤ := (c : ℤ) ^ 2
  set u : ℤ := (z₁ ^ 2).im
  set v : ℤ := (z₂ ^ 2).im
  have hv_pos : 0 < v := sq_im_pos_of_first_octant h2.1 h2.2.1
  have hdiff_pos : 0 < u - v := by
    rw [← hdiff]
    exact sq_im_pos_of_first_octant h4.1 h4.2.1
  have hvu : v < u := by linarith
  have hu2v : u ≠ 2 * v := by
    have h24 : v ≠ (z₄ ^ 2).im := hdist.2.2.2.2.1
    rw [hdiff] at h24
    omega
  have hAllDist : AllDistinct (lucasSquare C u v) := by
    rw [distinct_lucas_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hC_posSq : IsPosSquare C := by
    rw [isPosSquare_iff_exists_pos_root]
    exact ⟨(c : ℤ), by exact_mod_cast hc, rfl⟩
  have hAllPos : AllPositiveSquares (lucasSquare C u v) := by
    intro x hx
    simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq : C - u = z₁.norm - (z₁ ^ 2).im := by linarith [h1.2.2]
      rw [heq]
      exact isPosSquare_norm_sub_sq_im h1.2.1
    · have heq : C + u + v = z₃.norm + (z₃ ^ 2).im := by linarith [h3.2.2, hsum]
      rw [heq]
      exact isPosSquare_norm_add_sq_im h3.1 h3.2.1
    · have heq : C - v = z₂.norm - (z₂ ^ 2).im := by linarith [h2.2.2]
      rw [heq]
      exact isPosSquare_norm_sub_sq_im h2.2.1
    · have heq : C + u - v = z₄.norm + (z₄ ^ 2).im := by linarith [h4.2.2, hdiff]
      rw [heq]
      exact isPosSquare_norm_add_sq_im h4.1 h4.2.1
    · exact hC_posSq
    · have heq : C - u + v = z₄.norm - (z₄ ^ 2).im := by linarith [h4.2.2, hdiff]
      rw [heq]
      exact isPosSquare_norm_sub_sq_im h4.2.1
    · have heq : C + v = z₂.norm + (z₂ ^ 2).im := by linarith [h2.2.2]
      rw [heq]
      exact isPosSquare_norm_add_sq_im h2.1 h2.2.1
    · have heq : C - u - v = z₃.norm - (z₃ ^ 2).im := by linarith [h3.2.2, hsum]
      rw [heq]
      exact isPosSquare_norm_sub_sq_im h3.2.1
    · have heq : C + u = z₁.norm + (z₁ ^ 2).im := by linarith [h1.2.2]
      rw [heq]
      exact isPosSquare_norm_add_sq_im h1.1 h1.2.1
  exact ⟨⟨⟨3 * C, lucasSquare_isMagicSum C u v⟩, hAllDist, hAllPos⟩, rfl⟩

/-- **Four Gaussian integers to magic square.**
Four first-octant Gaussian integers `z₁, z₂, z₃, z₄` (`0 < zₖ.im < zₖ.re`) of norm `c²` (`0 < c`)
with pairwise distinct `(zₖ ^ 2).im`, `(z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im`, and
`(z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im` yield a `3×3` magic square of distinct positive squares
with center `c²`. -/
theorem four_gaussian_ints_to_magic (c : ℕ) (hc : 0 < c)
    (z₁ z₂ z₃ z₄ : GaussianInt)
    (h1 : 0 < z₁.im ∧ z₁.im < z₁.re ∧ z₁.norm = (c : ℤ) ^ 2)
    (h2 : 0 < z₂.im ∧ z₂.im < z₂.re ∧ z₂.norm = (c : ℤ) ^ 2)
    (h3 : 0 < z₃.im ∧ z₃.im < z₃.re ∧ z₃.norm = (c : ℤ) ^ 2)
    (h4 : 0 < z₄.im ∧ z₄.im < z₄.re ∧ z₄.norm = (c : ℤ) ^ 2)
    (hdist : (z₁ ^ 2).im ≠ (z₂ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₄ ^ 2).im ∧
      (z₂ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₂ ^ 2).im ≠ (z₄ ^ 2).im ∧ (z₃ ^ 2).im ≠ (z₄ ^ 2).im)
    (hsum : (z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im)
    (hdiff : (z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im) :
    ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (c : ℤ) ^ 2 :=
  ⟨lucasSquare ((c : ℤ) ^ 2) (z₁ ^ 2).im (z₂ ^ 2).im,
    lucasSquare_of_four_gaussian_ints c hc z₁ z₂ z₃ z₄ h1 h2 h3 h4 hdist hsum hdiff⟩

/-- **Gaussian integer characterization of magic squares of squares.**
For `0 < c`, a `3×3` magic square of distinct positive squares with center `c²` exists if and only
if there exist four Gaussian integers `z₁, z₂, z₃, z₄` with `0 < zₖ.im < zₖ.re`, `zₖ.norm = c²`,
pairwise distinct `(zₖ ^ 2).im`, `(z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im`, and
`(z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im`. -/
theorem exists_magic_iff_four_gaussian_ints (c : ℕ) (hc : 0 < c) :
    (∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (c : ℤ) ^ 2) ↔
      ∃ z₁ z₂ z₃ z₄ : GaussianInt,
        (0 < z₁.im ∧ z₁.im < z₁.re ∧ z₁.norm = (c : ℤ) ^ 2) ∧
        (0 < z₂.im ∧ z₂.im < z₂.re ∧ z₂.norm = (c : ℤ) ^ 2) ∧
        (0 < z₃.im ∧ z₃.im < z₃.re ∧ z₃.norm = (c : ℤ) ^ 2) ∧
        (0 < z₄.im ∧ z₄.im < z₄.re ∧ z₄.norm = (c : ℤ) ^ 2) ∧
        ((z₁ ^ 2).im ≠ (z₂ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₁ ^ 2).im ≠ (z₄ ^ 2).im ∧
          (z₂ ^ 2).im ≠ (z₃ ^ 2).im ∧ (z₂ ^ 2).im ≠ (z₄ ^ 2).im ∧ (z₃ ^ 2).im ≠ (z₄ ^ 2).im) ∧
        (z₃ ^ 2).im = (z₁ ^ 2).im + (z₂ ^ 2).im ∧
        (z₄ ^ 2).im = (z₁ ^ 2).im - (z₂ ^ 2).im := by
  constructor
  · rintro ⟨S, hS, hcen⟩
    exact magic_to_four_gaussian_ints S hS c hc hcen
  · rintro ⟨z₁, z₂, z₃, z₄, h1, h2, h3, h4, hdist, hsum, hdiff⟩
    exact four_gaussian_ints_to_magic c hc z₁ z₂ z₃ z₄ h1 h2 h3 h4 hdist hsum hdiff

end MagicSquared.Core.GaussianForm
