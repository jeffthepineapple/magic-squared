import MagicSquared.Core.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Three-term arithmetic progressions of squares and Pythagorean triangles

A 3-term arithmetic progression of squares `x², c², z²` (with `x < z`) is the same thing as a
Pythagorean pair `p² + q² = c²` with `0 < p < q`, via `p = (z - x)/2`, `q = (z + x)/2`, and the
common difference of the progression is `2 p q` (four times the area of the triangle).

In a `3×3` magic square of squares with center `c²`, the four lines through the center are
four such progressions; their (absolute) steps have the shape `u, v, u + v, |u - v|`, which gives
four distinct Pythagorean triangles with hypotenuse `c` whose areas satisfy the sum/difference
relations of `four_pythagorean_triangles_of_magic`.
-/

/-! ## 3-APs of squares ↔ Pythagorean legs -/

/-- A 3-AP of squares `x², c², z²` with `0 < x < z` decomposes as a Pythagorean pair
`p = (z - x)/2`, `q = (z + x)/2` with common difference `2 p q`. -/
theorem pythagorean_legs_of_three_ap_squares (x c z : ℕ) (hx : 0 < x) (hxz : x < z)
    (_hc : 0 < c) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) :
    2 ∣ (z - x) ∧ 2 ∣ (z + x) ∧
    0 < (z - x) / 2 ∧ (z - x) / 2 < (z + x) / 2 ∧
    ((z - x) / 2) ^ 2 + ((z + x) / 2) ^ 2 = c ^ 2 ∧
    z ^ 2 - c ^ 2 = 2 * ((z - x) / 2) * ((z + x) / 2) ∧
    c ^ 2 - x ^ 2 = 2 * ((z - x) / 2) * ((z + x) / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, z = x + d := ⟨z - x, by omega⟩
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have e1 : (x + (m + m) - x) / 2 = m := by omega
    have e2 : (x + (m + m) + x) / 2 = x + m := by omega
    rw [e1, e2]
    have key : m ^ 2 + (x + m) ^ 2 = c ^ 2 := by
      have : x ^ 2 + (x + (m + m)) ^ 2 = 2 * (m ^ 2 + (x + m) ^ 2) := by ring
      omega
    have hz : (x + (m + m)) ^ 2 = m ^ 2 + (x + m) ^ 2 + 2 * m * (x + m) := by ring
    have hx' : x ^ 2 + 2 * m * (x + m) = m ^ 2 + (x + m) ^ 2 := by ring
    refine ⟨⟨m, by omega⟩, ⟨x + m, by omega⟩, by omega, by omega, key, ?_, ?_⟩
    · rw [hz, key]; omega
    · rw [← key, ← hx']; omega
  · exfalso
    have : x ^ 2 + (x + (2 * m + 1)) ^ 2
        = 2 * (x ^ 2 + x * (2 * m + 1) + 2 * m ^ 2 + 2 * m) + 1 := by ring
    omega

/-- Converse: a Pythagorean pair `p² + q² = c²` with `0 < p < q` yields the 3-AP of squares
`(q - p)², c², (q + p)²` with common difference `2 p q`. -/
theorem three_ap_squares_of_pythagorean_legs (p q c : ℕ) (hp : 0 < p) (hpq : p < q)
    (h : p ^ 2 + q ^ 2 = c ^ 2) :
    0 < q - p ∧ q - p < q + p ∧
    (q - p) ^ 2 + (q + p) ^ 2 = 2 * c ^ 2 ∧
    (q + p) ^ 2 - c ^ 2 = 2 * p * q ∧
    c ^ 2 - (q - p) ^ 2 = 2 * p * q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = p + r := ⟨q - p, by omega⟩
  have e1 : p + r - p = r := by omega
  rw [e1]
  have a1 : r ^ 2 + (p + r + p) ^ 2 = 2 * (p ^ 2 + (p + r) ^ 2) := by ring
  have a2 : (p + r + p) ^ 2 = p ^ 2 + (p + r) ^ 2 + 2 * p * (p + r) := by ring
  have a3 : r ^ 2 + 2 * p * (p + r) = p ^ 2 + (p + r) ^ 2 := by ring
  refine ⟨by omega, by omega, by rw [a1, h], ?_, ?_⟩
  · rw [a2, h]; omega
  · rw [← h, ← a3]; omega

private theorem nat_eq_of_sq_eq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.pow_lt_pow_left hab two_ne_zero).ne
  · exact hab
  · exact absurd h (Nat.pow_lt_pow_left hab two_ne_zero).ne'

/-- The Pythagorean pair is determined by the hypotenuse `c` and the step `2 p q`. -/
theorem pythagorean_legs_unique_of_prod {p₁ q₁ p₂ q₂ c : ℕ}
    (h₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (h₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (_hp₁ : 0 < p₁) (hpq₁ : p₁ < q₁) (_hp₂ : 0 < p₂) (hpq₂ : p₂ < q₂)
    (hprod : 2 * p₁ * q₁ = 2 * p₂ * q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨r₁, rfl⟩ : ∃ r, q₁ = p₁ + r := ⟨q₁ - p₁, by omega⟩
  obtain ⟨r₂, rfl⟩ : ∃ r, q₂ = p₂ + r := ⟨q₂ - p₂, by omega⟩
  have e1 : (2 * p₁ + r₁) ^ 2 = (2 * p₂ + r₂) ^ 2 := by
    have a : (2 * p₁ + r₁) ^ 2 = p₁ ^ 2 + (p₁ + r₁) ^ 2 + 2 * p₁ * (p₁ + r₁) := by ring
    have b : (2 * p₂ + r₂) ^ 2 = p₂ ^ 2 + (p₂ + r₂) ^ 2 + 2 * p₂ * (p₂ + r₂) := by ring
    rw [a, b, h₁, h₂, hprod]
  have e2 : r₁ ^ 2 = r₂ ^ 2 := by
    have a : r₁ ^ 2 + 2 * p₁ * (p₁ + r₁) = p₁ ^ 2 + (p₁ + r₁) ^ 2 := by ring
    have b : r₂ ^ 2 + 2 * p₂ * (p₂ + r₂) = p₂ ^ 2 + (p₂ + r₂) ^ 2 := by ring
    omega
  have f1 := nat_eq_of_sq_eq e1
  have f2 := nat_eq_of_sq_eq e2
  omega

/-! ## From a pair of entries symmetric about the center to a Pythagorean pair -/

/-- Two positive squares `u < v` with `u + v = 2 c²` give a Pythagorean pair with step
`v - c²`. -/
theorem pythagorean_of_pair_lt (c : ℕ) (hc : 0 < c) (u v : ℤ) (huv : u + v = 2 * (c : ℤ) ^ 2)
    (hu : IsPosSquare u) (hv : IsPosSquare v) (hlt : u < v) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = c ^ 2 ∧
      2 * (p : ℤ) * (q : ℤ) = v - (c : ℤ) ^ 2 := by
  obtain ⟨hu0, x, hx⟩ := hu
  obtain ⟨_hv0, z, hz⟩ := hv
  have hX : ((x.natAbs : ℕ) : ℤ) ^ 2 = u := by rw [hx]; exact Int.natAbs_sq x
  have hZ : ((z.natAbs : ℕ) : ℤ) ^ 2 = v := by rw [hz]; exact Int.natAbs_sq z
  generalize x.natAbs = X at hX
  generalize z.natAbs = Z at hZ
  have hsum : X ^ 2 + Z ^ 2 = 2 * c ^ 2 := by
    have : ((X ^ 2 + Z ^ 2 : ℕ) : ℤ) = ((2 * c ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hXZ : X < Z := by
    by_contra hcon
    push_neg at hcon
    have h1 := Nat.pow_le_pow_left hcon 2
    have h2 : ((Z ^ 2 : ℕ) : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hX0 : 0 < X := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    norm_num at hX
    linarith
  obtain ⟨-, -, hp0, hpq, hpy, hz2, -⟩ :=
    pythagorean_legs_of_three_ap_squares X c Z hX0 hXZ hc hsum
  generalize (Z - X) / 2 = p at hp0 hpq hpy hz2
  generalize (Z + X) / 2 = q at hp0 hpq hpy hz2
  refine ⟨p, q, hp0, hpq, hpy, ?_⟩
  have hlt2 : X ^ 2 < Z ^ 2 := Nat.pow_lt_pow_left hXZ two_ne_zero
  have hZeq : Z ^ 2 = c ^ 2 + 2 * p * q := by omega
  have := congrArg (Nat.cast : ℕ → ℤ) hZeq
  push_cast at this
  linarith

/-- Two distinct positive squares `u ≠ v` with `u + v = 2 c²` give a Pythagorean pair with step
`|u - c²|`. -/
theorem pythagorean_of_pair (c : ℕ) (hc : 0 < c) (u v : ℤ) (huv : u + v = 2 * (c : ℤ) ^ 2)
    (hu : IsPosSquare u) (hv : IsPosSquare v) (hne : u ≠ v) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = c ^ 2 ∧
      2 * (p : ℤ) * (q : ℤ) = |u - (c : ℤ) ^ 2| := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨p, q, h1, h2, h3, h4⟩ := pythagorean_of_pair_lt c hc u v huv hu hv hlt
    refine ⟨p, q, h1, h2, h3, ?_⟩
    rw [abs_of_neg (by linarith)]
    linarith
  · obtain ⟨p, q, h1, h2, h3, h4⟩ :=
      pythagorean_of_pair_lt c hc v u (by linarith) hv hu hlt
    refine ⟨p, q, h1, h2, h3, ?_⟩
    rw [abs_of_pos (by linarith)]
    exact h4

/-! ## The four Pythagorean triangles of a magic square of squares -/

private theorem abs_combo (α β : ℤ) :
    (|α + β| = |α| + |β| ∧ (|α - β| + |β| = |α| ∨ |α - β| + |α| = |β|)) ∨
    (|α - β| = |α| + |β| ∧ (|α + β| + |β| = |α| ∨ |α + β| + |α| = |β|)) := by
  rcases abs_cases α with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases β with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases abs_cases (α + β) with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
  rcases abs_cases (α - β) with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
  first
  | (exfalso; linarith)
  | (left; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (left; exact ⟨by linarith, Or.inr (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inr (by linarith)⟩)

private theorem abs_ne_abs_of {s t : ℤ} (h1 : s ≠ t) (h2 : s ≠ -t) : |s| ≠ |t| := by
  rw [Ne, abs_eq_abs]
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- Combinatorial core: four Pythagorean pairs whose steps are `|α|, |β|, |α + β|, |α - β|`,
pairwise distinct, satisfy the conclusion of `four_pythagorean_triangles_of_magic`. -/
private theorem four_of_steps (c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ) (α β : ℤ)
    (h1p : 0 < p₁) (h1q : p₁ < q₁) (h1c : p₁ ^ 2 + q₁ ^ 2 = c ^ 2)
    (h2p : 0 < p₂) (h2q : p₂ < q₂) (h2c : p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (h3p : 0 < p₃) (h3q : p₃ < q₃) (h3c : p₃ ^ 2 + q₃ ^ 2 = c ^ 2)
    (h4p : 0 < p₄) (h4q : p₄ < q₄) (h4c : p₄ ^ 2 + q₄ ^ 2 = c ^ 2)
    (h1s : 2 * (p₁ : ℤ) * q₁ = |α|) (h2s : 2 * (p₂ : ℤ) * q₂ = |β|)
    (h3s : 2 * (p₃ : ℤ) * q₃ = |α + β|) (h4s : 2 * (p₄ : ℤ) * q₄ = |α - β|)
    (d12 : |α| ≠ |β|) (d13 : |α| ≠ |α + β|) (d14 : |α| ≠ |α - β|)
    (d23 : |β| ≠ |α + β|) (d24 : |β| ≠ |α - β|) (d34 : |α + β| ≠ |α - β|) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      ((p₁, q₁) ≠ (p₂, q₂) ∧ (p₁, q₁) ≠ (p₃, q₃) ∧ (p₁, q₁) ≠ (p₄, q₄) ∧
        (p₂, q₂) ≠ (p₃, q₃) ∧ (p₂, q₂) ≠ (p₄, q₄) ∧ (p₃, q₃) ≠ (p₄, q₄)) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) := by
  -- transfer to the products (as integers)
  have ne_of_abs : ∀ {a b c d : ℕ} {s t : ℤ}, 2 * (a : ℤ) * b = |s| → 2 * (c : ℤ) * d = |t| →
      |s| ≠ |t| → 2 * a * b ≠ 2 * c * d := by
    intro a b c d s t ha hb hst h
    apply hst
    rw [← ha, ← hb]
    exact_mod_cast h
  have pr_ne : ∀ {a b c d : ℕ}, 2 * a * b ≠ 2 * c * d → (a, b) ≠ (c, d) := by
    intro a b c d h hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact h rfl
  have m12 := ne_of_abs h1s h2s d12
  have m13 := ne_of_abs h1s h3s d13
  have m14 := ne_of_abs h1s h4s d14
  have m23 := ne_of_abs h2s h3s d23
  have m24 := ne_of_abs h2s h4s d24
  have m34 := ne_of_abs h3s h4s d34
  rcases abs_combo α β with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · have k3 : p₃ * q₃ = p₁ * q₁ + p₂ * q₂ := by
      have : ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have k4 : p₄ * q₄ + p₂ * q₂ = p₁ * q₁ ∨ p₄ * q₄ + p₁ * q₁ = p₂ * q₂ := by
      rcases hd with hd | hd
      · left
        have : ((p₄ * q₄ + p₂ * q₂ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
      · right
        have : ((p₄ * q₄ + p₁ * q₁ : ℕ) : ℤ) = ((p₂ * q₂ : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
    refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩,
      ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
      ⟨pr_ne m12, pr_ne m13, pr_ne m14, pr_ne m23, pr_ne m24, pr_ne m34⟩,
      ⟨m12, m13, m14, m23, m24, m34⟩, k3, ?_⟩
    omega
  · have k3 : p₄ * q₄ = p₁ * q₁ + p₂ * q₂ := by
      have : ((p₄ * q₄ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have k4 : p₃ * q₃ + p₂ * q₂ = p₁ * q₁ ∨ p₃ * q₃ + p₁ * q₁ = p₂ * q₂ := by
      rcases hd with hd | hd
      · left
        have : ((p₃ * q₃ + p₂ * q₂ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
      · right
        have : ((p₃ * q₃ + p₁ * q₁ : ℕ) : ℤ) = ((p₂ * q₂ : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
    refine ⟨p₁, q₁, p₂, q₂, p₄, q₄, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩,
      ⟨h4p, h4q, h4c⟩, ⟨h3p, h3q, h3c⟩,
      ⟨pr_ne m12, pr_ne m14, pr_ne m13, pr_ne m24, pr_ne m23, pr_ne m34.symm⟩,
      ⟨m12, m14, m13, m24, m23, m34.symm⟩, k3, ?_⟩
    omega


/-- **Four Pythagorean triangles.** A `3×3` magic square of squares with center `c²` yields four
pairwise distinct Pythagorean pairs `(pₖ, qₖ)` with hypotenuse `c` (one per line through the
center), whose areas `pₖ qₖ` are pairwise distinct and satisfy
`p₃ q₃ = p₁ q₁ + p₂ q₂` and `p₄ q₄ = |p₁ q₁ - p₂ q₂|`. -/
theorem four_pythagorean_triangles_of_magic (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      ((p₁, q₁) ≠ (p₂, q₂) ∧ (p₁, q₁) ≠ (p₃, q₃) ∧ (p₁, q₁) ≠ (p₄, q₄) ∧
        (p₂, q₂) ≠ (p₃, q₃) ∧ (p₂, q₂) ≠ (p₄, q₄) ∧ (p₃, q₃) ≠ (p₄, q₄)) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) := by
  obtain ⟨⟨M, hM⟩, hdist, hpos⟩ := hS
  have hM3 := magic_sum_eq_three_center S M hM
  obtain ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩ := hM
  -- positivity of squares for each entry
  have P : ∀ x ∈ S.toList, IsPosSquare x := hpos
  have P00 := P S.a00 (by simp [Square3x3.toList])
  have P01 := P S.a01 (by simp [Square3x3.toList])
  have P02 := P S.a02 (by simp [Square3x3.toList])
  have P10 := P S.a10 (by simp [Square3x3.toList])
  have P12 := P S.a12 (by simp [Square3x3.toList])
  have P20 := P S.a20 (by simp [Square3x3.toList])
  have P21 := P S.a21 (by simp [Square3x3.toList])
  have P22 := P S.a22 (by simp [Square3x3.toList])
  -- distinctness of the entries we need
  have D : S.toList.Nodup := hdist
  simp only [Square3x3.toList, List.nodup_cons, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, not_or] at D
  obtain ⟨⟨n00_01, n00_02, n00_10, n00_11, n00_12, n00_20, n00_21, n00_22⟩,
    ⟨n01_02, n01_10, n01_11, n01_12, n01_20, n01_21, n01_22⟩,
    ⟨n02_10, n02_11, n02_12, n02_20, n02_21, n02_22⟩,
    ⟨n10_11, n10_12, n10_20, n10_21, n10_22⟩,
    ⟨n11_12, n11_20, n11_21, n11_22⟩,
    ⟨n12_20, n12_21, n12_22⟩, ⟨n20_21, n20_22⟩, n21_22⟩ := D
  -- the four lines through the center
  obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s⟩ :=
    pythagorean_of_pair c hc S.a00 S.a22 (by linarith) P00 P22 n00_22
  obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s⟩ :=
    pythagorean_of_pair c hc S.a02 S.a20 (by linarith) P02 P20 n02_20
  obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s⟩ :=
    pythagorean_of_pair c hc S.a21 S.a01 (by linarith) P21 P01 (Ne.symm n01_21)
  obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s⟩ :=
    pythagorean_of_pair c hc S.a12 S.a10 (by linarith) P12 P10 (Ne.symm n10_12)
  -- express the steps in terms of `α = a00 - c²` and `β = a02 - c²`
  have e3 : S.a21 - (c : ℤ) ^ 2 = (S.a00 - (c : ℤ) ^ 2) + (S.a02 - (c : ℤ) ^ 2) := by linarith
  have e4 : S.a12 - (c : ℤ) ^ 2 = (S.a00 - (c : ℤ) ^ 2) - (S.a02 - (c : ℤ) ^ 2) := by linarith
  rw [e3] at h3s
  rw [e4] at h4s
  generalize hα : S.a00 - (c : ℤ) ^ 2 = α at h1s h3s h4s
  generalize hβ : S.a02 - (c : ℤ) ^ 2 = β at h2s h3s h4s
  -- pairwise distinct absolute steps
  have d12 : |α| ≠ |β| := abs_ne_abs_of (by intro h; apply n00_02; linarith)
    (by intro h; apply n00_20; linarith)
  have d13 : |α| ≠ |α + β| := abs_ne_abs_of (by intro h; apply n00_21; linarith)
    (by intro h; apply n00_01; linarith)
  have d14 : |α| ≠ |α - β| := abs_ne_abs_of (by intro h; apply n00_12; linarith)
    (by intro h; apply n00_10; linarith)
  have d23 : |β| ≠ |α + β| := abs_ne_abs_of (by intro h; apply n02_21; linarith)
    (by intro h; apply n01_02; linarith)
  have d24 : |β| ≠ |α - β| := abs_ne_abs_of (by intro h; apply n02_12; linarith)
    (by intro h; apply n02_10; linarith)
  have d34 : |α + β| ≠ |α - β| := abs_ne_abs_of (by intro h; apply n12_21; linarith)
    (by intro h; apply n10_21; linarith)
  exact four_of_steps c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ α β h1p h1q h1c h2p h2q h2c h3p h3q h3c
    h4p h4q h4c h1s h2s h3s h4s d12 d13 d14 d23 d24 d34
