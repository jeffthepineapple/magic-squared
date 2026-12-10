import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring

/-!
# Impossibility of Center `65² = 4225` in a `3×3` Magic Square of Squares

`c = 65 = 5 × 13` is the smallest positive integer hypotenuse admitting at least four ordered
positive Pythagorean decompositions `0 < p < q` with `p² + q² = c²`:
`(16, 63)`, `(25, 60)`, `(33, 56)`, and `(39, 52)`.

Although `65` passes the representation-count threshold (`4` Pythagorean triangles), their half-step
area products `p * q` are `1008, 1500, 1848, 2028`, and no two of these sum to a third. By
`four_pythagorean_triangles_of_magic`, any `3×3` magic square of distinct positive squares with
center `65²` would require `p₃ * q₃ = p₁ * q₁ + p₂ * q₂` among its Pythagorean triangles, so no
such magic square can have center `65²`.
-/

namespace MagicSquared.Gaussian.Center65Impossibility

/-- Floor of `√(65² - p²)` for `1 ≤ p ≤ 45`, used to certify non-squares in `46` kernel steps. -/
private def lowerRoot65 (p : ℕ) : ℕ :=
  if p ≤ 11 then 64
  else if p ≤ 16 then 63
  else if p ≤ 19 then 62
  else if p ≤ 22 then 61
  else if p ≤ 25 then 60
  else if p ≤ 27 then 59
  else if p ≤ 29 then 58
  else if p ≤ 31 then 57
  else if p ≤ 33 then 56
  else if p = 34 then 55
  else if p ≤ 36 then 54
  else if p = 37 then 53
  else if p ≤ 39 then 52
  else 91 - p

/-- Kernel-checked certificate over `p < 46`: either `p ∈ {0, 16, 25, 33, 39}` or `65² - p²` lies
strictly between consecutive squares `(lowerRoot65 p)²` and `(lowerRoot65 p + 1)²`. -/
private theorem lowerRoot65_spec :
    ∀ p : Fin 46,
      p.1 = 0 ∨ p.1 = 16 ∨ p.1 = 25 ∨ p.1 = 33 ∨ p.1 = 39 ∨
      ((lowerRoot65 p.1) ^ 2 < 65 ^ 2 - p.1 ^ 2 ∧
        65 ^ 2 - p.1 ^ 2 < (lowerRoot65 p.1 + 1) ^ 2) := by
  decide

private theorem nat_eq_of_sq_eq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.pow_lt_pow_left hab (by decide)).ne
  · exact hab
  · exact absurd h (Nat.pow_lt_pow_left hab (by decide)).ne'

private theorem not_sq_between_consecutive {q k : ℕ}
    (h1 : k ^ 2 < q ^ 2) (h2 : q ^ 2 < (k + 1) ^ 2) : False := by
  have hkq : k < q := by
    by_contra hle
    have hge : q ≤ k := by omega
    exact absurd h1 (not_lt_of_ge (Nat.pow_le_pow_left hge 2))
  have hqk : q < k + 1 := by
    by_contra hle
    have hge : k + 1 ≤ q := by omega
    exact absurd h2 (not_lt_of_ge (Nat.pow_le_pow_left hge 2))
  omega

/-- Every positive leg of `p² + q² = 65²` is strictly less than `65`. -/
theorem leg_lt_65_of_sq_sum {p q : ℕ} (hp : 0 < p) (h : p ^ 2 + q ^ 2 = 65 ^ 2) : q < 65 := by
  by_contra hge
  have hq : 65 ≤ q := by omega
  have hq2 : 65 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  have hp2 : 1 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  omega

/-- Complete classification of ordered positive Pythagorean pairs `(p, q)` with `p² + q² = 65²`. -/
theorem pythagorean_pairs_65 (p q : ℕ) :
    (0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = 65 ^ 2) ↔
      (p, q) ∈ ([(16, 63), (25, 60), (33, 56), (39, 52)] : List (ℕ × ℕ)) := by
  constructor
  · rintro ⟨hp, hpq, hsum⟩
    have hp46 : p < 46 := by
      by_contra hge
      have h46 : 46 ≤ p := by omega
      have h47 : 47 ≤ q := by omega
      have hp2 : 46 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h46 2
      have hq2 : 47 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h47 2
      omega
    rcases lowerRoot65_spec ⟨p, hp46⟩ with h0 | h16 | h25 | h33 | h39 | ⟨hlo, hhi⟩
    · simp only at h0; omega
    · simp only at h16; subst h16
      have hq : q = 63 := nat_eq_of_sq_eq (by omega : q ^ 2 = 63 ^ 2)
      subst hq; decide
    · simp only at h25; subst h25
      have hq : q = 60 := nat_eq_of_sq_eq (by omega : q ^ 2 = 60 ^ 2)
      subst hq; decide
    · simp only at h33; subst h33
      have hq : q = 56 := nat_eq_of_sq_eq (by omega : q ^ 2 = 56 ^ 2)
      subst hq; decide
    · simp only at h39; subst h39
      have hq : q = 52 := nat_eq_of_sq_eq (by omega : q ^ 2 = 52 ^ 2)
      subst hq; decide
    · simp only at hlo hhi
      have hq2 : 65 ^ 2 - p ^ 2 = q ^ 2 := by omega
      rw [hq2] at hlo hhi
      exact False.elim (not_sq_between_consecutive hlo hhi)
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Bounded-leg version `0 < p < q < 65` of `pythagorean_pairs_65`. -/
theorem pythagorean_pairs_65_lt (p q : ℕ) :
    (0 < p ∧ p < q ∧ q < 65 ∧ p ^ 2 + q ^ 2 = 65 ^ 2) ↔
      (p, q) ∈ ([(16, 63), (25, 60), (33, 56), (39, 52)] : List (ℕ × ℕ)) := by
  constructor
  · rintro ⟨hp, hpq, _, hsum⟩
    exact (pythagorean_pairs_65 p q).mp ⟨hp, hpq, hsum⟩
  · intro hmem
    obtain ⟨hp, hpq, hsum⟩ := (pythagorean_pairs_65 p q).mpr hmem
    exact ⟨hp, hpq, leg_lt_65_of_sq_sum hp hsum, hsum⟩

/-- Every ordered positive Pythagorean pair `(p, q)` with `p² + q² = 65²` has product
`p * q ∈ [1008, 1500, 1848, 2028]`. -/
theorem pythagorean_area_mem_65 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = 65 ^ 2) :
    p * q ∈ ([1008, 1500, 1848, 2028] : List ℕ) := by
  have hmem := (pythagorean_pairs_65 p q).mp ⟨hp, hpq, hsum⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Kernel-checked sum-free obstruction: no two elements of `[1008, 1500, 1848, 2028]` sum to an
element of `[1008, 1500, 1848, 2028]`. -/
theorem no_two_areas_sum_to_third_65 :
    ∀ a ∈ ([1008, 1500, 1848, 2028] : List ℕ),
      ∀ b ∈ ([1008, 1500, 1848, 2028] : List ℕ),
        a + b ∉ ([1008, 1500, 1848, 2028] : List ℕ) := by
  decide

/-- **Impossibility of center `65²`.** No `3×3` magic square of distinct positive squares has center
entry `65² = 4225`. -/
theorem no_magic_square_center_65 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (65 : ℤ) ^ 2 := by
  intro S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, _p₄, _q₄,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, -, -, -, hsum, -⟩ :=
    four_pythagorean_triangles_of_magic S hS 65 (by decide) hcen
  have ha1 := pythagorean_area_mem_65 h1p h1q h1c
  have ha2 := pythagorean_area_mem_65 h2p h2q h2c
  have ha3 := pythagorean_area_mem_65 h3p h3q h3c
  rw [hsum] at ha3
  exact no_two_areas_sum_to_third_65 (p₁ * q₁) ha1 (p₂ * q₂) ha2 ha3

/-- Explicit literal variant of `no_magic_square_center_65` (`65² = 4225`). -/
theorem no_magic_square_center_4225 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 4225 := by
  intro hcen
  exact no_magic_square_center_65 S hS (by linarith)

end MagicSquared.Gaussian.Center65Impossibility
