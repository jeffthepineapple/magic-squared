import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring

/-!
# Area-Product and Elliptic Ordinate Identities (Card 4G)

For a Pythagorean triangle with legs `(p_k, q_k)` and hypotenuse `c` (`p_k ^ 2 + q_k ^ 2 = c ^ 2`),
let `d_k = 2 * p_k * q_k` be four times its area (the common difference of the associated 3-term
arithmetic progression of squares), `(x_k, z_k) = (q_k - p_k, q_k + p_k)` be the root pair, and
`y_k = c * x_k * z_k = c * (q_k ^ 2 - p_k ^ 2)` be the ordinate of the corresponding point
`(c ^ 2, y_k)` on the congruent-number elliptic curve `Y ^ 2 = X ^ 3 - d_k ^ 2 * X`.

This module proves:
1. Single-triangle algebraic identities over `ℤ` and `ℕ`:
   - `x_k * z_k = q_k ^ 2 - p_k ^ 2` and `y_k = c * (q_k ^ 2 - p_k ^ 2)`,
   - `x_k ^ 2 = c ^ 2 - d_k`, `z_k ^ 2 = c ^ 2 + d_k`, `(q_k ^ 2 - p_k ^ 2) ^ 2 = c ^ 4 - d_k ^ 2`,
   - `y_k ^ 2 + d_k ^ 2 * c ^ 2 = c ^ 6` (equivalently `y_k ^ 2 = (c ^ 2) ^ 3 - d_k ^ 2 * c ^ 2`).
2. Four-triangle product identities over `ℤ` and `ℕ`:
   - `16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) = d₁ * d₂ * d₃ * d₄`,
   - `(y₁ * y₂ * y₃ * y₄) ^ 2 = c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2)`.
3. Direct instantiations for any `3×3` magic square of positive squares (`IsMagicSquareOfSquares`)
   both via `four_pythagorean_triangles_of_magic` and via normalized `lucasSquare ((c : ℤ) ^ 2) u v`.
-/

namespace MagicSquared.Elliptic.AreaProductIdentity

/-! ## Single-triangle identities over `ℤ` -/

/-- The product of the root pair `(x, z) = (q - p, q + p)` equals `q ^ 2 - p ^ 2`. -/
theorem root_pair_mul (p q x z : ℤ) (hx : x = q - p) (hz : z = q + p) :
    x * z = q ^ 2 - p ^ 2 := by
  subst hx hz
  ring

/-- The elliptic `Y`-coordinate `y = c * x * z` with `x = q - p`, `z = q + p` equals
`c * (q ^ 2 - p ^ 2)`. -/
theorem elliptic_y_eq_sub_sq (c p q x z y : ℤ)
    (hx : x = q - p) (hz : z = q + p) (hy : y = c * x * z) :
    y = c * (q ^ 2 - p ^ 2) := by
  subst hx hz hy
  ring

/-- From `p ^ 2 + q ^ 2 = c ^ 2` and `d = 2 * p * q`, the root pair `x = q - p`, `z = q + p`
satisfies `x ^ 2 = c ^ 2 - d`, `z ^ 2 = c ^ 2 + d`, `x ^ 2 + z ^ 2 = 2 * c ^ 2`, and
`z ^ 2 - x ^ 2 = 2 * d`. -/
theorem root_squares_of_pythagorean (c p q d x z : ℤ)
    (hc : p ^ 2 + q ^ 2 = c ^ 2) (hd : d = 2 * p * q)
    (hx : x = q - p) (hz : z = q + p) :
    x ^ 2 = c ^ 2 - d ∧ z ^ 2 = c ^ 2 + d ∧
      x ^ 2 + z ^ 2 = 2 * c ^ 2 ∧ z ^ 2 - x ^ 2 = 2 * d := by
  subst hd hx hz
  refine ⟨?_, ?_, ?_, by ring⟩
  · calc
      (q - p) ^ 2 = (p ^ 2 + q ^ 2) - 2 * p * q := by ring
      _ = c ^ 2 - 2 * p * q := by rw [hc]
  · calc
      (q + p) ^ 2 = (p ^ 2 + q ^ 2) + 2 * p * q := by ring
      _ = c ^ 2 + 2 * p * q := by rw [hc]
  · calc
      (q - p) ^ 2 + (q + p) ^ 2 = 2 * (p ^ 2 + q ^ 2) := by ring
      _ = 2 * c ^ 2 := by rw [hc]

/-- From `p ^ 2 + q ^ 2 = c ^ 2` and `d = 2 * p * q`, we have `(q ^ 2 - p ^ 2) ^ 2 = c ^ 4 - d ^ 2`. -/
theorem sq_sub_sq_sq_eq (c p q d : ℤ)
    (hc : p ^ 2 + q ^ 2 = c ^ 2) (hd : d = 2 * p * q) :
    (q ^ 2 - p ^ 2) ^ 2 = c ^ 4 - d ^ 2 := by
  subst hd
  calc
    (q ^ 2 - p ^ 2) ^ 2 = (p ^ 2 + q ^ 2) ^ 2 - (2 * p * q) ^ 2 := by ring
    _ = (c ^ 2) ^ 2 - (2 * p * q) ^ 2 := by rw [hc]
    _ = c ^ 4 - (2 * p * q) ^ 2 := by ring

/-- Exact elliptic ordinate relation: for `p ^ 2 + q ^ 2 = c ^ 2`, `d = 2 * p * q`,
`x = q - p`, `z = q + p`, and `y = c * x * z`, we have `y ^ 2 + d ^ 2 * c ^ 2 = c ^ 6`. -/
theorem elliptic_y_sq_add_step_sq (c p q d x z y : ℤ)
    (hc : p ^ 2 + q ^ 2 = c ^ 2) (hd : d = 2 * p * q)
    (hx : x = q - p) (hz : z = q + p) (hy : y = c * x * z) :
    y ^ 2 + d ^ 2 * c ^ 2 = c ^ 6 := by
  subst hd hx hz hy
  calc
    (c * (q - p) * (q + p)) ^ 2 + (2 * p * q) ^ 2 * c ^ 2
      = c ^ 2 * (p ^ 2 + q ^ 2) ^ 2 := by ring
    _ = c ^ 2 * (c ^ 2) ^ 2 := by rw [hc]
    _ = c ^ 6 := by ring

/-- Direct form of `elliptic_y_sq_add_step_sq` in terms of `c * (q ^ 2 - p ^ 2)` and `2 * p * q`. -/
theorem elliptic_y_sq_add_step_sq_of_legs (c p q : ℤ) (hc : p ^ 2 + q ^ 2 = c ^ 2) :
    (c * (q ^ 2 - p ^ 2)) ^ 2 + (2 * p * q) ^ 2 * c ^ 2 = c ^ 6 := by
  calc
    (c * (q ^ 2 - p ^ 2)) ^ 2 + (2 * p * q) ^ 2 * c ^ 2
      = c ^ 2 * (p ^ 2 + q ^ 2) ^ 2 := by ring
    _ = c ^ 2 * (c ^ 2) ^ 2 := by rw [hc]
    _ = c ^ 6 := by ring

/-- Congruent-curve form: `(X, Y) = (c ^ 2, y)` satisfies `Y ^ 2 = X ^ 3 - d ^ 2 * X`. -/
theorem elliptic_y_on_congruent_curve (c p q d x z y : ℤ)
    (hc : p ^ 2 + q ^ 2 = c ^ 2) (hd : d = 2 * p * q)
    (hx : x = q - p) (hz : z = q + p) (hy : y = c * x * z) :
    y ^ 2 = (c ^ 2) ^ 3 - d ^ 2 * (c ^ 2) := by
  have h := elliptic_y_sq_add_step_sq c p q d x z y hc hd hx hz hy
  have hpow : (c ^ 2) ^ 3 = c ^ 6 := by ring
  linarith

/-- Positivity of `y = c * (q - p) * (q + p)` when `0 < c` and `0 < p < q` (hence non-2-torsion). -/
theorem elliptic_y_pos (c p q x z y : ℤ)
    (hc : 0 < c) (hp : 0 < p) (hpq : p < q)
    (hx : x = q - p) (hz : z = q + p) (hy : y = c * x * z) :
    0 < y := by
  subst hx hz hy
  have hqp : 0 < q - p := by linarith
  have hqpa : 0 < q + p := by linarith
  exact mul_pos (mul_pos hc hqp) hqpa

/-! ## Four-triangle area-product and elliptic `Y`-product identities over `ℤ` -/

/-- Exact relation between the product of the four double-areas `p_k * q_k` and the product of
the four AP steps `d_k = 2 * p_k * q_k`:
`16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) = d₁ * d₂ * d₃ * d₄`. -/
theorem sixteen_mul_leg_products_eq_step_product
    (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ d₁ d₂ d₃ d₄ : ℤ)
    (hd₁ : d₁ = 2 * p₁ * q₁) (hd₂ : d₂ = 2 * p₂ * q₂)
    (hd₃ : d₃ = 2 * p₃ * q₃) (hd₄ : d₄ = 2 * p₄ * q₄) :
    16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) = d₁ * d₂ * d₃ * d₄ := by
  subst hd₁ hd₂ hd₃ hd₄
  ring

/-- Inline form of `16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄)`. -/
theorem sixteen_mul_leg_products_eq (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℤ) :
    16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) =
      (2 * p₁ * q₁) * (2 * p₂ * q₂) * (2 * p₃ * q₃) * (2 * p₄ * q₄) := by
  ring

/-- From four curve equations `y_k ^ 2 + d_k ^ 2 * c ^ 2 = c ^ 6` (`k = 1..4`) sharing center `c`,
the squared product of the four elliptic ordinates factors as
`c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2)`. -/
theorem elliptic_y_product_sq_of_curve_eqs
    (c d₁ d₂ d₃ d₄ y₁ y₂ y₃ y₄ : ℤ)
    (h₁ : y₁ ^ 2 + d₁ ^ 2 * c ^ 2 = c ^ 6)
    (h₂ : y₂ ^ 2 + d₂ ^ 2 * c ^ 2 = c ^ 6)
    (h₃ : y₃ ^ 2 + d₃ ^ 2 * c ^ 2 = c ^ 6)
    (h₄ : y₄ ^ 2 + d₄ ^ 2 * c ^ 2 = c ^ 6) :
    (y₁ * y₂ * y₃ * y₄) ^ 2 =
      c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2) := by
  have hy₁ : y₁ ^ 2 = c ^ 2 * (c ^ 4 - d₁ ^ 2) := by
    have : c ^ 2 * (c ^ 4 - d₁ ^ 2) = c ^ 6 - d₁ ^ 2 * c ^ 2 := by ring
    linarith
  have hy₂ : y₂ ^ 2 = c ^ 2 * (c ^ 4 - d₂ ^ 2) := by
    have : c ^ 2 * (c ^ 4 - d₂ ^ 2) = c ^ 6 - d₂ ^ 2 * c ^ 2 := by ring
    linarith
  have hy₃ : y₃ ^ 2 = c ^ 2 * (c ^ 4 - d₃ ^ 2) := by
    have : c ^ 2 * (c ^ 4 - d₃ ^ 2) = c ^ 6 - d₃ ^ 2 * c ^ 2 := by ring
    linarith
  have hy₄ : y₄ ^ 2 = c ^ 2 * (c ^ 4 - d₄ ^ 2) := by
    have : c ^ 2 * (c ^ 4 - d₄ ^ 2) = c ^ 6 - d₄ ^ 2 * c ^ 2 := by ring
    linarith
  calc
    (y₁ * y₂ * y₃ * y₄) ^ 2 = y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2 * y₄ ^ 2 := by ring
    _ = (c ^ 2 * (c ^ 4 - d₁ ^ 2)) * (c ^ 2 * (c ^ 4 - d₂ ^ 2)) *
          (c ^ 2 * (c ^ 4 - d₃ ^ 2)) * (c ^ 2 * (c ^ 4 - d₄ ^ 2)) := by
        rw [hy₁, hy₂, hy₃, hy₄]
    _ = c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2) := by
        ring

/-- Full four-triangle elliptic `Y`-product identity from Pythagorean legs `(p_k, q_k)`,
steps `d_k = 2 * p_k * q_k`, root pairs `(x_k, z_k) = (q_k - p_k, q_k + p_k)`, and ordinates
`y_k = c * x_k * z_k`. -/
theorem elliptic_y_product_sq
    (c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ d₁ d₂ d₃ d₄ x₁ z₁ x₂ z₂ x₃ z₃ x₄ z₄ y₁ y₂ y₃ y₄ : ℤ)
    (hc₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (hc₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (hc₃ : p₃ ^ 2 + q₃ ^ 2 = c ^ 2) (hc₄ : p₄ ^ 2 + q₄ ^ 2 = c ^ 2)
    (hd₁ : d₁ = 2 * p₁ * q₁) (hd₂ : d₂ = 2 * p₂ * q₂)
    (hd₃ : d₃ = 2 * p₃ * q₃) (hd₄ : d₄ = 2 * p₄ * q₄)
    (hx₁ : x₁ = q₁ - p₁) (hz₁ : z₁ = q₁ + p₁)
    (hx₂ : x₂ = q₂ - p₂) (hz₂ : z₂ = q₂ + p₂)
    (hx₃ : x₃ = q₃ - p₃) (hz₃ : z₃ = q₃ + p₃)
    (hx₄ : x₄ = q₄ - p₄) (hz₄ : z₄ = q₄ + p₄)
    (hy₁ : y₁ = c * x₁ * z₁) (hy₂ : y₂ = c * x₂ * z₂)
    (hy₃ : y₃ = c * x₃ * z₃) (hy₄ : y₄ = c * x₄ * z₄) :
    (y₁ * y₂ * y₃ * y₄) ^ 2 =
      c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2) :=
  elliptic_y_product_sq_of_curve_eqs c d₁ d₂ d₃ d₄ y₁ y₂ y₃ y₄
    (elliptic_y_sq_add_step_sq c p₁ q₁ d₁ x₁ z₁ y₁ hc₁ hd₁ hx₁ hz₁ hy₁)
    (elliptic_y_sq_add_step_sq c p₂ q₂ d₂ x₂ z₂ y₂ hc₂ hd₂ hx₂ hz₂ hy₂)
    (elliptic_y_sq_add_step_sq c p₃ q₃ d₃ x₃ z₃ y₃ hc₃ hd₃ hx₃ hz₃ hy₃)
    (elliptic_y_sq_add_step_sq c p₄ q₄ d₄ x₄ z₄ y₄ hc₄ hd₄ hx₄ hz₄ hy₄)

/-! ## Natural-number (`ℕ`) counterparts -/

/-- Over `ℕ` (with `p ≤ q`), `c * (q - p) * (q + p) = c * (q ^ 2 - p ^ 2)`. -/
theorem elliptic_y_eq_sub_sq_nat (c p q : ℕ) (hpq : p ≤ q) :
    c * (q - p) * (q + p) = c * (q ^ 2 - p ^ 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = p + r := ⟨q - p, by omega⟩
  have hsub1 : p + r - p = r := by omega
  have hsub2 : (p + r) ^ 2 - p ^ 2 = r * (2 * p + r) := by
    have : (p + r) ^ 2 = p ^ 2 + r * (2 * p + r) := by ring
    omega
  rw [hsub1, hsub2]
  ring

/-- Over `ℕ` (with `p ≤ q` and `p ^ 2 + q ^ 2 = c ^ 2`), `y ^ 2 + d ^ 2 * c ^ 2 = c ^ 6` and
`y ^ 2 = c ^ 2 * (c ^ 4 - d ^ 2)` with `d ^ 2 ≤ c ^ 4`. -/
theorem elliptic_y_sq_add_step_sq_nat (c p q d x z y : ℕ)
    (hpq : p ≤ q) (hc : p ^ 2 + q ^ 2 = c ^ 2) (hd : d = 2 * p * q)
    (hx : x = q - p) (hz : z = q + p) (hy : y = c * x * z) :
    d ^ 2 ≤ c ^ 4 ∧ y ^ 2 + d ^ 2 * c ^ 2 = c ^ 6 ∧ y ^ 2 = c ^ 2 * (c ^ 4 - d ^ 2) := by
  subst hd hx hz hy
  obtain ⟨r, rfl⟩ : ∃ r, q = p + r := ⟨q - p, by omega⟩
  have hsub : p + r - p = r := by omega
  rw [hsub]
  have hsum4 : (r * (p + r + p)) ^ 2 + (2 * p * (p + r)) ^ 2 = c ^ 4 := by
    calc
      (r * (p + r + p)) ^ 2 + (2 * p * (p + r)) ^ 2
        = (p ^ 2 + (p + r) ^ 2) ^ 2 := by ring
      _ = (c ^ 2) ^ 2 := by rw [hc]
      _ = c ^ 4 := by ring
  have hdle : (2 * p * (p + r)) ^ 2 ≤ c ^ 4 := by omega
  have hdiff4 : c ^ 4 - (2 * p * (p + r)) ^ 2 = (r * (p + r + p)) ^ 2 := by omega
  refine ⟨hdle, ?_, ?_⟩
  · calc
      (c * r * (p + r + p)) ^ 2 + (2 * p * (p + r)) ^ 2 * c ^ 2
        = c ^ 2 * ((r * (p + r + p)) ^ 2 + (2 * p * (p + r)) ^ 2) := by ring
      _ = c ^ 2 * c ^ 4 := by rw [hsum4]
      _ = c ^ 6 := by ring
  · rw [hdiff4]
    ring

/-- Over `ℕ`, `16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) = d₁ * d₂ * d₃ * d₄`. -/
theorem sixteen_mul_leg_products_eq_step_product_nat
    (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ d₁ d₂ d₃ d₄ : ℕ)
    (hd₁ : d₁ = 2 * p₁ * q₁) (hd₂ : d₂ = 2 * p₂ * q₂)
    (hd₃ : d₃ = 2 * p₃ * q₃) (hd₄ : d₄ = 2 * p₄ * q₄) :
    16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) = d₁ * d₂ * d₃ * d₄ := by
  subst hd₁ hd₂ hd₃ hd₄
  ring

/-- Over `ℕ`, four Pythagorean pairs with hypotenuse `c` satisfy
`(y₁ * y₂ * y₃ * y₄) ^ 2 = c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2)`. -/
theorem elliptic_y_product_sq_nat
    (c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ d₁ d₂ d₃ d₄ x₁ z₁ x₂ z₂ x₃ z₃ x₄ z₄ y₁ y₂ y₃ y₄ : ℕ)
    (hpq₁ : p₁ ≤ q₁) (hpq₂ : p₂ ≤ q₂) (hpq₃ : p₃ ≤ q₃) (hpq₄ : p₄ ≤ q₄)
    (hc₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (hc₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (hc₃ : p₃ ^ 2 + q₃ ^ 2 = c ^ 2) (hc₄ : p₄ ^ 2 + q₄ ^ 2 = c ^ 2)
    (hd₁ : d₁ = 2 * p₁ * q₁) (hd₂ : d₂ = 2 * p₂ * q₂)
    (hd₃ : d₃ = 2 * p₃ * q₃) (hd₄ : d₄ = 2 * p₄ * q₄)
    (hx₁ : x₁ = q₁ - p₁) (hz₁ : z₁ = q₁ + p₁)
    (hx₂ : x₂ = q₂ - p₂) (hz₂ : z₂ = q₂ + p₂)
    (hx₃ : x₃ = q₃ - p₃) (hz₃ : z₃ = q₃ + p₃)
    (hx₄ : x₄ = q₄ - p₄) (hz₄ : z₄ = q₄ + p₄)
    (hy₁ : y₁ = c * x₁ * z₁) (hy₂ : y₂ = c * x₂ * z₂)
    (hy₃ : y₃ = c * x₃ * z₃) (hy₄ : y₄ = c * x₄ * z₄) :
    (y₁ * y₂ * y₃ * y₄) ^ 2 =
      c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2) := by
  have h₁ := (elliptic_y_sq_add_step_sq_nat c p₁ q₁ d₁ x₁ z₁ y₁ hpq₁ hc₁ hd₁ hx₁ hz₁ hy₁).2.2
  have h₂ := (elliptic_y_sq_add_step_sq_nat c p₂ q₂ d₂ x₂ z₂ y₂ hpq₂ hc₂ hd₂ hx₂ hz₂ hy₂).2.2
  have h₃ := (elliptic_y_sq_add_step_sq_nat c p₃ q₃ d₃ x₃ z₃ y₃ hpq₃ hc₃ hd₃ hx₃ hz₃ hy₃).2.2
  have h₄ := (elliptic_y_sq_add_step_sq_nat c p₄ q₄ d₄ x₄ z₄ y₄ hpq₄ hc₄ hd₄ hx₄ hz₄ hy₄).2.2
  calc
    (y₁ * y₂ * y₃ * y₄) ^ 2 = y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2 * y₄ ^ 2 := by ring
    _ = (c ^ 2 * (c ^ 4 - d₁ ^ 2)) * (c ^ 2 * (c ^ 4 - d₂ ^ 2)) *
          (c ^ 2 * (c ^ 4 - d₃ ^ 2)) * (c ^ 2 * (c ^ 4 - d₄ ^ 2)) := by
        rw [h₁, h₂, h₃, h₄]
    _ = c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2) := by
        ring

/-! ## Instantiation on Lucas Squares and Magic Squares of Squares -/

/-- In a Lucas square with center `c ^ 2` whose 8 perimeter entries are squares `r00 ^ 2 .. r22 ^ 2`,
the four elliptic ordinates `y₁ = c * r00 * r22`, `y₂ = c * r02 * r20`, `y₃ = c * r21 * r01`,
`y₄ = c * r12 * r10` satisfy `y_k ^ 2 + d_k ^ 2 * c ^ 2 = c ^ 6` for `d_k ∈ {u, v, u + v, u - v}`
and `(y₁ * y₂ * y₃ * y₄) ^ 2 = c ^ 8 * (c ^ 4 - u ^ 2) * (c ^ 4 - v ^ 2) * (c ^ 4 - (u + v) ^ 2) * (c ^ 4 - (u - v) ^ 2)`. -/
theorem lucas_elliptic_y_product_sq
    (c u v r00 r01 r02 r10 r12 r20 r21 r22 : ℤ)
    (h00 : (lucasSquare (c ^ 2) u v).a00 = r00 ^ 2)
    (h01 : (lucasSquare (c ^ 2) u v).a01 = r01 ^ 2)
    (h02 : (lucasSquare (c ^ 2) u v).a02 = r02 ^ 2)
    (h10 : (lucasSquare (c ^ 2) u v).a10 = r10 ^ 2)
    (h12 : (lucasSquare (c ^ 2) u v).a12 = r12 ^ 2)
    (h20 : (lucasSquare (c ^ 2) u v).a20 = r20 ^ 2)
    (h21 : (lucasSquare (c ^ 2) u v).a21 = r21 ^ 2)
    (h22 : (lucasSquare (c ^ 2) u v).a22 = r22 ^ 2) :
    (c * r00 * r22) ^ 2 + u ^ 2 * c ^ 2 = c ^ 6 ∧
    (c * r02 * r20) ^ 2 + v ^ 2 * c ^ 2 = c ^ 6 ∧
    (c * r21 * r01) ^ 2 + (u + v) ^ 2 * c ^ 2 = c ^ 6 ∧
    (c * r12 * r10) ^ 2 + (u - v) ^ 2 * c ^ 2 = c ^ 6 ∧
    ((c * r00 * r22) * (c * r02 * r20) * (c * r21 * r01) * (c * r12 * r10)) ^ 2 =
      c ^ 8 * (c ^ 4 - u ^ 2) * (c ^ 4 - v ^ 2) * (c ^ 4 - (u + v) ^ 2) * (c ^ 4 - (u - v) ^ 2) := by
  dsimp [lucasSquare] at h00 h01 h02 h10 h12 h20 h21 h22
  have eq1 : (c * r00 * r22) ^ 2 + u ^ 2 * c ^ 2 = c ^ 6 := by
    calc
      (c * r00 * r22) ^ 2 + u ^ 2 * c ^ 2 = c ^ 2 * (r00 ^ 2 * r22 ^ 2 + u ^ 2) := by ring
      _ = c ^ 2 * ((c ^ 2 - u) * (c ^ 2 + u) + u ^ 2) := by rw [← h00, ← h22]
      _ = c ^ 6 := by ring
  have eq2 : (c * r02 * r20) ^ 2 + v ^ 2 * c ^ 2 = c ^ 6 := by
    calc
      (c * r02 * r20) ^ 2 + v ^ 2 * c ^ 2 = c ^ 2 * (r02 ^ 2 * r20 ^ 2 + v ^ 2) := by ring
      _ = c ^ 2 * ((c ^ 2 - v) * (c ^ 2 + v) + v ^ 2) := by rw [← h02, ← h20]
      _ = c ^ 6 := by ring
  have eq3 : (c * r21 * r01) ^ 2 + (u + v) ^ 2 * c ^ 2 = c ^ 6 := by
    have h21' : c ^ 2 - (u + v) = r21 ^ 2 := by linarith
    have h01' : c ^ 2 + (u + v) = r01 ^ 2 := by linarith
    calc
      (c * r21 * r01) ^ 2 + (u + v) ^ 2 * c ^ 2
        = c ^ 2 * (r21 ^ 2 * r01 ^ 2 + (u + v) ^ 2) := by ring
      _ = c ^ 2 * ((c ^ 2 - (u + v)) * (c ^ 2 + (u + v)) + (u + v) ^ 2) := by rw [← h21', ← h01']
      _ = c ^ 6 := by ring
  have eq4 : (c * r12 * r10) ^ 2 + (u - v) ^ 2 * c ^ 2 = c ^ 6 := by
    have h12' : c ^ 2 - (u - v) = r12 ^ 2 := by linarith
    have h10' : c ^ 2 + (u - v) = r10 ^ 2 := by linarith
    calc
      (c * r12 * r10) ^ 2 + (u - v) ^ 2 * c ^ 2
        = c ^ 2 * (r12 ^ 2 * r10 ^ 2 + (u - v) ^ 2) := by ring
      _ = c ^ 2 * ((c ^ 2 - (u - v)) * (c ^ 2 + (u - v)) + (u - v) ^ 2) := by rw [← h12', ← h10']
      _ = c ^ 6 := by ring
  exact ⟨eq1, eq2, eq3, eq4,
    elliptic_y_product_sq_of_curve_eqs c u v (u + v) (u - v)
      (c * r00 * r22) (c * r02 * r20) (c * r21 * r01) (c * r12 * r10) eq1 eq2 eq3 eq4⟩

/-- **Magic Square Area-Product and Elliptic Ordinate Theorem.**
Every `3×3` magic square of positive squares with center `c ^ 2` (`0 < c`) yields four pairwise
distinct Pythagorean leg pairs `(p_k, q_k)` (`0 < p_k < q_k`, `p_k ^ 2 + q_k ^ 2 = c ^ 2`) whose
steps `d_k = 2 * p_k * q_k`, root pairs `(x_k, z_k) = (q_k - p_k, q_k + p_k)`, and positive
elliptic ordinates `y_k = c * x_k * z_k = c * (q_k ^ 2 - p_k ^ 2)` satisfy the area-additivity
laws, `y_k ^ 2 + d_k ^ 2 * c ^ 2 = c ^ 6`,
`16 * (p₁ * q₁) * (p₂ * q₂) * (p₃ * q₃) * (p₄ * q₄) = d₁ * d₂ * d₃ * d₄`, and
`(y₁ * y₂ * y₃ * y₄) ^ 2 = c ^ 8 * (c ^ 4 - d₁ ^ 2) * (c ^ 4 - d₂ ^ 2) * (c ^ 4 - d₃ ^ 2) * (c ^ 4 - d₄ ^ 2)`. -/
theorem magic_square_area_and_elliptic_identities (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
      let d₁ : ℤ := 2 * p₁ * q₁
      let d₂ : ℤ := 2 * p₂ * q₂
      let d₃ : ℤ := 2 * p₃ * q₃
      let d₄ : ℤ := 2 * p₄ * q₄
      let y₁ : ℤ := c * (q₁ - p₁) * (q₁ + p₁)
      let y₂ : ℤ := c * (q₂ - p₂) * (q₂ + p₂)
      let y₃ : ℤ := c * (q₃ - p₃) * (q₃ + p₃)
      let y₄ : ℤ := c * (q₄ - p₄) * (q₄ + p₄)
      0 < y₁ ∧ 0 < y₂ ∧ 0 < y₃ ∧ 0 < y₄ ∧
      y₁ = (c : ℤ) * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) ∧
      y₂ = (c : ℤ) * ((q₂ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) ∧
      y₃ = (c : ℤ) * ((q₃ : ℤ) ^ 2 - (p₃ : ℤ) ^ 2) ∧
      y₄ = (c : ℤ) * ((q₄ : ℤ) ^ 2 - (p₄ : ℤ) ^ 2) ∧
      y₁ ^ 2 + d₁ ^ 2 * (c : ℤ) ^ 2 = (c : ℤ) ^ 6 ∧
      y₂ ^ 2 + d₂ ^ 2 * (c : ℤ) ^ 2 = (c : ℤ) ^ 6 ∧
      y₃ ^ 2 + d₃ ^ 2 * (c : ℤ) ^ 2 = (c : ℤ) ^ 6 ∧
      y₄ ^ 2 + d₄ ^ 2 * (c : ℤ) ^ 2 = (c : ℤ) ^ 6 ∧
      16 * ((p₁ : ℤ) * q₁) * ((p₂ : ℤ) * q₂) * ((p₃ : ℤ) * q₃) * ((p₄ : ℤ) * q₄) =
        d₁ * d₂ * d₃ * d₄ ∧
      (y₁ * y₂ * y₃ * y₄) ^ 2 =
        (c : ℤ) ^ 8 * ((c : ℤ) ^ 4 - d₁ ^ 2) * ((c : ℤ) ^ 4 - d₂ ^ 2) *
          ((c : ℤ) ^ 4 - d₃ ^ 2) * ((c : ℤ) ^ 4 - d₄ ^ 2) := by
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
    _hneq_pairs, _hneq_steps, hsum_area, hdiff_area⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have h1c' : (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h1c
  have h2c' : (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h2c
  have h3c' : (p₃ : ℤ) ^ 2 + (q₃ : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h3c
  have h4c' : (p₄ : ℤ) ^ 2 + (q₄ : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h4c
  refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
    hsum_area, hdiff_area, ?_⟩
  dsimp only
  have eq1 := elliptic_y_sq_add_step_sq (c : ℤ) p₁ q₁ (2 * p₁ * q₁) (q₁ - p₁) (q₁ + p₁)
    (c * (q₁ - p₁) * (q₁ + p₁)) h1c' rfl rfl rfl rfl
  have eq2 := elliptic_y_sq_add_step_sq (c : ℤ) p₂ q₂ (2 * p₂ * q₂) (q₂ - p₂) (q₂ + p₂)
    (c * (q₂ - p₂) * (q₂ + p₂)) h2c' rfl rfl rfl rfl
  have eq3 := elliptic_y_sq_add_step_sq (c : ℤ) p₃ q₃ (2 * p₃ * q₃) (q₃ - p₃) (q₃ + p₃)
    (c * (q₃ - p₃) * (q₃ + p₃)) h3c' rfl rfl rfl rfl
  have eq4 := elliptic_y_sq_add_step_sq (c : ℤ) p₄ q₄ (2 * p₄ * q₄) (q₄ - p₄) (q₄ + p₄)
    (c * (q₄ - p₄) * (q₄ + p₄)) h4c' rfl rfl rfl rfl
  refine ⟨
    elliptic_y_pos c p₁ q₁ _ _ _ hc' (by exact_mod_cast h1p) (by exact_mod_cast h1q) rfl rfl rfl,
    elliptic_y_pos c p₂ q₂ _ _ _ hc' (by exact_mod_cast h2p) (by exact_mod_cast h2q) rfl rfl rfl,
    elliptic_y_pos c p₃ q₃ _ _ _ hc' (by exact_mod_cast h3p) (by exact_mod_cast h3q) rfl rfl rfl,
    elliptic_y_pos c p₄ q₄ _ _ _ hc' (by exact_mod_cast h4p) (by exact_mod_cast h4q) rfl rfl rfl,
    by ring, by ring, by ring, by ring,
    eq1, eq2, eq3, eq4, by ring,
    elliptic_y_product_sq_of_curve_eqs c _ _ _ _ _ _ _ _ eq1 eq2 eq3 eq4⟩

end MagicSquared.Elliptic.AreaProductIdentity
