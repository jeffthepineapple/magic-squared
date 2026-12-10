import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two-Prime Pythagorean Area Identities and Sum/Difference Obstructions

Given two Pythagorean decompositions `a₁² + b₁² = p²` and `a₂² + b₂² = q²` over `ℤ`, a hypotenuse
product `p * q` inherits four canonical Pythagorean decompositions `(Pₖ, Qₖ)` (`k = 1..4`):
* `P₁ = p * a₂, Q₁ = p * b₂` and `P₂ = q * a₁, Q₂ = q * b₁` (scaled factor triangles),
* `P₃ = a₁ * a₂ - b₁ * b₂, Q₃ = a₁ * b₂ + b₁ * a₂` and
  `P₄ = a₁ * a₂ + b₁ * b₂, Q₄ = a₁ * b₂ - b₁ * a₂` (Gaussian product and conjugate product).

With `Q₄ = a₁ * b₂ - b₁ * a₂`, we have `P₃ * Q₃ + P₄ * Q₄ = 2 * a₂ * b₂ * (a₁² - b₁²)` and
`P₃ * Q₃ - P₄ * Q₄ = 2 * a₁ * b₁ * (a₂² - b₂²)` (negating `Q₄` swaps `+` and `-`), plus the
fundamental quadratic link `(P₁ * Q₁)² - (P₂ * Q₂)² = (P₃ * Q₃) * (P₄ * Q₄)`. For `0 < a₁, b₁, a₂, b₂`,
strict area-sum bounds combine with this quadratic link to obstruct any four pairwise distinct
positive areas in `{|P₁ * Q₁|, |P₂ * Q₂|, |P₃ * Q₃|, |P₄ * Q₄|}` from forming `{A, B, A + B, |A - B|}`.
-/

namespace MagicSquared.Gaussian.TwoPrimeAreaIdentities

/-! ## Canonical two-factor Pythagorean leg definitions -/

@[simp] def P₁ (p a₂ : ℤ) : ℤ := p * a₂
@[simp] def Q₁ (p b₂ : ℤ) : ℤ := p * b₂
@[simp] def P₂ (q a₁ : ℤ) : ℤ := q * a₁
@[simp] def Q₂ (q b₁ : ℤ) : ℤ := q * b₁
@[simp] def P₃ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := a₁ * a₂ - b₁ * b₂
@[simp] def Q₃ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := a₁ * b₂ + b₁ * a₂
@[simp] def P₄ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := a₁ * a₂ + b₁ * b₂
@[simp] def Q₄ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := a₁ * b₂ - b₁ * a₂

/-! ## Hypotenuse norm identities `Pₖ² + Qₖ² = (p * q)²` -/

theorem sq_sum_P₁_Q₁ {p a₂ b₂ q : ℤ} (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    (P₁ p a₂) ^ 2 + (Q₁ p b₂) ^ 2 = (p * q) ^ 2 := by
  simp only [P₁, Q₁]
  calc (p * a₂) ^ 2 + (p * b₂) ^ 2 = p ^ 2 * (a₂ ^ 2 + b₂ ^ 2) := by ring
    _ = p ^ 2 * q ^ 2 := by rw [h₂]
    _ = (p * q) ^ 2 := by ring

theorem sq_sum_P₂_Q₂ {a₁ b₁ p q : ℤ} (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) :
    (P₂ q a₁) ^ 2 + (Q₂ q b₁) ^ 2 = (p * q) ^ 2 := by
  simp only [P₂, Q₂]
  calc (q * a₁) ^ 2 + (q * b₁) ^ 2 = q ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by ring
    _ = q ^ 2 * p ^ 2 := by rw [h₁]
    _ = (p * q) ^ 2 := by ring

theorem sq_sum_P₃_Q₃ {a₁ b₁ p a₂ b₂ q : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    (P₃ a₁ b₁ a₂ b₂) ^ 2 + (Q₃ a₁ b₁ a₂ b₂) ^ 2 = (p * q) ^ 2 := by
  simp only [P₃, Q₃]
  calc (a₁ * a₂ - b₁ * b₂) ^ 2 + (a₁ * b₂ + b₁ * a₂) ^ 2
      = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
    _ = p ^ 2 * q ^ 2 := by rw [h₁, h₂]
    _ = (p * q) ^ 2 := by ring

theorem sq_sum_P₄_Q₄ {a₁ b₁ p a₂ b₂ q : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    (P₄ a₁ b₁ a₂ b₂) ^ 2 + (Q₄ a₁ b₁ a₂ b₂) ^ 2 = (p * q) ^ 2 := by
  simp only [P₄, Q₄]
  calc (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2
      = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
    _ = p ^ 2 * q ^ 2 := by rw [h₁, h₂]
    _ = (p * q) ^ 2 := by ring

/-- All four pairs `(Pₖ, Qₖ)` satisfy `Pₖ² + Qₖ² = (p * q)²`. -/
theorem four_two_prime_sq_sums {a₁ b₁ p a₂ b₂ q : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    (P₁ p a₂) ^ 2 + (Q₁ p b₂) ^ 2 = (p * q) ^ 2 ∧
    (P₂ q a₁) ^ 2 + (Q₂ q b₁) ^ 2 = (p * q) ^ 2 ∧
    (P₃ a₁ b₁ a₂ b₂) ^ 2 + (Q₃ a₁ b₁ a₂ b₂) ^ 2 = (p * q) ^ 2 ∧
    (P₄ a₁ b₁ a₂ b₂) ^ 2 + (Q₄ a₁ b₁ a₂ b₂) ^ 2 = (p * q) ^ 2 :=
  ⟨sq_sum_P₁_Q₁ h₂, sq_sum_P₂_Q₂ h₁, sq_sum_P₃_Q₃ h₁ h₂, sq_sum_P₄_Q₄ h₁ h₂⟩

/-! ## Area-product expansions, sum/difference formulas, and quadratic link -/

theorem area_P₁_Q₁ (p a₂ b₂ : ℤ) : P₁ p a₂ * Q₁ p b₂ = p ^ 2 * a₂ * b₂ := by
  simp only [P₁, Q₁]; ring

theorem area_P₂_Q₂ (q a₁ b₁ : ℤ) : P₂ q a₁ * Q₂ q b₁ = q ^ 2 * a₁ * b₁ := by
  simp only [P₂, Q₂]; ring

theorem area_P₃_Q₃ (a₁ b₁ a₂ b₂ : ℤ) :
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ =
      a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) + a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) := by
  simp only [P₃, Q₃]; ring

theorem area_P₄_Q₄ (a₁ b₁ a₂ b₂ : ℤ) :
    P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
      a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) - a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) := by
  simp only [P₄, Q₄]; ring

theorem area_P₃_Q₃_add_P₄_Q₄ (a₁ b₁ a₂ b₂ : ℤ) :
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
      2 * a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) := by
  simp only [P₃, Q₃, P₄, Q₄]; ring

theorem area_P₃_Q₃_sub_P₄_Q₄ (a₁ b₁ a₂ b₂ : ℤ) :
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
      2 * a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) := by
  simp only [P₃, Q₃, P₄, Q₄]; ring

/-- **Fundamental quadratic area identity**: `(P₁ * Q₁)² - (P₂ * Q₂)² = (P₃ * Q₃) * (P₄ * Q₄)`. -/
theorem area_sq_diff_P₁_P₂ {a₁ b₁ p a₂ b₂ q : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    (P₁ p a₂ * Q₁ p b₂) ^ 2 - (P₂ q a₁ * Q₂ q b₁) ^ 2 =
      (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) * (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) := by
  simp only [P₁, Q₁, P₂, Q₂, P₃, Q₃, P₄, Q₄]
  have hp4 : (p * a₂ * (p * b₂)) ^ 2 = (p ^ 2) ^ 2 * a₂ ^ 2 * b₂ ^ 2 := by ring
  have hq4 : (q * a₁ * (q * b₁)) ^ 2 = (q ^ 2) ^ 2 * a₁ ^ 2 * b₁ ^ 2 := by ring
  rw [hp4, hq4, ← h₁, ← h₂]; ring

theorem area_sq_diff_P₃_P₄ (a₁ b₁ a₂ b₂ : ℤ) :
    (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) ^ 2 - (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) ^ 2 =
      4 * a₁ * b₁ * a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) := by
  simp only [P₃, Q₃, P₄, Q₄]; ring

/-! ## Strict area-sum bounds and direct equation obstructions -/

theorem abs_area_add_lt_two_area₁ {a₁ b₁ p a₂ b₂ : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) :
    |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| <
      2 * (P₁ p a₂ * Q₁ p b₂) := by
  rw [area_P₃_Q₃_add_P₄_Q₄, area_P₁_Q₁, ← h₁, abs_lt]
  have hab : 0 < a₂ * b₂ := mul_pos ha₂ hb₂
  constructor <;> nlinarith [sq_pos_of_pos ha₁, sq_pos_of_pos hb₁]

theorem abs_area_sub_lt_two_area₂ {a₁ b₁ a₂ b₂ q : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| <
      2 * (P₂ q a₁ * Q₂ q b₁) := by
  rw [area_P₃_Q₃_sub_P₄_Q₄, area_P₂_Q₂, ← h₂, abs_lt]
  have hab : 0 < a₁ * b₁ := mul_pos ha₁ hb₁
  constructor <;> nlinarith [sq_pos_of_pos ha₂, sq_pos_of_pos hb₂]

theorem area_add_ne_pm_two_area₁ {a₁ b₁ p a₂ b₂ : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) :
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ ≠
      2 * (P₁ p a₂ * Q₁ p b₂) ∧
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ ≠
      -(2 * (P₁ p a₂ * Q₁ p b₂)) := by
  have hlt := abs_lt.mp (abs_area_add_lt_two_area₁ ha₁ hb₁ ha₂ hb₂ h₁)
  exact ⟨by linarith, by linarith⟩

theorem area_sub_ne_pm_two_area₂ {a₁ b₁ a₂ b₂ q : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ ≠
      2 * (P₂ q a₁ * Q₂ q b₁) ∧
    P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ ≠
      -(2 * (P₂ q a₁ * Q₂ q b₁)) := by
  have hlt := abs_lt.mp (abs_area_sub_lt_two_area₂ ha₁ hb₁ ha₂ hb₂ h₂)
  exact ⟨by linarith, by linarith⟩

theorem area_add_eq_pm_two_area₂_iff (a₁ b₁ a₂ b₂ q : ℤ) :
    (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        2 * (P₂ q a₁ * Q₂ q b₁) ↔
      a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) = q ^ 2 * a₁ * b₁) ∧
    (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        -(2 * (P₂ q a₁ * Q₂ q b₁)) ↔
      a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) = -(q ^ 2 * a₁ * b₁)) := by
  rw [area_P₃_Q₃_add_P₄_Q₄, area_P₂_Q₂]
  constructor <;> constructor <;> intro h <;> linarith

theorem area_sub_eq_pm_two_area₁_iff (a₁ b₁ p a₂ b₂ : ℤ) :
    (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        2 * (P₁ p a₂ * Q₁ p b₂) ↔
      a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) = p ^ 2 * a₂ * b₂) ∧
    (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        -(2 * (P₁ p a₂ * Q₁ p b₂)) ↔
      a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) = -(p ^ 2 * a₂ * b₂)) := by
  rw [area_P₃_Q₃_sub_P₄_Q₄, area_P₁_Q₁]
  constructor <;> constructor <;> intro h <;> linarith

theorem abs_area₃_add_abs_area₄_lt {a₁ b₁ p a₂ b₂ q : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂| + |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| <
        2 * (P₁ p a₂ * Q₁ p b₂) ∨
      |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂| + |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| <
        2 * (P₂ q a₁ * Q₂ q b₁) := by
  have hadd := abs_lt.mp (abs_area_add_lt_two_area₁ ha₁ hb₁ ha₂ hb₂ h₁)
  have hsub := abs_lt.mp (abs_area_sub_lt_two_area₂ ha₁ hb₁ ha₂ hb₂ h₂)
  rcases abs_cases (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) with ⟨_, _⟩ | ⟨_, _⟩
  · left; linarith
  · right; linarith
  · right; linarith
  · left; linarith

theorem abs_area₃_add_abs_area₄_lt_two_max {a₁ b₁ p a₂ b₂ q : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂| + |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| <
      2 * max (P₁ p a₂ * Q₁ p b₂) (P₂ q a₁ * Q₂ q b₁) := by
  rcases abs_area₃_add_abs_area₄_lt ha₁ hb₁ ha₂ hb₂ h₁ h₂ with h | h
  · have hle : P₁ p a₂ * Q₁ p b₂ ≤ max (P₁ p a₂ * Q₁ p b₂) (P₂ q a₁ * Q₂ q b₁) := le_max_left _ _
    linarith
  · have hle : P₂ q a₁ * Q₂ q b₁ ≤ max (P₁ p a₂ * Q₁ p b₂) (P₂ q a₁ * Q₂ q b₁) := le_max_right _ _
    linarith

private theorem abs_add_le_abs_add_abs (x y : ℤ) : |x + y| ≤ |x| + |y| := by
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (x + y) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private theorem abs_sub_le_abs_add_abs (x y : ℤ) : |x - y| ≤ |x| + |y| := by
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (x - y) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- The two cross-equations `P₃ * Q₃ + P₄ * Q₄ = ± 2 * (P₂ * Q₂)` and
`P₃ * Q₃ - P₄ * Q₄ = ± 2 * (P₁ * Q₁)` cannot hold simultaneously for `0 < a₁, b₁, a₂, b₂`. -/
theorem not_both_cross_area_eq {a₁ b₁ p a₂ b₂ q : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    (hcross₁ : P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        2 * (P₂ q a₁ * Q₂ q b₁) ∨
      P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        -(2 * (P₂ q a₁ * Q₂ q b₁)))
    (hcross₂ : P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        2 * (P₁ p a₂ * Q₁ p b₂) ∨
      P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ =
        -(2 * (P₁ p a₂ * Q₁ p b₂))) : False := by
  have habs := abs_area₃_add_abs_area₄_lt ha₁ hb₁ ha₂ hb₂ h₁ h₂
  have hge1 := abs_add_le_abs_add_abs (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂)
    (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂)
  have hge2 := abs_sub_le_abs_add_abs (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂)
    (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂)
  have hpos1 : 0 < P₁ p a₂ * Q₁ p b₂ := by
    rw [area_P₁_Q₁, ← h₁]; nlinarith [mul_pos ha₂ hb₂, sq_pos_of_pos ha₁, sq_pos_of_pos hb₁]
  have hpos2 : 0 < P₂ q a₁ * Q₂ q b₁ := by
    rw [area_P₂_Q₂, ← h₂]; nlinarith [mul_pos ha₁ hb₁, sq_pos_of_pos ha₂, sq_pos_of_pos hb₂]
  have heq1 : |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ + P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| =
      2 * (P₂ q a₁ * Q₂ q b₁) := by
    rcases hcross₁ with h | h <;> rw [h]
    · exact abs_of_pos (by linarith)
    · rw [abs_of_neg (by linarith)]; ring
  have heq2 : |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ - P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂| =
      2 * (P₁ p a₂ * Q₁ p b₂) := by
    rcases hcross₂ with h | h <;> rw [h]
    · exact abs_of_pos (by linarith)
    · rw [abs_of_neg (by linarith)]; ring
  rcases habs with hlt | hlt <;> linarith

/-! ## Complete four-area permutation obstruction -/

private theorem four_distinct_mem_four {y₁ y₂ y₃ y₄ x₁ x₂ x₃ x₄ : ℤ}
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h14 : y₁ ≠ y₄)
    (h23 : y₂ ≠ y₃) (h24 : y₂ ≠ y₄) (h34 : y₃ ≠ y₄)
    (m1 : y₁ = x₁ ∨ y₁ = x₂ ∨ y₁ = x₃ ∨ y₁ = x₄)
    (m2 : y₂ = x₁ ∨ y₂ = x₂ ∨ y₂ = x₃ ∨ y₂ = x₄)
    (m3 : y₃ = x₁ ∨ y₃ = x₂ ∨ y₃ = x₃ ∨ y₃ = x₄)
    (m4 : y₄ = x₁ ∨ y₄ = x₂ ∨ y₄ = x₃ ∨ y₄ = x₄) :
    ((x₁ = y₁ ∧ x₂ = y₂ ∨ x₁ = y₂ ∧ x₂ = y₁) ∧ (x₃ = y₃ ∧ x₄ = y₄ ∨ x₃ = y₄ ∧ x₄ = y₃)) ∨
    ((x₁ = y₁ ∧ x₂ = y₃ ∨ x₁ = y₃ ∧ x₂ = y₁) ∧ (x₃ = y₂ ∧ x₄ = y₄ ∨ x₃ = y₄ ∧ x₄ = y₂)) ∨
    ((x₁ = y₁ ∧ x₂ = y₄ ∨ x₁ = y₄ ∧ x₂ = y₁) ∧ (x₃ = y₂ ∧ x₄ = y₃ ∨ x₃ = y₃ ∧ x₄ = y₂)) ∨
    ((x₁ = y₂ ∧ x₂ = y₃ ∨ x₁ = y₃ ∧ x₂ = y₂) ∧ (x₃ = y₁ ∧ x₄ = y₄ ∨ x₃ = y₄ ∧ x₄ = y₁)) ∨
    ((x₁ = y₂ ∧ x₂ = y₄ ∨ x₁ = y₄ ∧ x₂ = y₂) ∧ (x₃ = y₁ ∧ x₄ = y₃ ∨ x₃ = y₃ ∧ x₄ = y₁)) ∨
    ((x₁ = y₃ ∧ x₂ = y₄ ∨ x₁ = y₄ ∧ x₂ = y₃) ∧ (x₃ = y₁ ∧ x₄ = y₂ ∨ x₃ = y₂ ∧ x₄ = y₁)) := by
  rcases m1 with h1 | h1 | h1 | h1 <;> subst h1 <;>
  (rcases m2 with h2 | h2 | h2 | h2 <;> first | exact (h12 h2.symm).elim | subst h2) <;>
  (rcases m3 with h3 | h3 | h3 | h3 <;>
    first | exact (h13 h3.symm).elim | exact (h23 h3.symm).elim | subst h3) <;>
  (rcases m4 with h4 | h4 | h4 | h4 <;>
    first | exact (h14 h4.symm).elim | exact (h24 h4.symm).elim | exact (h34 h4.symm).elim |
      (subst h4; simp))

private theorem pair_sq_diff {X₁ X₂ X₃ X₄ u v w₁ w₂ : ℤ}
    (h12 : X₁ = u ∧ X₂ = v ∨ X₁ = v ∧ X₂ = u)
    (h34 : X₃ = w₁ ∧ X₄ = w₂ ∨ X₃ = w₂ ∧ X₄ = w₁)
    (hsq : X₁ ^ 2 - X₂ ^ 2 = X₃ * X₄ ∨ X₂ ^ 2 - X₁ ^ 2 = X₃ * X₄) :
    u ^ 2 - v ^ 2 = w₁ * w₂ ∨ v ^ 2 - u ^ 2 = w₁ * w₂ := by
  have hw : X₃ * X₄ = w₁ * w₂ := by rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  rw [hw] at hsq
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsq
  · exact hsq.symm

private theorem sq_diff_abs_mul {u v x y : ℤ} (h : u ^ 2 - v ^ 2 = x * y) :
    u ^ 2 - v ^ 2 = |x| * |y| ∨ v ^ 2 - u ^ 2 = |x| * |y| := by
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rw [hx, hy]
  · left; exact h
  · right; calc v ^ 2 - u ^ 2 = -(u ^ 2 - v ^ 2) := by ring
      _ = -(x * y) := by rw [h]
      _ = x * -y := by ring
  · right; calc v ^ 2 - u ^ 2 = -(u ^ 2 - v ^ 2) := by ring
      _ = -(x * y) := by rw [h]
      _ = -x * y := by ring
  · left; calc u ^ 2 - v ^ 2 = x * y := h
      _ = -x * -y := by ring

private theorem no_ordered_sum_diff_of_sq_diff_and_sum_lt {A B X₁ X₂ X₃ X₄ : ℤ}
    (hB : 0 < B) (hBA : B < A) (h2B : A ≠ 2 * B)
    (hsq : X₁ ^ 2 - X₂ ^ 2 = X₃ * X₄ ∨ X₂ ^ 2 - X₁ ^ 2 = X₃ * X₄)
    (hsum : X₃ + X₄ < 2 * X₁ ∨ X₃ + X₄ < 2 * X₂)
    (m1 : A = X₁ ∨ A = X₂ ∨ A = X₃ ∨ A = X₄)
    (m2 : B = X₁ ∨ B = X₂ ∨ B = X₃ ∨ B = X₄)
    (m3 : A + B = X₁ ∨ A + B = X₂ ∨ A + B = X₃ ∨ A + B = X₄)
    (m4 : A - B = X₁ ∨ A - B = X₂ ∨ A - B = X₃ ∨ A - B = X₄) : False := by
  have hA : 0 < A := by omega
  have hAB : 0 < A * B := mul_pos hA hB
  rcases four_distinct_mem_four
      (by omega : A ≠ B) (by omega : A ≠ A + B) (by omega : A ≠ A - B)
      (by omega : B ≠ A + B) (by omega : B ≠ A - B) (by omega : A + B ≠ A - B)
      m1 m2 m3 m4 with
    ⟨h12, h34⟩ | ⟨h12, h34⟩ | ⟨h12, h34⟩ | ⟨h12, h34⟩ | ⟨h12, h34⟩ | ⟨h12, h34⟩
  · clear m1 m2 m3 m4 hsq
    rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases h34 with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> (rw [e1, e2, e3, e4] at hsum; omega)
  · have hp := pair_sq_diff h12 h34 hsq
    clear m1 m2 m3 m4 h12 h34 hsq hsum
    rcases hp with hp | hp <;> nlinarith [sq_pos_of_pos hB]
  · have hp := pair_sq_diff h12 h34 hsq
    clear m1 m2 m3 m4 h12 h34 hsq hsum
    rcases hp with hp | hp
    · exact h2B (by nlinarith)
    · nlinarith
  · have hp := pair_sq_diff h12 h34 hsq
    clear m1 m2 m3 m4 h12 h34 hsq hsum
    rcases hp with hp | hp <;> nlinarith [sq_pos_of_pos hA]
  · have hp := pair_sq_diff h12 h34 hsq
    clear m1 m2 m3 m4 h12 h34 hsq hsum
    rcases hp with hp | hp <;> nlinarith [mul_pos hA (by omega : 0 < 2 * A - B)]
  · have hp := pair_sq_diff h12 h34 hsq
    clear m1 m2 m3 m4 h12 h34 hsq hsum
    rcases hp with hp | hp <;> nlinarith

/-- List of the four unsigned area products associated to `a₁² + b₁² = p²` and `a₂² + b₂² = q²`. -/
def twoPrimeAreas (a₁ b₁ p a₂ b₂ q : ℤ) : List ℤ :=
  [|P₁ p a₂ * Q₁ p b₂|, |P₂ q a₁ * Q₂ q b₁|,
   |P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂|, |P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂|]

/-- **Universal two-factor four-area obstruction.** No four pairwise distinct positive integers
`d₁, d₂, d₃, d₄` drawn from `twoPrimeAreas a₁ b₁ p a₂ b₂ q` (`0 < a₁, b₁, a₂, b₂`) can satisfy
`d₃ = d₁ + d₂` and `d₄ = d₁ - d₂ ∨ d₄ = d₂ - d₁`. -/
theorem two_prime_areas_no_four_sum_diff {a₁ b₁ p a₂ b₂ q d₁ d₂ d₃ d₄ : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (_hd₃ : 0 < d₃) (hd₄ : 0 < d₄)
    (_hne12 : d₁ ≠ d₂) (hne14 : d₁ ≠ d₄) (hne24 : d₂ ≠ d₄)
    (hsum3 : d₃ = d₁ + d₂) (hdiff4 : d₄ = d₁ - d₂ ∨ d₄ = d₂ - d₁)
    (hm1 : d₁ ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q)
    (hm2 : d₂ ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q)
    (hm3 : d₃ ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q)
    (hm4 : d₄ ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q) : False := by
  have hp2 : 0 < p ^ 2 := by nlinarith [sq_pos_of_pos ha₁, sq_pos_of_pos hb₁]
  have hq2 : 0 < q ^ 2 := by nlinarith [sq_pos_of_pos ha₂, sq_pos_of_pos hb₂]
  have habs1 : |P₁ p a₂ * Q₁ p b₂| = P₁ p a₂ * Q₁ p b₂ :=
    abs_of_pos (by rw [area_P₁_Q₁]; positivity)
  have habs2 : |P₂ q a₁ * Q₂ q b₁| = P₂ q a₁ * Q₂ q b₁ :=
    abs_of_pos (by rw [area_P₂_Q₂]; positivity)
  have hsq := sq_diff_abs_mul (area_sq_diff_P₁_P₂ h₁ h₂)
  have hsum_lt := abs_area₃_add_abs_area₄_lt ha₁ hb₁ ha₂ hb₂ h₁ h₂
  simp only [twoPrimeAreas, habs1, habs2, List.mem_cons, List.not_mem_nil, or_false]
    at hm1 hm2 hm3 hm4
  rcases hdiff4 with rfl | rfl
  · exact no_ordered_sum_diff_of_sq_diff_and_sum_lt hd₂ (by omega) (by omega) hsq hsum_lt
      hm1 hm2 (hsum3 ▸ hm3) hm4
  · have hsum3' : d₃ = d₂ + d₁ := by omega
    exact no_ordered_sum_diff_of_sq_diff_and_sum_lt hd₁ (by omega) (by omega) hsq hsum_lt
      hm2 hm1 (hsum3' ▸ hm3) hm4

private theorem nat_sub_pos_cast {a b d : ℕ} (hd : 0 < d) (h : d = a - b) :
    (d : ℤ) = (a : ℤ) - (b : ℤ) := by
  have hle : b ≤ a := by
    by_contra hgt
    have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  have hadd : d + b = a := by omega
  have hZ : ((d + b : ℕ) : ℤ) = (a : ℤ) := congrArg Nat.cast hadd
  push_cast at hZ
  linarith

/-- Bridge to `IsMagicSquareOfSquares`: if every ordered positive Pythagorean pair `(r, s)` with
`r² + s² = c²` has area `(r * s : ℤ)` in `twoPrimeAreas a₁ b₁ p a₂ b₂ q`, then no `3×3` magic
square of distinct positive squares has center `c²`. -/
theorem no_magic_square_of_areas_mem_two_prime {a₁ b₁ p a₂ b₂ q : ℤ} {c : ℕ}
    (hc : 0 < c) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    (hareas : ∀ r s : ℕ, 0 < r → r < s → r ^ 2 + s ^ 2 = c ^ 2 →
      ((r * s : ℕ) : ℤ) ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
      -, ⟨n12, -, n14, -, n24, -⟩, hsum, hdiff⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  have pos_prod : ∀ {r s : ℕ}, 0 < r → r < s → (0 : ℤ) < ((r * s : ℕ) : ℤ) :=
    fun hr hrs => by exact_mod_cast Nat.mul_pos hr (lt_trans hr hrs)
  have ne_prod : ∀ {r₁ s₁ r₂ s₂ : ℕ}, 2 * r₁ * s₁ ≠ 2 * r₂ * s₂ →
      ((r₁ * s₁ : ℕ) : ℤ) ≠ ((r₂ * s₂ : ℕ) : ℤ) := by
    intro r₁ s₁ r₂ s₂ hne heq
    have heqN : r₁ * s₁ = r₂ * s₂ := by exact_mod_cast heq
    exact hne (by calc 2 * r₁ * s₁ = 2 * (r₁ * s₁) := by ring
      _ = 2 * (r₂ * s₂) := by rw [heqN]
      _ = 2 * r₂ * s₂ := by ring)
  have hsumZ : ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ) + ((p₂ * q₂ : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have h4pos : 0 < p₄ * q₄ := Nat.mul_pos h4p (lt_trans h4p h4q)
  have hdiffZ := hdiff.imp (nat_sub_pos_cast h4pos) (nat_sub_pos_cast h4pos)
  exact two_prime_areas_no_four_sum_diff ha₁ hb₁ ha₂ hb₂ h₁ h₂
    (pos_prod h1p h1q) (pos_prod h2p h2q) (pos_prod h3p h3q) (pos_prod h4p h4q)
    (ne_prod n12) (ne_prod n14) (ne_prod n24) hsumZ hdiffZ
    (hareas p₁ q₁ h1p h1q h1c) (hareas p₂ q₂ h2p h2q h2c)
    (hareas p₃ q₃ h3p h3q h3c) (hareas p₄ q₄ h4p h4q h4c)

end MagicSquared.Gaussian.TwoPrimeAreaIdentities
