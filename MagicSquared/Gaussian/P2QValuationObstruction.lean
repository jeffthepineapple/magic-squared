import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Ultrametric
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Descent.CoprimeStepGCD
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Gaussian.P2QFourSubsetSyzygy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `c = p^2 * q` Seven-Triangle Parametrization & Step Valuation Obstruction (`P2QValuationObstruction`)

For any two distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`), `c = p^2 * q` is the minimal
exponent pattern `(2, 1)` surviving `PrimePowerImpossibility` and `SemiprimeCenterImpossibility`.

This module establishes the complete valuation and parametrization structure of `c = p^2 * q`:
1. **Explicit 7-Triangle Brahmagupta–Fibonacci Parametrization (`seven_p2q_norm_identities`,
   `seven_p2q_area_formulas`)**: Explicit integer leg formulas `(p2qP₁ .. p2qP₇, p2qQ₁ .. p2qQ₇)`
   from `a₁^2 + b₁^2 = p^2` and `a₂^2 + b₂^2 = q^2`, all `7` Pythagorean norm identities
   `P_k^2 + Q_k^2 = (p^2 * q)^2`, and exact agreement of `|P_k * Q_k|` with the 5-stratum catalog
   `p2qSevenAreas` (`2` primitives + `2` `p`-multiples + `1` `p^2`-multiple + `1` `q`-multiple +
   `1` `p * q`-multiple).
2. **Triangle-Level `p * q`-Multiple & `p^2`-Multiple Obstructions
   (`p2q_lucas_triangles_gcd_obstruction`)**: On any primitive magic square `R` with
   `R.r11 = p^2 * q` and `R.toSquare = lucasSquare C u v`, the `p * q`-multiple (`p ∣ gcd ∧ q ∣ gcd`)
   and the `p^2`-multiple (`p^2 ∣ gcd`) are both **forbidden**, `p`-multiple and `p^2`-multiple
   cannot co-occur (`countP (p ∣ gcd) = 1`), and `(T.map gcd).Perm [1, 1, p, q]`.
3. **Exact Joint `(vp_p, vp_q)` Step Valuation Theorem (`p2q_step_divisibility_and_obstructions`,
   `p2q_joint_step_valuation_perm`)**: Among the 4 Lucas steps `[u, v, u + v, u - v]`, no step is
   divisible by both `p` and `q`, no step is divisible by `p^3` (or `p^4`), and the joint
   `(vp_p, vp_q)` valuation list is a permutation of `[(0, 0), (0, 0), (2, 0), (0, vq)]` with
   `2 ≤ vq` (forcing `[vp p u, vp p v, vp p (u + v), vp p (u - v)].Perm [0, 0, 0, 2]`).
-/

namespace MagicSquared.Gaussian.P2QValuationObstruction

open MagicSquared.Ultrametric
open MagicSquared.Descent.CoprimeStepGCD
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.TwoPrimeGeneralStructure
open MagicSquared.Gaussian.P2QFourSubsetSyzygy

/-! ## Section 1: Explicit 7-Triangle Brahmagupta–Fibonacci Parametrization on `c = p^2 * q` -/

/-- Completely primitive pair #1 on `c = p^2 * q` from `(b₁^2 - a₁^2, 2*a₁*b₁)` × `(a₂, b₂)`. -/
def p2qP₁ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := P₃ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂
def p2qQ₁ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := Q₃ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂

/-- Completely primitive pair #2 on `c = p^2 * q` from `(b₁^2 - a₁^2, 2*a₁*b₁)` × `(a₂, b₂)`. -/
def p2qP₂ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := P₄ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂
def p2qQ₂ (a₁ b₁ a₂ b₂ : ℤ) : ℤ := Q₄ (b₁ ^ 2 - a₁ ^ 2) (2 * a₁ * b₁) a₂ b₂

/-- Pure `p`-multiple pair #1 on `c = p^2 * q` (`p *` primitive #1 of `p * q`). -/
def p2qP₃ (a₁ b₁ p a₂ b₂ : ℤ) : ℤ := p * P₃ a₁ b₁ a₂ b₂
def p2qQ₃ (a₁ b₁ p a₂ b₂ : ℤ) : ℤ := p * Q₃ a₁ b₁ a₂ b₂

/-- Pure `p`-multiple pair #2 on `c = p^2 * q` (`p *` primitive #2 of `p * q`). -/
def p2qP₄ (a₁ b₁ p a₂ b₂ : ℤ) : ℤ := p * P₄ a₁ b₁ a₂ b₂
def p2qQ₄ (a₁ b₁ p a₂ b₂ : ℤ) : ℤ := p * Q₄ a₁ b₁ a₂ b₂

/-- Pure `p^2`-multiple pair on `c = p^2 * q`. -/
def p2qP₅ (p a₂ : ℤ) : ℤ := p ^ 2 * a₂
def p2qQ₅ (p b₂ : ℤ) : ℤ := p ^ 2 * b₂

/-- Pure `q`-multiple pair on `c = p^2 * q`. -/
def p2qP₆ (a₁ b₁ q : ℤ) : ℤ := q * (b₁ ^ 2 - a₁ ^ 2)
def p2qQ₆ (a₁ b₁ q : ℤ) : ℤ := 2 * q * a₁ * b₁

/-- Joint `p * q`-multiple pair on `c = p^2 * q`. -/
def p2qP₇ (a₁ p q : ℤ) : ℤ := p * q * a₁
def p2qQ₇ (b₁ p q : ℤ) : ℤ := p * q * b₁

/-- **Seven Norm Identities on `c = p^2 * q`**:
From `a₁ ^ 2 + b₁ ^ 2 = p ^ 2` and `a₂ ^ 2 + b₂ ^ 2 = q ^ 2`, all `7` explicit Brahmagupta–Fibonacci
leg pairs `(p2qPₖ, p2qQₖ)` satisfy `Pₖ ^ 2 + Qₖ ^ 2 = (p ^ 2 * q) ^ 2`. -/
theorem seven_p2q_norm_identities {a₁ b₁ p a₂ b₂ q : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) :
    (p2qP₁ a₁ b₁ a₂ b₂) ^ 2 + (p2qQ₁ a₁ b₁ a₂ b₂) ^ 2 = (p ^ 2 * q) ^ 2 ∧
    (p2qP₂ a₁ b₁ a₂ b₂) ^ 2 + (p2qQ₂ a₁ b₁ a₂ b₂) ^ 2 = (p ^ 2 * q) ^ 2 ∧
    (p2qP₃ a₁ b₁ p a₂ b₂) ^ 2 + (p2qQ₃ a₁ b₁ p a₂ b₂) ^ 2 = (p ^ 2 * q) ^ 2 ∧
    (p2qP₄ a₁ b₁ p a₂ b₂) ^ 2 + (p2qQ₄ a₁ b₁ p a₂ b₂) ^ 2 = (p ^ 2 * q) ^ 2 ∧
    (p2qP₅ p a₂) ^ 2 + (p2qQ₅ p b₂) ^ 2 = (p ^ 2 * q) ^ 2 ∧
    (p2qP₆ a₁ b₁ q) ^ 2 + (p2qQ₆ a₁ b₁ q) ^ 2 = (p ^ 2 * q) ^ 2 ∧
    (p2qP₇ a₁ p q) ^ 2 + (p2qQ₇ b₁ p q) ^ 2 = (p ^ 2 * q) ^ 2 := by
  have hp4 : (b₁ ^ 2 - a₁ ^ 2) ^ 2 + (2 * a₁ * b₁) ^ 2 = (p ^ 2) ^ 2 := by
    calc (b₁ ^ 2 - a₁ ^ 2) ^ 2 + (2 * a₁ * b₁) ^ 2 = (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by ring
      _ = (p ^ 2) ^ 2 := by rw [h₁]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [p2qP₁, p2qQ₁]; exact sq_sum_P₃_Q₃ hp4 h₂
  · dsimp [p2qP₂, p2qQ₂]; exact sq_sum_P₄_Q₄ hp4 h₂
  · dsimp [p2qP₃, p2qQ₃]
    calc (p * P₃ a₁ b₁ a₂ b₂) ^ 2 + (p * Q₃ a₁ b₁ a₂ b₂) ^ 2
        = p ^ 2 * ((P₃ a₁ b₁ a₂ b₂) ^ 2 + (Q₃ a₁ b₁ a₂ b₂) ^ 2) := by ring
      _ = p ^ 2 * (p * q) ^ 2 := by rw [sq_sum_P₃_Q₃ h₁ h₂]
      _ = (p ^ 2 * q) ^ 2 := by ring
  · dsimp [p2qP₄, p2qQ₄]
    calc (p * P₄ a₁ b₁ a₂ b₂) ^ 2 + (p * Q₄ a₁ b₁ a₂ b₂) ^ 2
        = p ^ 2 * ((P₄ a₁ b₁ a₂ b₂) ^ 2 + (Q₄ a₁ b₁ a₂ b₂) ^ 2) := by ring
      _ = p ^ 2 * (p * q) ^ 2 := by rw [sq_sum_P₄_Q₄ h₁ h₂]
      _ = (p ^ 2 * q) ^ 2 := by ring
  · dsimp [p2qP₅, p2qQ₅]
    calc (p ^ 2 * a₂) ^ 2 + (p ^ 2 * b₂) ^ 2 = p ^ 4 * (a₂ ^ 2 + b₂ ^ 2) := by ring
      _ = p ^ 4 * q ^ 2 := by rw [h₂]
      _ = (p ^ 2 * q) ^ 2 := by ring
  · dsimp [p2qP₆, p2qQ₆]
    calc (q * (b₁ ^ 2 - a₁ ^ 2)) ^ 2 + (2 * q * a₁ * b₁) ^ 2
        = q ^ 2 * ((b₁ ^ 2 - a₁ ^ 2) ^ 2 + (2 * a₁ * b₁) ^ 2) := by ring
      _ = q ^ 2 * (p ^ 2) ^ 2 := by rw [hp4]
      _ = (p ^ 2 * q) ^ 2 := by ring
  · dsimp [p2qP₇, p2qQ₇]
    calc (p * q * a₁) ^ 2 + (p * q * b₁) ^ 2 = p ^ 2 * q ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by ring
      _ = p ^ 2 * q ^ 2 * p ^ 2 := by rw [h₁]
      _ = (p ^ 2 * q) ^ 2 := by ring

/-- **Seven Area Identities on `c = p^2 * q`**:
For `0 ≤ a₁ ≤ b₁` and `0 ≤ a₂, b₂`, the unsigned products `|p2qPₖ * p2qQₖ|` of the `7` explicit
Brahmagupta–Fibonacci pairs equal the `7` closed-form area functions `p2qSevenAreas`. -/
theorem seven_p2q_area_formulas {a₁ b₁ p a₂ b₂ q : ℤ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    [|p2qP₁ a₁ b₁ a₂ b₂ * p2qQ₁ a₁ b₁ a₂ b₂|,
     |p2qP₂ a₁ b₁ a₂ b₂ * p2qQ₂ a₁ b₁ a₂ b₂|,
     |p2qP₃ a₁ b₁ p a₂ b₂ * p2qQ₃ a₁ b₁ p a₂ b₂|,
     |p2qP₄ a₁ b₁ p a₂ b₂ * p2qQ₄ a₁ b₁ p a₂ b₂|,
     |p2qP₅ p a₂ * p2qQ₅ p b₂|,
     |p2qP₆ a₁ b₁ q * p2qQ₆ a₁ b₁ q|,
     |p2qP₇ a₁ p q * p2qQ₇ b₁ p q|] = p2qSevenAreas a₁ b₁ p a₂ b₂ q := by
  have hb₁ : 0 ≤ b₁ := le_trans ha₁ hab₁
  have hdiff_nn : 0 ≤ b₁ ^ 2 - a₁ ^ 2 := by nlinarith
  have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
  have hp3 : |p2qP₃ a₁ b₁ p a₂ b₂ * p2qQ₃ a₁ b₁ p a₂ b₂| = areaPMult₁ a₁ b₁ p a₂ b₂ := by
    dsimp only [p2qP₃, p2qQ₃, areaPMult₁]
    have e : p * P₃ a₁ b₁ a₂ b₂ * (p * Q₃ a₁ b₁ a₂ b₂) =
        p ^ 2 * (P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) := by ring
    rw [e, abs_mul, abs_of_nonneg hp2_nn]
  have hp4 : |p2qP₄ a₁ b₁ p a₂ b₂ * p2qQ₄ a₁ b₁ p a₂ b₂| = areaPMult₂ a₁ b₁ p a₂ b₂ := by
    dsimp only [p2qP₄, p2qQ₄, areaPMult₂]
    have e : p * P₄ a₁ b₁ a₂ b₂ * (p * Q₄ a₁ b₁ a₂ b₂) =
        p ^ 2 * (P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) := by ring
    rw [e, abs_mul, abs_of_nonneg hp2_nn]
  have hp5 : |p2qP₅ p a₂ * p2qQ₅ p b₂| = areaP2Mult p a₂ b₂ := by
    dsimp only [p2qP₅, p2qQ₅, areaP2Mult]
    have e : p ^ 2 * a₂ * (p ^ 2 * b₂) = p ^ 4 * a₂ * b₂ := by ring
    rw [e, abs_of_nonneg (by positivity)]
  have hp6 : |p2qP₆ a₁ b₁ q * p2qQ₆ a₁ b₁ q| = areaQMult a₁ b₁ q := by
    dsimp only [p2qP₆, p2qQ₆, areaQMult]
    have e : q * (b₁ ^ 2 - a₁ ^ 2) * (2 * q * a₁ * b₁) =
        2 * q ^ 2 * a₁ * b₁ * (b₁ ^ 2 - a₁ ^ 2) := by ring
    rw [e, abs_of_nonneg (mul_nonneg (by positivity) hdiff_nn)]
  have hp7 : |p2qP₇ a₁ p q * p2qQ₇ b₁ p q| = areaPQMult a₁ b₁ p q := by
    dsimp only [p2qP₇, p2qQ₇, areaPQMult]
    have e : p * q * a₁ * (p * q * b₁) = p ^ 2 * q ^ 2 * a₁ * b₁ := by ring
    rw [e, abs_of_nonneg (by positivity)]
  simp only [p2qSevenAreas, p2qP₁, p2qQ₁, p2qP₂, p2qQ₂, areaPrim₁, areaPrim₂,
    hp3, hp4, hp5, hp6, hp7]

/-! ## Section 2: Combinatorial Permutation Helpers for 4-Element Stratifications -/

private theorem perm3_cases {α : Type*} (x y : α) :
    [x, x, y].Perm [x, x, y] ∧
    [x, y, x].Perm [x, x, y] ∧
    [y, x, x].Perm [x, x, y] := by
  have h2 : [x, y, x].Perm [x, x, y] := List.Perm.cons x (List.Perm.swap x y [])
  exact ⟨List.Perm.refl _, h2, (List.Perm.swap x y [x]).trans h2⟩

private theorem move4_z {α : Type*} (a b c z : α) :
    [a, b, c, z].Perm [a, b, c, z] ∧
    [a, b, z, c].Perm [a, b, c, z] ∧
    [a, z, b, c].Perm [a, b, c, z] ∧
    [z, a, b, c].Perm [a, b, c, z] := by
  have h3 : [a, b, z, c].Perm [a, b, c, z] :=
    List.Perm.cons a (List.Perm.cons b (List.Perm.swap c z []))
  have h2 : [a, z, b, c].Perm [a, b, c, z] :=
    (List.Perm.cons a (List.Perm.swap b z [c])).trans h3
  exact ⟨List.Perm.refl _, h3, h2, (List.Perm.swap a z [b, c]).trans h2⟩

private theorem perm4_of_disjoint_flags {α : Type*} (x y z : α)
    {b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : Bool}
    (hb : (if b₁ then 1 else 0) + (if b₂ then 1 else 0) +
          (if b₃ then 1 else 0) + (if b₄ then 1 else 0) = 1)
    (hc : (if c₁ then 1 else 0) + (if c₂ then 1 else 0) +
          (if c₃ then 1 else 0) + (if c₄ then 1 else 0) = 1)
    (hd₁ : !(b₁ && c₁) = true) (hd₂ : !(b₂ && c₂) = true)
    (hd₃ : !(b₃ && c₃) = true) (hd₄ : !(b₄ && c₄) = true) :
    [if b₁ then y else if c₁ then z else x,
     if b₂ then y else if c₂ then z else x,
     if b₃ then y else if c₃ then z else x,
     if b₄ then y else if c₄ then z else x].Perm [x, x, y, z] := by
  have one_hot : ∀ {u₁ u₂ u₃ u₄ : Bool},
      (if u₁ then 1 else 0) + (if u₂ then 1 else 0) +
      (if u₃ then 1 else 0) + (if u₄ then 1 else 0) = 1 →
      (u₁ = true ∧ u₂ = false ∧ u₃ = false ∧ u₄ = false) ∨
      (u₁ = false ∧ u₂ = true ∧ u₃ = false ∧ u₄ = false) ∨
      (u₁ = false ∧ u₂ = false ∧ u₃ = true ∧ u₄ = false) ∨
      (u₁ = false ∧ u₂ = false ∧ u₃ = false ∧ u₄ = true) := by
    intro u₁ u₂ u₃ u₄ h
    cases u₁ <;> cases u₂ <;> cases u₃ <;> cases u₄ <;> simp_all
  obtain ⟨_, p2, p3⟩ := perm3_cases x y
  rcases one_hot hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  rcases one_hot hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  simp only [Bool.and_self, Bool.not_true, ite_true, ite_false] at hd₁ hd₂ hd₃ hd₄ ⊢ <;>
  first
  | contradiction
  | exact List.Perm.refl _
  | exact (move4_z x x y z).2.1
  | exact (move4_z x x y z).2.2.1
  | exact (move4_z x x y z).2.2.2
  | exact p2.append_right [z]
  | exact (move4_z x y x z).2.1.trans (p2.append_right [z])
  | exact (move4_z x y x z).2.2.1.trans (p2.append_right [z])
  | exact (move4_z x y x z).2.2.2.trans (p2.append_right [z])
  | exact p3.append_right [z]
  | exact (move4_z y x x z).2.1.trans (p3.append_right [z])
  | exact (move4_z y x x z).2.2.1.trans (p3.append_right [z])
  | exact (move4_z y x x z).2.2.2.trans (p3.append_right [z])

/-! ## Section 3: Triangle-Level `p * q`-Multiple & `p^2`-Multiple Obstructions on `c = p^2 * q` -/

private theorem abs_combo4 (α β : ℤ) :
    (|α + β| = |α| + |β| ∧ (|α - β| + |β| = |α| ∨ |α - β| + |α| = |β|)) ∨
    (|α - β| = |α| + |β| ∧ (|α + β| + |β| = |α| ∨ |α + β| + |α| = |β|)) := by
  rcases abs_cases α with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases β with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (α + β) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (α - β) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  first
  | (exfalso; linarith)
  | (left; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (left; exact ⟨by linarith, Or.inr (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inr (by linarith)⟩)

private theorem dvd_p2_q_proper_cases {g p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hg : g ∣ p ^ 2 * q) (hlt : g < p ^ 2 * q) :
    g = 1 ∨ g = p ∨ g = p ^ 2 ∨ g = q ∨ g = p * q := by
  have dvd_p2 : ∀ {d : ℕ}, d ∣ p ^ 2 → d = 1 ∨ d = p ∨ d = p ^ 2 := by
    intro d hd
    rcases hp.eq_one_or_self_of_dvd (Nat.gcd d p) (Nat.gcd_dvd_right d p) with h1 | hp'
    · have hcop : Nat.Coprime d p := h1
      have hd1 : d ∣ 1 := (hcop.pow_right 2).dvd_of_dvd_mul_left (by simpa using hd)
      exact Or.inl (Nat.eq_one_of_dvd_one hd1)
    · obtain ⟨d', rfl⟩ := hp' ▸ Nat.gcd_dvd_left d p
      have hd'p : d' ∣ p := (mul_dvd_mul_iff_left hp.ne_zero).mp (by rwa [sq] at hd)
      rcases hp.eq_one_or_self_of_dvd d' hd'p with rfl | hd'eq
      · exact Or.inr (Or.inl (mul_one p))
      · rw [hd'eq]; exact Or.inr (Or.inr (sq p).symm)
  rcases hq.eq_one_or_self_of_dvd (Nat.gcd g q) (Nat.gcd_dvd_right g q) with hq1 | hqq
  · have hcop : Nat.Coprime g q := hq1
    rcases dvd_p2 (hcop.dvd_of_dvd_mul_right hg) with rfl | hgeq | hgeq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hgeq)
    · exact Or.inr (Or.inr (Or.inl hgeq))
  · obtain ⟨g', rfl⟩ := hqq ▸ Nat.gcd_dvd_left g q
    have hg'p2 : g' ∣ p ^ 2 := (mul_dvd_mul_iff_left hq.ne_zero).mp (by rwa [mul_comm (p ^ 2) q] at hg)
    rcases dvd_p2 hg'p2 with rfl | hg'eq | hg'eq
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mul_one q))))
    · rw [hg'eq]; exact Or.inr (Or.inr (Or.inr (Or.inr (mul_comm q p))))
    · rw [hg'eq] at hlt; exfalso; linarith

/-- **Triangle-Level `c = p^2 * q` GCD Obstruction & `[1, 1, p, q]` Multiset Law**:
In any primitive `R : RootSquare3x3` with `R.r11 = p ^ 2 * q` (`p ≠ q` primes),
`R.toSquare = lucasSquare C u v`, and Lucas-step triangles `T = [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]`:
1. **Forbidden `p * q`-multiple**: `∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2)` and
   `∀ x ∈ T, Nat.gcd x.1 x.2 ≠ p * q`;
2. **Mutual exclusion of `p`-multiples & `p^2`-multiples**: `T.countP (p ∣ gcd) = 1`;
3. **Forbidden `p^2`-multiple**: `∀ x ∈ T, ¬ p ^ 2 ∣ Nat.gcd x.1 x.2`;
4. **Exact GCD multiset**: `(T.map (fun x => Nat.gcd x.1 x.2)).Perm [1, 1, p, q]`. -/
theorem p2q_lucas_triangles_gcd_obstruction {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    (h1p : 0 < p₁) (h1q : p₁ < q₁) (h1c : p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2)
    (h2p : 0 < p₂) (h2q : p₂ < q₂) (h2c : p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2)
    (h3p : 0 < p₃) (h3q : p₃ < q₃) (h3c : p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2)
    (h4p : 0 < p₄) (h4q : p₄ < q₄) (h4c : p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2)
    (h1s : 2 * (p₁ : ℤ) * q₁ = |u|) (h2s : 2 * (p₂ : ℤ) * q₂ = |v|)
    (h3s : 2 * (p₃ : ℤ) * q₃ = |u + v|) (h4s : 2 * (p₄ : ℤ) * q₄ = |u - v|) :
    let T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
    (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2)) ∧
    (∀ x ∈ T, Nat.gcd x.1 x.2 ≠ p * q) ∧
    T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2)) = 1 ∧
    T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2)) = 1 ∧
    (∀ x ∈ T, ¬ p ^ 2 ∣ Nat.gcd x.1 x.2) ∧
    (T.map (fun x => Nat.gcd x.1 x.2)).Perm [1, 1, p, q] := by
  intro T
  have hcen21 : R.r11 = p ^ 2 * q ^ 1 := by simpa using hcen
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hp1 : p % 4 = 1 := hmod p hp (hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _)
  have hq1 : q % 4 = 1 := hmod q hq (hcen ▸ dvd_mul_left q (p ^ 2))
  have hmain := primitive_two_prime_power_lucas_triangles hp hq hpq (by decide) (by decide)
    R hpos hprim hmag hcen21 hluc h1p h1q h1c h2p h2q h2c h3p h3q h3c h4p h4q h4c h1s h2s h3s h4s
  have hc_p := hmain.2.2.2.1
  obtain ⟨y_p, -, hy_p_u⟩ := hmain.2.2.2.2.1
  have hc_q := hmain.2.2.2.2.2.1
  have hno_pq := hmain.2.2.2.2.2.2.2
  clear hmain
  have hcnt_p_only : T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2)) = 1 := by
    have hcongr : T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2)) =
        T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) := by
      refine List.countP_congr (fun x hx => ?_)
      simp only [decide_eq_true_eq]
      exact ⟨fun hp_x => ⟨hp_x, fun hq_x => hno_pq x hx ⟨hp_x, hq_x⟩⟩, fun h => h.1⟩
    exact hcongr.trans hc_p
  have hcnt_q_only : T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2)) = 1 := by
    have hcongr : T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2)) =
        T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) := by
      refine List.countP_congr (fun x hx => ?_)
      simp only [decide_eq_true_eq]
      exact ⟨fun hq_x => ⟨hq_x, fun hp_x => hno_pq x hx ⟨hp_x, hq_x⟩⟩, fun h => h.1⟩
    exact hcongr.trans hc_q
  have hne_pq : ∀ x ∈ T, Nat.gcd x.1 x.2 ≠ p * q := fun x hx heq =>
    hno_pq x hx ⟨heq ▸ dvd_mul_right p q, heq ▸ dvd_mul_left q p⟩
  have hT_props : ∀ x ∈ T, 0 < x.1 ∧ x.1 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = (p ^ 2 * q) ^ 2 := by
    intro x hx; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨h1p, h1q, hcen ▸ h1c⟩
    · exact ⟨h2p, h2q, hcen ▸ h2c⟩
    · exact ⟨h3p, h3q, hcen ▸ h3c⟩
    · exact ⟨h4p, h4q, hcen ▸ h4c⟩
  have hno_p2 : ∀ x₀ ∈ T, ¬ p ^ 2 ∣ Nat.gcd x₀.1 x₀.2 := by
    intro x₀ hx₀ hp2_x₀
    obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hab₁, hpy₁, _⟩, -⟩ :=
      existsUnique_prime_power_primitive_pair hp hp1 (by decide : 1 ≤ 1)
    obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hab₂, hpy₂, _⟩, -⟩ :=
      existsUnique_prime_power_primitive_pair hq hq1 (by decide : 1 ≤ 1)
    dsimp only at ha₁ hab₁ hpy₁ ha₂ hab₂ hpy₂
    have h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2 := by simpa using hpy₁
    have h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2 := by simpa using hpy₂
    have hp_x₀ : p ∣ Nat.gcd x₀.1 x₀.2 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_x₀
    have huniq_p : ∀ x ∈ T, p ∣ Nat.gcd x.1 x.2 → x = x₀ := by
      intro x hx hp_x
      have hx_eq := hy_p_u x ⟨hx, hp_x, fun hq_x => hno_pq x hx ⟨hp_x, hq_x⟩⟩
      have hx0_eq := hy_p_u x₀ ⟨hx₀, hp_x₀, fun hq_x => hno_pq x₀ hx₀ ⟨hp_x₀, hq_x⟩⟩
      exact hx_eq.trans hx0_eq.symm
    have hmem_two : ∀ x ∈ T, ((x.1 * x.2 : ℕ) : ℤ) ∈
        twoPrimeAreas ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) (2 * (a₁ : ℤ) * b₁)
          ((p ^ 2 : ℕ) : ℤ) (a₂ : ℤ) (b₂ : ℤ) (q : ℤ) := by
      intro x hx
      obtain ⟨hx1, hx2, hxc⟩ := hT_props x hx
      rcases p2q_pythagorean_gcd_and_seven_areas hp hq hpq hp1 hq1 ha₁ hab₁ h₁ ha₂ hab₂ h₂
          hx1 hx2 hxc with ⟨_, hor⟩ | ⟨hgp, _⟩ | ⟨_, ha_p2⟩ | ⟨_, ha_q⟩ | ⟨hgpq, _⟩
      · rcases hor with e | e
        · dsimp only [areaPrim₁] at e
          simp only [twoPrimeAreas, e, List.mem_cons, true_or, or_true]
        · dsimp only [areaPrim₂] at e
          simp only [twoPrimeAreas, e, List.mem_cons, true_or, or_true]
      · exfalso
        have hxeq := huniq_p x hx (hgp ▸ dvd_rfl)
        rw [← hxeq, hgp] at hp2_x₀
        have hle := Nat.le_of_dvd hp.pos hp2_x₀
        have hlt : p < p ^ 2 := by
          calc p = p * 1 := (mul_one p).symm
            _ < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
            _ = p ^ 2 := (sq p).symm
        omega
      · have ep2 : areaP2Mult (p : ℤ) a₂ b₂ = |P₁ ((p ^ 2 : ℕ) : ℤ) a₂ * Q₁ ((p ^ 2 : ℕ) : ℤ) b₂| := by
          dsimp only [areaP2Mult, P₁, Q₁]
          have e : ((p ^ 2 : ℕ) : ℤ) * a₂ * (((p ^ 2 : ℕ) : ℤ) * b₂) =
              (p : ℤ) ^ 4 * a₂ * b₂ := by push_cast; ring
          have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 4 * a₂ * b₂ :=
            mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) 4)
              (Nat.cast_nonneg a₂)) (Nat.cast_nonneg b₂)
          rw [e, abs_of_nonneg hnn]
        rw [ep2] at ha_p2
        simp only [twoPrimeAreas, ha_p2, List.mem_cons, true_or, or_true]
      · have hba_nn : (0 : ℤ) ≤ (b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2 := by
          have hlt_ab : a₁ ^ 2 ≤ b₁ ^ 2 := Nat.pow_le_pow_left (le_of_lt hab₁) 2
          exact sub_nonneg.mpr (by exact_mod_cast hlt_ab)
        have eq_q : areaQMult (a₁ : ℤ) b₁ q =
            |P₂ (q : ℤ) ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) * Q₂ (q : ℤ) (2 * (a₁ : ℤ) * b₁)| := by
          dsimp only [areaQMult, P₂, Q₂]
          have e : (q : ℤ) * ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) * ((q : ℤ) * (2 * (a₁ : ℤ) * b₁)) =
              2 * (q : ℤ) ^ 2 * a₁ * b₁ * ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) := by ring
          have hnn : (0 : ℤ) ≤ 2 * (q : ℤ) ^ 2 * a₁ * b₁ * ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by decide) (sq_nonneg _))
              (Nat.cast_nonneg a₁)) (Nat.cast_nonneg b₁)) hba_nn
          rw [e, abs_of_nonneg hnn]
        rw [eq_q] at ha_q
        simp only [twoPrimeAreas, ha_q, List.mem_cons, true_or, or_true]
      · exact (hne_pq x hx hgpq).elim
    obtain ⟨hnd_s, _⟩ := lucas_four_steps_distinct C u v (hluc ▸ hmag.2.1)
    have step_nat : ∀ {A B : ℕ} {d : ℤ}, 2 * (A : ℤ) * B = |d| →
        ((A * B : ℕ) : ℤ) * 2 = |d| := by
      intro A B d hs; rw [← hs]; push_cast; ring
    have ne_area : ∀ {A₁ B₁ A₂ B₂ : ℕ} {d₁ d₂ : ℤ},
        2 * (A₁ : ℤ) * B₁ = |d₁| → 2 * (A₂ : ℤ) * B₂ = |d₂| → d₁.natAbs ≠ d₂.natAbs →
        ((A₁ * B₁ : ℕ) : ℤ) ≠ ((A₂ * B₂ : ℕ) : ℤ) := by
      intro A₁ B₁ A₂ B₂ d₁ d₂ hs₁ hs₂ hne heq
      apply hne
      have hZ : ((d₁.natAbs : ℕ) : ℤ) = ((d₂.natAbs : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs, ← hs₁, ← hs₂]
        have := congrArg (fun z : ℤ => 2 * z) heq; push_cast at this ⊢; linarith
      exact Nat.cast_inj.mp hZ
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true] at hnd_s
    obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, _⟩ := hnd_s
    have hx₁_pos : (0 : ℤ) < (b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2 := by
      have hlt_ab : a₁ ^ 2 < b₁ ^ 2 := Nat.pow_lt_pow_left hab₁ (by decide : 2 ≠ 0)
      exact sub_pos.mpr (by exact_mod_cast hlt_ab)
    have hy₁_pos : (0 : ℤ) < 2 * (a₁ : ℤ) * b₁ :=
      mul_pos (mul_pos (by decide) (Int.ofNat_pos.mpr ha₁))
        (Int.ofNat_pos.mpr (lt_trans ha₁ hab₁))
    have hp4Z : ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) ^ 2 + (2 * (a₁ : ℤ) * b₁) ^ 2 =
        (((p ^ 2 : ℕ) : ℤ)) ^ 2 := by
      have h1Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast h₁
      calc ((b₁ : ℤ) ^ 2 - (a₁ : ℤ) ^ 2) ^ 2 + (2 * (a₁ : ℤ) * b₁) ^ 2
          = ((a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2) ^ 2 := by ring
        _ = (p : ℤ) ^ 2 ^ 2 := by rw [h1Z]; ring
        _ = (((p ^ 2 : ℕ) : ℤ)) ^ 2 := by push_cast; ring
    have s1 := step_nat h1s; have s2 := step_nat h2s
    have s3 := step_nat h3s; have s4 := step_nat h4s
    rcases abs_combo4 u v with ⟨hsum, hdiff⟩ | ⟨hsum, hdiff⟩
    · exact two_prime_areas_no_four_sum_diff hx₁_pos hy₁_pos
        (Int.ofNat_pos.mpr ha₂) (Int.ofNat_pos.mpr (lt_trans ha₂ hab₂))
        hp4Z (by exact_mod_cast h₂)
        (by exact_mod_cast Nat.mul_pos h1p (lt_trans h1p h1q))
        (by exact_mod_cast Nat.mul_pos h2p (lt_trans h2p h2q))
        (by exact_mod_cast Nat.mul_pos h3p (lt_trans h3p h3q))
        (by exact_mod_cast Nat.mul_pos h4p (lt_trans h4p h4q))
        (ne_area h1s h2s n12) (ne_area h1s h4s n14) (ne_area h2s h4s n24)
        (by linarith)
        (hdiff.imp (fun h => by linarith) (fun h => by linarith))
        (hmem_two (p₁, q₁) (by simp [T])) (hmem_two (p₂, q₂) (by simp [T]))
        (hmem_two (p₃, q₃) (by simp [T])) (hmem_two (p₄, q₄) (by simp [T]))
    · exact two_prime_areas_no_four_sum_diff hx₁_pos hy₁_pos
        (Int.ofNat_pos.mpr ha₂) (Int.ofNat_pos.mpr (lt_trans ha₂ hab₂))
        hp4Z (by exact_mod_cast h₂)
        (by exact_mod_cast Nat.mul_pos h1p (lt_trans h1p h1q))
        (by exact_mod_cast Nat.mul_pos h2p (lt_trans h2p h2q))
        (by exact_mod_cast Nat.mul_pos h4p (lt_trans h4p h4q))
        (by exact_mod_cast Nat.mul_pos h3p (lt_trans h3p h3q))
        (ne_area h1s h2s n12) (ne_area h1s h3s n13) (ne_area h2s h3s n23)
        (by linarith)
        (hdiff.imp (fun h => by linarith) (fun h => by linarith))
        (hmem_two (p₁, q₁) (by simp [T])) (hmem_two (p₂, q₂) (by simp [T]))
        (hmem_two (p₄, q₄) (by simp [T])) (hmem_two (p₃, q₃) (by simp [T]))
  have hgcd_val : ∀ x ∈ T, Nat.gcd x.1 x.2 =
      if decide (p ∣ Nat.gcd x.1 x.2) then p
      else if decide (q ∣ Nat.gcd x.1 x.2) then q else 1 := by
    intro x hx
    obtain ⟨hx1, hx2, hxc⟩ := hT_props x hx
    have hg_lt : Nat.gcd x.1 x.2 < p ^ 2 * q := by
      have hB_lt : x.2 < p ^ 2 * q := by
        by_contra hge
        have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
        have : 0 < x.1 ^ 2 := pow_pos hx1 2
        omega
      exact lt_of_le_of_lt (Nat.le_of_dvd (lt_trans hx1 hx2) (Nat.gcd_dvd_right x.1 x.2)) hB_lt
    have hg_dvd : Nat.gcd x.1 x.2 ∣ p ^ 2 * q := by
      have hsq : (Nat.gcd x.1 x.2) ^ 2 ∣ (p ^ 2 * q) ^ 2 :=
        hxc ▸ dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x.1 x.2) 2)
          (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x.1 x.2) 2)
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
    rcases dvd_p2_q_proper_cases hp hq hg_dvd hg_lt with hg | hg | hg | hg | hg
    · rw [hg]; simp [hp.not_dvd_one, hq.not_dvd_one]
    · rw [hg]; simp
    · exact (hno_p2 x hx (hg ▸ dvd_rfl)).elim
    · have hnpq : ¬ p ∣ q := fun hd =>
        hpq ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
      rw [hg]; simp [hnpq]
    · exact (hne_pq x hx hg).elim
  have hb_sum : (if decide (p ∣ Nat.gcd p₁ q₁) then 1 else 0) +
      (if decide (p ∣ Nat.gcd p₂ q₂) then 1 else 0) +
      (if decide (p ∣ Nat.gcd p₃ q₃) then 1 else 0) +
      (if decide (p ∣ Nat.gcd p₄ q₄) then 1 else 0) = 1 := by
    simp only [T, List.countP_cons, List.countP_nil] at hcnt_p_only; omega
  have hc_sum : (if decide (q ∣ Nat.gcd p₁ q₁) then 1 else 0) +
      (if decide (q ∣ Nat.gcd p₂ q₂) then 1 else 0) +
      (if decide (q ∣ Nat.gcd p₃ q₃) then 1 else 0) +
      (if decide (q ∣ Nat.gcd p₄ q₄) then 1 else 0) = 1 := by
    simp only [T, List.countP_cons, List.countP_nil] at hcnt_q_only; omega
  have hd_disj : ∀ x ∈ T,
      !(decide (p ∣ Nat.gcd x.1 x.2) && decide (q ∣ Nat.gcd x.1 x.2)) = true := by
    intro x hx; simp [hno_pq x hx]
  have hperm_gcd : (T.map (fun x => Nat.gcd x.1 x.2)).Perm [1, 1, p, q] := by
    have hlist : T.map (fun x => Nat.gcd x.1 x.2) =
        [if decide (p ∣ Nat.gcd p₁ q₁) then p else if decide (q ∣ Nat.gcd p₁ q₁) then q else 1,
         if decide (p ∣ Nat.gcd p₂ q₂) then p else if decide (q ∣ Nat.gcd p₂ q₂) then q else 1,
         if decide (p ∣ Nat.gcd p₃ q₃) then p else if decide (q ∣ Nat.gcd p₃ q₃) then q else 1,
         if decide (p ∣ Nat.gcd p₄ q₄) then p else if decide (q ∣ Nat.gcd p₄ q₄) then q else 1] := by
      dsimp only [T, List.map_cons, List.map_nil]
      rw [← hgcd_val (p₁, q₁) (by simp [T]), ← hgcd_val (p₂, q₂) (by simp [T]),
          ← hgcd_val (p₃, q₃) (by simp [T]), ← hgcd_val (p₄, q₄) (by simp [T])]
    rw [hlist]
    exact perm4_of_disjoint_flags 1 p q hb_sum hc_sum
      (hd_disj (p₁, q₁) (by simp [T])) (hd_disj (p₂, q₂) (by simp [T]))
      (hd_disj (p₃, q₃) (by simp [T])) (hd_disj (p₄, q₄) (by simp [T]))
  exact ⟨hno_pq, hne_pq, hcnt_p_only, hcnt_q_only, hno_p2, hperm_gcd⟩

/-! ## Section 4: Exact Step-Level `(vp_p, vp_q)` Valuation Laws on `[u, v, u + v, u - v]` -/

/-- **Exact `p`-adic Valuation `vp p d = 2` for Pure `p`-Multiple Triangles on `c = p^2 * q`**:
Because `p` still divides the reduced hypotenuse `p * q` after dividing out `Nat.gcd A B = p`,
neither reduced leg `A / p` nor `B / p` is divisible by `p`, locking `vp p d = 2`! -/
theorem vp_p_eq_two_of_gcd_eq_p {p q A B : ℕ} {d : ℤ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (_hA : 0 < A)
    (hpy : A ^ 2 + B ^ 2 = (p ^ 2 * q) ^ 2) (hgcd : Nat.gcd A B = p)
    (hd0 : d ≠ 0) (hs : 2 * (A : ℤ) * B = |d|) :
    vp p d = 2 := by
  have hdA : p ∣ A := hgcd ▸ Nat.gcd_dvd_left A B
  have hdB : p ∣ B := hgcd ▸ Nat.gcd_dvd_right A B
  obtain ⟨A', hAeq⟩ := hdA
  obtain ⟨B', hBeq⟩ := hdB
  have hpy' : A' ^ 2 + B' ^ 2 = (p * q) ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    calc p ^ 2 * (A' ^ 2 + B' ^ 2) = (p * A') ^ 2 + (p * B') ^ 2 := by ring
      _ = A ^ 2 + B ^ 2 := by rw [← hAeq, ← hBeq]
      _ = (p ^ 2 * q) ^ 2 := hpy
      _ = p ^ 2 * (p * q) ^ 2 := by ring
  have hcop' : Nat.gcd A' B' = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← Nat.gcd_mul_left, ← hAeq, ← hBeq, hgcd, mul_one]
  have hnpA' : ¬ p ∣ A' := fun hd =>
    hp.not_dvd_one (hcop' ▸ (prime_dvd_left_iff_dvd_gcd hp (dvd_mul_right p q) hpy').mp hd)
  have hnpB' : ¬ p ∣ B' := fun hd => by
    have hcopB : Nat.gcd B' A' = 1 := Nat.gcd_comm B' A' ▸ hcop'
    exact hp.not_dvd_one
      (hcopB ▸ (prime_dvd_left_iff_dvd_gcd hp (dvd_mul_right p q) (by linarith)).mp hd)
  have hnp2 : ¬ p ∣ 2 := fun h2 =>
    (Nat.prime_two.eq_one_or_self_of_dvd p h2).elim hp.ne_one hp2
  have hnp_prod : ¬ p ∣ 2 * A' * B' := fun hd => by
    rcases hp.dvd_mul.mp hd with hd2A | hdB'
    · rcases hp.dvd_mul.mp hd2A with hd2 | hdA'
      · exact hnp2 hd2
      · exact hnpA' hdA'
    · exact hnpB' hdB'
  have hp2_abs : (p : ℤ) ^ 2 ∣ |d| := by
    rw [← hs, hAeq, hBeq]
    refine ⟨2 * (A' : ℤ) * B', ?_⟩; push_cast; ring
  have hp2_d : (p : ℤ) ^ 2 ∣ d := by
    rcases abs_choice d with e | e <;> rw [e] at hp2_abs
    · exact hp2_abs
    · exact dvd_neg.mp hp2_abs
  have hle2 : 2 ≤ vp p d := (pow_dvd_iff_le_vp hp hd0 2).mp hp2_d
  have hnot3 : ¬ 3 ≤ vp p d := by
    intro hle3
    have hp3_d : (p : ℤ) ^ 3 ∣ d := (pow_dvd_iff_le_vp hp hd0 3).mpr hle3
    have hp3_abs : (p : ℤ) ^ 3 ∣ |d| := by
      rcases abs_choice d with e | e <;> rw [e]
      · exact hp3_d
      · exact dvd_neg.mpr hp3_d
    have hnat_eq : d.natAbs = p ^ 2 * (2 * A' * B') := by
      have hZ : ((d.natAbs : ℕ) : ℤ) = ((p ^ 2 * (2 * A' * B') : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, ← hs, hAeq, hBeq]; push_cast; ring
      exact Nat.cast_inj.mp hZ
    have hp3_nat : p ^ 3 ∣ d.natAbs := by
      apply Int.ofNat_dvd.mp
      push_cast; exact hp3_abs
    rw [hnat_eq, show p ^ 3 = p ^ 2 * p by ring] at hp3_nat
    exact hnp_prod (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) hp3_nat)
  omega

private theorem countP_cop_of_disjoint {p q : ℕ} {d₁ d₂ d₃ d₄ : ℤ}
    (hp : [d₁, d₂, d₃, d₄].countP (fun d => decide ((p : ℤ) ∣ d)) = 1)
    (hq : [d₁, d₂, d₃, d₄].countP (fun d => decide ((q : ℤ) ∣ d)) = 1)
    (h₁ : ¬ ((p : ℤ) ∣ d₁ ∧ (q : ℤ) ∣ d₁))
    (h₂ : ¬ ((p : ℤ) ∣ d₂ ∧ (q : ℤ) ∣ d₂))
    (h₃ : ¬ ((p : ℤ) ∣ d₃ ∧ (q : ℤ) ∣ d₃))
    (h₄ : ¬ ((p : ℤ) ∣ d₄ ∧ (q : ℤ) ∣ d₄)) :
    [d₁, d₂, d₃, d₄].countP (fun d => decide (¬ (p : ℤ) ∣ d ∧ ¬ (q : ℤ) ∣ d)) = 2 := by
  have eq_b : ∀ d : ℤ, ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d) →
      (if decide (¬ (p : ℤ) ∣ d ∧ ¬ (q : ℤ) ∣ d) then 1 else 0) +
      (if decide ((p : ℤ) ∣ d) then 1 else 0) +
      (if decide ((q : ℤ) ∣ d) then 1 else 0) = 1 := by
    intro d hd; by_cases hpd : (p : ℤ) ∣ d <;> by_cases hqd : (q : ℤ) ∣ d <;> simp_all
  have s1 := eq_b d₁ h₁; have s2 := eq_b d₂ h₂; have s3 := eq_b d₃ h₃; have s4 := eq_b d₄ h₄
  simp only [List.countP_cons, List.countP_nil] at hp hq ⊢
  omega

private theorem joint_perm_of_bools
    {b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : Bool} {vpq₁ vpq₂ vpq₃ vpq₄ : ℕ}
    (hb : (if b₁ then 1 else 0) + (if b₂ then 1 else 0) +
          (if b₃ then 1 else 0) + (if b₄ then 1 else 0) = 1)
    (hc : (if c₁ then 1 else 0) + (if c₂ then 1 else 0) +
          (if c₃ then 1 else 0) + (if c₄ then 1 else 0) = 1)
    (hd₁ : !(b₁ && c₁) = true) (hd₂ : !(b₂ && c₂) = true)
    (hd₃ : !(b₃ && c₃) = true) (hd₄ : !(b₄ && c₄) = true)
    (hz₁ : c₁ = false → vpq₁ = 0) (hz₂ : c₂ = false → vpq₂ = 0)
    (hz₃ : c₃ = false → vpq₃ = 0) (hz₄ : c₄ = false → vpq₄ = 0)
    (hg₁ : c₁ = true → 2 ≤ vpq₁) (hg₂ : c₂ = true → 2 ≤ vpq₂)
    (hg₃ : c₃ = true → 2 ≤ vpq₃) (hg₄ : c₄ = true → 2 ≤ vpq₄) :
    ∃ vq : ℕ, 2 ≤ vq ∧
      [(if b₁ then 2 else 0, vpq₁), (if b₂ then 2 else 0, vpq₂),
       (if b₃ then 2 else 0, vpq₃), (if b₄ then 2 else 0, vpq₄)].Perm
        [(0, 0), (0, 0), (2, 0), (0, vq)] := by
  set vq : ℕ := if c₁ then vpq₁ else if c₂ then vpq₂ else if c₃ then vpq₃ else vpq₄
  have one_hot : ∀ {u₁ u₂ u₃ u₄ : Bool},
      (if u₁ then 1 else 0) + (if u₂ then 1 else 0) +
      (if u₃ then 1 else 0) + (if u₄ then 1 else 0) = 1 →
      (u₁ = true ∧ u₂ = false ∧ u₃ = false ∧ u₄ = false) ∨
      (u₁ = false ∧ u₂ = true ∧ u₃ = false ∧ u₄ = false) ∨
      (u₁ = false ∧ u₂ = false ∧ u₃ = true ∧ u₄ = false) ∨
      (u₁ = false ∧ u₂ = false ∧ u₃ = false ∧ u₄ = true) := by
    intro u₁ u₂ u₃ u₄ h
    cases u₁ <;> cases u₂ <;> cases u₃ <;> cases u₄ <;> simp_all
  refine ⟨vq, ?_, ?_⟩
  · rcases one_hot hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hg₁ rfl
    · exact hg₂ rfl
    · exact hg₃ rfl
    · exact hg₄ rfl
  · have hlist :
        [(if b₁ then 2 else 0, vpq₁), (if b₂ then 2 else 0, vpq₂),
         (if b₃ then 2 else 0, vpq₃), (if b₄ then 2 else 0, vpq₄)] =
        [if b₁ then (2, 0) else if c₁ then (0, vq) else (0, 0),
         if b₂ then (2, 0) else if c₂ then (0, vq) else (0, 0),
         if b₃ then (2, 0) else if c₃ then (0, vq) else (0, 0),
         if b₄ then (2, 0) else if c₄ then (0, vq) else (0, 0)] := by
      rcases one_hot hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases one_hot hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false, vq] at hd₁ hd₂ hd₃ hd₄ ⊢ <;>
      (try contradiction) <;>
      simp [hz₁, hz₂, hz₃, hz₄]
    rw [hlist]
    exact perm4_of_disjoint_flags (0, 0) (2, 0) (0, vq) hb hc hd₁ hd₂ hd₃ hd₄

/-- **Joint `(vp_p, vp_q)` Step Valuation & Obstruction Theorem on `c = p^2 * q`**:
For ANY primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`)
with center root `R.r11 = p ^ 2 * q` (`p ≠ q` primes) and `R.toSquare = lucasSquare C u v`,
let `steps := [u, v, u + v, u - v]`:
1. **Forbidden joint `p * q`-step**: `∀ d ∈ steps, ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d)` and
   `∀ d ∈ steps, ¬ ((p * q : ℕ) : ℤ) ∣ d`;
2. **Exact step divisibility counts & mutual exclusion**:
   `steps.countP (p ∣ ·) = 1`, `steps.countP (q ∣ ·) = 1`, and
   `steps.countP (¬ p ∣ · ∧ ¬ q ∣ ·) = 2`;
3. **Forbidden `p^3` / `p^4` step (`p^2`-multiple excluded)**:
   `∀ d ∈ steps, ¬ (p : ℤ) ^ 3 ∣ d` and `∀ d ∈ steps, ¬ (p : ℤ) ^ 4 ∣ d`;
4. **Exact joint `(vp_p, vp_q)` valuation multiset**:
   `∃ vq : ℕ, 2 ≤ vq ∧ [(vp p u, vp q u), (vp p v, vp q v), (vp p (u + v), vp q (u + v)),
     (vp p (u - v), vp q (u - v))].Perm [(0, 0), (0, 0), (2, 0), (0, vq)]`;
5. **Exact `p`-adic valuation multiset**:
   `[vp p u, vp p v, vp p (u + v), vp p (u - v)].Perm [0, 0, 0, 2]`. -/
theorem p2q_step_divisibility_and_obstructions {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    let steps : List ℤ := [u, v, u + v, u - v]
    (∀ d ∈ steps, ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d)) ∧
    (∀ d ∈ steps, ¬ ((p * q : ℕ) : ℤ) ∣ d) ∧
    steps.countP (fun d => decide ((p : ℤ) ∣ d)) = 1 ∧
    steps.countP (fun d => decide ((q : ℤ) ∣ d)) = 1 ∧
    steps.countP (fun d => decide (¬ (p : ℤ) ∣ d ∧ ¬ (q : ℤ) ∣ d)) = 2 ∧
    (∀ d ∈ steps, ¬ (p : ℤ) ^ 3 ∣ d) ∧
    (∀ d ∈ steps, ¬ (p : ℤ) ^ 4 ∣ d) ∧
    (∃ vq : ℕ, 2 ≤ vq ∧
      [(vp p u, vp q u), (vp p v, vp q v),
       (vp p (u + v), vp q (u + v)), (vp p (u - v), vp q (u - v))].Perm
        [(0, 0), (0, 0), (2, 0), (0, vq)]) ∧
    [vp p u, vp p v, vp p (u + v), vp p (u - v)].Perm [0, 0, 0, 2] := by
  intro steps
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hpc : p ∣ R.r11 := hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _
  have hqc : q ∣ R.r11 := hcen ▸ dvd_mul_left q (p ^ 2)
  have hp1 : p % 4 = 1 := hmod p hp hpc
  have hq1 : q % 4 = 1 := hmod q hq hqc
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hC : C = (R.r11 : ℤ) ^ 2 := by
    have := congrArg Square3x3.a11 hluc
    simpa [lucasSquare, RootSquare3x3.toSquare] using this.symm
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  obtain ⟨_, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct C u v (hluc ▸ hmag.2.1)
  have hLpos : ∀ x ∈ (lucasSquare C u v).toList, IsPosSquare x := hluc ▸ hmag.2.2
  have mk_tri : ∀ (x y d : ℤ), x ∈ (lucasSquare C u v).toList →
      y ∈ (lucasSquare C u v).toList → x + y = 2 * (R.r11 : ℤ) ^ 2 → x - (R.r11 : ℤ) ^ 2 = -d →
      d ≠ 0 → ∃ A B : ℕ, 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = R.r11 ^ 2 ∧ 2 * (A : ℤ) * B = |d| := by
    intro x y d hx hy hsum hxd hd0
    obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair R.r11 hc_pos x y hsum
      (hLpos x hx) (hLpos y hy) (by omega)
    exact ⟨A, B, hA, hAB, hpy, by rw [hs, hxd, abs_neg]⟩
  obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s⟩ := mk_tri (C - u) (C + u) u
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hu0
  obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s⟩ := mk_tri (C - v) (C + v) v
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hv0
  obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s⟩ := mk_tri (C - u - v) (C + u + v) (u + v)
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hadd0
  obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s⟩ := mk_tri (C - u + v) (C + u - v) (u - v)
    (by simp [Square3x3.toList, lucasSquare]) (by simp [Square3x3.toList, lucasSquare])
    (by rw [← hC]; ring) (by rw [← hC]; ring) hsub0
  obtain ⟨hno_pq_T, hne_pq_T, hcnt_p_T, hcnt_q_T, hno_p2_T, _⟩ :=
    p2q_lucas_triangles_gcd_obstruction hp hq hpq R hpos hprim hmag hcen hluc
      h1p h1q h1c h2p h2q h2c h3p h3q h3c h4p h4q h4c h1s h2s h3s h4s
  set T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
  have ep1 := odd_prime_dvd_step_iff_dvd_gcd hp hp2 hpc h1c h1s
  have ep2 := odd_prime_dvd_step_iff_dvd_gcd hp hp2 hpc h2c h2s
  have ep3 := odd_prime_dvd_step_iff_dvd_gcd hp hp2 hpc h3c h3s
  have ep4 := odd_prime_dvd_step_iff_dvd_gcd hp hp2 hpc h4c h4s
  have eq1 := odd_prime_dvd_step_iff_dvd_gcd hq hq2 hqc h1c h1s
  have eq2 := odd_prime_dvd_step_iff_dvd_gcd hq hq2 hqc h2c h2s
  have eq3 := odd_prime_dvd_step_iff_dvd_gcd hq hq2 hqc h3c h3s
  have eq4 := odd_prime_dvd_step_iff_dvd_gcd hq hq2 hqc h4c h4s
  have hno_pq_s : ∀ d ∈ steps, ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d) := by
    intro d hd
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rw [ep1, eq1]; exact hno_pq_T (p₁, q₁) (by simp [T])
    · rw [ep2, eq2]; exact hno_pq_T (p₂, q₂) (by simp [T])
    · rw [ep3, eq3]; exact hno_pq_T (p₃, q₃) (by simp [T])
    · rw [ep4, eq4]; exact hno_pq_T (p₄, q₄) (by simp [T])
  have hno_prod_s : ∀ d ∈ steps, ¬ ((p * q : ℕ) : ℤ) ∣ d := by
    intro d hd hprod
    exact hno_pq_s d hd
      ⟨(Int.natCast_dvd_natCast.mpr (dvd_mul_right p q)).trans hprod,
       (Int.natCast_dvd_natCast.mpr (dvd_mul_left q p)).trans hprod⟩
  have hcnt_p_s : steps.countP (fun d => decide ((p : ℤ) ∣ d)) = 1 := by
    simp only [steps, T, List.countP_cons, List.countP_nil, decide_eq_true_eq,
      ep1, ep2, ep3, ep4] at hcnt_p_T ⊢
    exact hcnt_p_T
  have hcnt_q_s : steps.countP (fun d => decide ((q : ℤ) ∣ d)) = 1 := by
    simp only [steps, T, List.countP_cons, List.countP_nil, decide_eq_true_eq,
      eq1, eq2, eq3, eq4] at hcnt_q_T ⊢
    exact hcnt_q_T
  have hcnt_cop_s : steps.countP (fun d => decide (¬ (p : ℤ) ∣ d ∧ ¬ (q : ℤ) ∣ d)) = 2 :=
    countP_cop_of_disjoint hcnt_p_s hcnt_q_s
      (hno_pq_s u (by simp [steps])) (hno_pq_s v (by simp [steps]))
      (hno_pq_s (u + v) (by simp [steps])) (hno_pq_s (u - v) (by simp [steps]))
  have gcd_eq_p_of_dvd : ∀ x ∈ T, p ∣ Nat.gcd x.1 x.2 → Nat.gcd x.1 x.2 = p := by
    intro x hx hp_x
    have hpy_x : x.1 ^ 2 + x.2 ^ 2 = (p ^ 2 * q) ^ 2 := by
      simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hcen ▸ ‹_›
    have hx_pos : 0 < x.1 ∧ x.1 < x.2 := by
      simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have hg_lt : Nat.gcd x.1 x.2 < p ^ 2 * q := by
      have hB_lt : x.2 < p ^ 2 * q := by
        by_contra hge
        have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
        have : 0 < x.1 ^ 2 := pow_pos hx_pos.1 2
        omega
      exact lt_of_le_of_lt
        (Nat.le_of_dvd (lt_trans hx_pos.1 hx_pos.2) (Nat.gcd_dvd_right x.1 x.2)) hB_lt
    have hg_dvd : Nat.gcd x.1 x.2 ∣ p ^ 2 * q := by
      have hsq : (Nat.gcd x.1 x.2) ^ 2 ∣ (p ^ 2 * q) ^ 2 :=
        hpy_x ▸ dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x.1 x.2) 2)
          (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x.1 x.2) 2)
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq
    rcases dvd_p2_q_proper_cases hp hq hg_dvd hg_lt with hg | hg | hg | hg | hg
    · exact (hp.not_dvd_one (hg ▸ hp_x)).elim
    · exact hg
    · exact (hno_p2_T x hx (hg ▸ dvd_rfl)).elim
    · exact (hno_pq_T x hx ⟨hp_x, hg ▸ dvd_rfl⟩).elim
    · exact (hne_pq_T x hx hg).elim
  have vp_p_formula : ∀ {A B : ℕ} {d : ℤ}, (A, B) ∈ T → 0 < A →
      A ^ 2 + B ^ 2 = R.r11 ^ 2 → d ≠ 0 → 2 * (A : ℤ) * B = |d| →
      vp p d = if decide (p ∣ Nat.gcd A B) then 2 else 0 := by
    intro A B d hmem hA hpy hd0 hs
    by_cases hp_g : p ∣ Nat.gcd A B
    · rw [if_pos (decide_eq_true hp_g)]
      exact vp_p_eq_two_of_gcd_eq_p hp hp2 hA (hcen ▸ hpy) (gcd_eq_p_of_dvd (A, B) hmem hp_g) hd0 hs
    · rw [if_neg (by simp [hp_g])]
      have hnd : ¬ (p : ℤ) ∣ d := fun hd => hp_g ((odd_prime_dvd_step_iff_dvd_gcd hp hp2 hpc hpy hs).mp hd)
      have hiff : (p : ℤ) ∣ d ↔ 1 ≤ vp p d := by simpa using pow_dvd_iff_le_vp hp hd0 1
      rw [hiff] at hnd; omega
  have vp_q_zero_of_not : ∀ {A B : ℕ} {d : ℤ}, ¬ q ∣ Nat.gcd A B →
      A ^ 2 + B ^ 2 = R.r11 ^ 2 → d ≠ 0 → 2 * (A : ℤ) * B = |d| → vp q d = 0 := by
    intro A B d hnq hpy hd0 hs
    have hnd : ¬ (q : ℤ) ∣ d := fun hd => hnq ((odd_prime_dvd_step_iff_dvd_gcd hq hq2 hqc hpy hs).mp hd)
    have hiff : (q : ℤ) ∣ d ↔ 1 ≤ vp q d := by simpa using pow_dvd_iff_le_vp hq hd0 1
    rw [hiff] at hnd; omega
  have vp_q_ge_two_of_dvd : ∀ {A B : ℕ} {d : ℤ}, q ∣ Nat.gcd A B →
      d ≠ 0 → 2 * (A : ℤ) * B = |d| → 2 ≤ vp q d := by
    intro A B d hqg hd0 hs
    have hdA : q ∣ A := hqg.trans (Nat.gcd_dvd_left A B)
    have hdB : q ∣ B := hqg.trans (Nat.gcd_dvd_right A B)
    obtain ⟨A', rfl⟩ := hdA
    obtain ⟨B', rfl⟩ := hdB
    have hq2_abs : (q : ℤ) ^ 2 ∣ |d| := by
      rw [← hs]; refine ⟨2 * (A' : ℤ) * B', ?_⟩; push_cast; ring
    have hq2_d : (q : ℤ) ^ 2 ∣ d := by
      rcases abs_choice d with e | e <;> rw [e] at hq2_abs
      · exact hq2_abs
      · exact dvd_neg.mp hq2_abs
    exact (pow_dvd_iff_le_vp hq hd0 2).mp hq2_d
  set b₁ := decide (p ∣ Nat.gcd p₁ q₁)
  set b₂ := decide (p ∣ Nat.gcd p₂ q₂)
  set b₃ := decide (p ∣ Nat.gcd p₃ q₃)
  set b₄ := decide (p ∣ Nat.gcd p₄ q₄)
  set c₁ := decide (q ∣ Nat.gcd p₁ q₁)
  set c₂ := decide (q ∣ Nat.gcd p₂ q₂)
  set c₃ := decide (q ∣ Nat.gcd p₃ q₃)
  set c₄ := decide (q ∣ Nat.gcd p₄ q₄)
  have hb_sum : (if b₁ then 1 else 0) + (if b₂ then 1 else 0) +
      (if b₃ then 1 else 0) + (if b₄ then 1 else 0) = 1 := by
    simp only [T, List.countP_cons, List.countP_nil] at hcnt_p_T; dsimp [b₁, b₂, b₃, b₄]; omega
  have hc_sum : (if c₁ then 1 else 0) + (if c₂ then 1 else 0) +
      (if c₃ then 1 else 0) + (if c₄ then 1 else 0) = 1 := by
    simp only [T, List.countP_cons, List.countP_nil] at hcnt_q_T; dsimp [c₁, c₂, c₃, c₄]; omega
  have hd₁ : !(b₁ && c₁) = true := by simp [b₁, c₁, hno_pq_T (p₁, q₁) (by simp [T])]
  have hd₂ : !(b₂ && c₂) = true := by simp [b₂, c₂, hno_pq_T (p₂, q₂) (by simp [T])]
  have hd₃ : !(b₃ && c₃) = true := by simp [b₃, c₃, hno_pq_T (p₃, q₃) (by simp [T])]
  have hd₄ : !(b₄ && c₄) = true := by simp [b₄, c₄, hno_pq_T (p₄, q₄) (by simp [T])]
  have vpp1 := vp_p_formula (by simp [T]) h1p h1c hu0 h1s
  have vpp2 := vp_p_formula (by simp [T]) h2p h2c hv0 h2s
  have vpp3 := vp_p_formula (by simp [T]) h3p h3c hadd0 h3s
  have vpp4 := vp_p_formula (by simp [T]) h4p h4c hsub0 h4s
  obtain ⟨vq, hvq_ge, hperm_joint'⟩ := joint_perm_of_bools
    (vpq₁ := vp q u) (vpq₂ := vp q v) (vpq₃ := vp q (u + v)) (vpq₄ := vp q (u - v))
    hb_sum hc_sum hd₁ hd₂ hd₃ hd₄
    (fun hc => vp_q_zero_of_not (by simpa [c₁] using hc) h1c hu0 h1s)
    (fun hc => vp_q_zero_of_not (by simpa [c₂] using hc) h2c hv0 h2s)
    (fun hc => vp_q_zero_of_not (by simpa [c₃] using hc) h3c hadd0 h3s)
    (fun hc => vp_q_zero_of_not (by simpa [c₄] using hc) h4c hsub0 h4s)
    (fun hc => vp_q_ge_two_of_dvd (of_decide_eq_true hc) hu0 h1s)
    (fun hc => vp_q_ge_two_of_dvd (of_decide_eq_true hc) hv0 h2s)
    (fun hc => vp_q_ge_two_of_dvd (of_decide_eq_true hc) hadd0 h3s)
    (fun hc => vp_q_ge_two_of_dvd (of_decide_eq_true hc) hsub0 h4s)
  have hperm_joint :
      [(vp p u, vp q u), (vp p v, vp q v),
       (vp p (u + v), vp q (u + v)), (vp p (u - v), vp q (u - v))].Perm
        [(0, 0), (0, 0), (2, 0), (0, vq)] := by
    rw [vpp1, vpp2, vpp3, vpp4]; exact hperm_joint'
  have hperm_p : [vp p u, vp p v, vp p (u + v), vp p (u - v)].Perm [0, 0, 0, 2] := by
    have hmap := hperm_joint.map Prod.fst
    simp only [List.map_cons, List.map_nil] at hmap
    exact hmap.trans (List.Perm.cons 0 (List.Perm.cons 0 (List.Perm.swap 0 2 [])))
  have hno_p3 : ∀ d ∈ steps, ¬ (p : ℤ) ^ 3 ∣ d := by
    intro d hd hp3
    have hd0 : d ≠ 0 := by
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> assumption
    have hle3 : 3 ≤ vp p d := (pow_dvd_iff_le_vp hp hd0 3).mp hp3
    have hmem_vp : vp p d ∈ [0, 0, 0, 2] := by
      apply hperm_p.mem_iff.mp
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_vp
    rcases hmem_vp with e | e | e | e <;> omega
  have hno_p4 : ∀ d ∈ steps, ¬ (p : ℤ) ^ 4 ∣ d := fun d hd hp4 =>
    hno_p3 d hd ((pow_dvd_pow (p : ℤ) (by decide : 3 ≤ 4)).trans hp4)
  exact ⟨hno_pq_s, hno_prod_s, hcnt_p_s, hcnt_q_s, hcnt_cop_s,
    hno_p3, hno_p4, ⟨vq, hvq_ge, hperm_joint⟩, hperm_p⟩

end MagicSquared.Gaussian.P2QValuationObstruction
