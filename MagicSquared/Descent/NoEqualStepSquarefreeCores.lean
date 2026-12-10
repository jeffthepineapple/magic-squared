import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.StepRatioObstructions
import MagicSquared.Elliptic.CurveScaling
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# No Equal Step-Pair Squarefree Cores and Twist-Class `(A, A, B, B)` Obstruction

For any `3 × 3` magic square of distinct positive squares `S = lucasSquare C u v`, the four step
parameters `u`, `v`, `u + v`, `u - v` are nonzero with pairwise distinct magnitudes and correspond
to four congruent number elliptic curves `E_u`, `E_v`, `E_{u + v}`, `E_{u - v}` sharing the square
abscissa `X = C`.

This module proves:
1. **Uniqueness & 4-way equivalence** (`squarefreeCore_unique`, `step_twist_equivalence`):
   for nonzero steps `d₁, d₂ : ℤ`, equal squarefree core, common cofactor up to squares,
   `IsSquare (d₁.natAbs * d₂.natAbs)`, and rational curve scaling isomorphism `CurveScalingIsoRat`
   (`E_{d₁}(ℚ) ≅ E_{d₂}(ℚ)` via `(X, Y) ↦ (k² X, k³ Y)`) are all equivalent.
2. **Forward obstruction** (`not_sum_diff_isSquare_of_uv_same_core`,
   `no_sum_diff_same_core_of_uv_same_core`): if `u.natAbs = m * a²` and `v.natAbs = m * b²`, then
   `(u + v).natAbs * (u - v).natAbs` is not a square and `(u + v).natAbs`, `(u - v).natAbs` cannot
   share the same squarefree core.
3. **Symmetric dual obstruction** (`dual_step_natAbs_prod_eq_four_mul`,
   `no_uv_same_core_of_sum_diff_same_core`): since `(u + v) + (u - v) = 2 * u` and
   `(u + v) - (u - v) = 2 * v`, `((u + v) + (u - v)).natAbs * ((u + v) - (u - v)).natAbs =
   4 * (u.natAbs * v.natAbs)` is a square iff `u.natAbs * v.natAbs` is a square; hence equal
   squarefree cores for `(u + v, u - v)` forbid equal squarefree cores for `(u, v)`.
4. **No `(A, A, B, B)` or `(A, A, A, A)` twist-class pattern** (`no_both_curve_pairs_scaling_iso`,
   `no_twist_pattern_AABB_unsigned`, `no_twist_pattern_AABB_rat`, `no_single_twist_class_four_curves`):
   the four curves `E_u, E_v, E_{u + v}, E_{u - v}` cannot lie in one or two `ℚ^*/(ℚ^*)²`
   (or unsigned `ℚ^* / (± (ℚ^*)²)`) twist classes of pattern `(A, A, B, B)`.
-/

namespace MagicSquared.Descent.NoEqualStepSquarefreeCores

open MagicSquared.Descent.StepRatioObstructions
open MagicSquared.Elliptic.CurveScaling

/-! ### 1. Squarefree Core, Scaling Isomorphism, and `ℚ^*/(ℚ^*)^2` Twist-Class Predicates -/

/-- Two natural numbers `A` and `B` share a common cofactor `m` up to squares. -/
def SameSquareCofactor (A B : ℕ) : Prop :=
  ∃ m a b : ℕ, A = m * a ^ 2 ∧ B = m * b ^ 2

/-- Two positive natural numbers `A` and `B` share the exact same `Squarefree` core `m`. -/
def SameSquarefreeCore (A B : ℕ) : Prop :=
  ∃ m a b : ℕ, Squarefree m ∧ 0 < a ∧ 0 < b ∧ A = m * a ^ 2 ∧ B = m * b ^ 2

/-- Two rational parameters `d₁, d₂ : ℚ` lie in the same signed `ℚ^*/(ℚ^*)^2` coset. -/
def SameTwistClassRat (d₁ d₂ : ℚ) : Prop :=
  ∃ k : ℚ, k ≠ 0 ∧ d₂ = k ^ 2 * d₁

/-- Two congruent number curves `E_{d₁}` and `E_{d₂}` over `ℚ` are quadratic-scaling isomorphic
(`d₂ ^ 2 = k ^ 4 * d₁ ^ 2` for `k ≠ 0`, accounting for `E_{-d} = E_d`). -/
def CurveScalingIsoRat (d₁ d₂ : ℚ) : Prop :=
  ∃ k : ℚ, k ≠ 0 ∧ d₂ ^ 2 = k ^ 4 * d₁ ^ 2

/-! ### 2. Basic Properties of Twist Classes & Curve Scaling Bijection -/

theorem sameTwistClassRat_refl (d : ℚ) : SameTwistClassRat d d := ⟨1, one_ne_zero, by ring⟩

theorem sameTwistClassRat_symm {d₁ d₂ : ℚ} (h : SameTwistClassRat d₁ d₂) :
    SameTwistClassRat d₂ d₁ := by
  rcases h with ⟨k, hk, rfl⟩
  exact ⟨1 / k, one_div_ne_zero hk, by field_simp [hk]⟩

theorem sameTwistClassRat_trans {d₁ d₂ d₃ : ℚ}
    (h12 : SameTwistClassRat d₁ d₂) (h23 : SameTwistClassRat d₂ d₃) :
    SameTwistClassRat d₁ d₃ := by
  rcases h12 with ⟨k₁, hk₁, rfl⟩
  rcases h23 with ⟨k₂, hk₂, rfl⟩
  exact ⟨k₂ * k₁, mul_ne_zero hk₂ hk₁, by ring⟩

theorem curveScalingIsoRat_of_sameTwistClassRat {d₁ d₂ : ℚ}
    (h : SameTwistClassRat d₁ d₂) : CurveScalingIsoRat d₁ d₂ := by
  rcases h with ⟨k, hk, rfl⟩
  exact ⟨k, hk, by ring⟩

theorem curveScalingIsoRat_refl (d : ℚ) : CurveScalingIsoRat d d := ⟨1, one_ne_zero, by ring⟩

theorem curveScalingIsoRat_symm {d₁ d₂ : ℚ} (h : CurveScalingIsoRat d₁ d₂) :
    CurveScalingIsoRat d₂ d₁ := by
  rcases h with ⟨k, hk, hsq⟩
  exact ⟨1 / k, one_div_ne_zero hk, by rw [hsq]; field_simp [hk]⟩

theorem curveScalingIsoRat_trans {d₁ d₂ d₃ : ℚ}
    (h12 : CurveScalingIsoRat d₁ d₂) (h23 : CurveScalingIsoRat d₂ d₃) :
    CurveScalingIsoRat d₁ d₃ := by
  rcases h12 with ⟨k₁, hk₁, hsq1⟩
  rcases h23 with ⟨k₂, hk₂, hsq2⟩
  exact ⟨k₂ * k₁, mul_ne_zero hk₂ hk₁, by rw [hsq2, hsq1]; ring⟩

/-- Explicit non-2-torsion point bijection `E_{d₁}(ℚ) ≅ E_{d₂}(ℚ)` via `(X, Y) ↦ (k² X, k³ Y)`
when `d₂ ^ 2 = k ^ 4 * d₁ ^ 2` (`k ≠ 0`). -/
theorem isNonTwoTorsionRat_of_curveScalingIso {d₁ d₂ X Y k : ℚ}
    (hk : k ≠ 0) (hsq : d₂ ^ 2 = k ^ 4 * d₁ ^ 2) :
    IsNonTwoTorsionRat d₁ X Y ↔ IsNonTwoTorsionRat d₂ (k ^ 2 * X) (k ^ 3 * Y) := by
  have heq : OnCongruentCurveRat (k ^ 2 * d₁) (k ^ 2 * X) (k ^ 3 * Y) ↔
      OnCongruentCurveRat d₂ (k ^ 2 * X) (k ^ 3 * Y) := by
    unfold OnCongruentCurveRat
    have hcoeff : (k ^ 2 * d₁) ^ 2 = d₂ ^ 2 := by rw [hsq]; ring
    rw [hcoeff]
  exact (isNonTwoTorsionRat_scale_iff hk).trans (and_congr heq Iff.rfl)

/-! ### 3. Uniqueness of Squarefree Core and 4-Way Equivalence -/

private theorem rat_sq_eq_natAbs_sq (z : ℤ) : (z : ℚ) ^ 2 = (z.natAbs : ℚ) ^ 2 := by
  rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow]

/-- Uniqueness of the squarefree core decomposition `m * a ^ 2` (`Squarefree m`, `0 < a`). -/
theorem squarefreeCore_unique {m₁ m₂ a b : ℕ}
    (hm₁ : Squarefree m₁) (hm₂ : Squarefree m₂) (ha : 0 < a) (_hb : 0 < b)
    (heq : m₁ * a ^ 2 = m₂ * b ^ 2) : m₁ = m₂ ∧ a = b := by
  have hg0 : 0 < Nat.gcd a b := by
    rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h0 | hpos
    · exact absurd (Nat.eq_zero_of_gcd_eq_zero_left h0) (Nat.ne_of_gt ha)
    · exact hpos
  obtain ⟨g, a', b', hg, hco, rfl, rfl⟩ := Nat.exists_coprime' hg0
  have heq' : m₁ * a' ^ 2 = m₂ * b' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg : 0 < g ^ 2)
    calc g ^ 2 * (m₁ * a' ^ 2) = m₁ * (a' * g) ^ 2 := by ring
      _ = m₂ * (b' * g) ^ 2 := heq
      _ = g ^ 2 * (m₂ * b' ^ 2) := by ring
  have ha'1 : a' = 1 := Nat.isUnit_iff.mp <| hm₂ a' <| by
    rw [← sq]; exact (hco.pow 2 2).dvd_of_dvd_mul_right ⟨m₁, by rw [← heq']; ring⟩
  have hb'1 : b' = 1 := Nat.isUnit_iff.mp <| hm₁ b' <| by
    rw [← sq]; exact (hco.symm.pow 2 2).dvd_of_dvd_mul_right ⟨m₂, by rw [heq']; ring⟩
  subst ha'1; subst hb'1
  exact ⟨by simpa using heq', rfl⟩

/-- A natural number whose rational cast is a square in `ℚ` is already a square in `ℕ`. -/
theorem nat_isSquare_of_rat_cast_isSquare {N : ℕ} (h : IsSquare (N : ℚ)) : IsSquare N := by
  rcases h with ⟨q, hq⟩
  have hden_pos : 0 < q.den := q.den_pos
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
  have hq_div : ((q.num : ℚ) / (q.den : ℚ)) = q := Rat.num_div_den q
  have hclear_rat : (q.den : ℚ) ^ 2 * (N : ℚ) = (q.num : ℚ) ^ 2 := by
    rw [← hq_div] at hq; field_simp [hden_ne] at hq ⊢; linarith
  have hclear_nat : q.den ^ 2 * N = q.num.natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [hclear_rat, rat_sq_eq_natAbs_sq]
  obtain ⟨w, hw⟩ : q.den ∣ q.num.natAbs := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hclear_nat]; exact ⟨N, rfl⟩
  have hN : N = w ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hden_pos)
    calc q.den ^ 2 * N = q.num.natAbs ^ 2 := hclear_nat
      _ = (q.den * w) ^ 2 := by rw [hw]
      _ = q.den ^ 2 * w ^ 2 := by ring
  exact ⟨w, by rw [hN, sq]⟩

/-- Any common cofactor up to squares (`A = m * a²`, `B = m * b²`) makes `A * B` a square. -/
theorem isSquare_mul_of_sameSquareCofactor {A B : ℕ} (h : SameSquareCofactor A B) :
    IsSquare (A * B) := by
  rcases h with ⟨m, a, b, rfl, rfl⟩
  exact ⟨m * a * b, by ring⟩

/-- For positive `A, B : ℕ`, `IsSquare (A * B)` implies `SameSquarefreeCore A B`. -/
theorem sameSquarefreeCore_of_isSquare_mul {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hsq : IsSquare (A * B)) : SameSquarefreeCore A B := by
  rcases hsq with ⟨w, hw_mul⟩
  have hw : A * B = w ^ 2 := by rw [hw_mul, sq]
  have hg0 : 0 < Nat.gcd A B := by
    rcases Nat.eq_zero_or_pos (Nat.gcd A B) with h0 | hpos
    · exact absurd (Nat.eq_zero_of_gcd_eq_zero_left h0) (Nat.ne_of_gt hA)
    · exact hpos
  obtain ⟨g, A', B', hg, hco, rfl, rfl⟩ := Nat.exists_coprime' hg0
  have hA' : 0 < A' := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  have hB' : 0 < B' := Nat.pos_of_ne_zero (by rintro rfl; simp at hB)
  obtain ⟨w', rfl⟩ : g ∣ w := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hw]; exact ⟨A' * B', by ring⟩
  have hw' : A' * B' = w' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg : 0 < g ^ 2)
    calc g ^ 2 * (A' * B') = (A' * g) * (B' * g) := by ring
      _ = (g * w') ^ 2 := hw
      _ = g ^ 2 * w' ^ 2 := by ring
  have hu1 : IsUnit (GCDMonoid.gcd A' B') := by rw [gcd_eq_nat_gcd, hco.gcd_eq_one]; exact isUnit_one
  have hu2 : IsUnit (GCDMonoid.gcd B' A') := by
    rw [gcd_eq_nat_gcd, hco.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨a₁, ha₁⟩ := exists_eq_pow_of_mul_eq_pow hu1 hw'
  obtain ⟨b₁, hb₁⟩ := exists_eq_pow_of_mul_eq_pow hu2 (by rw [mul_comm, hw'])
  subst ha₁; subst hb₁
  have ha₁_pos : 0 < a₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hA')
  have hb₁_pos : 0 < b₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hB')
  obtain ⟨m, s, _, hs_pos, hsm, hsqfree⟩ := Nat.sq_mul_squarefree_of_pos hg
  exact ⟨m, s * a₁, s * b₁, hsqfree, Nat.mul_pos hs_pos ha₁_pos, Nat.mul_pos hs_pos hb₁_pos,
    by rw [← hsm]; ring, by rw [← hsm]; ring⟩

/-- Rational curve scaling isomorphism `CurveScalingIsoRat (d₁ : ℚ) (d₂ : ℚ)` implies
`IsSquare (d₁.natAbs * d₂.natAbs)`. -/
theorem isSquare_natAbs_mul_of_curveScalingIsoRat {d₁ d₂ : ℤ}
    (h : CurveScalingIsoRat (d₁ : ℚ) (d₂ : ℚ)) : IsSquare (d₁.natAbs * d₂.natAbs) := by
  rcases h with ⟨k, _hk, hsq⟩
  have hfac : ((d₂ : ℚ) - k ^ 2 * (d₁ : ℚ)) * ((d₂ : ℚ) + k ^ 2 * (d₁ : ℚ)) = 0 := by
    calc ((d₂ : ℚ) - k ^ 2 * (d₁ : ℚ)) * ((d₂ : ℚ) + k ^ 2 * (d₁ : ℚ)) =
        (d₂ : ℚ) ^ 2 - k ^ 4 * (d₁ : ℚ) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  apply nat_isSquare_of_rat_cast_isSquare
  refine ⟨k * (d₁ : ℚ), ?_⟩
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · have hd₂ : (d₂ : ℚ) = k ^ 2 * (d₁ : ℚ) := sub_eq_zero.mp hsub
    have hprod_rat : ((d₁ * d₂ : ℤ) : ℚ) = (k * (d₁ : ℚ)) ^ 2 := by push_cast; rw [hd₂]; ring
    have hnonneg : 0 ≤ d₁ * d₂ := by
      exact_mod_cast (show (0 : ℚ) ≤ ((d₁ * d₂ : ℤ) : ℚ) by rw [hprod_rat]; exact sq_nonneg _)
    have hnatQ : ((d₁.natAbs * d₂.natAbs : ℕ) : ℚ) = ((d₁ * d₂ : ℤ) : ℚ) := by
      have hnat : ((d₁.natAbs * d₂.natAbs : ℕ) : ℤ) = d₁ * d₂ := by
        rw [← Int.natAbs_mul, Int.natAbs_of_nonneg hnonneg]
      rw [← Int.cast_natCast, hnat]
    rw [hnatQ, hprod_rat]; ring
  · have hd₂ : (d₂ : ℚ) = -(k ^ 2 * (d₁ : ℚ)) := eq_neg_of_add_eq_zero_left hadd
    have hprod_rat : ((-(d₁ * d₂) : ℤ) : ℚ) = (k * (d₁ : ℚ)) ^ 2 := by push_cast; rw [hd₂]; ring
    have hnonneg : 0 ≤ -(d₁ * d₂) := by
      exact_mod_cast (show (0 : ℚ) ≤ ((-(d₁ * d₂) : ℤ) : ℚ) by rw [hprod_rat]; exact sq_nonneg _)
    have hnatQ : ((d₁.natAbs * d₂.natAbs : ℕ) : ℚ) = ((-(d₁ * d₂) : ℤ) : ℚ) := by
      have hnat : ((d₁.natAbs * d₂.natAbs : ℕ) : ℤ) = -(d₁ * d₂) := by
        rw [← Int.natAbs_mul, ← Int.natAbs_neg, Int.natAbs_of_nonneg hnonneg]
      rw [← Int.cast_natCast, hnat]
    rw [hnatQ, hprod_rat]; ring

/-- Conversely, for nonzero `d₁, d₂ : ℤ`, `SameSquareCofactor d₁.natAbs d₂.natAbs` implies
`CurveScalingIsoRat (d₁ : ℚ) (d₂ : ℚ)`. -/
theorem curveScalingIsoRat_of_sameSquareCofactor {d₁ d₂ : ℤ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (h : SameSquareCofactor d₁.natAbs d₂.natAbs) :
    CurveScalingIsoRat (d₁ : ℚ) (d₂ : ℚ) := by
  rcases h with ⟨m, a, b, h1, h2⟩
  have h1_pos : 0 < d₁.natAbs := Int.natAbs_pos.mpr hd₁
  have h2_pos : 0 < d₂.natAbs := Int.natAbs_pos.mpr hd₂
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at h1; omega)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at h2; omega)
  refine ⟨(b : ℚ) / (a : ℚ), div_ne_zero hbQ haQ, ?_⟩
  rw [rat_sq_eq_natAbs_sq d₁, rat_sq_eq_natAbs_sq d₂, h1, h2]
  push_cast
  field_simp [haQ]
  ring

/-- **Four-Way Twist & Squarefree-Core Equivalence for Nonzero Steps.** -/
theorem step_twist_equivalence {d₁ d₂ : ℤ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    (SameSquarefreeCore d₁.natAbs d₂.natAbs ↔ SameSquareCofactor d₁.natAbs d₂.natAbs) ∧
    (SameSquareCofactor d₁.natAbs d₂.natAbs ↔ IsSquare (d₁.natAbs * d₂.natAbs)) ∧
    (IsSquare (d₁.natAbs * d₂.natAbs) ↔ CurveScalingIsoRat (d₁ : ℚ) (d₂ : ℚ)) := by
  have h1_pos : 0 < d₁.natAbs := Int.natAbs_pos.mpr hd₁
  have h2_pos : 0 < d₂.natAbs := Int.natAbs_pos.mpr hd₂
  refine ⟨⟨fun ⟨m, a, b, _, _, _, hA, hB⟩ => ⟨m, a, b, hA, hB⟩,
           fun hcof => sameSquarefreeCore_of_isSquare_mul h1_pos h2_pos
             (isSquare_mul_of_sameSquareCofactor hcof)⟩,
          ⟨isSquare_mul_of_sameSquareCofactor, fun hsq => ?_⟩,
          ⟨fun hsq => ?_, isSquare_natAbs_mul_of_curveScalingIsoRat⟩⟩
  · rcases sameSquarefreeCore_of_isSquare_mul h1_pos h2_pos hsq with ⟨m, a, b, _, _, _, hA, hB⟩
    exact ⟨m, a, b, hA, hB⟩
  · rcases sameSquarefreeCore_of_isSquare_mul h1_pos h2_pos hsq with ⟨m, a, b, _, _, _, hA, hB⟩
    exact curveScalingIsoRat_of_sameSquareCofactor hd₁ hd₂ ⟨m, a, b, hA, hB⟩

/-! ### 4. Direction (1): Equal `(u, v)` Cores Forbid Equal `(u + v, u - v)` Cores -/

/-- **(1a)** If `u.natAbs = m * a ^ 2` and `v.natAbs = m * b ^ 2` in `lucasSquare C u v`,
then `(u + v).natAbs * (u - v).natAbs` is NOT a square. -/
theorem not_sum_diff_isSquare_of_uv_same_core (C u v : ℤ) (m a b : ℕ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hu : u.natAbs = m * a ^ 2) (hv : v.natAbs = m * b ^ 2) :
    ¬ IsSquare ((u + v).natAbs * (u - v).natAbs) := fun hsq =>
  no_simultaneous_square_step_products C u v hS
    ⟨isSquare_mul_of_sameSquareCofactor ⟨m, a, b, hu, hv⟩, hsq⟩

/-- **(1b)** If `u.natAbs = m * a ^ 2` and `v.natAbs = m * b ^ 2`, then `(u + v).natAbs` and
`(u - v).natAbs` CANNOT share any common cofactor up to squares. -/
theorem no_sum_diff_same_core_of_uv_same_core (C u v : ℤ) (m a b n c d : ℕ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hu : u.natAbs = m * a ^ 2) (hv : v.natAbs = m * b ^ 2) :
    ¬ ((u + v).natAbs = n * c ^ 2 ∧ (u - v).natAbs = n * d ^ 2) := fun ⟨hsum, hdiff⟩ =>
  not_sum_diff_isSquare_of_uv_same_core C u v m a b hS hu hv
    (isSquare_mul_of_sameSquareCofactor ⟨n, c, d, hsum, hdiff⟩)

theorem not_sameSquarefreeCore_sum_diff_of_uv (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (huv : SameSquarefreeCore u.natAbs v.natAbs) :
    ¬ SameSquarefreeCore (u + v).natAbs (u - v).natAbs := by
  rcases huv with ⟨m, a, b, _, _, _, hu, hv⟩
  rintro ⟨n, c, d, _, _, _, hsum, hdiff⟩
  exact no_sum_diff_same_core_of_uv_same_core C u v m a b n c d hS hu hv ⟨hsum, hdiff⟩

/-! ### 5. Direction (2): Dual Identities `(u + v) ± (u - v) = 2u, 2v` & Symmetric Obstruction -/

theorem dual_step_sum (u v : ℤ) : (u + v) + (u - v) = 2 * u := by ring

theorem dual_step_diff (u v : ℤ) : (u + v) - (u - v) = 2 * v := by ring

theorem dual_step_prod_eq_four_mul (u v : ℤ) :
    ((u + v) + (u - v)) * ((u + v) - (u - v)) = 4 * (u * v) := by ring

theorem dual_step_natAbs_prod_eq_four_mul (u v : ℤ) :
    ((u + v) + (u - v)).natAbs * ((u + v) - (u - v)).natAbs = 4 * (u.natAbs * v.natAbs) := by
  rw [← Int.natAbs_mul, dual_step_prod_eq_four_mul, Int.natAbs_mul, Int.natAbs_mul]; rfl

theorem isSquare_four_mul_iff (N : ℕ) : IsSquare (4 * N) ↔ IsSquare N := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨w, hw⟩ => ⟨2 * w, by rw [hw]; ring⟩⟩
  obtain ⟨w, rfl⟩ : 2 ∣ z := Nat.prime_two.dvd_of_dvd_pow (by rw [sq, ← hz]; exact ⟨2 * N, by ring⟩)
  exact ⟨w, by nlinarith⟩

theorem isSquare_dual_step_prod_iff (u v : ℤ) :
    IsSquare (((u + v) + (u - v)).natAbs * ((u + v) - (u - v)).natAbs) ↔
      IsSquare (u.natAbs * v.natAbs) := by
  rw [dual_step_natAbs_prod_eq_four_mul, isSquare_four_mul_iff]

/-- **(2a)** Symmetric obstruction: if `(u + v).natAbs = n * c ^ 2` and `(u - v).natAbs = n * d ^ 2`,
then neither `u.natAbs * v.natAbs` nor `((u + v) + (u - v)).natAbs * ((u + v) - (u - v)).natAbs`
(`= 4 * u.natAbs * v.natAbs`) is a square. -/
theorem not_uv_isSquare_of_sum_diff_same_core (C u v : ℤ) (n c d : ℕ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hsum : (u + v).natAbs = n * c ^ 2) (hdiff : (u - v).natAbs = n * d ^ 2) :
    ¬ IsSquare (u.natAbs * v.natAbs) ∧
      ¬ IsSquare (((u + v) + (u - v)).natAbs * ((u + v) - (u - v)).natAbs) := by
  have hnot_uv : ¬ IsSquare (u.natAbs * v.natAbs) := fun huv =>
    no_simultaneous_square_step_products C u v hS
      ⟨huv, isSquare_mul_of_sameSquareCofactor ⟨n, c, d, hsum, hdiff⟩⟩
  exact ⟨hnot_uv, fun hdual => hnot_uv ((isSquare_dual_step_prod_iff u v).mp hdual)⟩

/-- **(2b)** Symmetric squarefree-core obstruction: if `(u + v).natAbs = n * c ^ 2` and
`(u - v).natAbs = n * d ^ 2`, then `u.natAbs` and `v.natAbs` CANNOT share a common cofactor up to
squares (`u.natAbs = m * a ^ 2` and `v.natAbs = m * b ^ 2`). -/
theorem no_uv_same_core_of_sum_diff_same_core (C u v : ℤ) (n c d m a b : ℕ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hsum : (u + v).natAbs = n * c ^ 2) (hdiff : (u - v).natAbs = n * d ^ 2) :
    ¬ (u.natAbs = m * a ^ 2 ∧ v.natAbs = m * b ^ 2) := fun ⟨hu, hv⟩ =>
  no_sum_diff_same_core_of_uv_same_core C u v m a b n c d hS hu hv ⟨hsum, hdiff⟩

theorem not_sameSquarefreeCore_uv_of_sum_diff (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (hsd : SameSquarefreeCore (u + v).natAbs (u - v).natAbs) :
    ¬ SameSquarefreeCore u.natAbs v.natAbs :=
  fun huv => not_sameSquarefreeCore_sum_diff_of_uv C u v hS huv hsd

/-- If `u.natAbs = m₁ * a₁²`, `v.natAbs = m₂ * a₂²`, `(u + v).natAbs = m₃ * a₃²`,
`(u - v).natAbs = m₄ * a₄²`, then `m₁ = m₂` and `m₃ = m₄` cannot both hold. -/
theorem no_simultaneous_equal_squarefree_cores (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) (m₁ m₂ m₃ m₄ a₁ a₂ a₃ a₄ : ℕ)
    (hu : u.natAbs = m₁ * a₁ ^ 2) (hv : v.natAbs = m₂ * a₂ ^ 2)
    (hsum : (u + v).natAbs = m₃ * a₃ ^ 2) (hdiff : (u - v).natAbs = m₄ * a₄ ^ 2) :
    ¬ (m₁ = m₂ ∧ m₃ = m₄) := by
  rintro ⟨rfl, rfl⟩
  exact no_sum_diff_same_core_of_uv_same_core C u v m₁ a₁ a₂ m₃ a₃ a₄ hS hu hv ⟨hsum, hdiff⟩

/-! ### 6. Elliptic Curve Scaling & `ℚ^*/(ℚ^*)^2` Twist-Class `(A, A, B, B)` Impossibility -/

/-- **Neither direction allows both `(E_u, E_v)` and `(E_{u + v}, E_{u - v})` to be
quadratic-scaling isomorphic over `ℚ`.** -/
theorem no_both_curve_pairs_scaling_iso (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ (CurveScalingIsoRat (u : ℚ) (v : ℚ) ∧
        CurveScalingIsoRat ((u : ℚ) + (v : ℚ)) ((u : ℚ) - (v : ℚ))) := by
  rintro ⟨huv_iso, hsd_iso⟩
  have hcast_add : (u : ℚ) + (v : ℚ) = ((u + v : ℤ) : ℚ) := by push_cast; rfl
  have hcast_sub : (u : ℚ) - (v : ℚ) = ((u - v : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast_add, hcast_sub] at hsd_iso
  exact no_simultaneous_square_step_products C u v hS
    ⟨isSquare_natAbs_mul_of_curveScalingIsoRat huv_iso,
     isSquare_natAbs_mul_of_curveScalingIsoRat hsd_iso⟩

theorem no_both_curve_pairs_scaling_iso_int_cast (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ (CurveScalingIsoRat (u : ℚ) (v : ℚ) ∧
        CurveScalingIsoRat ((u + v : ℤ) : ℚ) ((u - v : ℤ) : ℚ)) := by
  rintro ⟨huv_iso, hsd_iso⟩
  exact no_both_curve_pairs_scaling_iso C u v hS
    ⟨huv_iso, by convert hsd_iso using 1 <;> push_cast <;> rfl⟩

theorem no_both_step_pairs_same_twist_class (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ (SameTwistClassRat (u : ℚ) (v : ℚ) ∧
        SameTwistClassRat ((u : ℚ) + (v : ℚ)) ((u : ℚ) - (v : ℚ))) := fun ⟨h1, h2⟩ =>
  no_both_curve_pairs_scaling_iso C u v hS
    ⟨curveScalingIsoRat_of_sameTwistClassRat h1, curveScalingIsoRat_of_sameTwistClassRat h2⟩

/-- **Unsigned Twist-Class `(A, A, B, B)` Impossibility Theorem.**
The four curves `E_u, E_v, E_{u + v}, E_{u - v}` cannot lie in one (`A = B`) or two (`A ≠ B`)
quadratic-scaling isomorphism classes of pattern `(A, A, B, B)` over `ℚ`. -/
theorem no_twist_pattern_AABB_unsigned (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ ∃ A B : ℚ, CurveScalingIsoRat A (u : ℚ) ∧ CurveScalingIsoRat A (v : ℚ) ∧
        CurveScalingIsoRat B ((u : ℚ) + (v : ℚ)) ∧ CurveScalingIsoRat B ((u : ℚ) - (v : ℚ)) := by
  rintro ⟨A, B, hAu, hAv, hBsum, hBdiff⟩
  exact no_both_curve_pairs_scaling_iso C u v hS
    ⟨curveScalingIsoRat_trans (curveScalingIsoRat_symm hAu) hAv,
     curveScalingIsoRat_trans (curveScalingIsoRat_symm hBsum) hBdiff⟩

/-- **Signed `ℚ^*/(ℚ^*)^2` Twist-Class `(A, A, B, B)` Impossibility Theorem.**
The four steps `(u, v, u + v, u - v)` cannot lie in one (`A = B`) or two (`A ≠ B`)
`ℚ^*/(ℚ^*)^2` twist classes of pattern `(A, A, B, B)`. -/
theorem no_twist_pattern_AABB_rat (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ ∃ A B : ℚ, SameTwistClassRat A (u : ℚ) ∧ SameTwistClassRat A (v : ℚ) ∧
        SameTwistClassRat B ((u : ℚ) + (v : ℚ)) ∧ SameTwistClassRat B ((u : ℚ) - (v : ℚ)) := by
  rintro ⟨A, B, hAu, hAv, hBsum, hBdiff⟩
  exact no_twist_pattern_AABB_unsigned C u v hS
    ⟨A, B, curveScalingIsoRat_of_sameTwistClassRat hAu,
     curveScalingIsoRat_of_sameTwistClassRat hAv,
     curveScalingIsoRat_of_sameTwistClassRat hBsum,
     curveScalingIsoRat_of_sameTwistClassRat hBdiff⟩

theorem no_twist_pattern_AABB_explicit_rat (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) (A B k₁ k₂ k₃ k₄ : ℚ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hk₄ : k₄ ≠ 0) :
    ¬ ((u : ℚ) = k₁ ^ 2 * A ∧ (v : ℚ) = k₂ ^ 2 * A ∧
        (u : ℚ) + (v : ℚ) = k₃ ^ 2 * B ∧ (u : ℚ) - (v : ℚ) = k₄ ^ 2 * B) :=
  fun ⟨hu, hv, hsum, hdiff⟩ => no_twist_pattern_AABB_rat C u v hS
    ⟨A, B, ⟨k₁, hk₁, hu⟩, ⟨k₂, hk₂, hv⟩, ⟨k₃, hk₃, hsum⟩, ⟨k₄, hk₄, hdiff⟩⟩

/-- **No Single Twist Class `(A, A, A, A)` for All Four Curves.** -/
theorem no_single_twist_class_four_curves (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ ∃ A : ℚ, CurveScalingIsoRat A (u : ℚ) ∧ CurveScalingIsoRat A (v : ℚ) ∧
        CurveScalingIsoRat A ((u : ℚ) + (v : ℚ)) ∧ CurveScalingIsoRat A ((u : ℚ) - (v : ℚ)) :=
  fun ⟨A, hAu, hAv, hAsum, hAdiff⟩ =>
    no_twist_pattern_AABB_unsigned C u v hS ⟨A, A, hAu, hAv, hAsum, hAdiff⟩

/-- General `Square3x3` wrapper for `S = lucasSquare C u v`. -/
theorem no_equal_step_squarefree_cores_of_magic (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v) :
    ¬ (SameSquarefreeCore u.natAbs v.natAbs ∧
        SameSquarefreeCore (u + v).natAbs (u - v).natAbs) ∧
    ¬ (CurveScalingIsoRat (u : ℚ) (v : ℚ) ∧
        CurveScalingIsoRat ((u : ℚ) + (v : ℚ)) ((u : ℚ) - (v : ℚ))) ∧
    ¬ (∃ A B : ℚ, SameTwistClassRat A (u : ℚ) ∧ SameTwistClassRat A (v : ℚ) ∧
        SameTwistClassRat B ((u : ℚ) + (v : ℚ)) ∧ SameTwistClassRat B ((u : ℚ) - (v : ℚ))) := by
  rw [hL] at hS
  exact ⟨fun ⟨huv, hsd⟩ => not_sameSquarefreeCore_sum_diff_of_uv C u v hS huv hsd,
         no_both_curve_pairs_scaling_iso C u v hS,
         no_twist_pattern_AABB_rat C u v hS⟩

end MagicSquared.Descent.NoEqualStepSquarefreeCores
