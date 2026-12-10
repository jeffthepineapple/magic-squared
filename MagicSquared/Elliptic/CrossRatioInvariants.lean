import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cross-Ratio and Four-Curve Pencil Invariants

In the Lucas parametrization `lucasSquare C u v`, the four 3-term arithmetic progressions of
squares through the center `C = c ^ 2` map to non-2-torsion integral points sharing the abscissa
`X = c ^ 2` across the four congruent number elliptic curves

* `E_u     : Y₁ ^ 2 = X ^ 3 - D₁ * X`,  where `D₁ = u ^ 2`,
* `E_v     : Y₂ ^ 2 = X ^ 3 - D₂ * X`,  where `D₂ = v ^ 2`,
* `E_{u+v} : Y₃ ^ 2 = X ^ 3 - D₃ * X`,  where `D₃ = (u + v) ^ 2`,
* `E_{u-v} : Y₄ ^ 2 = X ^ 3 - D₄ * X`,  where `D₄ = (u - v) ^ 2`.

This module formalizes:
1. The four squared branch parameters `D₁, D₂, D₃, D₄` and their fundamental identities:
   - Parallelogram identity `D₃ + D₄ = 2 * (D₁ + D₂)`,
   - Difference `D₃ - D₄ = 4 * u * v` and discriminant identity `(D₃ - D₄) ^ 2 = 16 * D₁ * D₂`,
   - Product identity `D₃ * D₄ = (D₁ - D₂) ^ 2`,
   - Total sum, product, and second moment of `(D₁, D₂, D₃, D₄)`.
2. Exact linear factorizations of all six differences `Dᵢ - Dⱼ`, positivity `0 < Dᵢ`, and the
   if-and-only-if characterization `[D₁, D₂, D₃, D₄].Nodup ↔ AllDistinct (lucasSquare C u v)`.
3. Projective cross-ratio components `(crossRatioNum, crossRatioDen, crossRatioComp)`, Plücker
   syzygy, and non-degeneracy (`≠ 0, ∞, 1`) iff `AllDistinct (lucasSquare C u v)`.
4. Shared-abscissa four-curve pencil ordinate-square syzygies and normalized ordering dichotomy.
-/

namespace MagicSquared.Elliptic.CrossRatioInvariants

/-! ### 1. The four squared branch parameters -/

/-- First squared branch parameter `D₁ = u ^ 2` (for `E_u : Y ^ 2 = X ^ 3 - u ^ 2 * X`). -/
def D₁ (u : ℤ) : ℤ := u ^ 2

/-- Second squared branch parameter `D₂ = v ^ 2` (for `E_v : Y ^ 2 = X ^ 3 - v ^ 2 * X`). -/
def D₂ (v : ℤ) : ℤ := v ^ 2

/-- Third squared branch parameter `D₃ = (u + v) ^ 2` (for `E_{u+v}`). -/
def D₃ (u v : ℤ) : ℤ := (u + v) ^ 2

/-- Fourth squared branch parameter `D₄ = (u - v) ^ 2` (for `E_{u-v}`). -/
def D₄ (u v : ℤ) : ℤ := (u - v) ^ 2

/-- Ordered list `[D₁, D₂, D₃, D₄]` of the four squared branch parameters. -/
def branchParams (u v : ℤ) : List ℤ := [D₁ u, D₂ v, D₃ u v, D₄ u v]

@[simp] theorem D₁_def (u : ℤ) : D₁ u = u ^ 2 := rfl
@[simp] theorem D₂_def (v : ℤ) : D₂ v = v ^ 2 := rfl
@[simp] theorem D₃_def (u v : ℤ) : D₃ u v = (u + v) ^ 2 := rfl
@[simp] theorem D₄_def (u v : ℤ) : D₄ u v = (u - v) ^ 2 := rfl
@[simp] theorem branchParams_def (u v : ℤ) :
    branchParams u v = [u ^ 2, v ^ 2, (u + v) ^ 2, (u - v) ^ 2] := rfl

/-! ### 2. Fundamental algebraic identities -/

/-- Parallelogram identity for the squared branch parameters: `D₃ + D₄ = 2 * (D₁ + D₂)`. -/
theorem branch_parallelogram (u v : ℤ) :
    D₃ u v + D₄ u v = 2 * (D₁ u + D₂ v) := by
  dsimp [D₁, D₂, D₃, D₄]; ring

/-- Unfolded parallelogram identity: `(u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2)`. -/
theorem sq_steps_parallelogram (u v : ℤ) :
    (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by ring

/-- Signed difference between the diagonal branch parameters: `D₃ - D₄ = 4 * u * v`. -/
theorem branch_sub (u v : ℤ) : D₃ u v - D₄ u v = 4 * u * v := by
  dsimp [D₃, D₄]; ring

/-- Discriminant identity: `(D₃ - D₄) ^ 2 = 16 * D₁ * D₂`. -/
theorem branch_discriminant (u v : ℤ) :
    (D₃ u v - D₄ u v) ^ 2 = 16 * D₁ u * D₂ v := by
  dsimp [D₁, D₂, D₃, D₄]; ring

/-- Unfolded discriminant identity: `((u + v) ^ 2 - (u - v) ^ 2) ^ 2 = 16 * u ^ 2 * v ^ 2`. -/
theorem sq_steps_discriminant (u v : ℤ) :
    ((u + v) ^ 2 - (u - v) ^ 2) ^ 2 = 16 * u ^ 2 * v ^ 2 := by ring

/-- Product identity: `D₃ * D₄ = (D₁ - D₂) ^ 2`. -/
theorem branch_mul (u v : ℤ) :
    D₃ u v * D₄ u v = (D₁ u - D₂ v) ^ 2 := by
  dsimp [D₁, D₂, D₃, D₄]; ring

/-- Unfolded product identity: `(u + v) ^ 2 * (u - v) ^ 2 = (u ^ 2 - v ^ 2) ^ 2`. -/
theorem sq_steps_mul (u v : ℤ) :
    (u + v) ^ 2 * (u - v) ^ 2 = (u ^ 2 - v ^ 2) ^ 2 := by ring

/-- Sum of all four squared branch parameters equals `3 * (D₁ + D₂)`. -/
theorem branch_sum_four (u v : ℤ) :
    D₁ u + D₂ v + D₃ u v + D₄ u v = 3 * (D₁ u + D₂ v) := by
  dsimp [D₁, D₂, D₃, D₄]; ring

/-- Product of all four squared branch parameters equals `(u * v * (u + v) * (u - v)) ^ 2`. -/
theorem branch_prod_four (u v : ℤ) :
    D₁ u * D₂ v * D₃ u v * D₄ u v = (u * v * (u + v) * (u - v)) ^ 2 := by
  dsimp [D₁, D₂, D₃, D₄]; ring

/-- Second moment of the four branch parameters:
`D₁ ^ 2 + D₂ ^ 2 + D₃ ^ 2 + D₄ ^ 2 = 3 * (D₁ + D₂) ^ 2 + 6 * D₁ * D₂`. -/
theorem branch_sum_sq (u v : ℤ) :
    D₁ u ^ 2 + D₂ v ^ 2 + D₃ u v ^ 2 + D₄ u v ^ 2 =
      3 * (D₁ u + D₂ v) ^ 2 + 6 * D₁ u * D₂ v := by
  dsimp [D₁, D₂, D₃, D₄]; ring

/-! ### 3. Exact pairwise difference factorizations -/

theorem D₁_sub_D₂ (u v : ℤ) : D₁ u - D₂ v = (u - v) * (u + v) := by dsimp [D₁, D₂]; ring
theorem D₁_sub_D₃ (u v : ℤ) : D₁ u - D₃ u v = -v * (2 * u + v) := by dsimp [D₁, D₃]; ring
theorem D₁_sub_D₄ (u v : ℤ) : D₁ u - D₄ u v = v * (2 * u - v) := by dsimp [D₁, D₄]; ring
theorem D₂_sub_D₃ (u v : ℤ) : D₂ v - D₃ u v = -u * (u + 2 * v) := by dsimp [D₂, D₃]; ring
theorem D₂_sub_D₄ (u v : ℤ) : D₂ v - D₄ u v = u * (2 * v - u) := by dsimp [D₂, D₄]; ring
theorem D₃_sub_D₄ (u v : ℤ) : D₃ u v - D₄ u v = 4 * u * v := branch_sub u v

private theorem sq_pos_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 0 < x ^ 2 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt <;> nlinarith

/-! ### 4. Positivity and distinctness under `AllDistinct (lucasSquare C u v)` -/

/-- All four squared branch parameters `D₁, D₂, D₃, D₄` are strictly positive whenever
`AllDistinct (lucasSquare C u v)`. -/
theorem branchParams_pos_of_allDistinct {C u v : ℤ}
    (hd : AllDistinct (lucasSquare C u v)) :
    0 < D₁ u ∧ 0 < D₂ v ∧ 0 < D₃ u v ∧ 0 < D₄ u v := by
  rcases (lucas_four_steps_distinct C u v hd).2 with ⟨hu, hv, huv_add, huv_sub⟩
  exact ⟨sq_pos_of_ne_zero hu, sq_pos_of_ne_zero hv,
    sq_pos_of_ne_zero huv_add, sq_pos_of_ne_zero huv_sub⟩

theorem D₁_pos_of_allDistinct {C u v : ℤ} (hd : AllDistinct (lucasSquare C u v)) :
    0 < D₁ u := (branchParams_pos_of_allDistinct hd).1

theorem D₂_pos_of_allDistinct {C u v : ℤ} (hd : AllDistinct (lucasSquare C u v)) :
    0 < D₂ v := (branchParams_pos_of_allDistinct hd).2.1

theorem D₃_pos_of_allDistinct {C u v : ℤ} (hd : AllDistinct (lucasSquare C u v)) :
    0 < D₃ u v := (branchParams_pos_of_allDistinct hd).2.2.1

theorem D₄_pos_of_allDistinct {C u v : ℤ} (hd : AllDistinct (lucasSquare C u v)) :
    0 < D₄ u v := (branchParams_pos_of_allDistinct hd).2.2.2

/-- Every `D ∈ branchParams u v` satisfies `0 < D` whenever `AllDistinct (lucasSquare C u v)`. -/
theorem forall_mem_branchParams_pos {C u v : ℤ}
    (hd : AllDistinct (lucasSquare C u v)) :
    ∀ D ∈ branchParams u v, 0 < D := by
  rcases branchParams_pos_of_allDistinct hd with ⟨h1, h2, h3, h4⟩
  intro D hD
  simp only [branchParams, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl <;> assumption

/-- Exact characterization: `[D₁ u, D₂ v, D₃ u v, D₄ u v].Nodup` holds if and only if
`AllDistinct (lucasSquare C u v)`. -/
theorem branchParams_nodup_iff_allDistinct (C u v : ℤ) :
    [D₁ u, D₂ v, D₃ u v, D₄ u v].Nodup ↔ AllDistinct (lucasSquare C u v) := by
  rw [distinct_lucas_iff]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  constructor
  · rintro ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; apply h34; dsimp [D₃, D₄]; rw [h]; ring
    · intro h; apply h34; dsimp [D₃, D₄]; rw [h]; ring
    · intro h; apply h12; dsimp [D₁, D₂]; rw [h]
    · intro h; apply h12; dsimp [D₁, D₂]; rw [h]; ring
    · intro h; apply h24; dsimp [D₂, D₄]; rw [h]; ring
    · intro h; apply h23; dsimp [D₂, D₃]; rw [h]; ring
    · intro h; apply h14; dsimp [D₁, D₄]; rw [h]; ring
    · intro h; apply h13; dsimp [D₁, D₃]; rw [h]; ring
  · rintro ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h12
      have hsub : (u - v) * (u + v) = 0 := by rw [← D₁_sub_D₂, sub_eq_zero]; exact h12
      rcases mul_eq_zero.mp hsub with h | h
      · exact huv (by omega)
      · exact hunv (by omega)
    · intro h13
      have hsub : (-v) * (2 * u + v) = 0 := by have h := D₁_sub_D₃ u v; linarith
      rcases mul_eq_zero.mp hsub with h | h
      · exact hv (by omega)
      · exact hvn2u (by omega)
    · intro h14
      have hsub : v * (2 * u - v) = 0 := by rw [← D₁_sub_D₄, sub_eq_zero]; exact h14
      rcases mul_eq_zero.mp hsub with h | h
      · exact hv h
      · exact hv2u (by omega)
    · intro h23
      have hsub : (-u) * (u + 2 * v) = 0 := by have h := D₂_sub_D₃ u v; linarith
      rcases mul_eq_zero.mp hsub with h | h
      · exact hu (by omega)
      · exact hun2v (by omega)
    · intro h24
      have hsub : u * (2 * v - u) = 0 := by rw [← D₂_sub_D₄, sub_eq_zero]; exact h24
      rcases mul_eq_zero.mp hsub with h | h
      · exact hu h
      · exact hu2v (by omega)
    · intro h34
      have hsub : 4 * (u * v) = 0 := by
        rw [← mul_assoc, ← D₃_sub_D₄, sub_eq_zero]; exact h34
      have huv0 : u * v = 0 := by linarith
      rcases mul_eq_zero.mp huv0 with h | h
      · exact hu h
      · exact hv h

/-- The four squared branch parameters `[D₁ u, D₂ v, D₃ u v, D₄ u v]` are pairwise distinct
whenever `AllDistinct (lucasSquare C u v)`. -/
theorem branchParams_nodup_of_allDistinct {C u v : ℤ}
    (hd : AllDistinct (lucasSquare C u v)) :
    [D₁ u, D₂ v, D₃ u v, D₄ u v].Nodup :=
  (branchParams_nodup_iff_allDistinct C u v).mpr hd

/-- Unfolded `Nodup` and positivity bundle for `[u ^ 2, v ^ 2, (u + v) ^ 2, (u - v) ^ 2]`
under `AllDistinct (lucasSquare C u v)`. -/
theorem sq_steps_nodup_and_pos_of_allDistinct {C u v : ℤ}
    (hd : AllDistinct (lucasSquare C u v)) :
    [u ^ 2, v ^ 2, (u + v) ^ 2, (u - v) ^ 2].Nodup ∧
      0 < u ^ 2 ∧ 0 < v ^ 2 ∧ 0 < (u + v) ^ 2 ∧ 0 < (u - v) ^ 2 :=
  ⟨branchParams_nodup_of_allDistinct hd, branchParams_pos_of_allDistinct hd⟩

/-! ### 5. Projective cross-ratio invariants -/

/-- Cleared-denominator numerator `(D₁ - D₃) * (D₂ - D₄)` of the cross-ratio `(D₁, D₂; D₃, D₄)`. -/
def crossRatioNum (u v : ℤ) : ℤ := (D₁ u - D₃ u v) * (D₂ v - D₄ u v)

/-- Cleared-denominator denominator `(D₁ - D₄) * (D₂ - D₃)` of `(D₁, D₂; D₃, D₄)`. -/
def crossRatioDen (u v : ℤ) : ℤ := (D₁ u - D₄ u v) * (D₂ v - D₃ u v)

/-- Complementary Plücker term `(D₁ - D₂) * (D₃ - D₄) = crossRatioNum - crossRatioDen`. -/
def crossRatioComp (u v : ℤ) : ℤ := (D₁ u - D₂ v) * (D₃ u v - D₄ u v)

/-- Plücker syzygy: `crossRatioNum u v - crossRatioDen u v = crossRatioComp u v`. -/
theorem crossRatio_plucker (u v : ℤ) :
    crossRatioNum u v - crossRatioDen u v = crossRatioComp u v := by
  dsimp [crossRatioNum, crossRatioDen, crossRatioComp]; ring

theorem crossRatioNum_factored (u v : ℤ) :
    crossRatioNum u v = u * v * (2 * u + v) * (u - 2 * v) := by
  dsimp [crossRatioNum, D₁, D₂, D₃, D₄]; ring

theorem crossRatioDen_factored (u v : ℤ) :
    crossRatioDen u v = -u * v * (2 * u - v) * (u + 2 * v) := by
  dsimp [crossRatioDen, D₁, D₂, D₃, D₄]; ring

theorem crossRatioComp_factored (u v : ℤ) :
    crossRatioComp u v = 4 * u * v * (u - v) * (u + v) := by
  dsimp [crossRatioComp, D₁, D₂, D₃, D₄]; ring

/-- The projective cross-ratio `(D₁, D₂; D₃, D₄)` avoids the three degenerate values `0, ∞, 1`
if and only if `AllDistinct (lucasSquare C u v)`. -/
theorem crossRatio_nondegenerate_iff_allDistinct (C u v : ℤ) :
    (crossRatioNum u v ≠ 0 ∧ crossRatioDen u v ≠ 0 ∧ crossRatioNum u v ≠ crossRatioDen u v) ↔
      AllDistinct (lucasSquare C u v) := by
  rw [← branchParams_nodup_iff_allDistinct C u v]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hnum, hden, hne⟩
    have hcomp : crossRatioComp u v ≠ 0 := by
      rw [← crossRatio_plucker]; exact sub_ne_zero.mpr hne
    unfold crossRatioNum at hnum
    unfold crossRatioDen at hden
    unfold crossRatioComp at hcomp
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · exact fun h => hcomp (by rw [h, sub_self, zero_mul])
    · exact fun h => hnum (by rw [h, sub_self, zero_mul])
    · exact fun h => hden (by rw [h, sub_self, zero_mul])
    · exact fun h => hden (by rw [h, sub_self, mul_zero])
    · exact fun h => hnum (by rw [h, sub_self, mul_zero])
    · exact fun h => hcomp (by rw [h, sub_self, mul_zero])
  · rintro ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
    refine ⟨?_, ?_, ?_⟩
    · exact mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h24)
    · exact mul_ne_zero (sub_ne_zero.mpr h14) (sub_ne_zero.mpr h23)
    · rw [← sub_ne_zero, crossRatio_plucker]
      exact mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h34)

/-! ### 6. Four-curve pencil ordinate syzygies and normalized ordering -/

/-- For points `(X, Yᵢ)` sharing abscissa `X` across `Yᵢ ^ 2 = X ^ 3 - Dᵢ * X`, the branch
parallelogram law `D₃ + D₄ = 2 * (D₁ + D₂)` eliminates `u, v` to give the exact pencil syzygy
`2 * (Y₁ ^ 2 + Y₂ ^ 2) - (Y₃ ^ 2 + Y₄ ^ 2) = 2 * X ^ 3`. -/
theorem pencil_ordinate_parallelogram {u v X Y₁ Y₂ Y₃ Y₄ : ℤ}
    (h1 : Y₁ ^ 2 = X ^ 3 - D₁ u * X) (h2 : Y₂ ^ 2 = X ^ 3 - D₂ v * X)
    (h3 : Y₃ ^ 2 = X ^ 3 - D₃ u v * X) (h4 : Y₄ ^ 2 = X ^ 3 - D₄ u v * X) :
    2 * (Y₁ ^ 2 + Y₂ ^ 2) - (Y₃ ^ 2 + Y₄ ^ 2) = 2 * X ^ 3 := by
  rw [h1, h2, h3, h4]
  dsimp [D₁, D₂, D₃, D₄]
  ring

/-- Ordinate-square discriminant relation across the shared-abscissa four-curve pencil:
`(Y₄ ^ 2 - Y₃ ^ 2) ^ 2 = 16 * (X ^ 3 - Y₁ ^ 2) * (X ^ 3 - Y₂ ^ 2)`. -/
theorem pencil_ordinate_discriminant {u v X Y₁ Y₂ Y₃ Y₄ : ℤ}
    (h1 : Y₁ ^ 2 = X ^ 3 - D₁ u * X) (h2 : Y₂ ^ 2 = X ^ 3 - D₂ v * X)
    (h3 : Y₃ ^ 2 = X ^ 3 - D₃ u v * X) (h4 : Y₄ ^ 2 = X ^ 3 - D₄ u v * X) :
    (Y₄ ^ 2 - Y₃ ^ 2) ^ 2 = 16 * (X ^ 3 - Y₁ ^ 2) * (X ^ 3 - Y₂ ^ 2) := by
  have hd1 : X ^ 3 - Y₁ ^ 2 = D₁ u * X := by linarith
  have hd2 : X ^ 3 - Y₂ ^ 2 = D₂ v * X := by linarith
  have hd34 : Y₄ ^ 2 - Y₃ ^ 2 = (D₃ u v - D₄ u v) * X := by linarith
  rw [hd1, hd2, hd34]
  calc
    ((D₃ u v - D₄ u v) * X) ^ 2 = (D₃ u v - D₄ u v) ^ 2 * X ^ 2 := by ring
    _ = (16 * D₁ u * D₂ v) * X ^ 2 := by rw [branch_discriminant]
    _ = 16 * (D₁ u * X) * (D₂ v * X) := by ring

/-- Ordinate-square product relation across the shared-abscissa four-curve pencil:
`(X ^ 3 - Y₃ ^ 2) * (X ^ 3 - Y₄ ^ 2) = (Y₂ ^ 2 - Y₁ ^ 2) ^ 2`. -/
theorem pencil_ordinate_mul {u v X Y₁ Y₂ Y₃ Y₄ : ℤ}
    (h1 : Y₁ ^ 2 = X ^ 3 - D₁ u * X) (h2 : Y₂ ^ 2 = X ^ 3 - D₂ v * X)
    (h3 : Y₃ ^ 2 = X ^ 3 - D₃ u v * X) (h4 : Y₄ ^ 2 = X ^ 3 - D₄ u v * X) :
    (X ^ 3 - Y₃ ^ 2) * (X ^ 3 - Y₄ ^ 2) = (Y₂ ^ 2 - Y₁ ^ 2) ^ 2 := by
  have hd3 : X ^ 3 - Y₃ ^ 2 = D₃ u v * X := by linarith
  have hd4 : X ^ 3 - Y₄ ^ 2 = D₄ u v * X := by linarith
  have hd12 : Y₂ ^ 2 - Y₁ ^ 2 = (D₁ u - D₂ v) * X := by linarith
  rw [hd3, hd4, hd12]
  calc
    (D₃ u v * X) * (D₄ u v * X) = (D₃ u v * D₄ u v) * X ^ 2 := by ring
    _ = (D₁ u - D₂ v) ^ 2 * X ^ 2 := by rw [branch_mul]
    _ = ((D₁ u - D₂ v) * X) ^ 2 := by ring

/-- Under normalized Lucas parameters (`0 < v < u` and `u ≠ 2 * v`), the four branch parameters
satisfy `0 < D₄ < D₂ < D₁ < D₃` when `u < 2 * v`, or `0 < D₂ < D₄ < D₁ < D₃` when `2 * v < u`. -/
theorem normalized_branchParams_order_dichotomy {u v : ℤ}
    (hv : 0 < v) (hvu : v < u) (hu2v : u ≠ 2 * v) :
    (u < 2 * v ∧ 0 < D₄ u v ∧ D₄ u v < D₂ v ∧ D₂ v < D₁ u ∧ D₁ u < D₃ u v) ∨
    (2 * v < u ∧ 0 < D₂ v ∧ D₂ v < D₄ u v ∧ D₄ u v < D₁ u ∧ D₁ u < D₃ u v) := by
  dsimp [D₁, D₂, D₃, D₄]
  rcases lt_or_gt_of_ne hu2v with hlt | hgt
  · left; exact ⟨hlt, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · right; exact ⟨hgt, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Any `IsMagicSquareOfSquares S` induces normalized Lucas parameters `(C, u, v)` whose four
squared branch parameters `[D₁ u, D₂ v, D₃ u v, D₄ u v]` are strictly positive, pairwise
distinct, and satisfy the strict ordering dichotomy. -/
theorem magic_square_branchParams_summary (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    ∃ C u v : ℤ, 0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      IsMagicSquareOfSquares (lucasSquare C u v) ∧ C = S.a11 ∧
      [D₁ u, D₂ v, D₃ u v, D₄ u v].Nodup ∧
      (0 < D₁ u ∧ 0 < D₂ v ∧ 0 < D₃ u v ∧ 0 < D₄ u v) ∧
      ((u < 2 * v ∧ 0 < D₄ u v ∧ D₄ u v < D₂ v ∧ D₂ v < D₁ u ∧ D₁ u < D₃ u v) ∨
       (2 * v < u ∧ 0 < D₂ v ∧ D₂ v < D₄ u v ∧ D₄ u v < D₁ u ∧ D₁ u < D₃ u v)) := by
  rcases exists_normalized_lucas_of_magic S hS with ⟨C, u, v, hv, hvu, hu2v, hM, hC⟩
  exact ⟨C, u, v, hv, hvu, hu2v, hM, hC,
    branchParams_nodup_of_allDistinct hM.2.1,
    branchParams_pos_of_allDistinct hM.2.1,
    normalized_branchParams_order_dichotomy hv hvu hu2v⟩

end MagicSquared.Elliptic.CrossRatioInvariants
