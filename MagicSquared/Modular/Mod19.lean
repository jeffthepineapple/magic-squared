import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 19

This file analyzes the Lucas parametrization `lucasSquare C u v` over `ZMod 19`.
Because `-1` is a quadratic non-residue modulo 19 (`19 ≡ 3 (mod 4)`), and the
quadratic residues modulo 19 are `{0, 1, 4, 5, 6, 7, 9, 11, 16, 17}`, exhaustive
finite verification (`decide`) establishes strong local constraints:

1. **Zero center (`C = 0`)**: forces `u = 0` and `v = 0` in `ZMod 19`.
2. **Nonzero center (`C ≠ 0`)**: forbids any of the 9 Lucas entries from being `0`
   in `ZMod 19`.
3. **Step vanishing**: for *every* solution `(C, u, v) ∈ (ZMod 19)³`, at least one
   Lucas step vanishes modulo 19 (`u = 0 ∨ v = 0`, equivalently `u * v = 0`).
4. **Exact classification**: every solution `(C, u, v) ∈ (ZMod 19)³` satisfies either
   `u = 0` with `v ∈ {0, ±3C, ±4C}` or `v = 0` with `u ∈ {0, ±3C, ±4C}`.

These `ZMod 19` constraints are lifted to divisibility results over `ℤ` for
`lucasSquare` and `IsMagicSquareOfSquares`.
-/

namespace MagicSquared.Modular.Mod19

/-- Fast decidable quadratic-residue test in `ZMod 19`. -/
def isSq19 (x : ZMod 19) : Bool :=
  x == 0 || x == 1 || x == 4 || x == 5 || x == 6 ||
  x == 7 || x == 9 || x == 11 || x == 16 || x == 17

/-- `isSq19 x = true` iff `x` is a square in `ZMod 19`. -/
theorem isSq19_iff (x : ZMod 19) : isSq19 x = true ↔ ∃ r : ZMod 19, x = r ^ 2 := by
  revert x
  decide

/-- Every integer square reduces to a square in `ZMod 19`. -/
theorem isSq19_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    isSq19 (n : ZMod 19) = true := by
  rcases h with ⟨r, rfl⟩
  rw [isSq19_iff]
  exact ⟨(r : ZMod 19), by push_cast; rfl⟩

/-- Multiplying a square in `ZMod 19` by a square preserves `isSq19`. -/
theorem isSq19_mul_sq {x d : ZMod 19} (hx : isSq19 x = true) :
    isSq19 (x * d ^ 2) = true := by
  rw [isSq19_iff] at hx ⊢
  rcases hx with ⟨r, rfl⟩
  exact ⟨r * d, by ring⟩

/-- All 9 entries of the Lucas square `(C, u, v)` are squares in `ZMod 19`. -/
def lucasSquares19 (C u v : ZMod 19) : Prop :=
  isSq19 (C - u) = true ∧
  isSq19 (C + u + v) = true ∧
  isSq19 (C - v) = true ∧
  isSq19 (C + u - v) = true ∧
  isSq19 C = true ∧
  isSq19 (C - u + v) = true ∧
  isSq19 (C + v) = true ∧
  isSq19 (C - u - v) = true ∧
  isSq19 (C + u) = true

instance (C u v : ZMod 19) : Decidable (lucasSquares19 C u v) := by
  unfold lucasSquares19
  infer_instance

/-- None of the 9 entries of the Lucas square `(C, u, v)` is `0` in `ZMod 19`. -/
def lucasAllNonzero19 (C u v : ZMod 19) : Prop :=
  C - u ≠ 0 ∧
  C + u + v ≠ 0 ∧
  C - v ≠ 0 ∧
  C + u - v ≠ 0 ∧
  C ≠ 0 ∧
  C - u + v ≠ 0 ∧
  C + v ≠ 0 ∧
  C - u - v ≠ 0 ∧
  C + u ≠ 0

instance (C u v : ZMod 19) : Decidable (lucasAllNonzero19 C u v) := by
  unfold lucasAllNonzero19
  infer_instance

/-- Scaling `(C, u, v)` by `d ^ 2` preserves `lucasSquares19`. -/
theorem lucasSquares19_scale {C u v d : ZMod 19} (h : lucasSquares19 C u v) :
    lucasSquares19 (C * d ^ 2) (u * d ^ 2) (v * d ^ 2) := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sub_mul] using isSq19_mul_sq (d := d) h00
  · simpa [add_mul] using isSq19_mul_sq (d := d) h01
  · simpa [sub_mul] using isSq19_mul_sq (d := d) h02
  · simpa [add_mul, sub_mul] using isSq19_mul_sq (d := d) h10
  · exact isSq19_mul_sq (d := d) h11
  · simpa [add_mul, sub_mul] using isSq19_mul_sq (d := d) h12
  · simpa [add_mul] using isSq19_mul_sq (d := d) h20
  · simpa [sub_mul] using isSq19_mul_sq (d := d) h21
  · simpa [add_mul] using isSq19_mul_sq (d := d) h22

/-- Every nonzero square in `ZMod 19` has a square inverse. -/
private theorem exists_inv_sq19 (C : ZMod 19) (hC0 : C ≠ 0) (hCsq : isSq19 C = true) :
    ∃ d : ZMod 19, C * d ^ 2 = 1 := by
  revert C hC0 hCsq
  decide

/-- When `C = 0` in `ZMod 19`, both Lucas steps must vanish (`u = 0` and `v = 0`). -/
theorem mod19_center_zero_forces_uv_zero (u v : ZMod 19) :
    lucasSquares19 0 u v → u = 0 ∧ v = 0 := by
  revert u v
  decide

/-- For unit center `C = 1` in `ZMod 19`, no Lucas entry can be `0`. -/
theorem mod19_unit_forbids_zero_entry (u v : ZMod 19) :
    lucasSquares19 1 u v → lucasAllNonzero19 1 u v := by
  revert u v
  decide

/-- Exact classification of all `(u, v) ∈ (ZMod 19)²` with `lucasSquares19 1 u v`. -/
theorem mod19_unit_classification (u v : ZMod 19) :
    lucasSquares19 1 u v →
      (u = 0 ∧ (v = 0 ∨ v = 3 ∨ v = -3 ∨ v = 4 ∨ v = -4)) ∨
      (v = 0 ∧ (u = 0 ∨ u = 3 ∨ u = -3 ∨ u = 4 ∨ u = -4)) := by
  revert u v
  decide

/-- If `C ≠ 0` in `ZMod 19` and all 9 Lucas entries are squares, then none of the 9 entries is `0`. -/
theorem mod19_nonzero_center_forbids_zero_entry (C u v : ZMod 19)
    (h : lucasSquares19 C u v) (hC : C ≠ 0) :
    lucasAllNonzero19 C u v := by
  rcases exists_inv_sq19 C hC h.2.2.2.2.1 with ⟨d, hd⟩
  have h1 : lucasSquares19 1 (u * d ^ 2) (v * d ^ 2) := by
    have hs := lucasSquares19_scale (d := d) h
    rwa [hd] at hs
  have hnz := mod19_unit_forbids_zero_entry (u * d ^ 2) (v * d ^ 2) h1
  rcases hnz with ⟨h00, h01, h02, h10, _h11, h12, h20, h21, h22⟩
  have nz_of : ∀ x : ZMod 19, x * d ^ 2 ≠ 0 → x ≠ 0 := by
    intro x hx h0
    apply hx
    simp [h0]
  refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩
  · exact nz_of (C - u) (by simpa [sub_mul, hd] using h00)
  · exact nz_of (C + u + v) (by simpa [add_mul, hd] using h01)
  · exact nz_of (C - v) (by simpa [sub_mul, hd] using h02)
  · exact nz_of (C + u - v) (by simpa [add_mul, sub_mul, hd] using h10)
  · exact nz_of (C - u + v) (by simpa [add_mul, sub_mul, hd] using h12)
  · exact nz_of (C + v) (by simpa [add_mul, hd] using h20)
  · exact nz_of (C - u - v) (by simpa [sub_mul, hd] using h21)
  · exact nz_of (C + u) (by simpa [add_mul, hd] using h22)

/-- Complete classification of all `(C, u, v) ∈ (ZMod 19)³` whose 9 Lucas entries are squares. -/
theorem mod19_classification (C u v : ZMod 19) (h : lucasSquares19 C u v) :
    (u = 0 ∧ (v = 0 ∨ v = 3 * C ∨ v = -3 * C ∨ v = 4 * C ∨ v = -4 * C)) ∨
    (v = 0 ∧ (u = 0 ∨ u = 3 * C ∨ u = -3 * C ∨ u = 4 * C ∨ u = -4 * C)) := by
  by_cases hC : C = 0
  · subst hC
    have huv := mod19_center_zero_forces_uv_zero u v h
    exact Or.inl ⟨huv.1, Or.inl huv.2⟩
  · rcases exists_inv_sq19 C hC h.2.2.2.2.1 with ⟨d, hd⟩
    have h1 : lucasSquares19 1 (u * d ^ 2) (v * d ^ 2) := by
      have hs := lucasSquares19_scale (d := d) h
      rwa [hd] at hs
    have hcl := mod19_unit_classification (u * d ^ 2) (v * d ^ 2) h1
    have unscale : ∀ (x k : ZMod 19), x * d ^ 2 = k → x = k * C := by
      intro x k hxk
      calc
        x = x * 1 := by ring
        _ = x * (C * d ^ 2) := by rw [hd]
        _ = (x * d ^ 2) * C := by ring
        _ = k * C := by rw [hxk]
    rcases hcl with ⟨hu0, hv⟩ | ⟨hv0, hu⟩
    · left
      refine ⟨by simpa using unscale u 0 hu0, ?_⟩
      rcases hv with h0 | h3 | hn3 | h4 | hn4
      · exact Or.inl (by simpa using unscale v 0 h0)
      · exact Or.inr (Or.inl (unscale v 3 h3))
      · exact Or.inr (Or.inr (Or.inl (unscale v (-3) hn3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (unscale v 4 h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (unscale v (-4) hn4))))
    · right
      refine ⟨by simpa using unscale v 0 hv0, ?_⟩
      rcases hu with h0 | h3 | hn3 | h4 | hn4
      · exact Or.inl (by simpa using unscale u 0 h0)
      · exact Or.inr (Or.inl (unscale u 3 h3))
      · exact Or.inr (Or.inr (Or.inl (unscale u (-3) hn3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (unscale u 4 h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (unscale u (-4) hn4))))

/-- For every solution `(C, u, v) ∈ (ZMod 19)³`, at least one of `u` or `v` is `0`. -/
theorem mod19_u_eq_zero_or_v_eq_zero (C u v : ZMod 19) (h : lucasSquares19 C u v) :
    u = 0 ∨ v = 0 := by
  rcases mod19_classification C u v h with ⟨hu, _⟩ | ⟨hv, _⟩
  · exact Or.inl hu
  · exact Or.inr hv

/-- For every solution `(C, u, v) ∈ (ZMod 19)³`, `u * v = 0`. -/
theorem mod19_uv_eq_zero (C u v : ZMod 19) (h : lucasSquares19 C u v) :
    u * v = 0 := by
  rcases mod19_u_eq_zero_or_v_eq_zero C u v h with hu | hv
  · simp [hu]
  · simp [hv]

/-! ### Lifting to integer Lucas squares and `IsMagicSquareOfSquares` -/

/-- If all 9 entries of `lucasSquare C u v` are positive squares, their reductions satisfy `lucasSquares19`. -/
theorem lucasSquares19_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    lucasSquares19 (C : ZMod 19) (u : ZMod 19) (v : ZMod 19) := by
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, isSq19 (x : ZMod 19) = true :=
    fun x hx => isSq19_of_isSquareInt (h x hx).2
  unfold Square3x3.toList lucasSquare at hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hmem (C - u) (by simp)
  · simpa using hmem (C + u + v) (by simp)
  · simpa using hmem (C - v) (by simp)
  · simpa using hmem (C + u - v) (by simp)
  · simpa using hmem C (by simp)
  · simpa using hmem (C - u + v) (by simp)
  · simpa using hmem (C + v) (by simp)
  · simpa using hmem (C - u - v) (by simp)
  · simpa using hmem (C + u) (by simp)

/-- Helper: integer divisibility by `19` is equivalent to vanishing in `ZMod 19`. -/
private theorem dvd19_iff (n : ℤ) : (19 : ℤ) ∣ n ↔ (n : ZMod 19) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n 19).symm

/-- In any Lucas square of positive squares, `19` divides at least one of the steps `u` or `v`. -/
theorem mod19_lucas_dvd_u_or_v (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (19 : ℤ) ∣ u ∨ (19 : ℤ) ∣ v := by
  have h19 := mod19_u_eq_zero_or_v_eq_zero (C : ZMod 19) (u : ZMod 19) (v : ZMod 19)
    (lucasSquares19_of_allPositiveSquares C u v h)
  simpa only [dvd19_iff] using h19

/-- If `19` divides the center `C` of a Lucas square of positive squares, then `19` divides
both steps `u, v` and every entry of the square. -/
theorem mod19_lucas_center_dvd_implies_all_dvd (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : (19 : ℤ) ∣ C) :
    (19 : ℤ) ∣ u ∧ (19 : ℤ) ∣ v ∧ ∀ x ∈ (lucasSquare C u v).toList, (19 : ℤ) ∣ x := by
  have hC0 : (C : ZMod 19) = 0 := (dvd19_iff C).mp hC
  have h19 := lucasSquares19_of_allPositiveSquares C u v h
  rw [hC0] at h19
  have huv := mod19_center_zero_forces_uv_zero (u : ZMod 19) (v : ZMod 19) h19
  have hu : (19 : ℤ) ∣ u := (dvd19_iff u).mpr huv.1
  have hv : (19 : ℤ) ∣ v := (dvd19_iff v).mpr huv.2
  refine ⟨hu, hv, ?_⟩
  intro x hx
  unfold Square3x3.toList lucasSquare at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_sub hC hu
  · exact dvd_add (dvd_add hC hu) hv
  · exact dvd_sub hC hv
  · exact dvd_sub (dvd_add hC hu) hv
  · exact hC
  · exact dvd_add (dvd_sub hC hu) hv
  · exact dvd_add hC hv
  · exact dvd_sub (dvd_sub hC hu) hv
  · exact dvd_add hC hu

/-- If `19 ∤ C` in a Lucas square of positive squares, then `19` divides none of its 9 entries. -/
theorem mod19_lucas_not_dvd_center_forbids_dvd_entry (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ ((19 : ℤ) ∣ C)) :
    ∀ x ∈ (lucasSquare C u v).toList, ¬ ((19 : ℤ) ∣ x) := by
  have hCnz : (C : ZMod 19) ≠ 0 := mt (dvd19_iff C).mpr hC
  have hnz := mod19_nonzero_center_forbids_zero_entry (C : ZMod 19) (u : ZMod 19) (v : ZMod 19)
    (lucasSquares19_of_allPositiveSquares C u v h) hCnz
  rcases hnz with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx
  unfold Square3x3.toList lucasSquare at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [dvd19_iff]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using h00
  · simpa using h01
  · simpa using h02
  · simpa using h10
  · simpa using h11
  · simpa using h12
  · simpa using h20
  · simpa using h21
  · simpa using h22

/-- Exact integer congruence classification modulo 19 for any Lucas square of positive squares. -/
theorem mod19_lucas_exact_congruence (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    ((19 : ℤ) ∣ u ∧
      ((19 : ℤ) ∣ v ∨ (19 : ℤ) ∣ (v - 3 * C) ∨ (19 : ℤ) ∣ (v + 3 * C) ∨
       (19 : ℤ) ∣ (v - 4 * C) ∨ (19 : ℤ) ∣ (v + 4 * C))) ∨
    ((19 : ℤ) ∣ v ∧
      ((19 : ℤ) ∣ u ∨ (19 : ℤ) ∣ (u - 3 * C) ∨ (19 : ℤ) ∣ (u + 3 * C) ∨
       (19 : ℤ) ∣ (u - 4 * C) ∨ (19 : ℤ) ∣ (u + 4 * C))) := by
  have hcl := mod19_classification (C : ZMod 19) (u : ZMod 19) (v : ZMod 19)
    (lucasSquares19_of_allPositiveSquares C u v h)
  have sub_eq : ∀ (a k : ℤ), (a : ZMod 19) = (k : ZMod 19) * (C : ZMod 19) →
      (19 : ℤ) ∣ (a - k * C) := by
    intro a k hak
    rw [dvd19_iff]
    push_cast
    rw [hak, sub_self]
  have add_eq : ∀ (a k : ℤ), (a : ZMod 19) = -(k : ZMod 19) * (C : ZMod 19) →
      (19 : ℤ) ∣ (a + k * C) := by
    intro a k hak
    rw [dvd19_iff]
    push_cast
    rw [hak]
    ring
  rcases hcl with ⟨hu0, hv⟩ | ⟨hv0, hu⟩
  · left
    refine ⟨(dvd19_iff u).mpr hu0, ?_⟩
    rcases hv with h0 | h3 | hn3 | h4 | hn4
    · exact Or.inl ((dvd19_iff v).mpr h0)
    · exact Or.inr (Or.inl (sub_eq v 3 (by simpa using h3)))
    · exact Or.inr (Or.inr (Or.inl (add_eq v 3 (by simpa using hn3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq v 4 (by simpa using h4)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (add_eq v 4 (by simpa using hn4)))))
  · right
    refine ⟨(dvd19_iff v).mpr hv0, ?_⟩
    rcases hu with h0 | h3 | hn3 | h4 | hn4
    · exact Or.inl ((dvd19_iff u).mpr h0)
    · exact Or.inr (Or.inl (sub_eq u 3 (by simpa using h3)))
    · exact Or.inr (Or.inr (Or.inl (add_eq u 3 (by simpa using hn3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq u 4 (by simpa using h4)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (add_eq u 4 (by simpa using hn4)))))

/-- For any 3×3 magic square of squares, if `19 ∤ S.a11` then `19` divides none of its entries. -/
theorem mod19_magic_not_dvd_center_forbids_dvd_entry (S : Square3x3)
    (h : IsMagicSquareOfSquares S) (hC : ¬ ((19 : ℤ) ∣ S.a11)) :
    ∀ x ∈ S.toList, ¬ ((19 : ℤ) ∣ x) := by
  rcases h with ⟨⟨M, hM⟩, _hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hpos ⊢
  exact mod19_lucas_not_dvd_center_forbids_dvd_entry S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos hC

/-- For any 3×3 magic square of squares, `19` divides the center iff `19` divides some entry. -/
theorem mod19_magic_dvd_center_iff_exists_dvd_entry (S : Square3x3)
    (h : IsMagicSquareOfSquares S) :
    (19 : ℤ) ∣ S.a11 ↔ ∃ x ∈ S.toList, (19 : ℤ) ∣ x := by
  constructor
  · intro hC
    exact ⟨S.a11, by simp [Square3x3.toList], hC⟩
  · rintro ⟨x, hx, h19x⟩
    by_contra hC
    exact mod19_magic_not_dvd_center_forbids_dvd_entry S h hC x hx h19x

/-- For any 3×3 magic square of squares, `19` divides at least one of the two primary Lucas steps. -/
theorem mod19_magic_dvd_step (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (19 : ℤ) ∣ (S.a22 - S.a11) ∨ (19 : ℤ) ∣ (S.a20 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hpos
  exact mod19_lucas_dvd_u_or_v S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

end MagicSquared.Modular.Mod19
