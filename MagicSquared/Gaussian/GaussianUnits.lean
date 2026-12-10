import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring

/-!
# Units of the Gaussian integers and first-quadrant associates

* `gaussian_unit_norm_one` : `IsUnit u ↔ u.norm = 1`.
* `gaussian_unit_cases`    : the units are exactly `1, -1, i, -i`.
* `gaussian_associated_pos_re_im` : two associated Gaussian integers with all
  coordinates strictly positive are equal.
* `gaussian_not_associated_swap` : with `0 < a < b` and `0 < c < d`,
  `⟨a, b⟩` is never associated to `⟨d, c⟩`.
-/

namespace MagicSquared.Gaussian

open GaussianInt

theorem gaussian_unit_norm_one (u : GaussianInt) : IsUnit u ↔ u.norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) u).symm

theorem gaussian_unit_natAbs_norm_one (u : GaussianInt) : IsUnit u ↔ u.norm.natAbs = 1 :=
  Zsqrtd.norm_eq_one_iff.symm

theorem gaussian_unit_cases (u : GaussianInt) (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hn := (gaussian_unit_norm_one u).1 hu
  rw [Zsqrtd.norm_def] at hn
  obtain ⟨x, y⟩ := u
  simp only at hn
  have hx : x * x + y * y = 1 := by linarith
  have hx1 : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg y]
  have hy1 : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg x]
  obtain ⟨hx1, hx2⟩ := hx1
  obtain ⟨hy1, hy2⟩ := hy1
  have hxs : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hys : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hxs with rfl | rfl | rfl <;> rcases hys with rfl | rfl | rfl
  · norm_num at hx
  · right; left; ext <;> simp
  · norm_num at hx
  · right; right; right; rfl
  · norm_num at hx
  · right; right; left; rfl
  · norm_num at hx
  · left; ext <;> simp
  · norm_num at hx

/-- Multiplication by a unit, written out coordinatewise. -/
private theorem mul_unit_cases (a b : ℤ) (u : GaussianInt) (hu : IsUnit u) :
    (⟨a, b⟩ * u : GaussianInt) = ⟨a, b⟩ ∨ (⟨a, b⟩ * u : GaussianInt) = ⟨-a, -b⟩ ∨
    (⟨a, b⟩ * u : GaussianInt) = ⟨-b, a⟩ ∨ (⟨a, b⟩ * u : GaussianInt) = ⟨b, -a⟩ := by
  rcases gaussian_unit_cases u hu with rfl | rfl | rfl | rfl
  · left; simp
  · right; left; ext <;> simp
  · right; right; left; ext <;> simp [Zsqrtd.mul_re, Zsqrtd.mul_im]
  · right; right; right; ext <;> simp [Zsqrtd.mul_re, Zsqrtd.mul_im]

theorem gaussian_associated_pos_eq {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : Associated (⟨a, b⟩ : GaussianInt) ⟨c, d⟩) : a = c ∧ b = d := by
  obtain ⟨u, hu⟩ := h
  rcases mul_unit_cases a b u u.isUnit with h | h | h | h <;> rw [h] at hu <;>
    simp only [Zsqrtd.mk.injEq] at hu <;> omega

theorem gaussian_not_associated_swap {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hc : 0 < c) (hd : 0 < d) (hcd : c < d)
    (h : Associated (⟨a, b⟩ : GaussianInt) ⟨d, c⟩) : False := by
  obtain ⟨u, hu⟩ := h
  rcases mul_unit_cases a b u u.isUnit with h | h | h | h <;> rw [h] at hu <;>
    simp only [Zsqrtd.mk.injEq] at hu <;> omega

/-- First-quadrant associates with `0 < a < b`, `0 < c < d`: associated to `⟨c, d⟩`
or to `⟨d, c⟩` forces `(a, b) = (c, d)`. -/
theorem gaussian_associated_pos_re_im {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hc : 0 < c) (hd : 0 < d) (hcd : c < d)
    (h : Associated (⟨a, b⟩ : GaussianInt) ⟨c, d⟩ ∨
      Associated (⟨a, b⟩ : GaussianInt) ⟨d, c⟩) : a = c ∧ b = d := by
  rcases h with h | h
  · exact gaussian_associated_pos_eq ha hb hc hd h
  · exact (gaussian_not_associated_swap ha hb hab hc hd hcd h).elim

end MagicSquared.Gaussian
