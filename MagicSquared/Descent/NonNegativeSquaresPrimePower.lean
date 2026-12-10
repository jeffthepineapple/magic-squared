import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Magic Squares of Non-Negative Squares Must Have All Entries Strictly Positive

Allowing `0 = 0²` in a `3×3` magic square of distinct squares produces no new solutions:
1. If the center entry `C = 0`, then opposite entries sum to `2 * C = 0`; since all entries are
   non-negative, every opposite pair `(C - d, C + d)` must be `(0, 0)`, contradicting `AllDistinct`.
2. If `C = c² > 0` and some perimeter entry `C ± d` is `0`, its antipodal partner equals
   `2 * C = 2 * c² = z²`, which is impossible for `c ≠ 0` by infinite descent at the prime `2`
   (since `v₂(z²)` is even while `v₂(2 * c²)` is odd).

Consequently, `0 ∉ S.toList` for every `S` satisfying `IsMagicSquareOfNonNegSquares S`, and
`IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S`. Moreover, since every integer square
is automatically non-negative, any `3×3` magic square of 9 distinct integer squares automatically
has all 9 entries strictly positive.
-/

namespace MagicSquared.Descent.NonNegativeSquaresPrimePower

/-- All 9 entries of `S` are non-negative integer squares (`0²` allowed a priori). -/
def AllNonNegSquares (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, 0 ≤ x ∧ IsSquareInt x

/-- A `3×3` magic square of 9 pairwise distinct non-negative integer squares. -/
def IsMagicSquareOfNonNegSquares (S : Square3x3) : Prop :=
  (∃ M, IsMagicSum S M) ∧ AllDistinct S ∧ AllNonNegSquares S

/-- Infinite descent at `2` on `ℕ`: `2 * c² = z²` forces `c = 0` and `z = 0`. -/
theorem two_mul_sq_eq_sq_nat (c z : ℕ) (h : 2 * c ^ 2 = z ^ 2) : c = 0 ∧ z = 0 := by
  induction' c using Nat.strong_induction_on with c ih generalizing z
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · refine ⟨rfl, ?_⟩
    have hz2 : z ^ 2 = 0 := by omega
    exact pow_eq_zero hz2
  · have h2z2 : 2 ∣ z ^ 2 := ⟨c ^ 2, h.symm⟩
    have h2z : 2 ∣ z := Nat.prime_two.dvd_of_dvd_pow h2z2
    obtain ⟨z', rfl⟩ := h2z
    have hc2_eq : c ^ 2 = 2 * z' ^ 2 := by
      have h4 : 2 * c ^ 2 = 2 * (2 * z' ^ 2) := by
        calc
          2 * c ^ 2 = (2 * z') ^ 2 := h
          _ = 2 * (2 * z' ^ 2) := by ring
      omega
    have h2c2 : 2 ∣ c ^ 2 := ⟨z' ^ 2, hc2_eq⟩
    have h2c : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow h2c2
    obtain ⟨c', rfl⟩ := h2c
    have hc'_lt : c' < 2 * c' := by omega
    have hc'_eq : 2 * c' ^ 2 = z' ^ 2 := by
      have h4' : 2 * (2 * c' ^ 2) = 2 * z' ^ 2 := by
        calc
          2 * (2 * c' ^ 2) = (2 * c') ^ 2 := by ring
          _ = 2 * z' ^ 2 := hc2_eq
      omega
    obtain ⟨hc'0, _⟩ := ih c' hc'_lt z' hc'_eq
    omega

/-- Over `ℤ`, `2 * c² = z²` forces `c = 0` and `z = 0`. -/
theorem two_mul_sq_eq_sq_int (c z : ℤ) (h : 2 * c ^ 2 = z ^ 2) : c = 0 ∧ z = 0 := by
  have hnat : 2 * c.natAbs ^ 2 = z.natAbs ^ 2 := by
    have hcast : ((2 * c.natAbs ^ 2 : ℕ) : ℤ) = ((z.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, h]
    exact_mod_cast hcast
  obtain ⟨hc0, hz0⟩ := two_mul_sq_eq_sq_nat c.natAbs z.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp hc0, Int.natAbs_eq_zero.mp hz0⟩

/-- If both `C` and `2 * C` are integer squares, then `C = 0`. -/
theorem two_mul_isSquareInt_imp_zero {C : ℤ}
    (hC : IsSquareInt C) (h2C : IsSquareInt (2 * C)) : C = 0 := by
  obtain ⟨c, rfl⟩ := hC
  obtain ⟨z, hz⟩ := h2C
  obtain ⟨hc0, _⟩ := two_mul_sq_eq_sq_int c z hz
  rw [hc0]
  ring

/-- In any antipodal pair `(C - d, C + d)` of integer squares with `0 < C` and `IsSquareInt C`,
neither entry can be `0`. -/
private theorem antipodal_pair_ne_zero {C d : ℤ}
    (hC_pos : 0 < C) (hC_sq : IsSquareInt C)
    (hm_sq : IsSquareInt (C - d)) (hp_sq : IsSquareInt (C + d)) :
    C - d ≠ 0 ∧ C + d ≠ 0 := by
  constructor
  · intro hm0
    have h2C : 2 * C = C + d := by linarith
    have h2C_sq : IsSquareInt (2 * C) := by rwa [h2C]
    have hC0 : C = 0 := two_mul_isSquareInt_imp_zero hC_sq h2C_sq
    linarith
  · intro hp0
    have h2C : 2 * C = C - d := by linarith
    have h2C_sq : IsSquareInt (2 * C) := by rwa [h2C]
    have hC0 : C = 0 := two_mul_isSquareInt_imp_zero hC_sq h2C_sq
    linarith

/-- The center entry of any magic square of distinct non-negative squares is strictly positive. -/
theorem center_pos_of_nonneg_magic (S : Square3x3) (h : IsMagicSquareOfNonNegSquares S) :
    0 < S.a11 := by
  obtain ⟨⟨M, hM⟩, hdist, hnonneg⟩ := h
  have hL : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hdistL : AllDistinct (lucasSquare C u v) := by rwa [← hL]
  have hu_ne : u ≠ 0 := ((distinct_lucas_iff C u v).mp hdistL).1
  have h00_nonneg : 0 ≤ C - u :=
    (hnonneg (C - u) (by rw [hL]; simp [Square3x3.toList, lucasSquare])).1
  have h22_nonneg : 0 ≤ C + u :=
    (hnonneg (C + u) (by rw [hL]; simp [Square3x3.toList, lucasSquare])).1
  have hC_nonneg : 0 ≤ C := by linarith
  have hC_ne : C ≠ 0 := by
    intro hC0
    apply hu_ne
    linarith
  omega

/-- **No Zero Entry Theorem.**
No `3×3` magic square of 9 distinct non-negative squares can contain `0` as an entry. -/
theorem no_zero_entry_in_nonneg_magic_square (S : Square3x3)
    (h : IsMagicSquareOfNonNegSquares S) :
    (0 : ℤ) ∉ S.toList := by
  have hC_pos : 0 < S.a11 := center_pos_of_nonneg_magic S h
  obtain ⟨⟨M, hM⟩, _, hnonneg⟩ := h
  have hL : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := by
    intro x hx
    rw [← hL] at hx
    exact (hnonneg x hx).2
  have hC_sq : IsSquareInt C := hsq C (by simp [Square3x3.toList, lucasSquare])
  obtain ⟨h00, h22⟩ := antipodal_pair_ne_zero (d := u) hC_pos hC_sq
    (hsq (C - u) (by simp [Square3x3.toList, lucasSquare]))
    (hsq (C + u) (by simp [Square3x3.toList, lucasSquare]))
  obtain ⟨h02, h20⟩ := antipodal_pair_ne_zero (d := v) hC_pos hC_sq
    (hsq (C - v) (by simp [Square3x3.toList, lucasSquare]))
    (hsq (C + v) (by simp [Square3x3.toList, lucasSquare]))
  have hm_add : C - (u + v) = C - u - v := by ring
  have hp_add : C + (u + v) = C + u + v := by ring
  obtain ⟨h21, h01⟩ := antipodal_pair_ne_zero (d := u + v) hC_pos hC_sq
    (by rw [hm_add]; exact hsq (C - u - v) (by simp [Square3x3.toList, lucasSquare]))
    (by rw [hp_add]; exact hsq (C + u + v) (by simp [Square3x3.toList, lucasSquare]))
  rw [hm_add] at h21
  rw [hp_add] at h01
  have hm_sub : C - (u - v) = C - u + v := by ring
  have hp_sub : C + (u - v) = C + u - v := by ring
  obtain ⟨h12, h10⟩ := antipodal_pair_ne_zero (d := u - v) hC_pos hC_sq
    (by rw [hm_sub]; exact hsq (C - u + v) (by simp [Square3x3.toList, lucasSquare]))
    (by rw [hp_sub]; exact hsq (C + u - v) (by simp [Square3x3.toList, lucasSquare]))
  rw [hm_sub] at h12
  rw [hp_sub] at h10
  have h11 : C ≠ 0 := by omega
  rw [hL]
  simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0)
  · exact h00 h0.symm
  · exact h01 h0.symm
  · exact h02 h0.symm
  · exact h10 h0.symm
  · exact h11 h0.symm
  · exact h12 h0.symm
  · exact h20 h0.symm
  · exact h21 h0.symm
  · exact h22 h0.symm

/-- Every entry of a magic square of distinct non-negative squares is a strictly positive square. -/
theorem allPositiveSquares_of_nonneg_magic (S : Square3x3)
    (h : IsMagicSquareOfNonNegSquares S) :
    AllPositiveSquares S := by
  have hno0 : (0 : ℤ) ∉ S.toList := no_zero_entry_in_nonneg_magic_square S h
  intro x hx
  obtain ⟨hx_nonneg, hx_sq⟩ := h.2.2 x hx
  have hx_ne : x ≠ 0 := by
    rintro rfl
    exact hno0 hx
  exact ⟨by omega, hx_sq⟩

/-- **Equivalence of Non-Negative and Strictly Positive Magic Squares of Squares.**
Allowing `0²` yields the exact same solution set as requiring strictly positive squares. -/
theorem isMagicSquareOfNonNegSquares_iff (S : Square3x3) :
    IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, allPositiveSquares_of_nonneg_magic S h⟩
  · rintro ⟨hM, hdist, hpos⟩
    refine ⟨hM, hdist, fun x hx => ?_⟩
    obtain ⟨hx_pos, hx_sq⟩ := hpos x hx
    exact ⟨le_of_lt hx_pos, hx_sq⟩

/-- Every integer square is automatically non-negative, so `AllNonNegSquares` is equivalent to
requiring `IsSquareInt` on each entry. -/
theorem allNonNegSquares_iff_allSquaresInt (S : Square3x3) :
    AllNonNegSquares S ↔ ∀ x ∈ S.toList, IsSquareInt x := by
  constructor
  · exact fun h x hx => (h x hx).2
  · intro h x hx
    obtain ⟨r, rfl⟩ := h x hx
    exact ⟨sq_nonneg r, ⟨r, rfl⟩⟩

/-- Even without any sign hypothesis, a `3×3` magic square of 9 distinct integer squares
automatically has all 9 entries strictly positive. -/
theorem isMagicSquareOfSquares_iff_allSquaresInt (S : Square3x3) :
    ((∃ M, IsMagicSum S M) ∧ AllDistinct S ∧ ∀ x ∈ S.toList, IsSquareInt x) ↔
      IsMagicSquareOfSquares S := by
  rw [← isMagicSquareOfNonNegSquares_iff]
  unfold IsMagicSquareOfNonNegSquares
  rw [allNonNegSquares_iff_allSquaresInt]

/-- Existential equivalence between non-negative and positive `3×3` magic squares of squares. -/
theorem exists_magicSquareOfNonNegSquares_iff :
    (∃ S : Square3x3, IsMagicSquareOfNonNegSquares S) ↔
      (∃ S : Square3x3, IsMagicSquareOfSquares S) :=
  exists_congr isMagicSquareOfNonNegSquares_iff

end MagicSquared.Descent.NonNegativeSquaresPrimePower
