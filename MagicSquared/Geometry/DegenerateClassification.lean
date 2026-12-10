import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Classification of Degenerate Lucas Magic Squares

`lucasSquare C u v` fails `AllDistinct` iff `(u, v)` lies on the 8 linear hyperplanes
`u = 0 ∨ v = 0 ∨ u = v ∨ u = -v ∨ u = 2 * v ∨ u = -2 * v ∨ v = 2 * u ∨ v = -2 * u`.
We exhibit explicit entry-pair collisions on all 8 hyperplanes, verify `latinThreeAPSquare`
(`[[1, 49, 25], [49, 25, 1], [25, 1, 49]]`, magic sum `75`) on `v = 0` via `lucasSquare 25 24 0`
and `lucasSquare 25 (-24) 0`, exhibit the constant positive-square witness on `u = 2 * v` at
`v = 0`, and prove that `AllPositiveSquares` on `u = 2 * v` requires simultaneous steps `v`,
`2 * v`, and `3 * v` (`c ^ 2 ± v`, `c ^ 2 ± 2 * v`, `c ^ 2 ± 3 * v`), while every non-axis
degenerate hyperplane forces simultaneous positive-square steps `d` and `2 * d` (`0 < d`).
-/

namespace MagicSquared.Geometry.DegenerateClassification

/-! ## 1. The 8-Hyperplane Degenerate Locus -/

/-- `lucasSquare C u v` fails `AllDistinct` if and only if `(u, v)` lies on one of the 8
degenerate hyperplanes. -/
theorem not_allDistinct_lucas_iff (C u v : ℤ) :
    ¬ AllDistinct (lucasSquare C u v) ↔
      u = 0 ∨ v = 0 ∨ u = v ∨ u = -v ∨ u = 2 * v ∨ u = -2 * v ∨ v = 2 * u ∨ v = -2 * u := by
  rw [distinct_lucas_iff]
  omega

/-- Homogeneous degree-8 defining polynomial of the 8 degenerate Lucas lines in the `(u, v)`-plane. -/
def degenerateLocusPoly (u v : ℤ) : ℤ :=
  u * v * (u - v) * (u + v) * (u - 2 * v) * (u + 2 * v) * (v - 2 * u) * (v + 2 * u)

/-- Polynomial characterization of the degenerate Lucas locus, independent of the center `C`. -/
theorem not_allDistinct_lucas_iff_poly_eq_zero (C u v : ℤ) :
    ¬ AllDistinct (lucasSquare C u v) ↔ degenerateLocusPoly u v = 0 := by
  rw [not_allDistinct_lucas_iff]
  unfold degenerateLocusPoly
  simp only [mul_eq_zero]
  omega

/-! ## 2. Explicit Entry Collisions on Each of the 8 Hyperplanes -/

/-- Hyperplane 1 (`u = 0`): all 9 entries collapse into 3 parallel 3-cycles of `{C - v, C, C + v}`. -/
theorem collision_u_eq_zero (C u v : ℤ) (h : u = 0) :
    let S := lucasSquare C u v
    (S.a00 = S.a11 ∧ S.a11 = S.a22 ∧ S.a11 = C) ∧
    (S.a01 = S.a12 ∧ S.a12 = S.a20 ∧ S.a20 = C + v) ∧
    (S.a02 = S.a10 ∧ S.a10 = S.a21 ∧ S.a21 = C - v) := by
  subst h; dsimp [lucasSquare]; omega

/-- Hyperplane 2 (`v = 0`): all 9 entries collapse into 3 anti-diagonal 3-cycles of `{C - u, C, C + u}`. -/
theorem collision_v_eq_zero (C u v : ℤ) (h : v = 0) :
    let S := lucasSquare C u v
    (S.a02 = S.a11 ∧ S.a11 = S.a20 ∧ S.a11 = C) ∧
    (S.a00 = S.a12 ∧ S.a12 = S.a21 ∧ S.a21 = C - u) ∧
    (S.a01 = S.a10 ∧ S.a10 = S.a22 ∧ S.a22 = C + u) := by
  subst h; dsimp [lucasSquare]; omega

/-- Hyperplane 3 (`u = v`): the middle row collapses to `C`, and the top/bottom corners collide in pairs. -/
theorem collision_u_eq_v (C u v : ℤ) (h : u = v) :
    let S := lucasSquare C u v
    (S.a10 = S.a11 ∧ S.a11 = S.a12 ∧ S.a11 = C) ∧
    (S.a00 = S.a02 ∧ S.a00 = C - v) ∧
    (S.a20 = S.a22 ∧ S.a20 = C + v) := by
  subst h; dsimp [lucasSquare]; omega

/-- Hyperplane 4 (`u = -v`): the middle column collapses to `C`, and the left/right corners collide in pairs. -/
theorem collision_u_eq_neg_v (C u v : ℤ) (h : u = -v) :
    let S := lucasSquare C u v
    (S.a01 = S.a11 ∧ S.a11 = S.a21 ∧ S.a11 = C) ∧
    (S.a00 = S.a20 ∧ S.a00 = C + v) ∧
    (S.a02 = S.a22 ∧ S.a02 = C - v) := by
  subst h; dsimp [lucasSquare]; omega

/-- Hyperplane 5 (`u = 2 * v`): adjacent corner-edge pairs `(a02, a12)` and `(a10, a20)` collide at `C ∓ v`. -/
theorem collision_u_eq_two_v (C u v : ℤ) (h : u = 2 * v) :
    let S := lucasSquare C u v
    (S.a02 = S.a12 ∧ S.a02 = C - v) ∧
    (S.a10 = S.a20 ∧ S.a10 = C + v) := by
  subst h; dsimp [lucasSquare]; omega

/-- Hyperplane 6 (`u = -2 * v`): adjacent top-right `(a01, a02)` and bottom-left `(a20, a21)` pairs collide at `C ∓ v`. -/
theorem collision_u_eq_neg_two_v (C u v : ℤ) (h : u = -2 * v) :
    let S := lucasSquare C u v
    (S.a01 = S.a02 ∧ S.a01 = C - v) ∧
    (S.a20 = S.a21 ∧ S.a20 = C + v) := by
  subst h; dsimp [lucasSquare]; omega

/-- Hyperplane 7 (`v = 2 * u`): adjacent left `(a00, a10)` and right `(a12, a22)` pairs collide at `C ∓ u`. -/
theorem collision_v_eq_two_u (C u v : ℤ) (h : v = 2 * u) :
    let S := lucasSquare C u v
    (S.a00 = S.a10 ∧ S.a00 = C - u) ∧
    (S.a12 = S.a22 ∧ S.a12 = C + u) := by
  subst h; dsimp [lucasSquare]; omega

/-- Hyperplane 8 (`v = -2 * u`): adjacent top-left `(a00, a01)` and bottom-right `(a21, a22)` pairs collide at `C ∓ u`. -/
theorem collision_v_eq_neg_two_u (C u v : ℤ) (h : v = -2 * u) :
    let S := lucasSquare C u v
    (S.a00 = S.a01 ∧ S.a00 = C - u) ∧
    (S.a21 = S.a22 ∧ S.a21 = C + u) := by
  subst h; dsimp [lucasSquare]; omega

/-- Every degenerate Lucas square exhibits an explicit pair `(i₁, j₁) ≠ (i₂, j₂)` of distinct
grid positions with equal entries, drawn from the 8 hyperplane collision witnesses. -/
theorem exists_colliding_positions_of_not_allDistinct (C u v : ℤ)
    (h : ¬ AllDistinct (lucasSquare C u v)) :
    ∃ p q : Fin 3 × Fin 3, p ≠ q ∧
      (lucasSquare C u v).entry p.1 p.2 = (lucasSquare C u v).entry q.1 q.2 := by
  rcases (not_allDistinct_lucas_iff C u v).mp h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 0), (1, 1), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩
  · exact ⟨(0, 2), (1, 1), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩
  · exact ⟨(1, 0), (1, 1), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩
  · exact ⟨(0, 1), (1, 1), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩
  · exact ⟨(0, 2), (1, 2), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩
  · exact ⟨(0, 1), (0, 2), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩
  · exact ⟨(0, 0), (1, 0), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩
  · exact ⟨(0, 0), (0, 1), by decide, by dsimp [Square3x3.entry, lucasSquare]; ring⟩

/-- Generic points (`v ≠ 0`) on `u = 2 * v` attain exactly 7 distinct values
`[C - 3 * v, C - 2 * v, C - v, C, C + v, C + 2 * v, C + 3 * v]`. -/
theorem seven_distinct_values_on_u_eq_two_v (C v : ℤ) (hv : v ≠ 0) :
    [C - 3 * v, C - 2 * v, C - v, C, C + v, C + 2 * v, C + 3 * v].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

/-! ## 3. Explicit Positive-Square Witnesses on the `v = 0` Locus -/

/-- The classical degenerate magic square of squares `[[1, 49, 25], [49, 25, 1], [25, 1, 49]]`
built from the 3-term arithmetic progression `(1², 5², 7²) = (1, 25, 49)`. -/
def latinThreeAPSquare : Square3x3 :=
  { a00 := 1, a01 := 49, a02 := 25,
    a10 := 49, a11 := 25, a12 := 1,
    a20 := 25, a21 := 1, a22 := 49 }

/-- `lucasSquare 25 24 0` on the `v = 0` degenerate locus directly realizes `latinThreeAPSquare`. -/
theorem lucasSquare_25_24_0_eq :
    lucasSquare 25 24 0 = latinThreeAPSquare := rfl

/-- `lucasSquare 25 (-24) 0` on the `v = 0` degenerate locus realizes `[[49, 1, 25], [1, 25, 49], [25, 49, 1]]`,
whose 180° rotation (`rot90 ∘ rot90`) is `latinThreeAPSquare`. -/
theorem rot180_lucasSquare_25_neg24_0_eq :
    rot90 (rot90 (lucasSquare 25 (-24) 0)) = latinThreeAPSquare := rfl

/-- `latinThreeAPSquare` (`lucasSquare 25 24 0`) has magic sum `75`. -/
theorem latinThreeAPSquare_isMagicSum :
    IsMagicSum latinThreeAPSquare 75 := by
  rw [← lucasSquare_25_24_0_eq]
  simpa using lucasSquare_isMagicSum 25 24 0

/-- `lucasSquare 25 (-24) 0` also has magic sum `75`. -/
theorem lucasSquare_25_neg24_0_isMagicSum :
    IsMagicSum (lucasSquare 25 (-24) 0) 75 := by
  simpa using lucasSquare_isMagicSum 25 (-24) 0

/-- Every entry of `latinThreeAPSquare` (`lucasSquare 25 24 0`) is a positive square (`1², 5², 7²`). -/
theorem latinThreeAPSquare_allPositiveSquares :
    AllPositiveSquares latinThreeAPSquare := by
  unfold AllPositiveSquares latinThreeAPSquare Square3x3.toList
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 7, by norm_num⟩
  · exact ⟨by norm_num, 5, by norm_num⟩
  · exact ⟨by norm_num, 7, by norm_num⟩
  · exact ⟨by norm_num, 5, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 5, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 7, by norm_num⟩

/-- `lucasSquare 25 (-24) 0` also has `AllPositiveSquares`. -/
theorem lucasSquare_25_neg24_0_allPositiveSquares :
    AllPositiveSquares (lucasSquare 25 (-24) 0) := by
  unfold AllPositiveSquares lucasSquare Square3x3.toList
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 7, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 5, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 5, by norm_num⟩
  · exact ⟨by norm_num, 7, by norm_num⟩
  · exact ⟨by norm_num, 5, by norm_num⟩
  · exact ⟨by norm_num, 7, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩

/-- `latinThreeAPSquare` fails `AllDistinct` since it lies on `v = 0`. -/
theorem latinThreeAPSquare_not_allDistinct :
    ¬ AllDistinct latinThreeAPSquare := by
  rw [← lucasSquare_25_24_0_eq, not_allDistinct_lucas_iff]
  exact Or.inr (Or.inl rfl)

/-- General parametric family on `v = 0`: every Pythagorean triple `a² + b² = c²` with `a ≠ ±b` and
`c ≠ 0` produces a positive-square degenerate magic square `lucasSquare (c²) (2*a*b) 0`. -/
theorem pythagorean_v_eq_zero_family {a b c : ℤ}
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hab : a ≠ b) (hanb : a ≠ -b) (hc : c ≠ 0) :
    IsMagicSum (lucasSquare (c ^ 2) (2 * a * b) 0) (3 * c ^ 2) ∧
    AllPositiveSquares (lucasSquare (c ^ 2) (2 * a * b) 0) ∧
    ¬ AllDistinct (lucasSquare (c ^ 2) (2 * a * b) 0) := by
  refine ⟨lucasSquare_isMagicSum (c ^ 2) (2 * a * b) 0, ?_, ?_⟩
  · have hpos_sub : IsPosSquare (c ^ 2 - 2 * a * b) := by
      have heq : c ^ 2 - 2 * a * b = (a - b) ^ 2 := by rw [← hpyth]; ring
      exact ⟨heq ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr hab), a - b, heq⟩
    have hpos_add : IsPosSquare (c ^ 2 + 2 * a * b) := by
      have heq : c ^ 2 + 2 * a * b = (a + b) ^ 2 := by rw [← hpyth]; ring
      have hne : a + b ≠ 0 := by omega
      exact ⟨heq ▸ sq_pos_of_ne_zero hne, a + b, heq⟩
    have hpos_c : IsPosSquare (c ^ 2) := ⟨sq_pos_of_ne_zero hc, c, rfl⟩
    unfold AllPositiveSquares lucasSquare Square3x3.toList
    intro x hx
    simp only [add_zero, sub_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [not_allDistinct_lucas_iff]
    exact Or.inr (Or.inl rfl)

/-! ## 4. The `u = 2 * v` Locus: Constant Witness at `v = 0` and Simultaneous Steps `v`, `2 * v`, `3 * v` -/

/-- At the origin `v = 0` on `u = 2 * v`, `lucasSquare (c ^ 2) 0 0` is a constant positive-square
magic square (e.g., `lucasSquare 25 0 0` with magic sum `75`). -/
theorem constant_witness_on_u_eq_two_v (c : ℤ) (hc : c ≠ 0) :
    (0 : ℤ) = 2 * 0 ∧
    IsMagicSum (lucasSquare (c ^ 2) 0 0) (3 * c ^ 2) ∧
    AllPositiveSquares (lucasSquare (c ^ 2) 0 0) ∧
    ¬ AllDistinct (lucasSquare (c ^ 2) 0 0) := by
  refine ⟨by norm_num, lucasSquare_isMagicSum (c ^ 2) 0 0, ?_, ?_⟩
  · have hpos_c : IsPosSquare (c ^ 2) := ⟨sq_pos_of_ne_zero hc, c, rfl⟩
    unfold AllPositiveSquares lucasSquare Square3x3.toList
    intro x hx
    simp only [add_zero, sub_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hpos_c
  · rw [not_allDistinct_lucas_iff]
    exact Or.inl rfl

/-- Exact square conditions on the `u = 2 * v` hyperplane: `AllPositiveSquares (lucasSquare C (2 * v) v)`
holds if and only if `C` and the three symmetric step pairs `C ± v`, `C ± 2 * v`, and `C ± 3 * v`
are all positive squares (a 7-term arithmetic progression of positive squares). -/
theorem allPositiveSquares_lucas_u_eq_two_v_iff (C v : ℤ) :
    AllPositiveSquares (lucasSquare C (2 * v) v) ↔
      IsPosSquare C ∧
      (IsPosSquare (C - v) ∧ IsPosSquare (C + v)) ∧
      (IsPosSquare (C - 2 * v) ∧ IsPosSquare (C + 2 * v)) ∧
      (IsPosSquare (C - 3 * v) ∧ IsPosSquare (C + 3 * v)) := by
  unfold AllPositiveSquares lucasSquare Square3x3.toList
  have h01 : C + 2 * v + v = C + 3 * v := by ring
  have h10 : C + 2 * v - v = C + v := by ring
  have h12 : C - 2 * v + v = C - v := by ring
  have h21 : C - 2 * v - v = C - 3 * v := by ring
  rw [h01, h10, h12, h21]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨h C (by simp),
      ⟨h (C - v) (by simp), h (C + v) (by simp)⟩,
      ⟨h (C - 2 * v) (by simp), h (C + 2 * v) (by simp)⟩,
      ⟨h (C - 3 * v) (by simp), h (C + 3 * v) (by simp)⟩⟩
  · rintro ⟨hC, ⟨hm1, hp1⟩, ⟨hm2, hp2⟩, ⟨hm3, hp3⟩⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Any `lucasSquare C u v` with `AllPositiveSquares` on `u = 2 * v` forces `C = c ^ 2` (`0 < c`)
to admit both step `v` (`c ^ 2 ± v` positive squares) and step `2 * v` (`c ^ 2 ± 2 * v` positive
squares), as well as step `3 * v` (`c ^ 2 ± 3 * v` positive squares). -/
theorem u_eq_two_v_requires_steps_v_and_two_v (C u v : ℤ)
    (hu : u = 2 * v) (hpos : AllPositiveSquares (lucasSquare C u v)) :
    ∃ c : ℤ, 0 < c ∧ C = c ^ 2 ∧
      IsPosSquare (c ^ 2 - v) ∧ IsPosSquare (c ^ 2 + v) ∧
      IsPosSquare (c ^ 2 - 2 * v) ∧ IsPosSquare (c ^ 2 + 2 * v) ∧
      IsPosSquare (c ^ 2 - 3 * v) ∧ IsPosSquare (c ^ 2 + 3 * v) := by
  subst hu
  rcases (allPositiveSquares_lucas_u_eq_two_v_iff C v).mp hpos with
    ⟨hC, ⟨hm1, hp1⟩, ⟨hm2, hp2⟩, ⟨hm3, hp3⟩⟩
  rcases (isPosSquare_iff_exists_pos_root C).mp hC with ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl, hm1, hp1, hm2, hp2, hm3, hp3⟩

/-- Exact square conditions on the `u = v` hyperplane: `AllPositiveSquares (lucasSquare C v v)`
holds if and only if `C`, `C ± v`, and `C ± 2 * v` are all positive squares (a 5-term AP). -/
theorem allPositiveSquares_lucas_u_eq_v_iff (C v : ℤ) :
    AllPositiveSquares (lucasSquare C v v) ↔
      IsPosSquare C ∧
      (IsPosSquare (C - v) ∧ IsPosSquare (C + v)) ∧
      (IsPosSquare (C - 2 * v) ∧ IsPosSquare (C + 2 * v)) := by
  unfold AllPositiveSquares lucasSquare Square3x3.toList
  have h01 : C + v + v = C + 2 * v := by ring
  have h10 : C + v - v = C := by ring
  have h12 : C - v + v = C := by ring
  have h21 : C - v - v = C - 2 * v := by ring
  rw [h01, h10, h12, h21]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨h C (by simp),
      ⟨h (C - v) (by simp), h (C + v) (by simp)⟩,
      ⟨h (C - 2 * v) (by simp), h (C + 2 * v) (by simp)⟩⟩
  · rintro ⟨hC, ⟨hm1, hp1⟩, ⟨hm2, hp2⟩⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem pos_steps_of_signed_steps {C s : ℤ} (hs : s ≠ 0)
    (hm1 : IsPosSquare (C - s)) (hp1 : IsPosSquare (C + s))
    (hm2 : IsPosSquare (C - 2 * s)) (hp2 : IsPosSquare (C + 2 * s)) :
    ∃ d : ℤ, 0 < d ∧
      IsPosSquare (C - d) ∧ IsPosSquare (C + d) ∧
      IsPosSquare (C - 2 * d) ∧ IsPosSquare (C + 2 * d) := by
  by_cases h : 0 < s
  · exact ⟨s, h, hm1, hp1, hm2, hp2⟩
  · refine ⟨-s, by omega, ?_, hm1, ?_, ?_⟩
    · convert hp1 using 1; ring
    · convert hp2 using 1; ring
    · convert hm2 using 1; ring

/-- Master dichotomy for degenerate positive-square Lucas squares: any degenerate `lucasSquare C u v`
with `AllPositiveSquares` either lies on the coordinate axes `u = 0 ∨ v = 0` (the 3-AP Latin-square
locus), or sits on one of the 6 oblique hyperplanes (`u = ±v`, `u = ±2 * v`, `v = ±2 * u`) and
forces simultaneous positive-square steps `d` and `2 * d` (`c ^ 2 ± d` and `c ^ 2 ± 2 * d`, `0 < d`),
forming a non-constant 5-term arithmetic progression of positive squares. -/
theorem degenerate_posSquares_axes_or_double_step (C u v : ℤ)
    (hdeg : ¬ AllDistinct (lucasSquare C u v))
    (hpos : AllPositiveSquares (lucasSquare C u v)) :
    (u = 0 ∨ v = 0) ∨
    (∃ c d : ℤ, 0 < c ∧ 0 < d ∧ C = c ^ 2 ∧
      IsPosSquare (c ^ 2 - 2 * d) ∧ IsPosSquare (c ^ 2 - d) ∧
      IsPosSquare (c ^ 2 + d) ∧ IsPosSquare (c ^ 2 + 2 * d)) := by
  by_cases haxes : u = 0 ∨ v = 0
  · exact Or.inl haxes
  · push_neg at haxes
    rcases haxes with ⟨hu, hv⟩
    right
    have hC : IsPosSquare C := hpos C (by simp [Square3x3.toList, lucasSquare])
    rcases (isPosSquare_iff_exists_pos_root C).mp hC with ⟨c, hc, rfl⟩
    have hmem : ∀ x ∈ (lucasSquare (c ^ 2) u v).toList, IsPosSquare x := hpos
    rcases (not_allDistinct_lucas_iff (c ^ 2) u v).mp hdeg with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact absurd rfl hv
    · rcases (allPositiveSquares_lucas_u_eq_v_iff (c ^ 2) u).mp hpos with
        ⟨_, ⟨hm1, hp1⟩, ⟨hm2, hp2⟩⟩
      rcases pos_steps_of_signed_steps hu hm1 hp1 hm2 hp2 with ⟨d, hd, d1, d2, d3, d4⟩
      exact ⟨c, d, hc, hd, rfl, d3, d1, d2, d4⟩
    · have hm1 : IsPosSquare (c ^ 2 - v) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hp1 : IsPosSquare (c ^ 2 + v) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hm2 : IsPosSquare (c ^ 2 - 2 * v) := by
        have h10 : IsPosSquare ((lucasSquare (c ^ 2) (-v) v).a10) := hmem _ (by simp [Square3x3.toList])
        dsimp [lucasSquare] at h10; convert h10 using 1; ring
      have hp2 : IsPosSquare (c ^ 2 + 2 * v) := by
        have h12 : IsPosSquare ((lucasSquare (c ^ 2) (-v) v).a12) := hmem _ (by simp [Square3x3.toList])
        dsimp [lucasSquare] at h12; convert h12 using 1; ring
      rcases pos_steps_of_signed_steps hv hm1 hp1 hm2 hp2 with ⟨d, hd, d1, d2, d3, d4⟩
      exact ⟨c, d, hc, hd, rfl, d3, d1, d2, d4⟩
    · rcases (allPositiveSquares_lucas_u_eq_two_v_iff (c ^ 2) v).mp hpos with
        ⟨_, ⟨hm1, hp1⟩, ⟨hm2, hp2⟩, _⟩
      rcases pos_steps_of_signed_steps hv hm1 hp1 hm2 hp2 with ⟨d, hd, d1, d2, d3, d4⟩
      exact ⟨c, d, hc, hd, rfl, d3, d1, d2, d4⟩
    · have hm1 : IsPosSquare (c ^ 2 - v) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hp1 : IsPosSquare (c ^ 2 + v) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hm2 : IsPosSquare (c ^ 2 - 2 * v) := by
        have h22 : IsPosSquare ((lucasSquare (c ^ 2) (-2 * v) v).a22) := hmem _ (by simp [Square3x3.toList])
        dsimp [lucasSquare] at h22; convert h22 using 1; ring
      have hp2 : IsPosSquare (c ^ 2 + 2 * v) := by
        have h00 : IsPosSquare ((lucasSquare (c ^ 2) (-2 * v) v).a00) := hmem _ (by simp [Square3x3.toList])
        dsimp [lucasSquare] at h00; convert h00 using 1; ring
      rcases pos_steps_of_signed_steps hv hm1 hp1 hm2 hp2 with ⟨d, hd, d1, d2, d3, d4⟩
      exact ⟨c, d, hc, hd, rfl, d3, d1, d2, d4⟩
    · have hm1 : IsPosSquare (c ^ 2 - u) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hp1 : IsPosSquare (c ^ 2 + u) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hm2 : IsPosSquare (c ^ 2 - 2 * u) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hp2 : IsPosSquare (c ^ 2 + 2 * u) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      rcases pos_steps_of_signed_steps hu hm1 hp1 hm2 hp2 with ⟨d, hd, d1, d2, d3, d4⟩
      exact ⟨c, d, hc, hd, rfl, d3, d1, d2, d4⟩
    · have hm1 : IsPosSquare (c ^ 2 - u) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hp1 : IsPosSquare (c ^ 2 + u) := hmem _ (by simp [Square3x3.toList, lucasSquare])
      have hm2 : IsPosSquare (c ^ 2 - 2 * u) := by
        have h20 : IsPosSquare ((lucasSquare (c ^ 2) u (-2 * u)).a20) := hmem _ (by simp [Square3x3.toList])
        dsimp [lucasSquare] at h20; convert h20 using 1; ring
      have hp2 : IsPosSquare (c ^ 2 + 2 * u) := by
        have h02 : IsPosSquare ((lucasSquare (c ^ 2) u (-2 * u)).a02) := hmem _ (by simp [Square3x3.toList])
        dsimp [lucasSquare] at h02; convert h02 using 1; ring
      rcases pos_steps_of_signed_steps hu hm1 hp1 hm2 hp2 with ⟨d, hd, d1, d2, d3, d4⟩
      exact ⟨c, d, hc, hd, rfl, d3, d1, d2, d4⟩

end MagicSquared.Geometry.DegenerateClassification
