import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic

/-!
# Local Analysis of 3×3 Magic Squares of Squares Modulo 13

This file analyzes the Lucas parametrization `lucasSquare C u v` reduced modulo `13`.
Over `ZMod 13`, the quadratic residues are `{0, 1, 3, 4, 9, 10, 12}`. By quadratic scaling
(reducing `C ≠ 0` to `C = 1`) and exhaustive `decide` verification over `(ZMod 13)²`,
only `43` of the `13³ = 2197` triples `(C, u, v) : (ZMod 13)³` have all 9 Lucas entries
equal to squares:

- `13` triples with `C = 0`: `(u = 0 ∧ IsSquare v)` or `(v = 0 ∧ IsSquare u)`.
- `30` triples with `C ≠ 0`: `IsSquare C` (6 choices) and `(u, v) ∈ {(0, 0), (0, ±2C), (±2C, 0)}`
  (5 choices per `C`).

In particular:
- In **every** survivor (whether `C = 0` or `C ≠ 0`), `u = 0 ∨ v = 0` in `ZMod 13`, hence
  `13 ∣ u ∨ 13 ∣ v`, `13 ∣ u * v`, and `13 ∣ u * v * (u + v) * (u - v)`.
- Whenever `13 ∤ C`, **no** entry of the magic square is divisible by `13`, and the nonzero
  Lucas parameter (if any) satisfies `±2 * C (mod 13)`.
-/

/-- Predicate asserting that all 9 entries of the Lucas square `(C, u, v)` are squares in
`ZMod 13`. -/
def AllLucasSquaresMod13 (C u v : ZMod 13) : Prop :=
  IsSquare (C - u) ∧
  IsSquare (C + u + v) ∧
  IsSquare (C - v) ∧
  IsSquare (C + u - v) ∧
  IsSquare C ∧
  IsSquare (C - u + v) ∧
  IsSquare (C + v) ∧
  IsSquare (C - u - v) ∧
  IsSquare (C + u)

private def isSq13 (x : ZMod 13) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 4 || x == 9 || x == 10 || x == 12

private theorem isSq13_eq_true_iff (x : ZMod 13) :
    isSq13 x = true ↔ IsSquare x := by
  unfold IsSquare
  revert x
  decide

private def allLucasSq13Bool (C u v : ZMod 13) : Bool :=
  isSq13 (C - u) &&
  isSq13 (C + u + v) &&
  isSq13 (C - v) &&
  isSq13 (C + u - v) &&
  isSq13 C &&
  isSq13 (C - u + v) &&
  isSq13 (C + v) &&
  isSq13 (C - u - v) &&
  isSq13 (C + u)

private theorem allLucasSq13Bool_eq_true_iff (C u v : ZMod 13) :
    allLucasSq13Bool C u v = true ↔ AllLucasSquaresMod13 C u v := by
  unfold allLucasSq13Bool AllLucasSquaresMod13
  simp only [Bool.and_eq_true, isSq13_eq_true_iff, and_assoc]

private theorem allLucasSq13Bool_zero_iff :
    ∀ u v : ZMod 13,
      allLucasSq13Bool 0 u v = true ↔
        (u = 0 ∧ isSq13 v = true) ∨ (v = 0 ∧ isSq13 u = true) := by
  decide

private theorem allLucasSq13Bool_one_iff :
    ∀ u v : ZMod 13,
      allLucasSq13Bool 1 u v = true ↔
        (u = 0 ∧ (v = 0 ∨ v = 2 ∨ v = -2)) ∨
        (v = 0 ∧ (u = 0 ∨ u = 2 ∨ u = -2)) := by
  decide

private theorem exists_sq_inv_zmod13 :
    ∀ C : ZMod 13, C ≠ 0 → isSq13 C = true → ∃ s : ZMod 13, C * (s * s) = 1 := by
  decide

private theorem isSquare_mul_sq {x s : ZMod 13} (hx : IsSquare x) :
    IsSquare (x * (s * s)) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨a * s, by ring⟩

private theorem allLucasSquaresMod13_scale {C u v s : ZMod 13}
    (h : AllLucasSquaresMod13 C u v) :
    AllLucasSquaresMod13 (C * (s * s)) (u * (s * s)) (v * (s * s)) := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  unfold AllLucasSquaresMod13
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sub_mul] using isSquare_mul_sq (s := s) h00
  · simpa [add_mul] using isSquare_mul_sq (s := s) h01
  · simpa [sub_mul] using isSquare_mul_sq (s := s) h02
  · simpa [add_mul, sub_mul] using isSquare_mul_sq (s := s) h10
  · exact isSquare_mul_sq (s := s) h11
  · simpa [add_mul, sub_mul] using isSquare_mul_sq (s := s) h12
  · simpa [add_mul] using isSquare_mul_sq (s := s) h20
  · simpa [sub_mul] using isSquare_mul_sq (s := s) h21
  · simpa [add_mul] using isSquare_mul_sq (s := s) h22

/-- Exact mod-13 constraint when `C = 0`: one parameter vanishes and the other is a square. -/
theorem lucas_mod13_zero_iff (u v : ZMod 13) :
    AllLucasSquaresMod13 0 u v ↔
      (u = 0 ∧ IsSquare v) ∨ (v = 0 ∧ IsSquare u) := by
  rw [← allLucasSq13Bool_eq_true_iff, allLucasSq13Bool_zero_iff]
  simp only [isSq13_eq_true_iff]

/-- Exact mod-13 constraint when `C = 1`: `(u, v) ∈ {(0, 0), (0, ±2), (±2, 0)}`. -/
theorem lucas_mod13_one_iff (u v : ZMod 13) :
    AllLucasSquaresMod13 1 u v ↔
      (u = 0 ∧ (v = 0 ∨ v = 2 ∨ v = -2)) ∨
      (v = 0 ∧ (u = 0 ∨ u = 2 ∨ u = -2)) := by
  rw [← allLucasSq13Bool_eq_true_iff, allLucasSq13Bool_one_iff]

/-- Exact classification of all `(C, u, v) ∈ (ZMod 13)³` whose 9 Lucas entries are squares. -/
theorem lucas_mod13_iff (C u v : ZMod 13) :
    AllLucasSquaresMod13 C u v ↔
      (C = 0 ∧ ((u = 0 ∧ IsSquare v) ∨ (v = 0 ∧ IsSquare u))) ∨
      (C ≠ 0 ∧ IsSquare C ∧
        ((u = 0 ∧ (v = 0 ∨ v = 2 * C ∨ v = -2 * C)) ∨
         (v = 0 ∧ (u = 0 ∨ u = 2 * C ∨ u = -2 * C)))) := by
  by_cases hC : C = 0
  · subst hC
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact lucas_mod13_zero_iff u v
  · simp only [hC, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro h
      have hCsq : IsSquare C := h.2.2.2.2.1
      refine ⟨hCsq, ?_⟩
      obtain ⟨s, hs⟩ := exists_sq_inv_zmod13 C hC ((isSq13_eq_true_iff C).mpr hCsq)
      have h1 : AllLucasSquaresMod13 1 (u * (s * s)) (v * (s * s)) := by
        simpa [hs] using allLucasSquaresMod13_scale (s := s) h
      have h1' := (lucas_mod13_one_iff _ _).mp h1
      have hu_rec : u * (s * s) * C = u := by
        calc u * (s * s) * C = u * (C * (s * s)) := by ring
          _ = u * 1 := by rw [hs]
          _ = u := by ring
      have hv_rec : v * (s * s) * C = v := by
        calc v * (s * s) * C = v * (C * (s * s)) := by ring
          _ = v * 1 := by rw [hs]
          _ = v := by ring
      rcases h1' with ⟨hu', hv' | hv' | hv'⟩ | ⟨hv', hu' | hu' | hu'⟩
      · exact Or.inl ⟨by rw [← hu_rec, hu', zero_mul], Or.inl (by rw [← hv_rec, hv', zero_mul])⟩
      · exact Or.inl ⟨by rw [← hu_rec, hu', zero_mul], Or.inr (Or.inl (by rw [← hv_rec, hv']))⟩
      · exact Or.inl ⟨by rw [← hu_rec, hu', zero_mul], Or.inr (Or.inr (by rw [← hv_rec, hv']))⟩
      · exact Or.inr ⟨by rw [← hv_rec, hv', zero_mul], Or.inl (by rw [← hu_rec, hu', zero_mul])⟩
      · exact Or.inr ⟨by rw [← hv_rec, hv', zero_mul], Or.inr (Or.inl (by rw [← hu_rec, hu']))⟩
      · exact Or.inr ⟨by rw [← hv_rec, hv', zero_mul], Or.inr (Or.inr (by rw [← hu_rec, hu']))⟩
    · rintro ⟨⟨r, rfl⟩, huv⟩
      have hscale := fun {u' v' : ZMod 13} (h1 : AllLucasSquaresMod13 1 u' v') =>
        allLucasSquaresMod13_scale (s := r) h1
      rcases huv with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
      · simpa using hscale ((lucas_mod13_one_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      · simpa using hscale ((lucas_mod13_one_iff 0 2).mpr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
      · simpa using hscale ((lucas_mod13_one_iff 0 (-2)).mpr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))
      · simpa using hscale ((lucas_mod13_one_iff 0 0).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
      · simpa using hscale ((lucas_mod13_one_iff 2 0).mpr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩))
      · simpa using hscale ((lucas_mod13_one_iff (-2) 0).mpr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩))

/-- In every `ZMod 13` Lucas square of squares (regardless of whether `C = 0`), at least one of
`u` or `v` vanishes modulo 13. -/
theorem lucas_mod13_u_eq_zero_or_v_eq_zero (C u v : ZMod 13)
    (h : AllLucasSquaresMod13 C u v) : u = 0 ∨ v = 0 := by
  rcases (lucas_mod13_iff C u v).mp h with
    ⟨_, ⟨hu, _⟩ | ⟨hv, _⟩⟩ | ⟨_, _, ⟨hu, _⟩ | ⟨hv, _⟩⟩
  · exact Or.inl hu
  · exact Or.inr hv
  · exact Or.inl hu
  · exact Or.inr hv

/-- In every `ZMod 13` Lucas square of squares, `u * v = 0`. -/
theorem lucas_mod13_mul_eq_zero (C u v : ZMod 13)
    (h : AllLucasSquaresMod13 C u v) : u * v = 0 := by
  rcases lucas_mod13_u_eq_zero_or_v_eq_zero C u v h with hu | hv
  · simp [hu]
  · simp [hv]

/-- In every `ZMod 13` Lucas square of squares, `u * v * (u + v) * (u - v) = 0`. -/
theorem lucas_mod13_step_prod_eq_zero (C u v : ZMod 13)
    (h : AllLucasSquaresMod13 C u v) : u * v * (u + v) * (u - v) = 0 := by
  rw [lucas_mod13_mul_eq_zero C u v h]
  simp

/-- Exact mod-13 constraint when `C ≠ 0`: `C` is a square and `(u, v) ∈ {(0, 0), (0, ±2C), (±2C, 0)}`. -/
theorem lucas_mod13_of_center_ne_zero (C u v : ZMod 13)
    (h : AllLucasSquaresMod13 C u v) (hC : C ≠ 0) :
    IsSquare C ∧
      ((u = 0 ∧ (v = 0 ∨ v = 2 * C ∨ v = -2 * C)) ∨
       (v = 0 ∧ (u = 0 ∨ u = 2 * C ∨ u = -2 * C))) := by
  rcases (lucas_mod13_iff C u v).mp h with ⟨h0, _⟩ | ⟨_, hCsq, huv⟩
  · exact absurd h0 hC
  · exact ⟨hCsq, huv⟩

/-- Exact mod-13 constraint when `C = 0`: one parameter vanishes and the other is a square. -/
theorem lucas_mod13_of_center_eq_zero (u v : ZMod 13)
    (h : AllLucasSquaresMod13 0 u v) :
    (u = 0 ∧ IsSquare v) ∨ (v = 0 ∧ IsSquare u) :=
  (lucas_mod13_zero_iff u v).mp h

private theorem mul_three_ne_zero_zmod13 :
    ∀ C : ZMod 13, C ≠ 0 → 3 * C ≠ 0 := by
  decide

/-- When `C ≠ 0` in `ZMod 13`, all 9 entries of a mod-13 Lucas square of squares are nonzero. -/
theorem lucas_mod13_all_entries_ne_zero_of_center_ne_zero (C u v : ZMod 13)
    (h : AllLucasSquaresMod13 C u v) (hC : C ≠ 0) :
    C - u ≠ 0 ∧ C + u + v ≠ 0 ∧ C - v ≠ 0 ∧ C + u - v ≠ 0 ∧ C ≠ 0 ∧
    C - u + v ≠ 0 ∧ C + v ≠ 0 ∧ C - u - v ≠ 0 ∧ C + u ≠ 0 := by
  have h3C : 3 * C ≠ 0 := mul_three_ne_zero_zmod13 C hC
  have hnC : -C ≠ 0 := neg_ne_zero.mpr hC
  rcases (lucas_mod13_of_center_ne_zero C u v h hC).2 with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩ <;> simpa using hC
  · refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩
    · simpa using hC
    · convert h3C using 1; ring
    · convert hnC using 1; ring
    · convert hnC using 1; ring
    · convert h3C using 1; ring
    · convert h3C using 1; ring
    · convert hnC using 1; ring
    · simpa using hC
  · refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩
    · simpa using hC
    · convert hnC using 1; ring
    · convert h3C using 1; ring
    · convert h3C using 1; ring
    · convert hnC using 1; ring
    · convert hnC using 1; ring
    · convert h3C using 1; ring
    · simpa using hC
  · refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩ <;> simpa using hC
  · refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩
    · convert hnC using 1; ring
    · convert h3C using 1; ring
    · simpa using hC
    · convert h3C using 1; ring
    · convert hnC using 1; ring
    · simpa using hC
    · convert hnC using 1; ring
    · convert h3C using 1; ring
  · refine ⟨?_, ?_, ?_, ?_, hC, ?_, ?_, ?_, ?_⟩
    · convert h3C using 1; ring
    · convert hnC using 1; ring
    · simpa using hC
    · convert hnC using 1; ring
    · convert h3C using 1; ring
    · simpa using hC
    · convert h3C using 1; ring
    · convert hnC using 1; ring

/-! ### Integer and `Square3x3` Consequences -/

/-- Casting an integer square into `ZMod 13` yields a square in `ZMod 13`. -/
theorem isSquare_zmod13_of_isSquareInt {n : ℤ} (h : IsSquareInt n) :
    IsSquare (n : ZMod 13) := by
  rcases h with ⟨r, rfl⟩
  refine ⟨(r : ZMod 13), ?_⟩
  push_cast
  ring

private theorem int_cast_zmod13_eq_zero_iff (n : ℤ) :
    (n : ZMod 13) = 0 ↔ (13 : ℤ) ∣ n := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd n 13)

/-- If all 9 entries of `lucasSquare C u v` are positive integer squares, then `(C, u, v)`
reduces to a `ZMod 13` Lucas square of squares. -/
theorem allLucasSquaresMod13_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    AllLucasSquaresMod13 (C : ZMod 13) (u : ZMod 13) (v : ZMod 13) := by
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquare (x : ZMod 13) :=
    fun x hx => isSquare_zmod13_of_isSquareInt (h x hx).2
  unfold AllLucasSquaresMod13
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [lucasSquare, Square3x3.toList] using hsq (C - u) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq (C + u + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq (C - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq (C + u - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq C (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq (C - u + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq (C + v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq (C - u - v) (by simp [lucasSquare, Square3x3.toList])
  · simpa [lucasSquare, Square3x3.toList] using hsq (C + u) (by simp [lucasSquare, Square3x3.toList])

/-- In any integer Lucas square whose 9 entries are positive squares, `13 ∣ u` or `13 ∣ v`. -/
theorem lucas_thirteen_dvd_u_or_v (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (13 : ℤ) ∣ u ∨ (13 : ℤ) ∣ v := by
  have hm := lucas_mod13_u_eq_zero_or_v_eq_zero (C : ZMod 13) (u : ZMod 13) (v : ZMod 13)
    (allLucasSquaresMod13_of_allPositiveSquares C u v h)
  rcases hm with hu | hv
  · exact Or.inl ((int_cast_zmod13_eq_zero_iff u).mp hu)
  · exact Or.inr ((int_cast_zmod13_eq_zero_iff v).mp hv)

/-- In any integer Lucas square whose 9 entries are positive squares, `13 ∣ u * v`. -/
theorem lucas_thirteen_dvd_u_mul_v (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (13 : ℤ) ∣ u * v := by
  rcases lucas_thirteen_dvd_u_or_v C u v h with hu | hv
  · exact dvd_mul_of_dvd_left hu v
  · exact dvd_mul_of_dvd_right hv u

/-- In any integer Lucas square whose 9 entries are positive squares,
`13 ∣ u * v * (u + v) * (u - v)`. -/
theorem lucas_thirteen_dvd_step_prod (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (13 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have huv := lucas_thirteen_dvd_u_mul_v C u v h
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left huv (u + v)) (u - v)

/-- If `13 ∤ C` in an integer Lucas square of positive squares, then one parameter is divisible by
`13` and the other is `0`, `2 * C`, or `-2 * C` modulo `13`. -/
theorem lucas_mod13_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ ((13 : ℤ) ∣ C)) :
    ((13 : ℤ) ∣ u ∧ ((13 : ℤ) ∣ v ∨ (13 : ℤ) ∣ v - 2 * C ∨ (13 : ℤ) ∣ v + 2 * C)) ∨
    ((13 : ℤ) ∣ v ∧ ((13 : ℤ) ∣ u ∨ (13 : ℤ) ∣ u - 2 * C ∨ (13 : ℤ) ∣ u + 2 * C)) := by
  have hCz : (C : ZMod 13) ≠ 0 := by
    intro h0
    exact hC ((int_cast_zmod13_eq_zero_iff C).mp h0)
  have hm := (lucas_mod13_of_center_ne_zero (C : ZMod 13) (u : ZMod 13) (v : ZMod 13)
    (allLucasSquaresMod13_of_allPositiveSquares C u v h) hCz).2
  rcases hm with ⟨hu, hv | hv | hv⟩ | ⟨hv, hu | hu | hu⟩
  · exact Or.inl ⟨(int_cast_zmod13_eq_zero_iff u).mp hu,
      Or.inl ((int_cast_zmod13_eq_zero_iff v).mp hv)⟩
  · refine Or.inl ⟨(int_cast_zmod13_eq_zero_iff u).mp hu, Or.inr (Or.inl ?_)⟩
    rw [← int_cast_zmod13_eq_zero_iff]
    push_cast
    rw [hv, sub_self]
  · refine Or.inl ⟨(int_cast_zmod13_eq_zero_iff u).mp hu, Or.inr (Or.inr ?_)⟩
    rw [← int_cast_zmod13_eq_zero_iff]
    push_cast
    rw [hv]
    ring
  · exact Or.inr ⟨(int_cast_zmod13_eq_zero_iff v).mp hv,
      Or.inl ((int_cast_zmod13_eq_zero_iff u).mp hu)⟩
  · refine Or.inr ⟨(int_cast_zmod13_eq_zero_iff v).mp hv, Or.inr (Or.inl ?_)⟩
    rw [← int_cast_zmod13_eq_zero_iff]
    push_cast
    rw [hu, sub_self]
  · refine Or.inr ⟨(int_cast_zmod13_eq_zero_iff v).mp hv, Or.inr (Or.inr ?_)⟩
    rw [← int_cast_zmod13_eq_zero_iff]
    push_cast
    rw [hu]
    ring

/-- If `13 ∤ C` in an integer Lucas square of positive squares, then `13` divides none of its
9 entries. -/
theorem lucas_not_dvd_entry_of_not_dvd_center (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) (hC : ¬ ((13 : ℤ) ∣ C)) :
    ∀ x ∈ (lucasSquare C u v).toList, ¬ ((13 : ℤ) ∣ x) := by
  have hCz : (C : ZMod 13) ≠ 0 := by
    intro h0
    exact hC ((int_cast_zmod13_eq_zero_iff C).mp h0)
  rcases lucas_mod13_all_entries_ne_zero_of_center_ne_zero (C : ZMod 13) (u : ZMod 13) (v : ZMod 13)
    (allLucasSquaresMod13_of_allPositiveSquares C u v h) hCz with
    ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  intro x hx hdvd
  have hxz : (x : ZMod 13) = 0 := (int_cast_zmod13_eq_zero_iff x).mpr hdvd
  unfold Square3x3.toList lucasSquare at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    push_cast at hxz <;>
    first
    | exact h00 hxz | exact h01 hxz | exact h02 hxz
    | exact h10 hxz | exact h11 hxz | exact h12 hxz
    | exact h20 hxz | exact h21 hxz | exact h22 hxz

/-- In any 3×3 magic square of distinct positive squares, `13` divides at least one of the two
diagonal steps `S.a22 - S.a11` or `S.a20 - S.a11`. -/
theorem magicSquare_thirteen_dvd_diag_step (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (13 : ℤ) ∣ (S.a22 - S.a11) ∨ (13 : ℤ) ∣ (S.a20 - S.a11) := by
  rcases h with ⟨⟨M, hM⟩, _, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hS] at hpos
  exact lucas_thirteen_dvd_u_or_v S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hpos

/-- In any 3×3 magic square of distinct positive squares, `13` divides the center entry if and only
if `13` divides at least one entry of the square. -/
theorem magicSquare_thirteen_dvd_center_iff_exists_entry (S : Square3x3)
    (h : IsMagicSquareOfSquares S) :
    (13 : ℤ) ∣ S.a11 ↔ ∃ x ∈ S.toList, (13 : ℤ) ∣ x := by
  constructor
  · intro hC
    exact ⟨S.a11, by simp [Square3x3.toList], hC⟩
  · rintro ⟨x, hx, hdvd⟩
    by_contra hC
    rcases h with ⟨⟨M, hM⟩, _, hpos⟩
    have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
      ((isMagic_iff_lucas S M).mp hM).2
    rw [hS] at hpos hx
    exact lucas_not_dvd_entry_of_not_dvd_center S.a11 (S.a22 - S.a11) (S.a20 - S.a11)
      hpos hC x hx hdvd
