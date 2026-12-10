import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Linarith

/-!
# Entry Ordering and Bounds for Normalized Lucas Magic Squares

For a `3×3` Lucas magic square `lucasSquare C u v` with positive square entries and normalized
parameters `0 < v < u`, `u ≠ 2 * v`, this file proves:

1. `lucas_u_add_v_lt_center`: `u + v < C` (from positivity of `C - u - v`).
2. `lucas_all_entries_lt_two_center`: every entry in `(lucasSquare C u v).toList` is strictly
   less than `2 * C`.
3. `lucas_min_entry_is_edge`: the bottom-edge entry `C - u - v` (`a21`) is strictly smaller than
   every other entry of `lucasSquare C u v`.
4. `lucas_max_entry_is_edge`: the top-edge entry `C + u + v` (`a01`) is strictly larger than
   every other entry of `lucasSquare C u v`.
-/

/-- In any Lucas square of positive squares, `u + v < C` since the entry `C - u - v` is positive. -/
theorem lucas_u_add_v_lt_center (C u v : ℤ)
    (hpos : AllPositiveSquares (lucasSquare C u v)) :
    u + v < C := by
  have hmem : C - u - v ∈ (lucasSquare C u v).toList := by
    simp [Square3x3.toList, lucasSquare]
  have hlt : 0 < C - u - v := (hpos (C - u - v) hmem).1
  omega

/-- Every entry of a Lucas square of positive squares is strictly less than `2 * C`. -/
theorem lucas_all_entries_lt_two_center (C u v : ℤ)
    (hpos : AllPositiveSquares (lucasSquare C u v)) :
    ∀ x ∈ (lucasSquare C u v).toList, x < 2 * C := by
  have h00 : 0 < C - u := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h01 : 0 < C + u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h02 : 0 < C - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h10 : 0 < C + u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h11 : 0 < C := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h12 : 0 < C - u + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h20 : 0 < C + v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h21 : 0 < C - u - v := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  have h22 : 0 < C + u := (hpos _ (by simp [Square3x3.toList, lucasSquare])).1
  intro x hx
  simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- Under `0 < v < u`, the bottom-edge entry `C - u - v` (`a21`) is strictly smaller than every
other entry of `lucasSquare C u v`. -/
theorem lucas_min_entry_is_edge (C u v : ℤ) (hv : 0 < v) (hvu : v < u) :
    ∀ x ∈ (lucasSquare C u v).toList, x ≠ C - u - v → C - u - v < x := by
  intro x hx hne
  simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Under `0 < v < u`, the top-edge entry `C + u + v` (`a01`) is strictly larger than every
other entry of `lucasSquare C u v`. -/
theorem lucas_max_entry_is_edge (C u v : ℤ) (hv : 0 < v) (hvu : v < u) :
    ∀ x ∈ (lucasSquare C u v).toList, x ≠ C + u + v → x < C + u + v := by
  intro x hx hne
  simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Entry-indexed form of `lucas_min_entry_is_edge`: `(2, 1)` is the unique strict minimum. -/
theorem lucas_min_entry_is_edge_entry (C u v : ℤ) (hv : 0 < v) (hvu : v < u) :
    ∀ i j : Fin 3, (i, j) ≠ (2, 1) → C - u - v < (lucasSquare C u v).entry i j := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  match i, hi, j, hj with
  | 0, _, 0, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 0, _, 1, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 0, _, 2, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 1, _, 0, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 1, _, 1, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 1, _, 2, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 2, _, 0, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 2, _, 1, _ => exact absurd rfl hij
  | 2, _, 2, _ => dsimp [Square3x3.entry, lucasSquare]; omega

/-- Entry-indexed form of `lucas_max_entry_is_edge`: `(0, 1)` is the unique strict maximum. -/
theorem lucas_max_entry_is_edge_entry (C u v : ℤ) (hv : 0 < v) (hvu : v < u) :
    ∀ i j : Fin 3, (i, j) ≠ (0, 1) → (lucasSquare C u v).entry i j < C + u + v := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  match i, hi, j, hj with
  | 0, _, 0, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 0, _, 1, _ => exact absurd rfl hij
  | 0, _, 2, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 1, _, 0, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 1, _, 1, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 1, _, 2, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 2, _, 0, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 2, _, 1, _ => dsimp [Square3x3.entry, lucasSquare]; omega
  | 2, _, 2, _ => dsimp [Square3x3.entry, lucasSquare]; omega

/-- Every entry of `lucasSquare C u v` lies in the closed interval `[C - u - v, C + u + v]`
under `0 < v < u`. -/
theorem lucas_entry_mem_Icc (C u v : ℤ) (hv : 0 < v) (hvu : v < u) :
    ∀ x ∈ (lucasSquare C u v).toList, C - u - v ≤ x ∧ x ≤ C + u + v := by
  intro x hx
  constructor
  · by_cases h : x = C - u - v
    · omega
    · exact le_of_lt (lucas_min_entry_is_edge C u v hv hvu x hx h)
  · by_cases h : x = C + u + v
    · omega
    · exact le_of_lt (lucas_max_entry_is_edge C u v hv hvu x hx h)
