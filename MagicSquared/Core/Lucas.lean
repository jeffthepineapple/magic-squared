import MagicSquared.Core.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lucas Parametrization of 3×3 Magic Squares

Every 3×3 magic square with center `C` has magic sum `3 * C` and is uniquely parametrized by
two integers `u, v` as `lucasSquare C u v`:

```
  C - u      C + u + v   C - v
  C + u - v  C           C - u + v
  C + v      C - u - v   C + u
```

This file establishes:
- The `lucasSquare` definition and its magic-sum characterization (`isMagic_iff_lucas`),
- Necessary and sufficient algebraic conditions for `AllDistinct` (`distinct_lucas_iff`),
- Distinctness of the four step magnitudes `|u|, |v|, |u + v|, |u - v|` (`lucas_four_steps_distinct`),
- The four 3-term arithmetic progressions through the center `C` (`lucas_arithmetic_progressions`),
- The explicit `D₄` symmetry action on `(u, v)` and normalization to `0 < v < u` with `u ≠ 2 * v`
  (`exists_normalized_lucas_of_magic`).
-/

/-- The Lucas parametrization of a 3×3 magic square with center `C` and parameters `u, v`. -/
def lucasSquare (C u v : ℤ) : Square3x3 where
  a00 := C - u
  a01 := C + u + v
  a02 := C - v
  a10 := C + u - v
  a11 := C
  a12 := C - u + v
  a20 := C + v
  a21 := C - u - v
  a22 := C + u

/-- Every Lucas square has magic sum `3 * C`. -/
theorem lucasSquare_isMagicSum (C u v : ℤ) :
    IsMagicSum (lucasSquare C u v) (3 * C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [lucasSquare] <;> ring

/-- A 3×3 grid has magic sum `M` if and only if `M = 3 * S.a11` and `S` is the Lucas square
with parameters `C = S.a11`, `u = S.a22 - S.a11`, and `v = S.a20 - S.a11`. -/
theorem isMagic_iff_lucas (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ M = 3 * S.a11 ∧ S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) := by
  constructor
  · intro h
    have hM : M = 3 * S.a11 := magic_sum_eq_three_center S M h
    refine ⟨hM, ?_⟩
    rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
    cases S
    dsimp [lucasSquare] at *
    congr 1 <;> linarith
  · rintro ⟨rfl, hS⟩
    rw [hS]
    exact lucasSquare_isMagicSum S.a11 (S.a22 - S.a11) (S.a20 - S.a11)

/-- The 9 entries of `lucasSquare C u v` are pairwise distinct if and only if `u` and `v`
satisfy the 8 linear non-degeneracy conditions. -/
theorem distinct_lucas_iff (C u v : ℤ) :
    AllDistinct (lucasSquare C u v) ↔
      u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧ u ≠ 2 * v ∧ u ≠ -2 * v ∧ v ≠ 2 * u ∧ v ≠ -2 * u := by
  unfold AllDistinct Square3x3.toList lucasSquare
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  constructor
  · intro h
    rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
      ⟨h9, h10, h11, h12, h13, h14, h15⟩,
      ⟨h16, h17, h18, h19, h20, h21⟩,
      ⟨h22, h23, h24, h25, h26⟩,
      ⟨h27, h28, h29, h30⟩,
      ⟨h31, h32, h33⟩,
      ⟨h34, h35⟩,
      h36⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_⟩,
      ?_⟩ <;> omega

/-- When `lucasSquare C u v` has all entries distinct, the four step sizes
`|u|, |v|, |u + v|, |u - v|` are pairwise distinct and all four steps are nonzero. -/
theorem lucas_four_steps_distinct (C u v : ℤ) (hd : AllDistinct (lucasSquare C u v)) :
    [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
      u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
  have h := (distinct_lucas_iff C u v).mp hd
  rcases h with ⟨hu, hv, huv, hunv, hu2v, hun2v, hv2u, hvn2u⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The four 3-term arithmetic progression identities centered at `C`, corresponding to the steps
`u`, `v`, `u + v`, and `u - v` in `lucasSquare C u v`. -/
theorem lucas_arithmetic_progressions (C u v : ℤ) :
    (lucasSquare C u v).a00 + (lucasSquare C u v).a22 = 2 * C ∧
    (lucasSquare C u v).a02 + (lucasSquare C u v).a20 = 2 * C ∧
    (lucasSquare C u v).a21 + (lucasSquare C u v).a01 = 2 * C ∧
    (lucasSquare C u v).a12 + (lucasSquare C u v).a10 = 2 * C := by
  dsimp [lucasSquare]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Horizontal reflection swaps the Lucas parameters `(u, v) ↦ (v, u)`. -/
theorem reflectH_lucasSquare (C u v : ℤ) :
    reflectH (lucasSquare C u v) = lucasSquare C v u := by
  dsimp [reflectH, lucasSquare]
  congr 1 <;> ring

/-- Matrix transpose negates the second Lucas parameter `(u, v) ↦ (u, -v)`. -/
theorem transpose_lucasSquare (C u v : ℤ) :
    transpose (lucasSquare C u v) = lucasSquare C u (-v) := by
  dsimp [transpose, lucasSquare]
  congr 1 <;> ring

/-- 90° clockwise rotation maps `(u, v) ↦ (-v, u)`. -/
theorem rot90_lucasSquare (C u v : ℤ) :
    rot90 (lucasSquare C u v) = lucasSquare C (-v) u := by
  rw [Square3x3.rot90_eq_reflectH_transpose, transpose_lucasSquare, reflectH_lucasSquare]

/-- Vertical reflection maps `(u, v) ↦ (-v, -u)`. -/
theorem reflectV_lucasSquare (C u v : ℤ) :
    reflectV (lucasSquare C u v) = lucasSquare C (-v) (-u) := by
  rw [Square3x3.reflectV_eq_rot90_rot90_reflectH, reflectH_lucasSquare,
    rot90_lucasSquare, rot90_lucasSquare]

/-- Conjugating `transpose` by `reflectH` negates the first Lucas parameter `(u, v) ↦ (-u, v)`. -/
theorem negate_u_lucasSquare (C u v : ℤ) :
    reflectH (transpose (reflectH (lucasSquare C u v))) = lucasSquare C (-u) v := by
  rw [reflectH_lucasSquare, transpose_lucasSquare, reflectH_lucasSquare]

/-- Every 3×3 magic square of distinct positive squares can be normalized by `D₄` symmetries
(preserving the center entry) to a Lucas square with `0 < v < u` and `u ≠ 2 * v`. -/
theorem exists_normalized_lucas_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    ∃ C u v : ℤ, 0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      IsMagicSquareOfSquares (lucasSquare C u v) ∧ (lucasSquare C u v).a11 = S.a11 := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  set C : ℤ := S.a11
  set u0 : ℤ := S.a22 - S.a11
  set v0 : ℤ := S.a20 - S.a11
  have h0 : IsMagicSquareOfSquares (lucasSquare C u0 v0) := by
    rw [← hS]
    exact ⟨⟨M, hM⟩, hdist, hpos⟩
  -- Step 1: Ensure the first parameter is positive.
  have h1 : ∃ u1 : ℤ, 0 < u1 ∧ IsMagicSquareOfSquares (lucasSquare C u1 v0) := by
    have hu0 : u0 ≠ 0 := ((distinct_lucas_iff C u0 v0).mp h0.2.1).1
    by_cases hpos_u : 0 < u0
    · exact ⟨u0, hpos_u, h0⟩
    · refine ⟨-u0, by omega, ?_⟩
      rw [← negate_u_lucasSquare]
      exact reflectH_preserves_magic _ (transpose_preserves_magic _ (reflectH_preserves_magic _ h0))
  rcases h1 with ⟨u1, hu1_pos, h1_magic⟩
  -- Step 2: Ensure the second parameter is positive while preserving positivity of the first.
  have h2 : ∃ v1 : ℤ, 0 < v1 ∧ IsMagicSquareOfSquares (lucasSquare C u1 v1) := by
    have hv0 : v0 ≠ 0 := ((distinct_lucas_iff C u1 v0).mp h1_magic.2.1).2.1
    by_cases hpos_v : 0 < v0
    · exact ⟨v0, hpos_v, h1_magic⟩
    · refine ⟨-v0, by omega, ?_⟩
      rw [← transpose_lucasSquare]
      exact transpose_preserves_magic _ h1_magic
  rcases h2 with ⟨v1, hv1_pos, h2_magic⟩
  -- Step 3: Order the two positive parameters so that `0 < v < u`.
  have huv1 : u1 ≠ v1 := ((distinct_lucas_iff C u1 v1).mp h2_magic.2.1).2.2.1
  by_cases hlt : v1 < u1
  · have hu2v : u1 ≠ 2 * v1 := ((distinct_lucas_iff C u1 v1).mp h2_magic.2.1).2.2.2.2.1
    exact ⟨C, u1, v1, hv1_pos, hlt, hu2v, h2_magic, rfl⟩
  · have hswap_magic : IsMagicSquareOfSquares (lucasSquare C v1 u1) := by
      rw [← reflectH_lucasSquare]
      exact reflectH_preserves_magic _ h2_magic
    have hv2u : v1 ≠ 2 * u1 := ((distinct_lucas_iff C v1 u1).mp hswap_magic.2.1).2.2.2.2.1
    exact ⟨C, v1, u1, hu1_pos, by omega, hv2u, hswap_magic, rfl⟩
