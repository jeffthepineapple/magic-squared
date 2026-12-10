import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Affine & Sign-Flip Invariance for 3×3 Magic Squares of Squares

This file establishes:
1. Scaling and affine-shift invariance of magic sums and distinctness, together with square-scaling
   invariance of `IsMagicSquareOfSquares`:
   - `scale_preserves_magicSquareOfSquares`: scaling by `k ^ 2` for any `k ≠ 0` preserves
     `IsMagicSquareOfSquares`,
   - `scale_isPosSquare_preserves_magicSquareOfSquares`: scaling by any positive square `c`
     preserves `IsMagicSquareOfSquares`.
2. Explicit `D₄` sign-flip and swap formulas on `lucasSquare C u v` (`lucas_sign_flip_u`,
   `lucas_sign_flip_v`, `lucas_swap_uv`, `lucas_rot90`, `lucas_reflectV`, `lucas_sign_flip_uv`)
   and their `IsMagicSquareOfSquares` equivalences.
3. Non-vanishing of the four Lucas step parameters (`lucas_steps_nonzero`):
   `IsMagicSquareOfSquares (lucasSquare C u v) → u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0`.
-/

/-! ### 1. Scaling and affine invariance -/

/-- Entry-wise additive shift of a `Square3x3` by an integer `d`. -/
def Square3x3.shift (d : ℤ) (S : Square3x3) : Square3x3 where
  a00 := S.a00 + d
  a01 := S.a01 + d
  a02 := S.a02 + d
  a10 := S.a10 + d
  a11 := S.a11 + d
  a12 := S.a12 + d
  a20 := S.a20 + d
  a21 := S.a21 + d
  a22 := S.a22 + d

theorem Square3x3.shift_toList (d : ℤ) (S : Square3x3) :
    (S.shift d).toList = S.toList.map (fun x => x + d) := rfl

/-- Scaling a magic square by `c` scales its magic sum by `c`. -/
theorem isMagicSum_scale (c : ℤ) (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    IsMagicSum (S.scale c) (c * M) := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square3x3.scale] <;>
    first
    | (rw [← mul_add, ← mul_add, hr0])
    | (rw [← mul_add, ← mul_add, hr1])
    | (rw [← mul_add, ← mul_add, hr2])
    | (rw [← mul_add, ← mul_add, hc0])
    | (rw [← mul_add, ← mul_add, hc1])
    | (rw [← mul_add, ← mul_add, hc2])
    | (rw [← mul_add, ← mul_add, hd0])
    | (rw [← mul_add, ← mul_add, hd1])

/-- Shifting every entry of a magic square by `d` shifts its magic sum by `3 * d`. -/
theorem isMagicSum_shift (d : ℤ) (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    IsMagicSum (S.shift d) (M + 3 * d) := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [Square3x3.shift] <;> linarith

/-- Scaling a Lucas square by `c` scales `(C, u, v)` by `c`. -/
theorem scale_lucasSquare (c C u v : ℤ) :
    (lucasSquare C u v).scale c = lucasSquare (c * C) (c * u) (c * v) := by
  dsimp [Square3x3.scale, lucasSquare]
  congr 1 <;> ring

/-- Shifting a Lucas square by `d` shifts the center `C` by `d` and leaves `(u, v)` unchanged. -/
theorem shift_lucasSquare (d C u v : ℤ) :
    (lucasSquare C u v).shift d = lucasSquare (C + d) u v := by
  dsimp [Square3x3.shift, lucasSquare]
  congr 1 <;> ring

/-- Scaling by a nonzero integer preserves pairwise distinctness of entries. -/
theorem allDistinct_scale {c : ℤ} (hc : c ≠ 0) (S : Square3x3) (h : AllDistinct S) :
    AllDistinct (S.scale c) := by
  unfold AllDistinct at *
  rw [Square3x3.scale_toList]
  exact h.map (fun _ _ hxy => mul_left_cancel₀ hc hxy)

/-- Scaling by a nonzero integer preserves and reflects `AllDistinct`. -/
theorem allDistinct_scale_iff {c : ℤ} (hc : c ≠ 0) (S : Square3x3) :
    AllDistinct (S.scale c) ↔ AllDistinct S :=
  ⟨Square3x3.allDistinct_of_scale c S, allDistinct_scale hc S⟩

/-- Shifting by any integer preserves pairwise distinctness of entries. -/
theorem allDistinct_shift (d : ℤ) (S : Square3x3) (h : AllDistinct S) :
    AllDistinct (S.shift d) := by
  unfold AllDistinct at *
  rw [Square3x3.shift_toList]
  exact h.map (fun _ _ hxy => add_right_cancel hxy)

/-- Multiplying two positive perfect squares produces a positive perfect square. -/
theorem isPosSquare_mul {c x : ℤ} (hc : IsPosSquare c) (hx : IsPosSquare x) :
    IsPosSquare (c * x) := by
  rcases hc with ⟨hc_pos, a, rfl⟩
  rcases hx with ⟨hx_pos, b, rfl⟩
  exact ⟨mul_pos hc_pos hx_pos, a * b, by ring⟩

/-- Multiplying a positive perfect square by `k ^ 2` (for `k ≠ 0`) produces a positive square. -/
theorem isPosSquare_mul_sq {k x : ℤ} (hk : k ≠ 0) (hx : IsPosSquare x) :
    IsPosSquare (k ^ 2 * x) :=
  isPosSquare_mul ⟨sq_pos_of_ne_zero hk, k, rfl⟩ hx

/-- Scaling by a positive square preserves `AllPositiveSquares`. -/
theorem allPositiveSquares_scale {c : ℤ} (hc : IsPosSquare c) (S : Square3x3)
    (h : AllPositiveSquares S) : AllPositiveSquares (S.scale c) := by
  intro y hy
  rw [Square3x3.scale_toList, List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact isPosSquare_mul hc (h x hx)

/-- Scaling by `k ^ 2` for `k ≠ 0` preserves `AllPositiveSquares`. -/
theorem allPositiveSquares_scale_sq {k : ℤ} (hk : k ≠ 0) (S : Square3x3)
    (h : AllPositiveSquares S) : AllPositiveSquares (S.scale (k ^ 2)) :=
  allPositiveSquares_scale ⟨sq_pos_of_ne_zero hk, k, rfl⟩ S h

/-- Scaling by any positive perfect square `c` preserves `IsMagicSquareOfSquares`. -/
theorem scale_isPosSquare_preserves_magicSquareOfSquares {c : ℤ} (hc : IsPosSquare c)
    (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    IsMagicSquareOfSquares (S.scale c) := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hc_ne : c ≠ 0 := ne_of_gt hc.1
  exact ⟨⟨c * M, isMagicSum_scale c S M hM⟩,
    allDistinct_scale hc_ne S hdist,
    allPositiveSquares_scale hc S hpos⟩

/-- Scaling by `k ^ 2` for any `k ≠ 0` (i.e., scaling all roots by `|k|`) preserves
`IsMagicSquareOfSquares`. Note that scaling entries by a non-square `k` does not preserve
being a square of integers, so `k ^ 2` is the sharp scaling factor on entries. -/
theorem scale_preserves_magicSquareOfSquares {k : ℤ} (hk : k ≠ 0) (S : Square3x3)
    (h : IsMagicSquareOfSquares S) :
    IsMagicSquareOfSquares (S.scale (k ^ 2)) :=
  scale_isPosSquare_preserves_magicSquareOfSquares ⟨sq_pos_of_ne_zero hk, k, rfl⟩ S h

/-! ### 2. Explicit `D₄` sign-flip and swap formulas on Lucas squares -/

/-- Horizontal reflection swaps the Lucas parameters: `(C, u, v) ↦ (C, v, u)`. -/
theorem lucas_swap_uv (C u v : ℤ) :
    reflectH (lucasSquare C u v) = lucasSquare C v u :=
  reflectH_lucasSquare C u v

/-- Matrix transpose flips the sign of `v`: `(C, u, v) ↦ (C, u, -v)`. -/
theorem lucas_sign_flip_v (C u v : ℤ) :
    transpose (lucasSquare C u v) = lucasSquare C u (-v) :=
  transpose_lucasSquare C u v

/-- Conjugating `transpose` by `reflectH` flips the sign of `u`: `(C, u, v) ↦ (C, -u, v)`. -/
theorem lucas_sign_flip_u (C u v : ℤ) :
    reflectH (transpose (reflectH (lucasSquare C u v))) = lucasSquare C (-u) v :=
  negate_u_lucasSquare C u v

/-- 90° clockwise rotation maps `(C, u, v) ↦ (C, -v, u)`. -/
theorem lucas_rot90 (C u v : ℤ) :
    rot90 (lucasSquare C u v) = lucasSquare C (-v) u :=
  rot90_lucasSquare C u v

/-- Vertical reflection maps `(C, u, v) ↦ (C, -v, -u)`. -/
theorem lucas_reflectV (C u v : ℤ) :
    reflectV (lucasSquare C u v) = lucasSquare C (-v) (-u) :=
  reflectV_lucasSquare C u v

/-- 180° rotation flips the signs of both `u` and `v`: `(C, u, v) ↦ (C, -u, -v)`. -/
theorem lucas_sign_flip_uv (C u v : ℤ) :
    rot90 (rot90 (lucasSquare C u v)) = lucasSquare C (-u) (-v) := by
  rw [rot90_lucasSquare, rot90_lucasSquare]

/-- `IsMagicSquareOfSquares` is invariant under flipping the sign of `u`. -/
theorem isMagicSquareOfSquares_lucas_sign_flip_u (C u v : ℤ) :
    IsMagicSquareOfSquares (lucasSquare C u v) ↔
      IsMagicSquareOfSquares (lucasSquare C (-u) v) := by
  constructor
  · intro h
    rw [← lucas_sign_flip_u]
    exact reflectH_preserves_magic _ (transpose_preserves_magic _ (reflectH_preserves_magic _ h))
  · intro h
    have h' : IsMagicSquareOfSquares (lucasSquare C (-(-u)) v) := by
      rw [← lucas_sign_flip_u]
      exact reflectH_preserves_magic _ (transpose_preserves_magic _ (reflectH_preserves_magic _ h))
    simpa only [neg_neg] using h'

/-- `IsMagicSquareOfSquares` is invariant under flipping the sign of `v`. -/
theorem isMagicSquareOfSquares_lucas_sign_flip_v (C u v : ℤ) :
    IsMagicSquareOfSquares (lucasSquare C u v) ↔
      IsMagicSquareOfSquares (lucasSquare C u (-v)) := by
  constructor
  · intro h
    rw [← lucas_sign_flip_v]
    exact transpose_preserves_magic _ h
  · intro h
    have h' : IsMagicSquareOfSquares (lucasSquare C u (-(-v))) := by
      rw [← lucas_sign_flip_v]
      exact transpose_preserves_magic _ h
    simpa only [neg_neg] using h'

/-- `IsMagicSquareOfSquares` is invariant under swapping `u` and `v`. -/
theorem isMagicSquareOfSquares_lucas_swap_uv (C u v : ℤ) :
    IsMagicSquareOfSquares (lucasSquare C u v) ↔
      IsMagicSquareOfSquares (lucasSquare C v u) := by
  constructor
  · intro h
    rw [← lucas_swap_uv]
    exact reflectH_preserves_magic _ h
  · intro h
    rw [← lucas_swap_uv]
    exact reflectH_preserves_magic _ h

/-- `IsMagicSquareOfSquares` is invariant under flipping the signs of both `u` and `v`. -/
theorem isMagicSquareOfSquares_lucas_sign_flip_uv (C u v : ℤ) :
    IsMagicSquareOfSquares (lucasSquare C u v) ↔
      IsMagicSquareOfSquares (lucasSquare C (-u) (-v)) :=
  (isMagicSquareOfSquares_lucas_sign_flip_u C u v).trans
    (isMagicSquareOfSquares_lucas_sign_flip_v C (-u) v)

/-! ### 3. Non-vanishing of Lucas step parameters -/

/-- In any 3×3 magic square of distinct positive squares in Lucas form, all four step parameters
`u`, `v`, `u + v`, and `u - v` are nonzero. -/
theorem lucas_steps_nonzero {C u v : ℤ} (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 :=
  (lucas_four_steps_distinct C u v h.2.1).2
