import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Mod 5 Step Divisibility for 3×3 Magic Squares of Squares

In `ZMod 5`, the quadratic residues are `{0, 1, 4}`. If all 9 entries of a Lucas square
`lucasSquare C u v` are squares modulo 5, then the four steps `u, v, u + v, u - v` cannot
all be nonzero modulo 5, so their product vanishes in `ZMod 5`. Lifting to `ℤ` yields
`5 ∣ u * v * (u + v) * (u - v)` for every 3×3 magic square of squares.
-/

/-- If all 9 entries of `lucasSquare C u v` reduced modulo 5 are squares in `ZMod 5`,
then the product of the four steps `u * v * (u + v) * (u - v)` is `0` in `ZMod 5`. -/
theorem zmod5_lucas_squares_step_prod_zero (C u v : ZMod 5)
    (h00 : ∃ r : ZMod 5, C - u = r ^ 2)
    (h01 : ∃ r : ZMod 5, C + u + v = r ^ 2)
    (h02 : ∃ r : ZMod 5, C - v = r ^ 2)
    (h10 : ∃ r : ZMod 5, C + u - v = r ^ 2)
    (h11 : ∃ r : ZMod 5, C = r ^ 2)
    (h12 : ∃ r : ZMod 5, C - u + v = r ^ 2)
    (h20 : ∃ r : ZMod 5, C + v = r ^ 2)
    (h21 : ∃ r : ZMod 5, C - u - v = r ^ 2)
    (h22 : ∃ r : ZMod 5, C + u = r ^ 2) :
    u * v * (u + v) * (u - v) = 0 := by
  letI : ∀ {P : ZMod 5 → Prop} [DecidablePred P], Decidable (∀ x : ZMod 5, P x) :=
    fun {_} _ => Fintype.decidableForallFintype
  letI : ∀ {P : ZMod 5 → Prop} [DecidablePred P], Decidable (∃ x : ZMod 5, P x) :=
    fun {_} _ => Fintype.decidableExistsFintype
  revert C u v
  decide

private theorem isPosSquare_cast_zmod5 {n : ℤ} (h : IsPosSquare n) :
    ∃ r : ZMod 5, (n : ZMod 5) = r ^ 2 := by
  rcases h.2 with ⟨r, rfl⟩
  exact ⟨(r : ZMod 5), by push_cast; rfl⟩

/-- For any 3×3 magic square of squares `S = lucasSquare C u v`, the product of its four
step sizes `u * v * (u + v) * (u - v)` is divisible by `5`. -/
theorem five_dvd_step_prod (S : Square3x3) (C u v : ℤ)
    (hmagic : IsMagicSquareOfSquares S) (hS : S = lucasSquare C u v) :
    (5 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rw [hS] at hmagic
  have hall : AllPositiveSquares (lucasSquare C u v) := hmagic.2.2
  have hmem : ∀ x ∈ (lucasSquare C u v).toList, ∃ r : ZMod 5, (x : ZMod 5) = r ^ 2 :=
    fun x hx => isPosSquare_cast_zmod5 (hall x hx)
  have h00 : ∃ r : ZMod 5, (C : ZMod 5) - (u : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C - u) (by simp [lucasSquare, Square3x3.toList])
  have h01 : ∃ r : ZMod 5, (C : ZMod 5) + (u : ZMod 5) + (v : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C + u + v) (by simp [lucasSquare, Square3x3.toList])
  have h02 : ∃ r : ZMod 5, (C : ZMod 5) - (v : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C - v) (by simp [lucasSquare, Square3x3.toList])
  have h10 : ∃ r : ZMod 5, (C : ZMod 5) + (u : ZMod 5) - (v : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C + u - v) (by simp [lucasSquare, Square3x3.toList])
  have h11 : ∃ r : ZMod 5, (C : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem C (by simp [lucasSquare, Square3x3.toList])
  have h12 : ∃ r : ZMod 5, (C : ZMod 5) - (u : ZMod 5) + (v : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C - u + v) (by simp [lucasSquare, Square3x3.toList])
  have h20 : ∃ r : ZMod 5, (C : ZMod 5) + (v : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C + v) (by simp [lucasSquare, Square3x3.toList])
  have h21 : ∃ r : ZMod 5, (C : ZMod 5) - (u : ZMod 5) - (v : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C - u - v) (by simp [lucasSquare, Square3x3.toList])
  have h22 : ∃ r : ZMod 5, (C : ZMod 5) + (u : ZMod 5) = r ^ 2 := by
    simpa [lucasSquare, Square3x3.toList] using hmem (C + u) (by simp [lucasSquare, Square3x3.toList])
  have hzero : ((u * v * (u + v) * (u - v) : ℤ) : ZMod 5) = 0 := by
    push_cast
    exact zmod5_lucas_squares_step_prod_zero (C : ZMod 5) (u : ZMod 5) (v : ZMod 5)
      h00 h01 h02 h10 h11 h12 h20 h21 h22
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u * v * (u + v) * (u - v)) 5).mp hzero
