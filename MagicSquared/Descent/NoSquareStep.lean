import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.FermatDiffFourth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# No Step of a 3×3 Magic Square of Squares Is a Square

In any `3 × 3` magic square of distinct positive squares `S = lucasSquare C u v`, each of the
four lines through the center `C = c²` is a non-degenerate 3-term arithmetic progression of
positive squares `C - s, C, C + s` (`s ∈ {u, v, u + v, u - v}`). If `|s| = w²` for some `w : ℕ`,
then `s ≠ 0` forces `w > 0`, and writing `C = c²`, `C - s = x² > 0`, `C + s = z² > 0` yields
`c⁴ - w⁴ = C² - s² = (C - s)(C + s) = (x z)²` with `c, w, x z ≠ 0`, contradicting Fermat's
difference-of-fourth-powers theorem (`MagicSquared.Descent.FermatDiffFourth.not_fermat_diff_42`).
-/

namespace MagicSquared.Descent.NoSquareStep

open MagicSquared.Descent.FermatDiffFourth

/-- In any Pythagorean triple `p ^ 2 + q ^ 2 = c ^ 2` with positive legs `0 < p` and `0 < q`,
the associated 3-AP step `2 * p * q` is never a perfect square `w ^ 2`. -/
theorem no_pythagorean_step_eq_sq (p q c w : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hpyth : p ^ 2 + q ^ 2 = c ^ 2) :
    2 * p * q ≠ w ^ 2 := by
  intro hstep
  rcases eq_or_ne p q with rfl | hpq
  · have hp0 : (p : ℤ) ≠ 0 := by omega
    have hf : (p : ℤ) ^ 4 + (p : ℤ) ^ 4 = ((p : ℤ) * (c : ℤ)) ^ 2 := by
      have hcast : ((p ^ 2 + p ^ 2 : ℕ) : ℤ) = ((c ^ 2 : ℕ) : ℤ) := congrArg Nat.cast hpyth
      push_cast at hcast
      calc
        (p : ℤ) ^ 4 + (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 + (p : ℤ) ^ 2) := by ring
        _ = (p : ℤ) ^ 2 * (c : ℤ) ^ 2 := by rw [hcast]
        _ = ((p : ℤ) * (c : ℤ)) ^ 2 := by ring
    exact not_fermat_42 hp0 hp0 hf
  · have hc0 : (c : ℤ) ≠ 0 := by
      rcases Nat.eq_zero_or_pos c with rfl | hc_pos
      · simp at hpyth
        omega
      · omega
    have hw0 : (w : ℤ) ≠ 0 := by
      rcases Nat.eq_zero_or_pos w with rfl | hw_pos
      · simp at hstep
        omega
      · omega
    have hdiff0 : (p : ℤ) ^ 2 - (q : ℤ) ^ 2 ≠ 0 := by
      intro h0
      have hsub : ((p : ℤ) - (q : ℤ)) * ((p : ℤ) + (q : ℤ)) = 0 := by
        linear_combination h0
      rcases mul_eq_zero.mp hsub with h1 | h2
      · apply hpq
        omega
      · omega
    have hcast_c : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpyth
    have hcast_w : 2 * (p : ℤ) * (q : ℤ) = (w : ℤ) ^ 2 := by exact_mod_cast hstep
    have hf : (c : ℤ) ^ 4 - (w : ℤ) ^ 4 = ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) ^ 2 := by
      calc
        (c : ℤ) ^ 4 - (w : ℤ) ^ 4 = ((c : ℤ) ^ 2) ^ 2 - ((w : ℤ) ^ 2) ^ 2 := by ring
        _ = ((p : ℤ) ^ 2 + (q : ℤ) ^ 2) ^ 2 - (2 * (p : ℤ) * (q : ℤ)) ^ 2 := by
            rw [← hcast_c, ← hcast_w]
        _ = ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) ^ 2 := by ring
    exact not_fermat_diff_42 (c : ℤ) (w : ℤ) ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) hc0 hw0 hdiff0 hf

/-- In any non-degenerate 3-term arithmetic progression of positive squares `C - s, C, C + s`
(`s ≠ 0`), the step magnitude `s.natAbs` is never a perfect square `w ^ 2`. -/
theorem no_three_ap_pos_squares_square_step (C s : ℤ)
    (hs : s ≠ 0) (hC : IsPosSquare C) (hm : IsPosSquare (C - s)) (hp : IsPosSquare (C + s))
    (w : ℕ) :
    s.natAbs ≠ w ^ 2 := by
  intro hw
  have hw0_nat : w ≠ 0 := by
    rintro rfl
    simp [Int.natAbs_eq_zero] at hw
    exact hs hw
  have hw0 : (w : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hw0_nat
  obtain ⟨hC_pos, c, hc⟩ := hC
  obtain ⟨hm_pos, x, hx⟩ := hm
  obtain ⟨hp_pos, z, hz⟩ := hp
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    linarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    linarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
    linarith
  have hs_sq : s ^ 2 = (w : ℤ) ^ 4 := by
    have habs : ((s.natAbs : ℕ) : ℤ) = (w : ℤ) ^ 2 := by exact_mod_cast hw
    calc
      s ^ 2 = ((s.natAbs : ℕ) : ℤ) ^ 2 := (Int.natAbs_sq s).symm
      _ = ((w : ℤ) ^ 2) ^ 2 := by rw [habs]
      _ = (w : ℤ) ^ 4 := by ring
  have hfermat : c ^ 4 - (w : ℤ) ^ 4 = (x * z) ^ 2 := by
    calc
      c ^ 4 - (w : ℤ) ^ 4 = (c ^ 2) ^ 2 - s ^ 2 := by rw [← hs_sq]; ring
      _ = C ^ 2 - s ^ 2 := by rw [← hc]
      _ = (C - s) * (C + s) := by ring
      _ = x ^ 2 * z ^ 2 := by rw [hx, hz]
      _ = (x * z) ^ 2 := by ring
  exact not_fermat_diff_42 c (w : ℤ) (x * z) hc0 hw0 (mul_ne_zero hx0 hz0) hfermat

/-- Direct Lucas-square form of `no_step_is_square`: in any magic square of squares
`lucasSquare C u v`, every step magnitude in `[u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]`
avoids `w ^ 2`. -/
theorem no_lucas_step_is_square (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ w ^ 2 := by
  obtain ⟨_, hdist, hpos⟩ := hS
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hdist
  have hC : IsPosSquare C := hpos C (by simp [Square3x3.toList, lucasSquare])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact no_three_ap_pos_squares_square_step C u hu0 hC
      (hpos (C - u) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + u) (by simp [Square3x3.toList, lucasSquare])) w
  · exact no_three_ap_pos_squares_square_step C v hv0 hC
      (hpos (C - v) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + v) (by simp [Square3x3.toList, lucasSquare])) w
  · have hm : C - (u + v) = (lucasSquare C u v).a21 := by dsimp [lucasSquare]; ring
    have hp : C + (u + v) = (lucasSquare C u v).a01 := by dsimp [lucasSquare]; ring
    exact no_three_ap_pos_squares_square_step C (u + v) huv0 hC
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList])) w
  · have hm : C - (u - v) = (lucasSquare C u v).a12 := by dsimp [lucasSquare]; ring
    have hp : C + (u - v) = (lucasSquare C u v).a10 := by dsimp [lucasSquare]; ring
    exact no_three_ap_pos_squares_square_step C (u - v) hsub0 hC
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList])) w

/-- **No Square Step Theorem.**
In any `3 × 3` magic square of distinct positive squares `S = lucasSquare C u v`,
none of the four step magnitudes `u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs`
can equal `w ^ 2` for any `w : ℕ`. -/
theorem no_step_is_square (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ w ^ 2 := by
  rw [hL] at hS
  exact no_lucas_step_is_square C u v hS d hd w

/-- Signed integer formulation: in any `3 × 3` magic square of squares `S = lucasSquare C u v`,
none of `u, v, u + v, u - v` can equal `± w ^ 2` for any `w : ℤ`. -/
theorem no_int_step_is_signed_square (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (s : ℤ) (hs : s ∈ [u, v, u + v, u - v]) (w : ℤ) :
    s ≠ w ^ 2 ∧ s ≠ -(w ^ 2) := by
  have hmem : s.natAbs ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  have hne := no_step_is_square S C u v hS hL s.natAbs hmem w.natAbs
  constructor
  · intro h
    apply hne
    rw [h, Int.natAbs_pow]
  · intro h
    apply hne
    rw [h, Int.natAbs_neg, Int.natAbs_pow]

/-- `IsSquare` corollary: in any `3 × 3` magic square of squares `S = lucasSquare C u v`,
none of the four step magnitudes `u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs`
is a square in `ℕ`. -/
theorem not_isSquare_step (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) :
    ¬ IsSquare d := by
  rintro ⟨w, rfl⟩
  apply no_step_is_square S C u v hS hL (w * w) hd w
  ring

/-- `IsSquareInt` corollary: in any `3 × 3` magic square of squares `S = lucasSquare C u v`,
neither `s` nor `-s` is an integer square for any `s ∈ [u, v, u + v, u - v]`. -/
theorem not_isSquareInt_step (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (s : ℤ) (hs : s ∈ [u, v, u + v, u - v]) :
    ¬ IsSquareInt s ∧ ¬ IsSquareInt (-s) := by
  constructor
  · rintro ⟨w, hw⟩
    exact (no_int_step_is_signed_square S C u v hS hL s hs w).1 hw
  · rintro ⟨w, hw⟩
    apply (no_int_step_is_signed_square S C u v hS hL s hs w).2
    linarith

end MagicSquared.Descent.NoSquareStep
