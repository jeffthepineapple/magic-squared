import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.FermatDiffFourth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# No Opposite Entries of a 3×3 Magic Square of Squares Are Fourth Powers

In any `3 × 3` magic square of distinct positive squares `S`, each of the four antipodal pairs
`(S.a00, S.a22)`, `(S.a01, S.a21)`, `(S.a02, S.a20)`, and `(S.a10, S.a12)` forms the endpoints
of a 3-term arithmetic progression through the positive square center `S.a11 = c ^ 2`, so
`x + y = 2 * c ^ 2` with `0 < x`, `0 < y`, and `x ≠ y`.

If `(x, y) = (r ^ 4, s ^ 4)` for integers `r, s : ℤ`, then `r ≠ 0`, `s ≠ 0`, and `r ^ 4 ≠ s ^ 4`.
From `r ^ 4 + s ^ 4 = 2 * c ^ 2`, we have `s ^ 4 - r ^ 4 = 2 * (c ^ 2 - r ^ 4)` (so `2 ∣ s ^ 4 - r ^ 4`
and `(s ^ 4 - r ^ 4) / 2 = c ^ 2 - r ^ 4 ≠ 0`) together with the algebraic identity
`c ^ 4 - (r * s) ^ 4 = (c ^ 2 - r ^ 4) ^ 2 = ((s ^ 4 - r ^ 4) / 2) ^ 2`,
which contradicts Fermat's infinite-descent theorem on the difference of two fourth powers
(`MagicSquared.Descent.FermatDiffFourth.not_fermat_diff_42`).
-/

namespace MagicSquared.Descent.NoOppositeFourthPowers

open MagicSquared.Descent.FermatDiffFourth

/-- Polynomial syzygy for a 3-term arithmetic progression `(r ^ 4, c ^ 2, s ^ 4)`:
eliminating `s ^ 4 = 2 * c ^ 2 - r ^ 4` expresses `c ^ 4 - (r * s) ^ 4` directly as the
square `(c ^ 2 - r ^ 4) ^ 2`. -/
theorem fourth_square_fourth_ap_syzygy (r s c : ℤ) (h : r ^ 4 + s ^ 4 = 2 * c ^ 2) :
    c ^ 4 - (r * s) ^ 4 = (c ^ 2 - r ^ 4) ^ 2 := by
  calc
    c ^ 4 - (r * s) ^ 4 = (c ^ 2 - r ^ 4) ^ 2 + r ^ 4 * (2 * c ^ 2 - (r ^ 4 + s ^ 4)) := by ring
    _ = (c ^ 2 - r ^ 4) ^ 2 + r ^ 4 * (2 * c ^ 2 - 2 * c ^ 2) := by rw [h]
    _ = (c ^ 2 - r ^ 4) ^ 2 := by ring

/-- Parity and half-difference identity for `r ^ 4 + s ^ 4 = 2 * c ^ 2`:
`s ^ 4 - r ^ 4` is even with quotient `(s ^ 4 - r ^ 4) / 2 = c ^ 2 - r ^ 4`. -/
theorem two_dvd_fourth_sub_fourth_of_ap (r s c : ℤ) (h : r ^ 4 + s ^ 4 = 2 * c ^ 2) :
    (2 : ℤ) ∣ (s ^ 4 - r ^ 4) ∧ (s ^ 4 - r ^ 4) / 2 = c ^ 2 - r ^ 4 := by
  have hdiff : s ^ 4 - r ^ 4 = 2 * (c ^ 2 - r ^ 4) := by linarith
  refine ⟨⟨c ^ 2 - r ^ 4, hdiff⟩, ?_⟩
  rw [hdiff]
  exact Int.mul_ediv_cancel_left (c ^ 2 - r ^ 4) (by decide : (2 : ℤ) ≠ 0)

/-- Equivalent half-difference form of the fourth-power 3-AP syzygy:
if `r ^ 4 + s ^ 4 = 2 * c ^ 2`, then `c ^ 4 - (r * s) ^ 4 = ((s ^ 4 - r ^ 4) / 2) ^ 2`. -/
theorem fourth_square_fourth_ap_half_diff_syzygy (r s c : ℤ) (h : r ^ 4 + s ^ 4 = 2 * c ^ 2) :
    c ^ 4 - (r * s) ^ 4 = ((s ^ 4 - r ^ 4) / 2) ^ 2 := by
  rw [(two_dvd_fourth_sub_fourth_of_ap r s c h).2]
  exact fourth_square_fourth_ap_syzygy r s c h

/-- No non-constant 3-term arithmetic progression can have nonzero fourth-power endpoints `r ^ 4`
and `s ^ 4` around a square midpoint `c ^ 2`. -/
theorem no_fourth_square_fourth_ap (r s c : ℤ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hne : r ^ 4 ≠ s ^ 4) :
    r ^ 4 + s ^ 4 ≠ 2 * c ^ 2 := by
  intro h
  have hr4_pos : 0 < r ^ 4 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hpow : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [hpow]
    exact sq_pos_of_pos hr2
  have hs4_nonneg : 0 ≤ s ^ 4 := by
    have hpow : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [hpow]
    exact sq_nonneg (s ^ 2)
  have hc : c ≠ 0 := by
    rintro rfl
    linarith
  have hrs : r * s ≠ 0 := mul_ne_zero hr hs
  have hd : c ^ 2 - r ^ 4 ≠ 0 := by
    intro hd0
    apply hne
    linarith
  exact not_fermat_diff_42 c (r * s) (c ^ 2 - r ^ 4) hc hrs hd
    (fourth_square_fourth_ap_syzygy r s c h)

/-- Natural-number version of `no_fourth_square_fourth_ap`: for positive distinct `r, s : ℕ`,
`r ^ 4 + s ^ 4 ≠ 2 * c ^ 2`. -/
theorem no_fourth_square_fourth_ap_nat (r s c : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    r ^ 4 + s ^ 4 ≠ 2 * c ^ 2 := by
  intro h
  have hr_int : (r : ℤ) ≠ 0 := by omega
  have hs_int : (s : ℤ) ≠ 0 := by omega
  have hne4_nat : r ^ 4 ≠ s ^ 4 := by
    intro heq4
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · exact absurd heq4 (ne_of_lt (Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)))
    · exact hne rfl
    · exact absurd heq4 (ne_of_gt (Nat.pow_lt_pow_left hgt (by decide : 4 ≠ 0)))
  have hne4 : (r : ℤ) ^ 4 ≠ (s : ℤ) ^ 4 := by
    exact_mod_cast hne4_nat
  have h_int : (r : ℤ) ^ 4 + (s : ℤ) ^ 4 = 2 * (c : ℤ) ^ 2 := by
    exact_mod_cast h
  exact no_fourth_square_fourth_ap (r : ℤ) (s : ℤ) (c : ℤ) hr_int hs_int hne4 h_int

/-- Any two distinct positive integers `x, y` averaging to a positive square `C` (`x + y = 2 * C`)
cannot both be fourth powers `(r ^ 4, s ^ 4)`. -/
theorem no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare
    (x y C : ℤ) (hC : IsPosSquare C) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hsum : x + y = 2 * C) (r s : ℤ) :
    (x, y) ≠ (r ^ 4, s ^ 4) := by
  intro hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  obtain ⟨_, c, rfl⟩ := hC
  have hr : r ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num at hy
  exact no_fourth_square_fourth_ap r s c hr hs hne hsum

/-- Direct Lucas-square form of `no_opposite_fourth_powers`: in any `3 × 3` magic square of
distinct positive squares `lucasSquare C u v`, none of the four antipodal entry pairs equals
`(r ^ 4, s ^ 4)`. -/
theorem no_lucas_opposite_fourth_powers (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) (r s : ℤ) :
    ((lucasSquare C u v).a00, (lucasSquare C u v).a22) ≠ (r ^ 4, s ^ 4) ∧
    ((lucasSquare C u v).a01, (lucasSquare C u v).a21) ≠ (r ^ 4, s ^ 4) ∧
    ((lucasSquare C u v).a02, (lucasSquare C u v).a20) ≠ (r ^ 4, s ^ 4) ∧
    ((lucasSquare C u v).a10, (lucasSquare C u v).a12) ≠ (r ^ 4, s ^ 4) := by
  obtain ⟨_, hdist, hpos⟩ := hS
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hdist
  obtain ⟨hap00, hap02, hap21, hap12⟩ := lucas_arithmetic_progressions C u v
  have hC : IsPosSquare C := hpos C (by simp [Square3x3.toList, lucasSquare])
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare
      (lucasSquare C u v).a00 (lucasSquare C u v).a22 C hC
      (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1
      (by dsimp [lucasSquare]; omega)
      hap00 r s
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare
      (lucasSquare C u v).a01 (lucasSquare C u v).a21 C hC
      (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1
      (by dsimp [lucasSquare]; omega)
      (by linarith [hap21]) r s
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare
      (lucasSquare C u v).a02 (lucasSquare C u v).a20 C hC
      (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1
      (by dsimp [lucasSquare]; omega)
      hap02 r s
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare
      (lucasSquare C u v).a10 (lucasSquare C u v).a12 C hC
      (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1
      (by dsimp [lucasSquare]; omega)
      (by linarith [hap12]) r s

/-- **No Opposite Fourth Powers Theorem.**
In any `3 × 3` magic square of distinct positive squares `S`, none of the four antipodal entry
pairs `(S.a00, S.a22)`, `(S.a01, S.a21)`, `(S.a02, S.a20)`, `(S.a10, S.a12)` can equal
`(r ^ 4, s ^ 4)` for any `r, s : ℤ`. -/
theorem no_opposite_fourth_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (r s : ℤ) :
    (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
    (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
    (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
    (S.a10, S.a12) ≠ (r ^ 4, s ^ 4) := by
  obtain ⟨M, hM⟩ := hS.1
  have hL : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  have hSL : IsMagicSquareOfSquares (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) :=
    hL ▸ hS
  rw [hL]
  exact no_lucas_opposite_fourth_powers S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hSL r s

/-- List-membership formulation of `no_opposite_fourth_powers` across the four canonical
antipodal entry pairs. -/
theorem no_opposite_fourth_powers_mem (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (p : ℤ × ℤ)
    (hp : p ∈ [(S.a00, S.a22), (S.a01, S.a21), (S.a02, S.a20), (S.a10, S.a12)])
    (r s : ℤ) :
    p ≠ (r ^ 4, s ^ 4) := by
  obtain ⟨h00, h01, h02, h10⟩ := no_opposite_fourth_powers S hS r s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h00
  · exact h01
  · exact h02
  · exact h10

/-- Indexed `Fin 3` antipodal formulation: for every non-center coordinate `(i, j) ≠ (1, 1)` in a
`3 × 3` magic square of squares `S`, the entry `S.entry i j` and its central reflection
`S.entry (2 - i) (2 - j)` cannot both be fourth powers. -/
theorem no_antipodal_entry_fourth_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (i j : Fin 3) (hij : (i, j) ≠ (1, 1)) (r s : ℤ) :
    (S.entry i j, S.entry ⟨2 - i.1, by omega⟩ ⟨2 - j.1, by omega⟩) ≠ (r ^ 4, s ^ 4) := by
  have hfwd := no_opposite_fourth_powers S hS r s
  have hrev := no_opposite_fourth_powers S hS s r
  fin_cases i <;> fin_cases j
  · exact hfwd.1
  · exact hfwd.2.1
  · exact hfwd.2.2.1
  · exact hfwd.2.2.2
  · exact absurd rfl hij
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hrev.2.2.2 (Prod.ext h2 h1)
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hrev.2.2.1 (Prod.ext h2 h1)
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hrev.2.1 (Prod.ext h2 h1)
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hrev.1 (Prod.ext h2 h1)

/-- Generalization to `(4 * k)`-th powers (`k : ℕ`): since `r ^ (4 * k) = (r ^ k) ^ 4`,
no antipodal entry pair in `S` can equal `(r ^ (4 * k), s ^ (4 * k))`. -/
theorem no_opposite_four_mul_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (k : ℕ) (r s : ℤ) :
    (S.a00, S.a22) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a01, S.a21) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a02, S.a20) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a10, S.a12) ≠ (r ^ (4 * k), s ^ (4 * k)) := by
  have hrk : r ^ (4 * k) = (r ^ k) ^ 4 := by
    rw [mul_comm, pow_mul]
  have hsk : s ^ (4 * k) = (s ^ k) ^ 4 := by
    rw [mul_comm, pow_mul]
  rw [hrk, hsk]
  exact no_opposite_fourth_powers S hS (r ^ k) (s ^ k)

end MagicSquared.Descent.NoOppositeFourthPowers

export MagicSquared.Descent.NoOppositeFourthPowers (no_opposite_fourth_powers)
