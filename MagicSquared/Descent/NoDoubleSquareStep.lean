import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# No Step of a 3×3 Magic Square of Squares Is Twice a Square

In any `3×3` magic square of distinct positive squares `S = lucasSquare C u v`, each of the
four lines through the center `C = c²` is a non-degenerate 3-term arithmetic progression of
positive squares `C - s, C, C + s` (`s ∈ {u, v, u + v, u - v}`). Passing to Pythagorean legs
`p = (z - x)/2 > 0`, `q = (z + x)/2 > 0` with `p² + q² = c²` and `|s| = 2 p q`, if `|s| = 2 w²`
then `p q = w²`. Dividing out `g = gcd(p, q)` yields coprime positive legs `p', q'` with
`p' q' = w'²` and `p'² + q'² = c'²`, forcing `p' = a²` and `q' = b²` (`a, b > 0`), hence
`a⁴ + b⁴ = c'²`, contradicting Fermat's right-triangle / fourth-power theorem (`not_fermat_42`).
-/

namespace MagicSquared.Descent.NoDoubleSquareStep

/-- In any Pythagorean triple `p² + q² = c²` with positive legs `0 < p` and `0 < q`,
the leg product `p * q` is never a perfect square. -/
theorem no_pythagorean_prod_eq_sq (p q c w : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hpyth : p ^ 2 + q ^ 2 = c ^ 2) :
    p * q ≠ w ^ 2 := by
  intro hprod
  have hg0 : 0 < Nat.gcd p q := by
    rcases Nat.eq_zero_or_pos (Nat.gcd p q) with h0 | hpos
    · have hp0 : p = 0 := Nat.eq_zero_of_gcd_eq_zero_left h0
      omega
    · exact hpos
  obtain ⟨g, p', q', hg, hco, rfl, rfl⟩ := Nat.exists_coprime' hg0
  have hp' : 0 < p' := by
    rcases Nat.eq_zero_or_pos p' with rfl | hpos
    · simp at hp
    · exact hpos
  have hq' : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with rfl | hpos
    · simp at hq
    · exact hpos
  have hgc : g ∣ c := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hpyth]
    exact ⟨p' ^ 2 + q' ^ 2, by ring⟩
  obtain ⟨c', rfl⟩ := hgc
  have hgw : g ∣ w := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hprod]
    exact ⟨p' * q', by ring⟩
  obtain ⟨w', rfl⟩ := hgw
  have hg2 : 0 < g ^ 2 := Nat.pow_pos hg
  have hpyth' : p' ^ 2 + q' ^ 2 = c' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hg2
    calc
      g ^ 2 * (p' ^ 2 + q' ^ 2) = (p' * g) ^ 2 + (q' * g) ^ 2 := by ring
      _ = (g * c') ^ 2 := hpyth
      _ = g ^ 2 * c' ^ 2 := by ring
  have hprod' : p' * q' = w' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hg2
    calc
      g ^ 2 * (p' * q') = (p' * g) * (q' * g) := by ring
      _ = (g * w') ^ 2 := hprod
      _ = g ^ 2 * w' ^ 2 := by ring
  have hu1 : IsUnit (GCDMonoid.gcd p' q') := by
    rw [gcd_eq_nat_gcd, hco.gcd_eq_one]
    exact isUnit_one
  have hu2 : IsUnit (GCDMonoid.gcd q' p') := by
    rw [gcd_eq_nat_gcd, hco.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hu1 hprod'
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hu2 (by rw [mul_comm, hprod'])
  subst ha
  subst hb
  have ha0 : (a : ℤ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simp at hp'
    · omega
  have hb0 : (b : ℤ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp at hq'
    · omega
  have hf : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c' : ℤ) ^ 2 := by
    have hcast : (((a ^ 2) ^ 2 + (b ^ 2) ^ 2 : ℕ) : ℤ) = ((c' ^ 2 : ℕ) : ℤ) :=
      congrArg Nat.cast hpyth'
    push_cast at hcast
    calc
      (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = ((a : ℤ) ^ 2) ^ 2 + ((b : ℤ) ^ 2) ^ 2 := by ring
      _ = (c' : ℤ) ^ 2 := hcast
  exact not_fermat_42 ha0 hb0 hf

/-- In any Pythagorean triple `p² + q² = c²` with positive legs `0 < p` and `0 < q`,
the common difference `2 * p * q` of the associated 3-AP of squares is never twice a square. -/
theorem no_pythagorean_step_eq_double_sq (p q c w : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hpyth : p ^ 2 + q ^ 2 = c ^ 2) :
    2 * p * q ≠ 2 * w ^ 2 := by
  intro h
  apply no_pythagorean_prod_eq_sq p q c w hp hq hpyth
  rw [mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

/-- In any non-degenerate 3-term arithmetic progression of positive squares `C - s, C, C + s`
(`s ≠ 0`), the step magnitude `s.natAbs` is never twice a square `2 * w²`. -/
theorem no_three_ap_pos_squares_double_square_step (C s : ℤ)
    (hs : s ≠ 0) (hC : IsPosSquare C) (hm : IsPosSquare (C - s)) (hp : IsPosSquare (C + s))
    (w : ℕ) :
    s.natAbs ≠ 2 * w ^ 2 := by
  obtain ⟨hC0, r, hr⟩ := hC
  have hc_sq : ((r.natAbs : ℕ) : ℤ) ^ 2 = C := by
    rw [hr]
    exact Int.natAbs_sq r
  set c : ℕ := r.natAbs
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · rw [hc0] at hc_sq
      norm_num at hc_sq
      linarith
    · exact hc_pos
  have hsum : (C - s) + (C + s) = 2 * (c : ℤ) ^ 2 := by
    linarith [hc_sq]
  have hne : C - s ≠ C + s := by omega
  obtain ⟨p, q, hp0, hpq, hpyth, hstep⟩ :=
    pythagorean_of_pair c hc (C - s) (C + s) hsum hm hp hne
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hsub : (C - s) - (c : ℤ) ^ 2 = -s := by linarith [hc_sq]
  have habs : |-s| = (s.natAbs : ℤ) := by
    rcases abs_cases (-s) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  rw [hsub, habs] at hstep
  have hstep_nat : 2 * p * q = s.natAbs := by
    exact_mod_cast hstep
  rw [← hstep_nat]
  exact no_pythagorean_step_eq_double_sq p q c w hp0 hq0 hpyth

/-- Direct Lucas-square form of `no_step_is_double_square`: in any magic square of squares
`lucasSquare C u v`, every step magnitude in `[u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]`
avoids `2 * w²`. -/
theorem no_lucas_step_is_double_square (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v))
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ 2 * w ^ 2 := by
  obtain ⟨_, hdist, hpos⟩ := hS
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hdist
  have hC : IsPosSquare C := hpos C (by simp [Square3x3.toList, lucasSquare])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact no_three_ap_pos_squares_double_square_step C u hu0 hC
      (hpos (C - u) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + u) (by simp [Square3x3.toList, lucasSquare])) w
  · exact no_three_ap_pos_squares_double_square_step C v hv0 hC
      (hpos (C - v) (by simp [Square3x3.toList, lucasSquare]))
      (hpos (C + v) (by simp [Square3x3.toList, lucasSquare])) w
  · have hm : C - (u + v) = (lucasSquare C u v).a21 := by dsimp [lucasSquare]; ring
    have hp : C + (u + v) = (lucasSquare C u v).a01 := by dsimp [lucasSquare]; ring
    exact no_three_ap_pos_squares_double_square_step C (u + v) huv0 hC
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList])) w
  · have hm : C - (u - v) = (lucasSquare C u v).a12 := by dsimp [lucasSquare]; ring
    have hp : C + (u - v) = (lucasSquare C u v).a10 := by dsimp [lucasSquare]; ring
    exact no_three_ap_pos_squares_double_square_step C (u - v) hsub0 hC
      (by rw [hm]; exact hpos _ (by simp [Square3x3.toList]))
      (by rw [hp]; exact hpos _ (by simp [Square3x3.toList])) w

/-- **No Double-Square Step Theorem.**
In any `3×3` magic square of distinct positive squares `S = lucasSquare C u v`,
none of the four step magnitudes `u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs`
can equal `2 * w²` for any `w : ℕ`. -/
theorem no_step_is_double_square (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ 2 * w ^ 2 := by
  rw [hL] at hS
  exact no_lucas_step_is_double_square C u v hS d hd w

/-- Signed integer formulation: in any `3×3` magic square of squares `S = lucasSquare C u v`,
none of `u, v, u + v, u - v` can equal `± 2 * w²` for any `w : ℤ`. -/
theorem no_int_step_is_signed_double_square (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (s : ℤ) (hs : s ∈ [u, v, u + v, u - v]) (w : ℤ) :
    s ≠ 2 * w ^ 2 ∧ s ≠ -(2 * w ^ 2) := by
  have hmem : s.natAbs ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  have hne := no_step_is_double_square S C u v hS hL s.natAbs hmem w.natAbs
  constructor
  · intro h
    apply hne
    rw [h, Int.natAbs_mul, Int.natAbs_pow]
    rfl
  · intro h
    apply hne
    rw [h, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow]
    rfl

end MagicSquared.Descent.NoDoubleSquareStep
