import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Core.CenterParityAndSign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Pythagorean Leg-Gap Bounds, Perimeter Root Dictionary, and Leg Parity

For a normalized `3×3` positive root grid `R : RootSquare3x3` (`R.AllPos`,
`IsMagicSquareOfSquares R.toSquare`, `R.toSquare = lucasSquare C u v` with `0 < v < u`), the four
lines through the center `c = R.r11` (`C = c ^ 2`) have steps `u`, `v`, `u + v`, `u - v` and
correspond to four Pythagorean leg pairs `(pᵢ, qᵢ)` (`0 < pᵢ < qᵢ`, `pᵢ ^ 2 + qᵢ ^ 2 = c ^ 2`):

1. **Direct link to the 8 perimeter roots**: `qᵢ - pᵢ` is the smaller antipodal root and `qᵢ + pᵢ`
   is the larger antipodal root (`(q₁ - p₁, q₁ + p₁) = (r00, r22)`, `(q₂ - p₂, q₂ + p₂) = (r02, r20)`,
   `(q₃ - p₃, q₃ + p₃) = (r21, r01)`, `(q₄ - p₄, q₄ + p₄) = (r12, r10)`).
2. **Opposite parity and `12 ∣ pᵢ * qᵢ` on primitives**: When `R.IsPrimitive`, `(pᵢ + qᵢ) % 2 = 1`,
   `pᵢ % 2 ≠ qᵢ % 2`, `4 ∣ 2 * pᵢ * qᵢ`, `24 ∣ 2 * pᵢ * qᵢ`, and `12 ∣ pᵢ * qᵢ` (`twenty_four_dvd_steps`).
3. **Strict ordering of leg-differences**: When `2 * p₃ * q₃ = u + v` is the largest step,
   `q₃ - p₃ < q₁ - p₁ < q₂ - p₂` and `q₃ - p₃ < q₄ - p₄` (in fact `q₃ - p₃ < q₁ - p₁ < q₄ - p₄`).
-/

namespace MagicSquared.Descent.PythagoreanLegGapBounds

open MagicSquared.Core.CenterParityAndSign

/-! ### Section 1: Antipodal Root Pairs, Leg Sums/Differences, and Step Monotonicity -/

private theorem nat_eq_of_sq_eq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.pow_lt_pow_left hab two_ne_zero).ne
  · exact hab
  · exact absurd h (Nat.pow_lt_pow_left hab two_ne_zero).ne'

private theorem nat_eq_of_int_sq_eq {a b : ℕ} (h : (a : ℤ) ^ 2 = (b : ℤ) ^ 2) : a = b :=
  nat_eq_of_sq_eq (by exact_mod_cast h)

private theorem nat_lt_of_int_sq_lt {a b : ℕ} (h : (a : ℤ) ^ 2 < (b : ℤ) ^ 2) : a < b := by
  by_contra hge
  have hle : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast Nat.le_of_not_lt hge
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := by positivity
  nlinarith

/-- Any Pythagorean leg pair `(p, q)` (`0 < p < q`, `p ^ 2 + q ^ 2 = c ^ 2`) with step
`2 * p * q = d` matches the smaller antipodal root `x` (`x ^ 2 = c ^ 2 - d`) as `q - p = x` and
the larger antipodal root `z` (`z ^ 2 = c ^ 2 + d`) as `q + p = z`. -/
theorem antipodal_roots_of_pythagorean_step {p q c : ℕ} (x z : ℕ) {d : ℤ}
    (hp : 0 < p) (hpq : p < q) (hpy : p ^ 2 + q ^ 2 = c ^ 2)
    (hx : (x : ℤ) ^ 2 = (c : ℤ) ^ 2 - d) (hz : (z : ℤ) ^ 2 = (c : ℤ) ^ 2 + d)
    (hd : 2 * (p : ℤ) * (q : ℤ) = d) :
    q - p = x ∧ q + p = z ∧ x < c ∧ c < z ∧ p = (z - x) / 2 ∧ q = (z + x) / 2 := by
  have hpyZ : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpy
  have hsub_cast : ((q - p : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) := by omega
  have hdiff_sq : ((q - p : ℕ) : ℤ) ^ 2 = (x : ℤ) ^ 2 := by
    rw [hsub_cast]
    linarith [show ((q : ℤ) - (p : ℤ)) ^ 2 = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 - 2 * (p : ℤ) * (q : ℤ) by ring]
  have hsum_sq : ((q + p : ℕ) : ℤ) ^ 2 = (z : ℤ) ^ 2 := by
    push_cast
    linarith [show ((q : ℤ) + (p : ℤ)) ^ 2 = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 2 * (p : ℤ) * (q : ℤ) by ring]
  have hqp_x : q - p = x := nat_eq_of_int_sq_eq hdiff_sq
  have hqp_z : q + p = z := nat_eq_of_int_sq_eq hsum_sq
  have hd_pos : 0 < d := by rw [← hd]; have : 0 < q := lt_trans hp hpq; positivity
  exact ⟨hqp_x, hqp_z, nat_lt_of_int_sq_lt (by linarith only [hx, hd_pos]),
    nat_lt_of_int_sq_lt (by linarith only [hz, hd_pos]), by omega, by omega⟩

/-- Conversely, any positive antipodal root pair `(x, z)` centered at `c` with positive step `d`
(`x ^ 2 = c ^ 2 - d`, `z ^ 2 = c ^ 2 + d`) yields `p = (z - x) / 2`, `q = (z + x) / 2` with
`q - p = x`, `q + p = z`, `p ^ 2 + q ^ 2 = c ^ 2`, and `2 * p * q = d`. -/
theorem exists_pythagorean_legs_of_antipodal_roots {x c z : ℕ} {d : ℤ}
    (hx0 : 0 < x) (hc0 : 0 < c) (hd0 : 0 < d)
    (hx : (x : ℤ) ^ 2 = (c : ℤ) ^ 2 - d) (hz : (z : ℤ) ^ 2 = (c : ℤ) ^ 2 + d) :
    2 ∣ (z - x) ∧ 2 ∣ (z + x) ∧ 0 < (z - x) / 2 ∧ (z - x) / 2 < (z + x) / 2 ∧
    ((z - x) / 2) ^ 2 + ((z + x) / 2) ^ 2 = c ^ 2 ∧
    2 * (((z - x) / 2 : ℕ) : ℤ) * (((z + x) / 2 : ℕ) : ℤ) = d ∧
    (z + x) / 2 - (z - x) / 2 = x ∧ (z + x) / 2 + (z - x) / 2 = z := by
  have hxz : x < z := nat_lt_of_int_sq_lt (by linarith only [hx, hz, hd0])
  have hsum : x ^ 2 + z ^ 2 = 2 * c ^ 2 :=
    by exact_mod_cast (by linarith only [hx, hz] : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2)
  obtain ⟨h2sub, h2add, hp0, hpq, hpy, _, _⟩ :=
    pythagorean_legs_of_three_ap_squares x c z hx0 hxz hc0 hsum
  set p : ℕ := (z - x) / 2; set q : ℕ := (z + x) / 2
  have h2p : 2 * p = z - x := Nat.mul_div_cancel' h2sub
  have h2q : 2 * q = z + x := Nat.mul_div_cancel' h2add
  have hdiff : q - p = x := by omega
  have hadd : q + p = z := by omega
  have hstep : 2 * (p : ℤ) * (q : ℤ) = d := by
    have hpyZ : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpy
    have haddZ : (q : ℤ) + (p : ℤ) = (z : ℤ) := by exact_mod_cast hadd
    have hid : ((q : ℤ) + (p : ℤ)) ^ 2 = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 2 * (p : ℤ) * (q : ℤ) := by ring
    rw [haddZ] at hid
    linarith only [hid, hpyZ, hz]
  exact ⟨h2sub, h2add, hp0, hpq, hpy, hstep, hdiff, hadd⟩

/-- **Step-to-gap monotonicity**: For two ordered Pythagorean pairs `(p₁, q₁)` and `(p₂, q₂)` with
common hypotenuse `c`, `2 * p₁ * q₁ < 2 * p₂ * q₂` implies `q₂ - p₂ < q₁ - p₁`,
`q₁ + p₁ < q₂ + p₂`, `p₁ < p₂`, and `q₂ < q₁`. -/
theorem pythagorean_step_lt_monotone {p₁ q₁ p₂ q₂ c : ℕ}
    (_hp₁ : 0 < p₁) (hpq₁ : p₁ < q₁) (_hp₂ : 0 < p₂) (hpq₂ : p₂ < q₂)
    (h₁ : p₁ ^ 2 + q₁ ^ 2 = c ^ 2) (h₂ : p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (hlt : 2 * p₁ * q₁ < 2 * p₂ * q₂) :
    q₂ - p₂ < q₁ - p₁ ∧ q₁ + p₁ < q₂ + p₂ ∧ p₁ < p₂ ∧ q₂ < q₁ := by
  have h₁Z : (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h₁
  have h₂Z : (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h₂
  have hltZ : 2 * (p₁ : ℤ) * (q₁ : ℤ) < 2 * (p₂ : ℤ) * (q₂ : ℤ) := by exact_mod_cast hlt
  have hsub₁ : ((q₁ - p₁ : ℕ) : ℤ) = (q₁ : ℤ) - (p₁ : ℤ) := by omega
  have hsub₂ : ((q₂ - p₂ : ℕ) : ℤ) = (q₂ : ℤ) - (p₂ : ℤ) := by omega
  have hgap : q₂ - p₂ < q₁ - p₁ := by
    apply nat_lt_of_int_sq_lt; rw [hsub₁, hsub₂]
    have i1 : ((q₁ : ℤ) - (p₁ : ℤ)) ^ 2 = (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 - 2 * (p₁ : ℤ) * (q₁ : ℤ) := by ring
    have i2 : ((q₂ : ℤ) - (p₂ : ℤ)) ^ 2 = (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 - 2 * (p₂ : ℤ) * (q₂ : ℤ) := by ring
    linarith only [i1, i2, h₁Z, h₂Z, hltZ]
  have hsum : q₁ + p₁ < q₂ + p₂ := by
    apply nat_lt_of_int_sq_lt; push_cast
    have i1 : ((q₁ : ℤ) + (p₁ : ℤ)) ^ 2 = (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 + 2 * (p₁ : ℤ) * (q₁ : ℤ) := by ring
    have i2 : ((q₂ : ℤ) + (p₂ : ℤ)) ^ 2 = (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 + 2 * (p₂ : ℤ) * (q₂ : ℤ) := by ring
    linarith only [i1, i2, h₁Z, h₂Z, hltZ]
  have hp_lt : p₁ < p₂ := by omega
  have hq_lt : q₂ < q₁ := by
    have hp_sq : p₁ ^ 2 < p₂ ^ 2 := Nat.pow_lt_pow_left hp_lt two_ne_zero
    exact nat_lt_of_int_sq_lt (by exact_mod_cast (by omega : q₂ ^ 2 < q₁ ^ 2))
  exact ⟨hgap, hsum, hp_lt, hq_lt⟩

/-! ### Section 2: Linking the 4 Leg Pairs to the 8 Perimeter Roots of Normalized `R` -/

/-- Canonical smaller and larger Pythagorean legs for the 4 lines of a normalized `RootSquare3x3`:
1 = main diagonal (`u`), 2 = anti-diagonal (`v`), 3 = middle column (`u + v`), 4 = middle row (`u - v`). -/
def legP1 (R : RootSquare3x3) : ℕ := (R.r22 - R.r00) / 2
def legQ1 (R : RootSquare3x3) : ℕ := (R.r22 + R.r00) / 2
def legP2 (R : RootSquare3x3) : ℕ := (R.r20 - R.r02) / 2
def legQ2 (R : RootSquare3x3) : ℕ := (R.r20 + R.r02) / 2
def legP3 (R : RootSquare3x3) : ℕ := (R.r01 - R.r21) / 2
def legQ3 (R : RootSquare3x3) : ℕ := (R.r01 + R.r21) / 2
def legP4 (R : RootSquare3x3) : ℕ := (R.r10 - R.r12) / 2
def legQ4 (R : RootSquare3x3) : ℕ := (R.r10 + R.r12) / 2

private theorem lucas_root_sq_eqs (R : RootSquare3x3) (C u v : ℤ)
    (hluc : R.toSquare = lucasSquare C u v) :
    (R.r00 : ℤ) ^ 2 = C - u ∧ (R.r01 : ℤ) ^ 2 = C + u + v ∧ (R.r02 : ℤ) ^ 2 = C - v ∧
    (R.r10 : ℤ) ^ 2 = C + u - v ∧ (R.r11 : ℤ) ^ 2 = C ∧ (R.r12 : ℤ) ^ 2 = C - u + v ∧
    (R.r20 : ℤ) ^ 2 = C + v ∧ (R.r21 : ℤ) ^ 2 = C - u - v ∧ (R.r22 : ℤ) ^ 2 = C + u :=
  ⟨by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a00 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a01 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a02 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a10 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a11 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a12 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a20 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a21 hluc,
   by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a22 hluc⟩

private theorem area_relations_of_lucas_steps {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ} {u v : ℤ}
    (hvu : v < u)
    (hs1 : 2 * (p₁ : ℤ) * (q₁ : ℤ) = u) (hs2 : 2 * (p₂ : ℤ) * (q₂ : ℤ) = v)
    (hs3 : 2 * (p₃ : ℤ) * (q₃ : ℤ) = u + v) (hs4 : 2 * (p₄ : ℤ) * (q₄ : ℤ) = u - v) :
    p₂ * q₂ < p₁ * q₁ ∧ p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧ p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
  have e1 : 2 * ((p₁ * q₁ : ℕ) : ℤ) = u := by push_cast; rw [← mul_assoc]; exact hs1
  have e2 : 2 * ((p₂ * q₂ : ℕ) : ℤ) = v := by push_cast; rw [← mul_assoc]; exact hs2
  have e3 : 2 * ((p₃ * q₃ : ℕ) : ℤ) = u + v := by push_cast; rw [← mul_assoc]; exact hs3
  have e4 : 2 * ((p₄ * q₄ : ℕ) : ℤ) = u - v := by push_cast; rw [← mul_assoc]; exact hs4
  have hlt : p₂ * q₂ < p₁ * q₁ :=
    by exact_mod_cast (by linarith only [e1, e2, hvu] : ((p₂ * q₂ : ℕ) : ℤ) < ((p₁ * q₁ : ℕ) : ℤ))
  have hsum : p₃ * q₃ = p₁ * q₁ + p₂ * q₂ := by
    exact_mod_cast (by rw [Nat.cast_add]; linarith only [e1, e2, e3] :
      ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ))
  have hadd4 : p₄ * q₄ + p₂ * q₂ = p₁ * q₁ := by
    exact_mod_cast (by rw [Nat.cast_add]; linarith only [e1, e2, e4] :
      ((p₄ * q₄ + p₂ * q₂ : ℕ) : ℤ) = ((p₁ * q₁ : ℕ) : ℤ))
  exact ⟨hlt, hsum, Nat.eq_sub_of_add_eq hadd4⟩

/-- For any normalized `R : RootSquare3x3` (`R.AllPos`, `R.toSquare = lucasSquare C u v`,
`0 < v < u`), the four canonical leg pairs `(legP_i R, legQ_i R)` satisfy `0 < pᵢ < qᵢ`,
`pᵢ ^ 2 + qᵢ ^ 2 = R.r11 ^ 2`, have steps `u, v, u + v, u - v`, and recover all 8 perimeter roots
as `qᵢ - pᵢ` (smaller antipodal root) and `qᵢ + pᵢ` (larger antipodal root). -/
theorem normalized_canonical_legs_link_roots (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hluc : R.toSquare = lucasSquare C u v) (hv : 0 < v) (hvu : v < u) :
    (0 < legP1 R ∧ legP1 R < legQ1 R ∧ (legP1 R) ^ 2 + (legQ1 R) ^ 2 = R.r11 ^ 2) ∧
    (0 < legP2 R ∧ legP2 R < legQ2 R ∧ (legP2 R) ^ 2 + (legQ2 R) ^ 2 = R.r11 ^ 2) ∧
    (0 < legP3 R ∧ legP3 R < legQ3 R ∧ (legP3 R) ^ 2 + (legQ3 R) ^ 2 = R.r11 ^ 2) ∧
    (0 < legP4 R ∧ legP4 R < legQ4 R ∧ (legP4 R) ^ 2 + (legQ4 R) ^ 2 = R.r11 ^ 2) ∧
    2 * (legP1 R : ℤ) * (legQ1 R : ℤ) = u ∧ 2 * (legP2 R : ℤ) * (legQ2 R : ℤ) = v ∧
    2 * (legP3 R : ℤ) * (legQ3 R : ℤ) = u + v ∧ 2 * (legP4 R : ℤ) * (legQ4 R : ℤ) = u - v ∧
    (legQ1 R - legP1 R = R.r00 ∧ legQ1 R + legP1 R = R.r22) ∧
    (legQ2 R - legP2 R = R.r02 ∧ legQ2 R + legP2 R = R.r20) ∧
    (legQ3 R - legP3 R = R.r21 ∧ legQ3 R + legP3 R = R.r01) ∧
    (legQ4 R - legP4 R = R.r12 ∧ legQ4 R + legP4 R = R.r10) ∧
    legP2 R * legQ2 R < legP1 R * legQ1 R ∧
    legP3 R * legQ3 R = legP1 R * legQ1 R + legP2 R * legQ2 R ∧
    legP4 R * legQ4 R = legP1 R * legQ1 R - legP2 R * legQ2 R := by
  obtain ⟨h00, _, h02, _, hc, h12, _, h21, _⟩ := hpos
  obtain ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩ := lucas_root_sq_eqs R C u v hluc
  have hu : 0 < u := lt_trans hv hvu
  obtain ⟨_, _, hp1, hpq1, hpy1, hs1, hd1, ha1⟩ :=
    exists_pythagorean_legs_of_antipodal_roots h00 hc hu
      (by rw [e00, e11]) (by rw [e22, e11])
  obtain ⟨_, _, hp2, hpq2, hpy2, hs2, hd2, ha2⟩ :=
    exists_pythagorean_legs_of_antipodal_roots h02 hc hv
      (by rw [e02, e11]) (by rw [e20, e11])
  obtain ⟨_, _, hp3, hpq3, hpy3, hs3, hd3, ha3⟩ :=
    exists_pythagorean_legs_of_antipodal_roots h21 hc (add_pos hu hv)
      (by rw [e21, e11]; ring) (by rw [e01, e11]; ring)
  obtain ⟨_, _, hp4, hpq4, hpy4, hs4, hd4, ha4⟩ :=
    exists_pythagorean_legs_of_antipodal_roots h12 hc (sub_pos.mpr hvu)
      (by rw [e12, e11]; ring) (by rw [e10, e11]; ring)
  have hs1' : 2 * (legP1 R : ℤ) * (legQ1 R : ℤ) = u := hs1
  have hs2' : 2 * (legP2 R : ℤ) * (legQ2 R : ℤ) = v := hs2
  have hs3' : 2 * (legP3 R : ℤ) * (legQ3 R : ℤ) = u + v := hs3
  have hs4' : 2 * (legP4 R : ℤ) * (legQ4 R : ℤ) = u - v := hs4
  obtain ⟨hlt12, hsum3, hdiff4⟩ := area_relations_of_lucas_steps hvu hs1' hs2' hs3' hs4'
  exact ⟨⟨hp1, hpq1, hpy1⟩, ⟨hp2, hpq2, hpy2⟩, ⟨hp3, hpq3, hpy3⟩, ⟨hp4, hpq4, hpy4⟩,
    hs1', hs2', hs3', hs4', ⟨hd1, ha1⟩, ⟨hd2, ha2⟩, ⟨hd3, ha3⟩, ⟨hd4, ha4⟩,
    hlt12, hsum3, hdiff4⟩

/-- **Universal perimeter-root dictionary**: Given *any* four Pythagorean leg pairs `(pᵢ, qᵢ)`
(`0 < pᵢ < qᵢ`, `pᵢ ^ 2 + qᵢ ^ 2 = R.r11 ^ 2`) with steps `u`, `v`, `u + v`, `u - v` of a
normalized `R : RootSquare3x3`, `qᵢ - pᵢ` is the smaller antipodal root and `qᵢ + pᵢ` is the
larger antipodal root for all four lines through the center. -/
theorem normalized_pythagorean_legs_eq_perimeter_roots (R : RootSquare3x3) (C u v : ℤ)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ} (hluc : R.toSquare = lucasSquare C u v)
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2)
    (hs1 : 2 * (p₁ : ℤ) * (q₁ : ℤ) = u) (hs2 : 2 * (p₂ : ℤ) * (q₂ : ℤ) = v)
    (hs3 : 2 * (p₃ : ℤ) * (q₃ : ℤ) = u + v) (hs4 : 2 * (p₄ : ℤ) * (q₄ : ℤ) = u - v) :
    (q₁ - p₁ = R.r00 ∧ q₁ + p₁ = R.r22 ∧ R.r00 < R.r11 ∧ R.r11 < R.r22) ∧
    (q₂ - p₂ = R.r02 ∧ q₂ + p₂ = R.r20 ∧ R.r02 < R.r11 ∧ R.r11 < R.r20) ∧
    (q₃ - p₃ = R.r21 ∧ q₃ + p₃ = R.r01 ∧ R.r21 < R.r11 ∧ R.r11 < R.r01) ∧
    (q₄ - p₄ = R.r12 ∧ q₄ + p₄ = R.r10 ∧ R.r12 < R.r11 ∧ R.r11 < R.r10) ∧
    (p₁ = legP1 R ∧ q₁ = legQ1 R) ∧ (p₂ = legP2 R ∧ q₂ = legQ2 R) ∧
    (p₃ = legP3 R ∧ q₃ = legQ3 R) ∧ (p₄ = legP4 R ∧ q₄ = legQ4 R) := by
  obtain ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩ := lucas_root_sq_eqs R C u v hluc
  obtain ⟨d1, a1, l1, g1, ep1, eq1⟩ :=
    antipodal_roots_of_pythagorean_step R.r00 R.r22 h1.1 h1.2.1 h1.2.2
      (by rw [e00, e11]) (by rw [e22, e11]) hs1
  obtain ⟨d2, a2, l2, g2, ep2, eq2⟩ :=
    antipodal_roots_of_pythagorean_step R.r02 R.r20 h2.1 h2.2.1 h2.2.2
      (by rw [e02, e11]) (by rw [e20, e11]) hs2
  obtain ⟨d3, a3, l3, g3, ep3, eq3⟩ :=
    antipodal_roots_of_pythagorean_step R.r21 R.r01 h3.1 h3.2.1 h3.2.2
      (by rw [e21, e11]; ring) (by rw [e01, e11]; ring) hs3
  obtain ⟨d4, a4, l4, g4, ep4, eq4⟩ :=
    antipodal_roots_of_pythagorean_step R.r12 R.r10 h4.1 h4.2.1 h4.2.2
      (by rw [e12, e11]; ring) (by rw [e10, e11]; ring) hs4
  exact ⟨⟨d1, a1, l1, g1⟩, ⟨d2, a2, l2, g2⟩, ⟨d3, a3, l3, g3⟩, ⟨d4, a4, l4, g4⟩,
    ⟨ep1, eq1⟩, ⟨ep2, eq2⟩, ⟨ep3, eq3⟩, ⟨ep4, eq4⟩⟩

/-! ### Section 3: Opposite Parity of Legs and `12 ∣ pᵢ * qᵢ` on Primitives -/

/-- Whenever `p ^ 2 + q ^ 2 = c ^ 2` with odd hypotenuse `c % 2 = 1`, `p` and `q` have opposite
parity: `(p + q) % 2 = 1`, `p % 2 ≠ q % 2`, `2 ∣ p * q`, and `4 ∣ 2 * p * q`. -/
theorem pythagorean_legs_opposite_parity_of_odd_hyp {p q c : ℕ}
    (hpy : p ^ 2 + q ^ 2 = c ^ 2) (hc : c % 2 = 1) :
    ((p % 2 = 0 ∧ q % 2 = 1) ∨ (p % 2 = 1 ∧ q % 2 = 0)) ∧
    (p + q) % 2 = 1 ∧ p % 2 ≠ q % 2 ∧ 2 ∣ p * q ∧ 4 ∣ 2 * p * q := by
  have hp_eq : p = 2 * (p / 2) + p % 2 := (Nat.div_add_mod p 2).symm
  have hq_eq : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  have hc_eq : c = 2 * (c / 2) + 1 := by have hd := (Nat.div_add_mod c 2).symm; omega
  set kp := p / 2; set kq := q / 2; set kc := c / 2
  have hopp : (p % 2 = 0 ∧ q % 2 = 1) ∨ (p % 2 = 1 ∧ q % 2 = 0) := by
    rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hp0 | hp1 <;>
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq0 | hq1
    · exfalso; have hp' : p = 2 * kp := by omega
      have hq' : q = 2 * kq := by omega
      have hmod : 4 * (kp ^ 2 + kq ^ 2) = 4 * (kc ^ 2 + kc) + 1 := by rw [hp', hq', hc_eq] at hpy; linarith
      omega
    · exact Or.inl ⟨hp0, hq1⟩
    · exact Or.inr ⟨hp1, hq0⟩
    · exfalso; have hp' : p = 2 * kp + 1 := by omega
      have hq' : q = 2 * kq + 1 := by omega
      have hmod : 4 * (kp ^ 2 + kp + kq ^ 2 + kq) + 2 = 4 * (kc ^ 2 + kc) + 1 := by
        rw [hp', hq', hc_eq] at hpy; linarith
      omega
  have hsum : (p + q) % 2 = 1 := by rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hne : p % 2 ≠ q % 2 := by rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have h2pq : 2 ∣ p * q := by
    rcases hopp with ⟨hp0, _⟩ | ⟨_, hq0⟩
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hp0) q
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hq0) p
  rcases h2pq with ⟨k, hk⟩
  exact ⟨hopp, hsum, hne, ⟨k, hk⟩, ⟨k, by rw [mul_assoc, hk]; ring⟩⟩

private theorem twelve_dvd_of_twenty_four_dvd_step {p q : ℕ} {d : ℤ}
    (hd24 : (24 : ℤ) ∣ d) (hs : 2 * (p : ℤ) * (q : ℤ) = |d|) :
    12 ∣ p * q ∧ 24 ∣ 2 * p * q ∧ 4 ∣ 2 * p * q := by
  rcases hd24 with ⟨k, rfl⟩
  have hmul : 2 * ((p * q : ℕ) : ℤ) = 2 * (p : ℤ) * (q : ℤ) := by push_cast; ring
  have h12Z : (12 : ℤ) ∣ ((p * q : ℕ) : ℤ) := by
    rcases abs_cases (24 * k) with ⟨hab, _⟩ | ⟨hab, _⟩
    · exact ⟨k, by linarith only [hmul, hs, hab]⟩
    · exact ⟨-k, by linarith only [hmul, hs, hab]⟩
  obtain ⟨m, hm⟩ := Int.ofNat_dvd.mp h12Z
  exact ⟨⟨m, hm⟩, ⟨m, by rw [mul_assoc, hm]; ring⟩, ⟨6 * m, by rw [mul_assoc, hm]; ring⟩⟩

/-- On any primitive `R : RootSquare3x3`, every Pythagorean leg pair `(pᵢ, qᵢ)` attached to one of
the four steps `u, v, u + v, u - v` has opposite parity (`(pᵢ + qᵢ) % 2 = 1`, `pᵢ % 2 ≠ qᵢ % 2`)
and satisfies `4 ∣ 2 * pᵢ * qᵢ`, `24 ∣ 2 * pᵢ * qᵢ`, and `12 ∣ pᵢ * qᵢ` by `twenty_four_dvd_steps`. -/
theorem primitive_normalized_legs_parity_and_twelve_dvd (R : RootSquare3x3) (C u v : ℤ)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v)
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2)
    (hs1 : 2 * (p₁ : ℤ) * (q₁ : ℤ) = u) (hs2 : 2 * (p₂ : ℤ) * (q₂ : ℤ) = v)
    (hs3 : 2 * (p₃ : ℤ) * (q₃ : ℤ) = u + v) (hs4 : 2 * (p₄ : ℤ) * (q₄ : ℤ) = u - v) :
    ((p₁ + q₁) % 2 = 1 ∧ (p₂ + q₂) % 2 = 1 ∧ (p₃ + q₃) % 2 = 1 ∧ (p₄ + q₄) % 2 = 1) ∧
    (p₁ % 2 ≠ q₁ % 2 ∧ p₂ % 2 ≠ q₂ % 2 ∧ p₃ % 2 ≠ q₃ % 2 ∧ p₄ % 2 ≠ q₄ % 2) ∧
    ((q₁ - p₁) % 2 = 1 ∧ (q₂ - p₂) % 2 = 1 ∧ (q₃ - p₃) % 2 = 1 ∧ (q₄ - p₄) % 2 = 1) ∧
    (4 ∣ 2 * p₁ * q₁ ∧ 4 ∣ 2 * p₂ * q₂ ∧ 4 ∣ 2 * p₃ * q₃ ∧ 4 ∣ 2 * p₄ * q₄) ∧
    (24 ∣ 2 * p₁ * q₁ ∧ 24 ∣ 2 * p₂ * q₂ ∧ 24 ∣ 2 * p₃ * q₃ ∧ 24 ∣ 2 * p₄ * q₄) ∧
    (12 ∣ p₁ * q₁ ∧ 12 ∣ p₂ * q₂ ∧ 12 ∣ p₃ * q₃ ∧ 12 ∣ p₄ * q₄) := by
  have hc_odd : R.r11 % 2 = 1 := primitive_center_mod_two R hpos hprim hmag
  obtain ⟨_, par1, ne1, _, _⟩ := pythagorean_legs_opposite_parity_of_odd_hyp h1.2.2 hc_odd
  obtain ⟨_, par2, ne2, _, _⟩ := pythagorean_legs_opposite_parity_of_odd_hyp h2.2.2 hc_odd
  obtain ⟨_, par3, ne3, _, _⟩ := pythagorean_legs_opposite_parity_of_odd_hyp h3.2.2 hc_odd
  obtain ⟨_, par4, ne4, _, _⟩ := pythagorean_legs_opposite_parity_of_odd_hyp h4.2.2 hc_odd
  obtain ⟨du, dv, duv, dsub⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  have pos_abs : ∀ {p q : ℕ} {d : ℤ}, 2 * (p : ℤ) * (q : ℤ) = d → 2 * (p : ℤ) * (q : ℤ) = |d| :=
    fun hd => by rw [abs_of_nonneg (by rw [← hd]; positivity), hd]
  obtain ⟨t12_1, t24_1, t4_1⟩ := twelve_dvd_of_twenty_four_dvd_step du (pos_abs hs1)
  obtain ⟨t12_2, t24_2, t4_2⟩ := twelve_dvd_of_twenty_four_dvd_step dv (pos_abs hs2)
  obtain ⟨t12_3, t24_3, t4_3⟩ := twelve_dvd_of_twenty_four_dvd_step duv (pos_abs hs3)
  obtain ⟨t12_4, t24_4, t4_4⟩ := twelve_dvd_of_twenty_four_dvd_step dsub (pos_abs hs4)
  have hpq1 := h1.2.1; have hpq2 := h2.2.1; have hpq3 := h3.2.1; have hpq4 := h4.2.1
  exact ⟨⟨par1, par2, par3, par4⟩, ⟨ne1, ne2, ne3, ne4⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨t4_1, t4_2, t4_3, t4_4⟩, ⟨t24_1, t24_2, t24_3, t24_4⟩, ⟨t12_1, t12_2, t12_3, t12_4⟩⟩

/-! ### Section 4: Strict Ordering of the 4 Leg-Differences and Leg-Sums -/

/-- **Strict ordering of the 4 leg-differences**: For any four Pythagorean pairs `(pᵢ, qᵢ)` with
common hypotenuse `c` satisfying `p₂ * q₂ < p₁ * q₁`, `p₃ * q₃ = p₁ * q₁ + p₂ * q₂` (largest step),
and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂`, we have
`q₃ - p₃ < q₁ - p₁ < q₂ - p₂`, `q₃ - p₃ < q₄ - p₄`, and `q₁ - p₁ < q₄ - p₄`. -/
theorem leg_gap_strict_ordering_of_steps {c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2)
    (hlt12 : p₂ * q₂ < p₁ * q₁) (hsum3 : p₃ * q₃ = p₁ * q₁ + p₂ * q₂)
    (hdiff4 : p₄ * q₄ = p₁ * q₁ - p₂ * q₂) :
    q₃ - p₃ < q₁ - p₁ ∧ q₁ - p₁ < q₂ - p₂ ∧ q₃ - p₃ < q₄ - p₄ ∧ q₁ - p₁ < q₄ - p₄ ∧
    q₂ + p₂ < q₁ + p₁ ∧ q₄ + p₄ < q₁ + p₁ ∧ q₁ + p₁ < q₃ + p₃ ∧
    p₂ < p₁ ∧ p₄ < p₁ ∧ p₁ < p₃ ∧ q₃ < q₁ ∧ q₁ < q₂ ∧ q₁ < q₄ := by
  have hp2q2_pos : 0 < p₂ * q₂ := Nat.mul_pos h2.1 (lt_trans h2.1 h2.2.1)
  have a13 : p₁ * q₁ < p₃ * q₃ := by omega
  have a41 : p₄ * q₄ < p₁ * q₁ := by omega
  have hs21 : 2 * p₂ * q₂ < 2 * p₁ * q₁ := by rw [mul_assoc, mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hlt12 two_pos
  have hs13 : 2 * p₁ * q₁ < 2 * p₃ * q₃ := by rw [mul_assoc, mul_assoc]; exact Nat.mul_lt_mul_of_pos_left a13 two_pos
  have hs41 : 2 * p₄ * q₄ < 2 * p₁ * q₁ := by rw [mul_assoc, mul_assoc]; exact Nat.mul_lt_mul_of_pos_left a41 two_pos
  obtain ⟨g21, s21, lp21, lq21⟩ := pythagorean_step_lt_monotone h2.1 h2.2.1 h1.1 h1.2.1 h2.2.2 h1.2.2 hs21
  obtain ⟨g13, s13, lp13, lq13⟩ := pythagorean_step_lt_monotone h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2 h3.2.2 hs13
  obtain ⟨g41, s41, lp41, lq41⟩ := pythagorean_step_lt_monotone h4.1 h4.2.1 h1.1 h1.2.1 h4.2.2 h1.2.2 hs41
  exact ⟨g13, g21, lt_trans g13 g41, g41, s21, s41, s13, lp21, lp41, lp13, lq13, lq21, lq41⟩

/-- **Normalized leg-gap strict ordering and total-order dichotomy**: On any normalized magic
square of squares `R.toSquare = lucasSquare C u v` (`0 < v < u`), the four leg-differences satisfy
`q₃ - p₃ < q₁ - p₁ < q₂ - p₂` and `q₃ - p₃ < q₁ - p₁ < q₄ - p₄`, and split into two strict total
orderings below `R.r11` according to `u < 2 * v` versus `2 * v < u`. -/
theorem normalized_leg_gap_strict_ordering (R : RootSquare3x3) (C u v : ℤ)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (_hv : 0 < v) (hvu : v < u)
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2)
    (hs1 : 2 * (p₁ : ℤ) * (q₁ : ℤ) = u) (hs2 : 2 * (p₂ : ℤ) * (q₂ : ℤ) = v)
    (hs3 : 2 * (p₃ : ℤ) * (q₃ : ℤ) = u + v) (hs4 : 2 * (p₄ : ℤ) * (q₄ : ℤ) = u - v) :
    q₃ - p₃ < q₁ - p₁ ∧ q₁ - p₁ < q₂ - p₂ ∧ q₃ - p₃ < q₄ - p₄ ∧ q₁ - p₁ < q₄ - p₄ ∧
    ((u < 2 * v ∧ q₃ - p₃ < q₁ - p₁ ∧ q₁ - p₁ < q₂ - p₂ ∧ q₂ - p₂ < q₄ - p₄ ∧ q₄ - p₄ < R.r11) ∨
     (2 * v < u ∧ q₃ - p₃ < q₁ - p₁ ∧ q₁ - p₁ < q₄ - p₄ ∧ q₄ - p₄ < q₂ - p₂ ∧ q₂ - p₂ < R.r11)) := by
  obtain ⟨_, ⟨d2, _, l2, _⟩, _, ⟨d4, _, l4, _⟩, _, _, _, _⟩ :=
    normalized_pythagorean_legs_eq_perimeter_roots R C u v hluc h1 h2 h3 h4 hs1 hs2 hs3 hs4
  obtain ⟨hlt12, hsum3, hdiff4⟩ := area_relations_of_lucas_steps hvu hs1 hs2 hs3 hs4
  obtain ⟨g31, g12, g34, g14, _, _, _, _, _, _, _, _, _⟩ :=
    leg_gap_strict_ordering_of_steps h1 h2 h3 h4 hlt12 hsum3 hdiff4
  have hu2v : u ≠ 2 * v := ((distinct_lucas_iff C u v).mp (hluc ▸ hmag.2.1)).2.2.2.2.1
  refine ⟨g31, g12, g34, g14, ?_⟩
  rcases lt_or_gt_of_ne hu2v with hlt2v | hgt2v
  · left
    have hs42 : 2 * p₄ * q₄ < 2 * p₂ * q₂ := by
      exact_mod_cast (by push_cast; linarith only [hs2, hs4, hlt2v] : ((2 * p₄ * q₄ : ℕ) : ℤ) < ((2 * p₂ * q₂ : ℕ) : ℤ))
    exact ⟨hlt2v, g31, g12, (pythagorean_step_lt_monotone h4.1 h4.2.1 h2.1 h2.2.1 h4.2.2 h2.2.2 hs42).1, d4 ▸ l4⟩
  · right
    have hs24 : 2 * p₂ * q₂ < 2 * p₄ * q₄ := by
      exact_mod_cast (by push_cast; linarith only [hs2, hs4, hgt2v] : ((2 * p₂ * q₂ : ℕ) : ℤ) < ((2 * p₄ * q₄ : ℕ) : ℤ))
    exact ⟨hgt2v, g31, g14, (pythagorean_step_lt_monotone h2.1 h2.2.1 h4.1 h4.2.1 h2.2.2 h4.2.2 hs24).1, d2 ▸ l2⟩

/-- **Complete primitive synthesis**: Every primitive magic square of squares `R₀` normalizes via
`D₄` symmetries to a primitive `R` (`R.r11 = R₀.r11`) with four Pythagorean leg pairs `(pᵢ, qᵢ)`
linked to all 8 perimeter roots of `R`, each of opposite parity with `12 ∣ pᵢ * qᵢ`, and satisfying
`q₃ - p₃ < q₁ - p₁ < q₂ - p₂` and `q₃ - p₃ < q₄ - p₄`. -/
theorem exists_primitive_normalized_pythagorean_leg_gaps (R₀ : RootSquare3x3)
    (hpos₀ : R₀.AllPos) (hprim₀ : R₀.IsPrimitive) (hmag₀ : IsMagicSquareOfSquares R₀.toSquare) :
    ∃ (R : RootSquare3x3) (u v : ℤ) (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ),
      R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      R.r11 = R₀.r11 ∧ 0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v ∧
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2) ∧
      2 * (p₁ : ℤ) * (q₁ : ℤ) = u ∧ 2 * (p₂ : ℤ) * (q₂ : ℤ) = v ∧
      2 * (p₃ : ℤ) * (q₃ : ℤ) = u + v ∧ 2 * (p₄ : ℤ) * (q₄ : ℤ) = u - v ∧
      (q₁ - p₁ = R.r00 ∧ q₁ + p₁ = R.r22) ∧ (q₂ - p₂ = R.r02 ∧ q₂ + p₂ = R.r20) ∧
      (q₃ - p₃ = R.r21 ∧ q₃ + p₃ = R.r01) ∧ (q₄ - p₄ = R.r12 ∧ q₄ + p₄ = R.r10) ∧
      ((p₁ + q₁) % 2 = 1 ∧ (p₂ + q₂) % 2 = 1 ∧ (p₃ + q₃) % 2 = 1 ∧ (p₄ + q₄) % 2 = 1) ∧
      (4 ∣ 2 * p₁ * q₁ ∧ 4 ∣ 2 * p₂ * q₂ ∧ 4 ∣ 2 * p₃ * q₃ ∧ 4 ∣ 2 * p₄ * q₄) ∧
      (12 ∣ p₁ * q₁ ∧ 12 ∣ p₂ * q₂ ∧ 12 ∣ p₃ * q₃ ∧ 12 ∣ p₄ * q₄) ∧
      q₃ - p₃ < q₁ - p₁ ∧ q₁ - p₁ < q₂ - p₂ ∧ q₃ - p₃ < q₄ - p₄ := by
  obtain ⟨R, u, v, hp, hpr, hm, hr, hv, hvu, hu2v, _, hluc, _, _, _, _⟩ :=
    exists_primitive_normalized_rootSquare R₀ hpos₀ hprim₀ hmag₀
  obtain ⟨h1, h2, h3, h4, hs1, hs2, hs3, hs4, r1, r2, r3, r4, _, _, _⟩ :=
    normalized_canonical_legs_link_roots R ((R.r11 : ℤ) ^ 2) u v hp hluc hv hvu
  obtain ⟨hpar, _, _, h4d, _, h12d⟩ :=
    primitive_normalized_legs_parity_and_twelve_dvd R ((R.r11 : ℤ) ^ 2) u v
      hp hpr hm hluc h1 h2 h3 h4 hs1 hs2 hs3 hs4
  obtain ⟨g31, g12, g34, _, _⟩ :=
    normalized_leg_gap_strict_ordering R ((R.r11 : ℤ) ^ 2) u v hm hluc hv hvu
      h1 h2 h3 h4 hs1 hs2 hs3 hs4
  exact ⟨R, u, v, legP1 R, legQ1 R, legP2 R, legQ2 R, legP3 R, legQ3 R, legP4 R, legQ4 R,
    hp, hpr, hm, hr, hv, hvu, hu2v, hluc, h1, h2, h3, h4, hs1, hs2, hs3, hs4,
    r1, r2, r3, r4, hpar, h4d, h12d, g31, g12, g34⟩

end MagicSquared.Descent.PythagoreanLegGapBounds
