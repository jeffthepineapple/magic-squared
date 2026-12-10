import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Descent.MinimumEntryEdgeOnly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Generalized Pell Equations, Chord Norms, and Exact Antipodal GCD Laws

For any positive root grid `R : RootSquare3x3` (`R.AllPos`, `IsMagicSquareOfSquares R.toSquare`)
with center root `c = R.r11`:

1. **Four Generalized Pell & Chord-Norm Equations**: Each of the 4 antipodal root pairs
   `(r, r') ∈ {(R.r00, R.r22), (R.r02, R.r20), (R.r21, R.r01), (R.r12, R.r10)}` satisfies the
   `ℤ[√2]` norm equation `(r' : ℤ) ^ 2 - 2 * (c : ℤ) ^ 2 = - (r : ℤ) ^ 2` together with the
   sum-of-two-squares chord identity `((r' : ℤ) + (r : ℤ)) ^ 2 + ((r' : ℤ) - (r : ℤ)) ^ 2 = 4 * (c : ℤ) ^ 2`.
2. **Exact Antipodal–Center GCD Law**: For every natural-number 3-AP of squares
   `r ^ 2 + r' ^ 2 = 2 * c ^ 2`, all three pairwise GCDs coincide:
   `Nat.gcd r' r = Nat.gcd c r = Nat.gcd c r'`.
   Hence `Nat.gcd R.r01 R.r21 = Nat.gcd R.r11 R.r21` (and analogously for all 4 antipodal pairs).
3. **Pairwise Coprimality of the Four Antipodal GCDs on Primitives**: When `R.IsPrimitive`, a prime
   `p` dividing `Nat.gcd R.r11 R.r21` divides `C` and `u + v` (not all 9 roots), so `Nat.gcd R.r11 R.r21`
   need not be `1`; however, the 4 antipodal GCDs are **pairwise coprime**, their product divides
   `R.r11`, and `Nat.gcd R.r01 R.r21` is coprime to all 6 other perimeter roots.
4. **Normalized Minimum Root `r21 = k`**: When `R.toSquare = lucasSquare C u v` (`0 < v < u`) and
   `R.r21 = k`, `k` is the strict minimum of all 9 roots, `(R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = -(k : ℤ) ^ 2`,
   `(R.r01 + k) ^ 2 + (R.r01 - k) ^ 2 = 4 * R.r11 ^ 2`, `Nat.gcd R.r01 k = Nat.gcd R.r11 k`, and
   dividing by `d = Nat.gcd R.r11 k` yields a pairwise-coprime solution `(R.r01 / d, R.r11 / d, k / d)`.
-/

namespace MagicSquared.Descent.PellCornerAndEdgeEquations

open RootSquare3x3

/-! ### Section 1: Universal 3-AP of Squares — Generalized Pell, Chord Norm, and Exact GCD Law -/

/-- Algebraic equivalence between `r ^ 2 + r' ^ 2 = 2 * c ^ 2`, both orientations of the
generalized Pell equation `x ^ 2 - 2 * c ^ 2 = - y ^ 2`, and `(r' + r) ^ 2 + (r' - r) ^ 2 = 4 * c ^ 2`. -/
theorem pell_and_chord_norm_of_ap_sq_int {r r' c : ℤ} (h : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    r' ^ 2 - 2 * c ^ 2 = - r ^ 2 ∧
    r ^ 2 - 2 * c ^ 2 = - r' ^ 2 ∧
    (r' + r) ^ 2 + (r' - r) ^ 2 = 4 * c ^ 2 := by
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination 2 * h

/-- Natural-number chord-norm identity `(r' + r) ^ 2 + (r' - r) ^ 2 = 4 * c ^ 2` when `r ≤ r'`. -/
theorem chord_norm_nat_of_ap_sq {r r' c : ℕ} (h : r ^ 2 + r' ^ 2 = 2 * c ^ 2) (hle : r ≤ r') :
    (r' + r) ^ 2 + (r' - r) ^ 2 = 4 * c ^ 2 := by
  have hZ : (r : ℤ) ^ 2 + (r' : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast h
  have hsub : ((r' - r : ℕ) : ℤ) = (r' : ℤ) - (r : ℤ) := Int.ofNat_sub hle
  have hgoalZ : (((r' + r) ^ 2 + (r' - r) ^ 2 : ℕ) : ℤ) = ((4 * c ^ 2 : ℕ) : ℤ) := by
    push_cast [hsub]
    linear_combination 2 * hZ
  exact Int.ofNat.inj hgoalZ

private theorem odd_sq_mod_four {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 4 = 1 := by
  set q := x / 2
  have hxeq : x = 2 * q + 1 := by have hd := (Nat.div_add_mod x 2).symm; omega
  have hsq : x ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hxeq]; ring
  omega

private theorem no_sq_mul_odd_eq_two_sq {g m c : ℕ} (hg : 0 < g) (hm : m % 2 = 1)
    (heq : g ^ 2 * m = 2 * c ^ 2) : False := by
  obtain ⟨d, g', c', hd, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c hg)
  have h1 : g' ^ 2 * m = 2 * c' ^ 2 := by
    apply Nat.mul_right_cancel (Nat.pow_pos hd (n := 2))
    calc (g' ^ 2 * m) * d ^ 2 = (g' * d) ^ 2 * m := by ring
      _ = 2 * (c' * d) ^ 2 := heq
      _ = (2 * c' ^ 2) * d ^ 2 := by ring
  have hg'_even : 2 ∣ g' := by
    rcases (by omega : g' % 2 = 0 ∨ g' % 2 = 1) with h0 | h1p
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      set q1 := g' / 2
      set q2 := m / 2
      have hg_eq : g' = 2 * q1 + 1 := by have := (Nat.div_add_mod g' 2).symm; omega
      have hm_eq : m = 2 * q2 + 1 := by have := (Nat.div_add_mod m 2).symm; omega
      have hgm : g' ^ 2 * m = 2 * (4 * q1 ^ 2 * q2 + 2 * q1 ^ 2 + 4 * q1 * q2 + 2 * q1 + q2) + 1 := by
        rw [hg_eq, hm_eq]; ring
      omega
  obtain ⟨q, rfl⟩ := hg'_even
  have hc'_sq : 2 * (q ^ 2 * m) = c' ^ 2 := by
    have h4 : 2 * (2 * (q ^ 2 * m)) = 2 * c' ^ 2 := by linear_combination h1
    omega
  have hc'_even : 2 ∣ c' := by
    rcases (by omega : c' % 2 = 0 ∨ c' % 2 = 1) with h0 | h1p
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso; have := odd_sq_mod_four h1p; omega
  have h2_dvd_one : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨q, rfl⟩ hc'_even
  omega

/-- In any natural-number 3-term arithmetic progression of squares `r ^ 2 + r' ^ 2 = 2 * c ^ 2`,
`Nat.gcd r' r = Nat.gcd c r`. -/
theorem ap_sq_gcd_eq_left {r r' c : ℕ} (h : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    Nat.gcd r' r = Nat.gcd c r := by
  apply Nat.dvd_antisymm
  · rcases Nat.eq_zero_or_pos (Nat.gcd r' r) with hg0 | hg_pos
    · have hr' : r' = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
      have hr : r = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg0
      subst hr hr'
      rcases Nat.eq_zero_or_pos c with rfl | hc_pos
      · simp
      · exfalso; nlinarith
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right r' r)
      set g := Nat.gcd r' r
      obtain ⟨b, a, _hcop, hr', hr⟩ := Nat.exists_coprime r' r
      have hfactor : g ^ 2 * (a ^ 2 + b ^ 2) = 2 * c ^ 2 := by
        calc g ^ 2 * (a ^ 2 + b ^ 2) = (a * g) ^ 2 + (b * g) ^ 2 := by ring
          _ = r ^ 2 + r' ^ 2 := by rw [← hr, ← hr']
          _ = 2 * c ^ 2 := h
      have heven : 2 ∣ a ^ 2 + b ^ 2 := by
        rcases (by omega : (a ^ 2 + b ^ 2) % 2 = 0 ∨ (a ^ 2 + b ^ 2) % 2 = 1) with h0 | h1
        · exact Nat.dvd_of_mod_eq_zero h0
        · exact False.elim (no_sq_mul_odd_eq_two_sq hg_pos h1 hfactor)
      obtain ⟨k, hk⟩ := heven
      have hgk : g ^ 2 * k = c ^ 2 := by
        have h2 : 2 * (g ^ 2 * k) = 2 * c ^ 2 := by
          calc 2 * (g ^ 2 * k) = g ^ 2 * (2 * k) := by ring
            _ = g ^ 2 * (a ^ 2 + b ^ 2) := by rw [← hk]
            _ = 2 * c ^ 2 := hfactor
        omega
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨k, hgk.symm⟩
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right c r)
    have hc_dvd : (Nat.gcd c r) ^ 2 ∣ 2 * c ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left c r) 2) 2
    have hr_dvd : (Nat.gcd c r) ^ 2 ∣ r ^ 2 :=
      pow_dvd_pow_of_dvd (Nat.gcd_dvd_right c r) 2
    have hr'_dvd : (Nat.gcd c r) ^ 2 ∣ r' ^ 2 :=
      (Nat.dvd_add_right hr_dvd).mp (h.symm ▸ hc_dvd)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hr'_dvd

/-- Full pairwise GCD equality for any `r ^ 2 + r' ^ 2 = 2 * c ^ 2`:
`Nat.gcd r' r = Nat.gcd c r = Nat.gcd c r'`. -/
theorem ap_sq_gcd_eq {r r' c : ℕ} (h : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    Nat.gcd r' r = Nat.gcd c r ∧
    Nat.gcd r' r = Nat.gcd c r' ∧
    Nat.gcd c r = Nat.gcd c r' := by
  have h1 : Nat.gcd r' r = Nat.gcd c r := ap_sq_gcd_eq_left h
  have h2 : Nat.gcd r r' = Nat.gcd c r' := ap_sq_gcd_eq_left (by linarith : r' ^ 2 + r ^ 2 = 2 * c ^ 2)
  rw [Nat.gcd_comm] at h2
  exact ⟨h1, h2, h1.symm.trans h2⟩

/-- Dividing `(r, r', c)` by `d = Nat.gcd c r` reduces `r' ^ 2 - 2 * c ^ 2 = - r ^ 2` to a
pairwise-coprime generalized negative Pell triple `(r' / d, c / d, r / d)`. -/
theorem reduced_pell_of_ap_sq {r r' c : ℕ} (hr : 0 < r) (h : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    let d := Nat.gcd c r
    0 < d ∧ d = Nat.gcd r' r ∧ d = Nat.gcd c r' ∧
    ((r' / d : ℕ) : ℤ) ^ 2 - 2 * ((c / d : ℕ) : ℤ) ^ 2 = - ((r / d : ℕ) : ℤ) ^ 2 ∧
    Nat.Coprime (c / d) (r / d) ∧ Nat.Coprime (r' / d) (r / d) ∧ Nat.Coprime (c / d) (r' / d) := by
  dsimp only
  set d := Nat.gcd c r with hd_def
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right c hr
  obtain ⟨h1, _h2, h3⟩ := ap_sq_gcd_eq h
  have hdr : d ∣ r := Nat.gcd_dvd_right c r
  have hdc : d ∣ c := Nat.gcd_dvd_left c r
  have hdr' : d ∣ r' := by rw [hd_def, ← h1]; exact Nat.gcd_dvd_left r' r
  have hap_div : (r / d) ^ 2 + (r' / d) ^ 2 = 2 * (c / d) ^ 2 := by
    apply Nat.mul_right_cancel (Nat.pow_pos hd_pos (n := 2))
    calc ((r / d) ^ 2 + (r' / d) ^ 2) * d ^ 2
        = ((r / d) * d) ^ 2 + ((r' / d) * d) ^ 2 := by ring
      _ = r ^ 2 + r' ^ 2 := by rw [Nat.div_mul_cancel hdr, Nat.div_mul_cancel hdr']
      _ = 2 * c ^ 2 := h
      _ = 2 * ((c / d) * d) ^ 2 := by rw [Nat.div_mul_cancel hdc]
      _ = (2 * (c / d) ^ 2) * d ^ 2 := by ring
  have hap_divZ : ((r / d : ℕ) : ℤ) ^ 2 + ((r' / d : ℕ) : ℤ) ^ 2 = 2 * ((c / d : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hap_div
  refine ⟨hd_pos, h1.symm, h3, by linarith, Nat.coprime_div_gcd_div_gcd hd_pos, ?_, ?_⟩
  · rw [hd_def, ← h1]; exact Nat.coprime_div_gcd_div_gcd (h1.symm ▸ hd_pos)
  · rw [hd_def, h3]; exact Nat.coprime_div_gcd_div_gcd (h3 ▸ hd_pos)

/-! ### Section 2: The Four Generalized Pell and Chord-Norm Equations on `RootSquare3x3` -/

/-- Natural-number antipodal sum-of-squares equations `r ^ 2 + r' ^ 2 = 2 * R.r11 ^ 2` for all 4
antipodal root pairs of any magic square of squares `R`. -/
theorem antipodal_root_sq_sums (R : RootSquare3x3) (_hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r00 ^ 2 + R.r22 ^ 2 = 2 * R.r11 ^ 2 ∧
    R.r02 ^ 2 + R.r20 ^ 2 = 2 * R.r11 ^ 2 ∧
    R.r21 ^ 2 + R.r01 ^ 2 = 2 * R.r11 ^ 2 ∧
    R.r12 ^ 2 + R.r10 ^ 2 = 2 * R.r11 ^ 2 := by
  obtain ⟨M, hM⟩ := hmag.1
  have hluc := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have haps := lucas_arithmetic_progressions
    R.toSquare.a11 (R.toSquare.a22 - R.toSquare.a11) (R.toSquare.a20 - R.toSquare.a11)
  rw [← hluc] at haps; dsimp [RootSquare3x3.toSquare] at haps
  exact ⟨by exact_mod_cast haps.1, by exact_mod_cast haps.2.1,
    by exact_mod_cast haps.2.2.1, by exact_mod_cast haps.2.2.2⟩

/-- The 4 generalized negative Pell equations `(r' : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (r : ℤ) ^ 2`
linking the four antipodal root pairs `(r00, r22)`, `(r02, r20)`, `(r21, r01)`, `(r12, r10)` to `R.r11`. -/
theorem four_pell_equations (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    (R.r22 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r00 : ℤ) ^ 2 ∧
    (R.r20 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r02 : ℤ) ^ 2 ∧
    (R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r21 : ℤ) ^ 2 ∧
    (R.r10 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r12 : ℤ) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  have h1Z : (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h1
  have h2Z : (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h2
  have h3Z : (R.r21 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h3
  have h4Z : (R.r12 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Dual orientation `(r : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (r' : ℤ) ^ 2` of the 4 Pell equations. -/
theorem four_pell_equations_symm (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    (R.r00 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r22 : ℤ) ^ 2 ∧
    (R.r02 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r20 : ℤ) ^ 2 ∧
    (R.r21 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r01 : ℤ) ^ 2 ∧
    (R.r12 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (R.r10 : ℤ) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := four_pell_equations R hpos hmag
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The 4 chord-norm equations `((r' : ℤ) + (r : ℤ)) ^ 2 + ((r' : ℤ) - (r : ℤ)) ^ 2 = 4 * (R.r11 : ℤ) ^ 2`
linking the four antipodal root pairs to `c = R.r11`. -/
theorem four_chord_norm_equations (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    ((R.r22 : ℤ) + (R.r00 : ℤ)) ^ 2 + ((R.r22 : ℤ) - (R.r00 : ℤ)) ^ 2 = 4 * (R.r11 : ℤ) ^ 2 ∧
    ((R.r20 : ℤ) + (R.r02 : ℤ)) ^ 2 + ((R.r20 : ℤ) - (R.r02 : ℤ)) ^ 2 = 4 * (R.r11 : ℤ) ^ 2 ∧
    ((R.r01 : ℤ) + (R.r21 : ℤ)) ^ 2 + ((R.r01 : ℤ) - (R.r21 : ℤ)) ^ 2 = 4 * (R.r11 : ℤ) ^ 2 ∧
    ((R.r10 : ℤ) + (R.r12 : ℤ)) ^ 2 + ((R.r10 : ℤ) - (R.r12 : ℤ)) ^ 2 = 4 * (R.r11 : ℤ) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  have h1Z : (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h1
  have h2Z : (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h2
  have h3Z : (R.r21 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h3
  have h4Z : (R.r12 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by exact_mod_cast h4
  exact ⟨(pell_and_chord_norm_of_ap_sq_int h1Z).2.2, (pell_and_chord_norm_of_ap_sq_int h2Z).2.2,
    (pell_and_chord_norm_of_ap_sq_int h3Z).2.2, (pell_and_chord_norm_of_ap_sq_int h4Z).2.2⟩

/-! ### Section 3: Exact Antipodal GCD Laws and Pairwise Coprimality on Primitives -/

/-- Exact vertical-edge GCD law: `Nat.gcd R.r01 R.r21 = Nat.gcd R.r11 R.r21`. -/
theorem gcd_r01_r21_eq_gcd_r11_r21 (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    Nat.gcd R.r01 R.r21 = Nat.gcd R.r11 R.r21 :=
  ap_sq_gcd_eq_left (antipodal_root_sq_sums R hpos hmag).2.2.1

/-- Exact antipodal–center GCD identities for all 4 antipodal pairs of `R`. -/
theorem four_antipodal_gcd_laws (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    (Nat.gcd R.r01 R.r21 = Nat.gcd R.r11 R.r21 ∧ Nat.gcd R.r01 R.r21 = Nat.gcd R.r11 R.r01) ∧
    (Nat.gcd R.r22 R.r00 = Nat.gcd R.r11 R.r00 ∧ Nat.gcd R.r22 R.r00 = Nat.gcd R.r11 R.r22) ∧
    (Nat.gcd R.r20 R.r02 = Nat.gcd R.r11 R.r02 ∧ Nat.gcd R.r20 R.r02 = Nat.gcd R.r11 R.r20) ∧
    (Nat.gcd R.r10 R.r12 = Nat.gcd R.r11 R.r12 ∧ Nat.gcd R.r10 R.r12 = Nat.gcd R.r11 R.r10) := by
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  exact ⟨⟨(ap_sq_gcd_eq h3).1, (ap_sq_gcd_eq h3).2.1⟩, ⟨(ap_sq_gcd_eq h1).1, (ap_sq_gcd_eq h1).2.1⟩,
    ⟨(ap_sq_gcd_eq h2).1, (ap_sq_gcd_eq h2).2.1⟩, ⟨(ap_sq_gcd_eq h4).1, (ap_sq_gcd_eq h4).2.1⟩⟩

/-- Primitive specialization of `four_antipodal_gcd_laws` for all 4 antipodal pairs. -/
theorem primitive_four_antipodal_gcd_laws (R : RootSquare3x3) (hpos : R.AllPos)
    (_hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    Nat.gcd R.r01 R.r21 = Nat.gcd R.r11 R.r21 ∧
    Nat.gcd R.r22 R.r00 = Nat.gcd R.r11 R.r00 ∧
    Nat.gcd R.r20 R.r02 = Nat.gcd R.r11 R.r02 ∧
    Nat.gcd R.r10 R.r12 = Nat.gcd R.r11 R.r12 := by
  obtain ⟨g01, g22, g20, g10⟩ := four_antipodal_gcd_laws R hpos hmag
  exact ⟨g01.1, g22.1, g20.1, g10.1⟩

private theorem sq_mod_four_zero_or_one (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h0 | h1
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    left; have : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
    omega
  · exact Or.inr (odd_sq_mod_four h1)

private theorem even_pair_of_sq_sum_eq_two_even_sq {r r' c : ℕ}
    (h : r ^ 2 + r' ^ 2 = 2 * c ^ 2) (hc : 2 ∣ c) : 2 ∣ r ∧ 2 ∣ r' := by
  obtain ⟨m, rfl⟩ := hc
  have hr4 := sq_mod_four_zero_or_one r
  have hr'4 := sq_mod_four_zero_or_one r'
  have hsum4 : (r ^ 2 + r' ^ 2) % 4 = 0 := by
    have : 2 * (2 * m) ^ 2 = 4 * (2 * m ^ 2) := by ring
    omega
  refine ⟨?_, ?_⟩
  · rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso; have := odd_sq_mod_four h1; omega
  · rcases (by omega : r' % 2 = 0 ∨ r' % 2 = 1) with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso; have := odd_sq_mod_four h1; omega

private theorem primitive_not_two_dvd_r11 (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) : ¬ 2 ∣ R.r11 := by
  intro hc2
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  obtain ⟨d00, d22⟩ := even_pair_of_sq_sum_eq_two_even_sq h1 hc2
  obtain ⟨d02, d20⟩ := even_pair_of_sq_sum_eq_two_even_sq h2 hc2
  obtain ⟨d21, d01⟩ := even_pair_of_sq_sum_eq_two_even_sq h3 hc2
  obtain ⟨d12, d10⟩ := even_pair_of_sq_sum_eq_two_even_sq h4 hc2
  exact hprim 2 Nat.prime_two ⟨d00, d01, d02, d10, hc2, d12, d20, d21, d22⟩

private theorem not_prime_dvd_c_and_uv (R : RootSquare3x3) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p)
    (hc : p ∣ R.r11) (hu : (p : ℤ) ∣ R.toSquare.a22 - R.toSquare.a11)
    (hv : (p : ℤ) ∣ R.toSquare.a20 - R.toSquare.a11) : False := by
  obtain ⟨M, hM⟩ := hmag.1
  set C := R.toSquare.a11
  set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have hC : (p : ℤ) ∣ C := dvd_pow (Int.natCast_dvd_natCast.mpr hc) (by decide : 2 ≠ 0)
  have f : ∀ r : ℕ, (p : ℤ) ∣ (r : ℤ) ^ 2 → p ∣ r := fun r hr =>
    hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_pow] using hr))
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := congrArg Square3x3.a00 hluc
  have e01 : (R.r01 : ℤ) ^ 2 = C + u + v := congrArg Square3x3.a01 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := congrArg Square3x3.a02 hluc
  have e10 : (R.r10 : ℤ) ^ 2 = C + u - v := congrArg Square3x3.a10 hluc
  have e12 : (R.r12 : ℤ) ^ 2 = C - u + v := congrArg Square3x3.a12 hluc
  have e20 : (R.r20 : ℤ) ^ 2 = C + v := congrArg Square3x3.a20 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = C - u - v := congrArg Square3x3.a21 hluc
  have e22 : (R.r22 : ℤ) ^ 2 = C + u := congrArg Square3x3.a22 hluc
  exact hprim p hp ⟨f _ (e00 ▸ dvd_sub hC hu), f _ (e01 ▸ dvd_add (dvd_add hC hu) hv),
    f _ (e02 ▸ dvd_sub hC hv), f _ (e10 ▸ dvd_sub (dvd_add hC hu) hv), hc,
    f _ (e12 ▸ dvd_add (dvd_sub hC hu) hv), f _ (e20 ▸ dvd_add hC hv),
    f _ (e21 ▸ dvd_sub (dvd_sub hC hu) hv), f _ (e22 ▸ dvd_add hC hu)⟩

/-- On any primitive magic square of squares `R`, the 4 antipodal GCDs are **pairwise coprime**
and their product divides the center root `R.r11`. -/
theorem primitive_four_antipodal_gcds_pairwise_coprime (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    let g00 := Nat.gcd R.r22 R.r00
    let g02 := Nat.gcd R.r20 R.r02
    let g01 := Nat.gcd R.r01 R.r21
    let g10 := Nat.gcd R.r10 R.r12
    Nat.Coprime g00 g02 ∧ Nat.Coprime g00 g01 ∧ Nat.Coprime g00 g10 ∧
    Nat.Coprime g02 g01 ∧ Nat.Coprime g02 g10 ∧ Nat.Coprime g01 g10 ∧
    g00 * g02 * g01 * g10 ∣ R.r11 := by
  dsimp only
  obtain ⟨g01_eq, g00_eq, g02_eq, g10_eq⟩ := four_antipodal_gcd_laws R hpos hmag
  obtain ⟨M, hM⟩ := hmag.1
  set C := R.toSquare.a11
  set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have step00 : ∀ p : ℕ, p ∣ Nat.gcd R.r22 R.r00 → p ∣ R.r11 ∧ (p : ℤ) ∣ u := fun p hp => by
    rw [g00_eq.2] at hp
    exact ⟨hp.trans (Nat.gcd_dvd_left _ _),
      dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_right _ _))) (by decide))
        (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_left _ _))) (by decide))⟩
  have step02 : ∀ p : ℕ, p ∣ Nat.gcd R.r20 R.r02 → p ∣ R.r11 ∧ (p : ℤ) ∣ v := fun p hp => by
    rw [g02_eq.2] at hp
    exact ⟨hp.trans (Nat.gcd_dvd_left _ _),
      dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_right _ _))) (by decide))
        (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_left _ _))) (by decide))⟩
  have step01 : ∀ p : ℕ, p ∣ Nat.gcd R.r01 R.r21 → p ∣ R.r11 ∧ (p : ℤ) ∣ u + v := fun p hp => by
    rw [g01_eq.2] at hp
    have e01 : (R.r01 : ℤ) ^ 2 - C = u + v := by
      have := congrArg Square3x3.a01 hluc; dsimp [RootSquare3x3.toSquare, lucasSquare] at this; linarith
    exact ⟨hp.trans (Nat.gcd_dvd_left _ _), e01 ▸
      dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_right _ _))) (by decide))
        (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_left _ _))) (by decide))⟩
  have step10 : ∀ p : ℕ, p ∣ Nat.gcd R.r10 R.r12 → p ∣ R.r11 ∧ (p : ℤ) ∣ u - v := fun p hp => by
    rw [g10_eq.2] at hp
    have e10 : (R.r10 : ℤ) ^ 2 - C = u - v := by
      have := congrArg Square3x3.a10 hluc; dsimp [RootSquare3x3.toSquare, lucasSquare] at this; linarith
    exact ⟨hp.trans (Nat.gcd_dvd_left _ _), e10 ▸
      dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_right _ _))) (by decide))
        (dvd_pow (Int.natCast_dvd_natCast.mpr (hp.trans (Nat.gcd_dvd_left _ _))) (by decide))⟩
  have c1 : Nat.Coprime (Nat.gcd R.r22 R.r00) (Nat.gcd R.r20 R.r02) :=
    Nat.coprime_of_dvd fun p hp d1 d2 =>
      not_prime_dvd_c_and_uv R hprim hmag hp (step00 p d1).1 (step00 p d1).2 (step02 p d2).2
  have c2 : Nat.Coprime (Nat.gcd R.r22 R.r00) (Nat.gcd R.r01 R.r21) :=
    Nat.coprime_of_dvd fun p hp d1 d2 =>
      not_prime_dvd_c_and_uv R hprim hmag hp (step00 p d1).1 (step00 p d1).2
        (by simpa using dvd_sub (step01 p d2).2 (step00 p d1).2)
  have c3 : Nat.Coprime (Nat.gcd R.r22 R.r00) (Nat.gcd R.r10 R.r12) :=
    Nat.coprime_of_dvd fun p hp d1 d2 =>
      not_prime_dvd_c_and_uv R hprim hmag hp (step00 p d1).1 (step00 p d1).2
        (by simpa using dvd_sub (step00 p d1).2 (step10 p d2).2)
  have c4 : Nat.Coprime (Nat.gcd R.r20 R.r02) (Nat.gcd R.r01 R.r21) :=
    Nat.coprime_of_dvd fun p hp d1 d2 =>
      not_prime_dvd_c_and_uv R hprim hmag hp (step02 p d1).1
        (by simpa using dvd_sub (step01 p d2).2 (step02 p d1).2) (step02 p d1).2
  have c5 : Nat.Coprime (Nat.gcd R.r20 R.r02) (Nat.gcd R.r10 R.r12) :=
    Nat.coprime_of_dvd fun p hp d1 d2 =>
      not_prime_dvd_c_and_uv R hprim hmag hp (step02 p d1).1
        (by simpa using dvd_add (step10 p d2).2 (step02 p d1).2) (step02 p d1).2
  have c6 : Nat.Coprime (Nat.gcd R.r01 R.r21) (Nat.gcd R.r10 R.r12) :=
    Nat.coprime_of_dvd fun p hp d1 d2 => by
      have hc := (step01 p d1).1
      have hp_ne2 : p ≠ 2 := fun h2 => primitive_not_two_dvd_r11 R hpos hprim hmag (h2 ▸ hc)
      have hp2_cop : Nat.Coprime p 2 :=
        hp.coprime_iff_not_dvd.mpr fun hdv => hp_ne2 (le_antisymm (Nat.le_of_dvd (by decide) hdv) hp.two_le)
      have h2uZ : (p : ℤ) ∣ 2 * u := by
        have hsum : (p : ℤ) ∣ (u + v) + (u - v) := dvd_add (step01 p d1).2 (step10 p d2).2
        have heq : (u + v) + (u - v) = 2 * u := by ring
        rwa [heq] at hsum
      have h2vZ : (p : ℤ) ∣ 2 * v := by
        have hdiff : (p : ℤ) ∣ (u + v) - (u - v) := dvd_sub (step01 p d1).2 (step10 p d2).2
        have heq : (u + v) - (u - v) = 2 * v := by ring
        rwa [heq] at hdiff
      have h2u : p ∣ 2 * u.natAbs := by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h2uZ
      have h2v : p ∣ 2 * v.natAbs := by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp h2vZ
      exact not_prime_dvd_c_and_uv R hprim hmag hp hc
        (Int.natCast_dvd.mpr (hp2_cop.dvd_of_dvd_mul_left h2u))
        (Int.natCast_dvd.mpr (hp2_cop.dvd_of_dvd_mul_left h2v))
  have hd00 : Nat.gcd R.r22 R.r00 ∣ R.r11 := g00_eq.1 ▸ Nat.gcd_dvd_left _ _
  have hd02 : Nat.gcd R.r20 R.r02 ∣ R.r11 := g02_eq.1 ▸ Nat.gcd_dvd_left _ _
  have hd01 : Nat.gcd R.r01 R.r21 ∣ R.r11 := g01_eq.1 ▸ Nat.gcd_dvd_left _ _
  have hd10 : Nat.gcd R.r10 R.r12 ∣ R.r11 := g10_eq.1 ▸ Nat.gcd_dvd_left _ _
  have hd12 := c1.mul_dvd_of_dvd_of_dvd hd00 hd02
  have hd123 := (c2.mul c4).mul_dvd_of_dvd_of_dvd hd12 hd01
  exact ⟨c1, c2, c3, c4, c5, c6, ((c3.mul c5).mul c6).mul_dvd_of_dvd_of_dvd hd123 hd10⟩

/-! ### Section 4: Normalized Minimum Root `r21 = k` Generalized Negative Pell & Coprimality -/

private theorem nat_lt_of_int_sq_lt {a b : ℕ} (h : (a : ℤ) ^ 2 < (b : ℤ) ^ 2) : a < b := by
  by_contra hge
  have hle : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast Nat.le_of_not_lt hge
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := by positivity
  nlinarith

/-- In a normalized primitive Lucas root grid (`0 < v < u`) with minimum root `R.r21 = k`,
`(R.r01, R.r11, k)` satisfies `(R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = -(k : ℤ) ^ 2`,
`(R.r01 + k) ^ 2 + (R.r01 - k) ^ 2 = 4 * R.r11 ^ 2`, `Nat.gcd R.r01 k = Nat.gcd R.r11 k`, and
`Nat.gcd R.r01 k` is coprime to all 6 non-vertical-edge perimeter roots. -/
theorem normalized_min_root_pell_and_gcd (R : RootSquare3x3) {C u v : ℤ} {k : ℕ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (hv : 0 < v) (hvu : v < u) (hk : R.r21 = k) :
    0 < k ∧ k < R.r11 ∧ k < R.r01 ∧
    (R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = - (k : ℤ) ^ 2 ∧
    (R.r01 + k) ^ 2 + (R.r01 - k) ^ 2 = 4 * R.r11 ^ 2 ∧
    Nat.gcd R.r01 k = Nat.gcd R.r11 k ∧
    Nat.gcd R.r11 R.r01 = Nat.gcd R.r11 k ∧
    Nat.Coprime (Nat.gcd R.r01 k) R.r00 ∧ Nat.Coprime (Nat.gcd R.r01 k) R.r02 ∧
    Nat.Coprime (Nat.gcd R.r01 k) R.r10 ∧ Nat.Coprime (Nat.gcd R.r01 k) R.r12 ∧
    Nat.Coprime (Nat.gcd R.r01 k) R.r20 ∧ Nat.Coprime (Nat.gcd R.r01 k) R.r22 := by
  subst hk
  have hmin := MagicSquared.Descent.MinimumEntryEdgeOnly.normalized_a21_strict_min C u v hv hvu
  rw [← hluc] at hmin; dsimp [RootSquare3x3.toSquare] at hmin
  have hlt11 : R.r21 < R.r11 := nat_lt_of_int_sq_lt hmin.2.2.2.2.1
  have hlt01 : R.r21 < R.r01 := nat_lt_of_int_sq_lt hmin.2.1
  have hap := (antipodal_root_sq_sums R hpos hmag).2.2.1
  obtain ⟨hg1, _hg2, hg3⟩ := ap_sq_gcd_eq hap
  obtain ⟨_, c00_01, _, c02_01, _, c01_10, _⟩ :=
    primitive_four_antipodal_gcds_pairwise_coprime R hpos hprim hmag
  obtain ⟨_, g00_eq, g02_eq, g10_eq⟩ := four_antipodal_gcd_laws R hpos hmag
  have hd_r11 : Nat.gcd R.r01 R.r21 ∣ R.r11 := hg1 ▸ Nat.gcd_dvd_left R.r11 R.r21
  have cop : ∀ r g : ℕ, g = Nat.gcd R.r11 r →
      Nat.Coprime (Nat.gcd R.r01 R.r21) g → Nat.Coprime (Nat.gcd R.r01 R.r21) r :=
    fun r g hgeq hcop => Nat.coprime_of_dvd fun p hp dp dr =>
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dp (hgeq ▸ Nat.dvd_gcd (dp.trans hd_r11) dr))
  exact ⟨hpos.2.2.2.2.2.2.2.1, hlt11, hlt01, (four_pell_equations R hpos hmag).2.2.1,
    chord_norm_nat_of_ap_sq hap (Nat.le_of_lt hlt01), hg1, hg3.symm,
    cop R.r00 _ g00_eq.1 c00_01.symm, cop R.r02 _ g02_eq.1 c02_01.symm,
    cop R.r10 _ g10_eq.2 c01_10, cop R.r12 _ g10_eq.1 c01_10,
    cop R.r20 _ g02_eq.2 c02_01.symm, cop R.r22 _ g00_eq.2 c00_01.symm⟩

/-- Special case `R.r21 = 1`: `Nat.Coprime R.r01 R.r11` and `(R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = -1`. -/
theorem normalized_min_root_one_coprime_pell (R : RootSquare3x3) {C u v : ℤ}
    (hpos : R.AllPos) (hmag : IsMagicSquareOfSquares R.toSquare)
    (_hluc : R.toSquare = lucasSquare C u v) (_hv : 0 < v) (_hvu : v < u) (hk : R.r21 = 1) :
    (R.r01 : ℤ) ^ 2 - 2 * (R.r11 : ℤ) ^ 2 = -1 ∧
    (R.r01 + 1) ^ 2 + (R.r01 - 1) ^ 2 = 4 * R.r11 ^ 2 ∧
    Nat.Coprime R.r01 R.r11 := by
  have hap := (antipodal_root_sq_sums R hpos hmag).2.2.1
  have hpell := (four_pell_equations R hpos hmag).2.2.1
  obtain ⟨_hg1, hg2, _hg3⟩ := ap_sq_gcd_eq hap
  rw [hk] at hpell hap hg2
  have hcop : Nat.Coprime R.r01 R.r11 := by
    rw [Nat.Coprime, Nat.gcd_comm, ← hg2, Nat.gcd_one_right]
  exact ⟨by simpa using hpell, chord_norm_nat_of_ap_sq hap hpos.2.1, hcop⟩

end MagicSquared.Descent.PellCornerAndEdgeEquations
