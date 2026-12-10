import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import Mathlib.Tactic.Ring

/-!
# Mod 8 and Mod 24 Root Congruences

Elementary integer congruence theorems for squares of integers coprime to `2`, `3`, and `6`,
and their consequences for the total entry sum and magic sum of a `3×3` magic square of squares
whose roots are coprime to `6`.
-/

/-- The square of any odd integer is congruent to `1` modulo `8`. -/
theorem odd_sq_mod_eight (r : ℤ) (hr : ¬ (2 : ℤ) ∣ r) : r ^ 2 % 8 = 1 := by
  set q : ℤ := r / 8
  have hdiv : r = 8 * q + r % 8 := (Int.ediv_add_emod r 8).symm
  have hmod_ne : r % 2 ≠ 0 := by
    intro h
    exact hr (Int.dvd_of_emod_eq_zero h)
  have hcases : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  rcases hcases with h | h | h | h
  · have hsq : r ^ 2 = 8 * (8 * q ^ 2 + 2 * q) + 1 := by rw [hdiv, h]; ring
    omega
  · have hsq : r ^ 2 = 8 * (8 * q ^ 2 + 6 * q + 1) + 1 := by rw [hdiv, h]; ring
    omega
  · have hsq : r ^ 2 = 8 * (8 * q ^ 2 + 10 * q + 3) + 1 := by rw [hdiv, h]; ring
    omega
  · have hsq : r ^ 2 = 8 * (8 * q ^ 2 + 14 * q + 6) + 1 := by rw [hdiv, h]; ring
    omega

/-- The square of any integer not divisible by `3` is congruent to `1` modulo `3`. -/
theorem not_dvd_three_sq_mod_three (r : ℤ) (h3 : ¬ (3 : ℤ) ∣ r) : r ^ 2 % 3 = 1 := by
  set q : ℤ := r / 3
  have hdiv : r = 3 * q + r % 3 := (Int.ediv_add_emod r 3).symm
  have hmod_ne : r % 3 ≠ 0 := by
    intro h
    exact h3 (Int.dvd_of_emod_eq_zero h)
  have hcases : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hcases with h | h
  · have hsq : r ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hdiv, h]; ring
    omega
  · have hsq : r ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hdiv, h]; ring
    omega

/-- The square of any integer coprime to `6` is congruent to `1` modulo `24`. -/
theorem coprime_six_sq_mod_24 (r : ℤ) (h2 : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    r ^ 2 % 24 = 1 := by
  have h8 : r ^ 2 % 8 = 1 := odd_sq_mod_eight r h2
  have h3' : r ^ 2 % 3 = 1 := not_dvd_three_sq_mod_three r h3
  omega

/-- Natural-number version of `coprime_six_sq_mod_24`. -/
theorem nat_coprime_six_sq_mod_24 (r : ℕ) (h2 : ¬ 2 ∣ r) (h3 : ¬ 3 ∣ r) :
    (r : ℤ) ^ 2 % 24 = 1 := by
  apply coprime_six_sq_mod_24 (r : ℤ)
  · intro hd
    exact h2 (Int.ofNat_dvd.mp hd)
  · intro hd
    exact h3 (Int.ofNat_dvd.mp hd)

/-- `Nat.Coprime r 6` implies `r` is divisible by neither `2` nor `3`. -/
theorem not_dvd_two_three_of_coprime_six {r : ℕ} (h : Nat.Coprime r 6) : ¬ 2 ∣ r ∧ ¬ 3 ∣ r := by
  constructor
  · intro h2
    have hgcd : 2 ∣ Nat.gcd r 6 := Nat.dvd_gcd h2 (by decide)
    rw [h.gcd_eq_one] at hgcd
    omega
  · intro h3
    have hgcd : 3 ∣ Nat.gcd r 6 := Nat.dvd_gcd h3 (by decide)
    rw [h.gcd_eq_one] at hgcd
    omega

/-- Sum of all 9 entries of a `Square3x3`. -/
def Square3x3.sumAll (S : Square3x3) : ℤ :=
  S.a00 + S.a01 + S.a02 + S.a10 + S.a11 + S.a12 + S.a20 + S.a21 + S.a22

theorem Square3x3.sumAll_eq_toList_sum (S : Square3x3) : S.sumAll = S.toList.sum := by
  simp only [Square3x3.sumAll, Square3x3.toList, List.sum_cons, List.sum_nil]
  ring

theorem Square3x3.sumAll_eq_three_mul_magic (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.sumAll = 3 * M := by
  rcases h with ⟨hr0, hr1, hr2, _, _, _, _, _⟩
  unfold Square3x3.sumAll
  omega

/-- Every root of a `RootSquare3x3` is coprime to `6` (divisible by neither `2` nor `3`). -/
def RootSquare3x3.AllCoprimeSix (R : RootSquare3x3) : Prop :=
  (¬ 2 ∣ R.r00 ∧ ¬ 3 ∣ R.r00) ∧
  (¬ 2 ∣ R.r01 ∧ ¬ 3 ∣ R.r01) ∧
  (¬ 2 ∣ R.r02 ∧ ¬ 3 ∣ R.r02) ∧
  (¬ 2 ∣ R.r10 ∧ ¬ 3 ∣ R.r10) ∧
  (¬ 2 ∣ R.r11 ∧ ¬ 3 ∣ R.r11) ∧
  (¬ 2 ∣ R.r12 ∧ ¬ 3 ∣ R.r12) ∧
  (¬ 2 ∣ R.r20 ∧ ¬ 3 ∣ R.r20) ∧
  (¬ 2 ∣ R.r21 ∧ ¬ 3 ∣ R.r21) ∧
  (¬ 2 ∣ R.r22 ∧ ¬ 3 ∣ R.r22)

/-- If every root of `R : RootSquare3x3` is coprime to `6` and `R.toSquare` is magic with magic
sum `M`, then the sum of all 9 entries of `R.toSquare` is congruent to `9 (mod 24)` and
`M` is congruent to `3 (mod 24)`. -/
theorem primitive_sum_all_entries_mod_24 (R : RootSquare3x3) (M : ℤ)
    (hmagic : IsMagicSum R.toSquare M) (hcop : R.AllCoprimeSix) :
    R.toSquare.sumAll % 24 = 9 ∧ M % 24 = 3 := by
  obtain ⟨⟨h00_2, h00_3⟩, ⟨h01_2, h01_3⟩, ⟨h02_2, h02_3⟩,
          ⟨h10_2, h10_3⟩, ⟨h11_2, h11_3⟩, ⟨h12_2, h12_3⟩,
          ⟨h20_2, h20_3⟩, ⟨h21_2, h21_3⟩, ⟨h22_2, h22_3⟩⟩ := hcop
  have s00 := nat_coprime_six_sq_mod_24 R.r00 h00_2 h00_3
  have s01 := nat_coprime_six_sq_mod_24 R.r01 h01_2 h01_3
  have s02 := nat_coprime_six_sq_mod_24 R.r02 h02_2 h02_3
  have s10 := nat_coprime_six_sq_mod_24 R.r10 h10_2 h10_3
  have s11 := nat_coprime_six_sq_mod_24 R.r11 h11_2 h11_3
  have s12 := nat_coprime_six_sq_mod_24 R.r12 h12_2 h12_3
  have s20 := nat_coprime_six_sq_mod_24 R.r20 h20_2 h20_3
  have s21 := nat_coprime_six_sq_mod_24 R.r21 h21_2 h21_3
  have s22 := nat_coprime_six_sq_mod_24 R.r22 h22_2 h22_3
  have hM : M = 3 * R.toSquare.a11 := magic_sum_eq_three_center R.toSquare M hmagic
  dsimp only [RootSquare3x3.toSquare] at hM
  constructor
  · dsimp only [Square3x3.sumAll, RootSquare3x3.toSquare]
    omega
  · omega
