import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.PrimeFiveModEight
import MagicSquared.Descent.FermatDiffFourth
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.PurePowerCoprime
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Gaussian.P2QFourSubsetSyzygy
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Infinite-Family Obstructions for `c = p ^ a * q` Centers (`PrimePowerTimesPrimeObstruction`)

For any two distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) and any exponent `a ≥ 2`,
consider a primitive magic square of squares `R : RootSquare3x3` with `R.r11 = p ^ a * q`.
By `TwoPrimeGeneralStructure`, the four magic half-step areas `[H₁, H₂, H₁ + H₂, H₁ - H₂]`
(`0 < H₂ < H₁`) are a permutation of `[T₁, T₂, A_q, A_p]`, where `(X₁, Y₁), (X₂, Y₂)` are the
two completely primitive pairs of `p ^ a * q`, `A_q = q ^ 2 * u_p * v_p`, and `p ^ (2 * i) ∣ A_p`
(`1 ≤ i ≤ a`).

Analyzing all `6` Lucas pairings of `{T₁, T₂, A_q, A_p}` into `{{H₁, H₂}, {H₁ + H₂, H₁ - H₂}}`:
1. **Unique Surviving Pairing & Prime-Order Law (`p_pow_q_prime_order_and_quartic_reciprocity`)**:
   `FermatDiffFourth.not_fourth_eq_fourth_add_sq_nat` eliminates `4` of the `6` pairings, forcing
   `{H₁, H₂} = {T_r, A_p}` and `{H₁ + H₂, H₁ - H₂} = {T_s, A_q}`. Consequently:
   - `A_p ∈ {2 * α, 2 * β}` rules out `i = a` (`1 ≤ i < a`) and forces `p ^ (2 * i) < q ^ 2`
     (`p ≤ p ^ i < q`), and
   - `2 * T_r ≡ ± T_s (mod q)` factors in `ZMod q` via `π_p ^ a = ⟨s, t⟩` and `ι ^ 2 = -1` as
     `((s ± ι * t) * (s ∓ ι * t)⁻¹) ^ 4 = ± 2`, forcing **`∃ w : ZMod q, w ^ 4 = 2 ∨ w ^ 4 = -2`**.
2. **Unconditional Infinite-Family Impossibilities**:
   - `no_magic_square_prime_pow_mul_smaller_prime_center` (+ inert-scaled family): rules out
     `((2 ^ e * m * p ^ a * q : ℕ) : ℤ) ^ 2` for **all** primes `q ≤ p` and **all** `a : ℕ`.
   - `no_magic_square_prime_pow_mul_nonbiquadratic_prime` (+ `q % 8 = 5`, `q ∈ {17, 41, 97, 113}`,
     and **every prime `q < 73`**): rules out `((2 ^ e * m * p ^ a * q : ℕ) : ℤ) ^ 2` for **all**
     primes `p` and **all** `a : ℕ` whenever `± 2` is not a fourth power in `ZMod q`.
-/

namespace MagicSquared.Gaussian.PrimePowerTimesPrimeObstruction

open GaussianInt RootSquare3x3
open MagicSquared.Descent.FermatDiffFourth
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Gaussian.PurePowerCoprime
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.TwoPrimeGeneralStructure
open MagicSquared.Gaussian.P2QFourSubsetSyzygy

/-! ## Section 1: Six-Pairing Combinatorics & Fermat Fourth-Power Elimination -/

private theorem four_distinct_mem_four_nat {y₁ y₂ y₃ y₄ x₁ x₂ x₃ x₄ : ℕ}
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h14 : y₁ ≠ y₄)
    (h23 : y₂ ≠ y₃) (h24 : y₂ ≠ y₄) (h34 : y₃ ≠ y₄)
    (m1 : y₁ = x₁ ∨ y₁ = x₂ ∨ y₁ = x₃ ∨ y₁ = x₄)
    (m2 : y₂ = x₁ ∨ y₂ = x₂ ∨ y₂ = x₃ ∨ y₂ = x₄)
    (m3 : y₃ = x₁ ∨ y₃ = x₂ ∨ y₃ = x₃ ∨ y₃ = x₄)
    (m4 : y₄ = x₁ ∨ y₄ = x₂ ∨ y₄ = x₃ ∨ y₄ = x₄) :
    ((x₁ = y₁ ∧ x₂ = y₂ ∨ x₁ = y₂ ∧ x₂ = y₁) ∧ (x₃ = y₃ ∧ x₄ = y₄ ∨ x₃ = y₄ ∧ x₄ = y₃)) ∨
    ((x₁ = y₁ ∧ x₂ = y₃ ∨ x₁ = y₃ ∧ x₂ = y₁) ∧ (x₃ = y₂ ∧ x₄ = y₄ ∨ x₃ = y₄ ∧ x₄ = y₂)) ∨
    ((x₁ = y₁ ∧ x₂ = y₄ ∨ x₁ = y₄ ∧ x₂ = y₁) ∧ (x₃ = y₂ ∧ x₄ = y₃ ∨ x₃ = y₃ ∧ x₄ = y₂)) ∨
    ((x₁ = y₂ ∧ x₂ = y₃ ∨ x₁ = y₃ ∧ x₂ = y₂) ∧ (x₃ = y₁ ∧ x₄ = y₄ ∨ x₃ = y₄ ∧ x₄ = y₁)) ∨
    ((x₁ = y₂ ∧ x₂ = y₄ ∨ x₁ = y₄ ∧ x₂ = y₂) ∧ (x₃ = y₁ ∧ x₄ = y₃ ∨ x₃ = y₃ ∧ x₄ = y₁)) ∨
    ((x₁ = y₃ ∧ x₂ = y₄ ∨ x₁ = y₄ ∧ x₂ = y₃) ∧ (x₃ = y₁ ∧ x₄ = y₂ ∨ x₃ = y₂ ∧ x₄ = y₁)) := by
  rcases m1 with h1 | h1 | h1 | h1 <;> subst h1 <;>
  (rcases m2 with h2 | h2 | h2 | h2 <;> first | exact (h12 h2.symm).elim | subst h2) <;>
  (rcases m3 with h3 | h3 | h3 | h3 <;>
    first | exact (h13 h3.symm).elim | exact (h23 h3.symm).elim | subst h3) <;>
  (rcases m4 with h4 | h4 | h4 | h4 <;>
    first | exact (h14 h4.symm).elim | exact (h24 h4.symm).elim | exact (h34 h4.symm).elim |
      (subst h4; simp))

private theorem coprime_of_prime_pow_pyth {p a u v : ℕ} (hp : Nat.Prime p)
    (hpy : u ^ 2 + v ^ 2 = (p ^ a) ^ 2) (hnp : ¬ p ∣ u) :
    Nat.Coprime u v ∧ ¬ p ∣ v := by
  have hnv : ¬ p ∣ v := by
    intro hv
    have hp2 : p ^ 2 ∣ (p ^ a) ^ 2 := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exfalso; simp at hpy; rcases hv with ⟨k, rfl⟩; have := hp.two_le; nlinarith
      · exact pow_dvd_pow_of_dvd (dvd_pow_self p (by omega)) 2
    have hu2 : p ^ 2 ∣ u ^ 2 := (Nat.dvd_add_left (pow_dvd_pow_of_dvd hv 2)).mp (hpy ▸ hp2)
    exact hnp (hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hu2))
  refine ⟨Nat.coprime_of_dvd (fun r hr hru hrv => ?_), hnv⟩
  have hrsum : r ∣ (p ^ a) ^ 2 := by
    rw [← hpy]
    exact dvd_add (hru.trans (dvd_pow_self u (by decide))) (hrv.trans (dvd_pow_self v (by decide)))
  have hrp : r = p :=
    (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow hrsum))).resolve_left hr.ne_one
  exact hnp (hrp ▸ hru)

private theorem coprime_mul_sub_sq {u v : ℕ} (huv : u < v) (hcop : Nat.Coprime u v) :
    Nat.Coprime (u * v) (v ^ 2 - u ^ 2) := by
  refine Nat.coprime_of_dvd (fun r hr hmul hsub => ?_)
  have hle : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (le_of_lt huv) 2
  have hadd : u ^ 2 + (v ^ 2 - u ^ 2) = v ^ 2 := Nat.add_sub_of_le hle
  rcases hr.dvd_mul.mp hmul with hru | hrv
  · have hv2 : r ∣ v ^ 2 := hadd ▸ dvd_add (hru.trans (dvd_pow_self u (by decide))) hsub
    exact hr.not_dvd_one (hcop ▸ Nat.dvd_gcd hru (hr.dvd_of_dvd_pow hv2))
  · have hu2 : r ∣ u ^ 2 :=
      (Nat.dvd_add_left hsub).mp (hadd.symm ▸ (hrv.trans (dvd_pow_self v (by decide))))
    exact hr.not_dvd_one (hcop ▸ Nat.dvd_gcd (hr.dvd_of_dvd_pow hu2) hrv)

private theorem not_top_mult_eq_mul_cross {P Q u_P v_P u_Q v_Q k : ℕ}
    (hP_pos : 0 < P) (hQ_pos : 0 < Q)
    (huvP : u_P < v_P) (hpyP : u_P ^ 2 + v_P ^ 2 = P ^ 2) (hcopP : Nat.Coprime u_P v_P)
    (huQ : 0 < u_Q) (huvQ : u_Q < v_Q)
    (hk_pos : 0 < k) (hcop_Q : Nat.Coprime (Q ^ 2) (k * u_Q * v_Q))
    (heq : Q ^ 2 * (u_P * v_P) = (k * u_Q * v_Q) * (v_P ^ 2 - u_P ^ 2)) : False := by
  have hcop_uv_diff : Nat.Coprime (u_P * v_P) (v_P ^ 2 - u_P ^ 2) := coprime_mul_sub_sq huvP hcopP
  have hdvd1 : Q ^ 2 ∣ v_P ^ 2 - u_P ^ 2 :=
    hcop_Q.dvd_of_dvd_mul_left ⟨u_P * v_P, heq.symm⟩
  have hdvd2 : v_P ^ 2 - u_P ^ 2 ∣ Q ^ 2 :=
    hcop_uv_diff.symm.dvd_of_dvd_mul_right ⟨k * u_Q * v_Q, by linarith⟩
  have hdiff_eq : v_P ^ 2 - u_P ^ 2 = Q ^ 2 := Nat.dvd_antisymm hdvd2 hdvd1
  have huv_eq : u_P * v_P = k * u_Q * v_Q := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hQ_pos 2)
    calc u_P * v_P * Q ^ 2 = Q ^ 2 * (u_P * v_P) := by ring
      _ = (k * u_Q * v_Q) * (v_P ^ 2 - u_P ^ 2) := heq
      _ = (k * u_Q * v_Q) * Q ^ 2 := by rw [hdiff_eq]
  have hle : u_P ^ 2 ≤ v_P ^ 2 := Nat.pow_le_pow_left (le_of_lt huvP) 2
  have hfourth : Q ^ 4 + (2 * k * u_Q * v_Q) ^ 2 = P ^ 4 := by
    have hZ : ((Q ^ 4 + (2 * k * u_Q * v_Q) ^ 2 : ℕ) : ℤ) = ((P ^ 4 : ℕ) : ℤ) := by
      have hdZ : (v_P : ℤ) ^ 2 - (u_P : ℤ) ^ 2 = (Q : ℤ) ^ 2 := by
        have := congrArg (Nat.cast : ℕ → ℤ) hdiff_eq
        rw [Nat.cast_sub hle] at this; push_cast at this; exact this
      have hpZ : (u_P : ℤ) ^ 2 + (v_P : ℤ) ^ 2 = (P : ℤ) ^ 2 := by exact_mod_cast hpyP
      have hmZ : (u_P : ℤ) * (v_P : ℤ) = (k : ℤ) * u_Q * v_Q := by exact_mod_cast huv_eq
      push_cast
      calc (Q : ℤ) ^ 4 + (2 * (k : ℤ) * u_Q * v_Q) ^ 2
          = ((Q : ℤ) ^ 2) ^ 2 + 4 * ((k : ℤ) * u_Q * v_Q) ^ 2 := by ring
        _ = ((v_P : ℤ) ^ 2 - (u_P : ℤ) ^ 2) ^ 2 + 4 * ((u_P : ℤ) * v_P) ^ 2 := by rw [← hdZ, ← hmZ]
        _ = ((u_P : ℤ) ^ 2 + (v_P : ℤ) ^ 2) ^ 2 := by ring
        _ = ((P : ℤ) ^ 2) ^ 2 := by rw [hpZ]
        _ = (P : ℤ) ^ 4 := by ring
    exact_mod_cast hZ
  have hvQ_pos : 0 < v_Q := lt_trans huQ huvQ
  exact not_fourth_eq_fourth_add_sq_nat P Q (2 * k * u_Q * v_Q)
    hP_pos.ne' hQ_pos.ne' (by positivity) hfourth

/-! ## Section 2: Gaussian Quartic Factorization in `ZMod q` -/

private theorem inOrbit_abs_eq (x₁ y₁ x₂ y₂ t : ℤ) :
    (t = |P₃ (x₁.natAbs : ℤ) (y₁.natAbs : ℤ) x₂ y₂ * Q₃ (x₁.natAbs : ℤ) (y₁.natAbs : ℤ) x₂ y₂| ∨
     t = |P₄ (x₁.natAbs : ℤ) (y₁.natAbs : ℤ) x₂ y₂ * Q₄ (x₁.natAbs : ℤ) (y₁.natAbs : ℤ) x₂ y₂|) ↔
    (t = |P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂| ∨ t = |P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂|) := by
  have hx : (x₁.natAbs : ℤ) = x₁ ∨ (x₁.natAbs : ℤ) = -x₁ :=
    (Int.natAbs_eq x₁).imp Eq.symm (fun h => by linarith)
  have hy : (y₁.natAbs : ℤ) = y₁ ∨ (y₁.natAbs : ℤ) = -y₁ :=
    (Int.natAbs_eq y₁).imp Eq.symm (fun h => by linarith)
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · rfl
  · have e1 : P₃ x₁ (-y₁) x₂ y₂ * Q₃ x₁ (-y₁) x₂ y₂ = P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂ := by
      simp only [P₃, Q₃, P₄, Q₄]; ring
    have e2 : P₄ x₁ (-y₁) x₂ y₂ * Q₄ x₁ (-y₁) x₂ y₂ = P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂ := by
      simp only [P₃, Q₃, P₄, Q₄]; ring
    rw [e1, e2, or_comm]
  · have e1 : P₃ (-x₁) y₁ x₂ y₂ * Q₃ (-x₁) y₁ x₂ y₂ = P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂ := by
      simp only [P₃, Q₃, P₄, Q₄]; ring
    have e2 : P₄ (-x₁) y₁ x₂ y₂ * Q₄ (-x₁) y₁ x₂ y₂ = P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂ := by
      simp only [P₃, Q₃, P₄, Q₄]; ring
    rw [e1, e2, or_comm]
  · have e1 : P₃ (-x₁) (-y₁) x₂ y₂ * Q₃ (-x₁) (-y₁) x₂ y₂ = P₃ x₁ y₁ x₂ y₂ * Q₃ x₁ y₁ x₂ y₂ := by
      simp only [P₃, Q₃]; ring
    have e2 : P₄ (-x₁) (-y₁) x₂ y₂ * Q₄ (-x₁) (-y₁) x₂ y₂ = P₄ x₁ y₁ x₂ y₂ * Q₄ x₁ y₁ x₂ y₂ := by
      simp only [P₄, Q₄]; ring
    rw [e1, e2]

private theorem quartic_zmod_q_of_prim_ratio {p q a u_p v_p u_q v_q T_r T_s : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (ha : 1 ≤ a)
    (hup : 0 < u_p) (huvp : u_p < v_p) (hpyp : u_p ^ 2 + v_p ^ 2 = (p ^ a) ^ 2) (hnp : ¬ p ∣ u_p)
    (_huq : 0 < u_q) (_huvq : u_q < v_q) (hpyq : u_q ^ 2 + v_q ^ 2 = q ^ 2) (hnq : ¬ q ∣ u_q)
    (horb_r : (T_r : ℤ) = |P₃ (u_p : ℤ) v_p u_q v_q * Q₃ (u_p : ℤ) v_p u_q v_q| ∨
              (T_r : ℤ) = |P₄ (u_p : ℤ) v_p u_q v_q * Q₄ (u_p : ℤ) v_p u_q v_q|)
    (horb_s : (T_s : ℤ) = |P₃ (u_p : ℤ) v_p u_q v_q * Q₃ (u_p : ℤ) v_p u_q v_q| ∨
              (T_s : ℤ) = |P₄ (u_p : ℤ) v_p u_q v_q * Q₄ (u_p : ℤ) v_p u_q v_q|)
    (hratio : (2 : ZMod q) * (T_r : ZMod q) = (T_s : ZMod q) ∨
              (2 : ZMod q) * (T_r : ZMod q) = -(T_s : ZMod q)) :
    ∃ w : ZMod q, w ^ 4 = 2 ∨ w ^ 4 = -2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨π_p, hπ_p, -, -⟩ := exists_gaussian_split_prime hp hp1
  set wp : GaussianInt := π_p ^ a
  set s : ℤ := wp.re
  set t : ℤ := wp.im
  have hst_norm : s ^ 2 + t ^ 2 = (p : ℤ) ^ a := gaussian_pow_re_sq_add_im_sq hπ_p a
  have hwp2_re : (π_p ^ (2 * a)).re = s ^ 2 - t ^ 2 := by
    have hmul : π_p ^ (2 * a) = wp * wp := by
      dsimp [wp]; rw [mul_comm 2 a, pow_mul, sq]
    rw [hmul]; simp [Zsqrtd.mul_re, s, t]; ring
  have hwp2_im : (π_p ^ (2 * a)).im = 2 * s * t := by
    have hmul : π_p ^ (2 * a) = wp * wp := by
      dsimp [wp]; rw [mul_comm 2 a, pow_mul, sq]
    rw [hmul]; simp [Zsqrtd.mul_im, s, t]; ring
  obtain ⟨hn_re, hn_im⟩ := gaussian_pow_parts_coprime hp hp1 hπ_p (by omega : 1 ≤ 2 * a)
  rw [hwp2_re] at hn_re; rw [hwp2_im] at hn_im
  set A_int : ℤ := s ^ 2 - t ^ 2
  set B_int : ℤ := 2 * s * t
  have hAB_sq : A_int.natAbs ^ 2 + B_int.natAbs ^ 2 = p ^ (2 * a) := by
    have hZ : ((A_int.natAbs ^ 2 + B_int.natAbs ^ 2 : ℕ) : ℤ) = ((p ^ (2 * a) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
      dsimp [A_int, B_int]
      calc (s ^ 2 - t ^ 2) ^ 2 + (2 * s * t) ^ 2 = (s ^ 2 + t ^ 2) ^ 2 := by ring
        _ = ((p : ℤ) ^ a) ^ 2 := by rw [hst_norm]
        _ = ((p ^ (2 * a) : ℕ) : ℤ) := by push_cast; ring
    exact Nat.cast_inj.mp hZ
  have hAB_ne : A_int.natAbs ≠ B_int.natAbs := by
    intro heq; rw [heq] at hAB_sq
    have h2 : 2 ∣ p ^ (2 * a) := ⟨B_int.natAbs ^ 2, by linarith⟩
    have := (hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left (by decide)
    omega
  have hpow : p ^ (2 * a) = (p ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
  have hu_orb : ∀ k : ℤ,
      (k = |P₃ (u_p : ℤ) v_p u_q v_q * Q₃ (u_p : ℤ) v_p u_q v_q| ∨
       k = |P₄ (u_p : ℤ) v_p u_q v_q * Q₄ (u_p : ℤ) v_p u_q v_q|) ↔
      (k = |P₃ A_int B_int u_q v_q * Q₃ A_int B_int u_q v_q| ∨
       k = |P₄ A_int B_int u_q v_q * Q₄ A_int B_int u_q v_q|) := by
    intro k
    rw [← inOrbit_abs_eq A_int B_int u_q v_q k]
    rcases lt_or_gt_of_ne hAB_ne with hlt | hgt
    · have hA_np : ¬ p ∣ A_int.natAbs := fun hd => hn_re (Int.ofNat_dvd_left.mpr hd)
      have hA_pos : 0 < A_int.natAbs := Nat.pos_of_ne_zero (fun h0 => hA_np (h0 ▸ dvd_zero p))
      obtain ⟨e1, e2⟩ := prime_mod_four_eq_one_primitive_pythagorean_unique hp hp1
        hup huvp (hpow ▸ hpyp) hnp hA_pos hlt hAB_sq hA_np
      rw [e1, e2]
    · have hB_np : ¬ p ∣ B_int.natAbs := fun hd => hn_im (Int.ofNat_dvd_left.mpr hd)
      have hB_pos : 0 < B_int.natAbs := Nat.pos_of_ne_zero (fun h0 => hB_np (h0 ▸ dvd_zero p))
      obtain ⟨e1, e2⟩ := prime_mod_four_eq_one_primitive_pythagorean_unique hp hp1
        hup huvp (hpow ▸ hpyp) hnp hB_pos hgt (by linarith) hB_np
      rw [e1, e2]
      have s1 : P₃ (B_int.natAbs : ℤ) (A_int.natAbs : ℤ) u_q v_q *
          Q₃ (B_int.natAbs : ℤ) (A_int.natAbs : ℤ) u_q v_q =
          -(P₄ (A_int.natAbs : ℤ) (B_int.natAbs : ℤ) u_q v_q *
            Q₄ (A_int.natAbs : ℤ) (B_int.natAbs : ℤ) u_q v_q) := by
        simp only [P₃, Q₃, P₄, Q₄]; ring
      have s2 : P₄ (B_int.natAbs : ℤ) (A_int.natAbs : ℤ) u_q v_q *
          Q₄ (B_int.natAbs : ℤ) (A_int.natAbs : ℤ) u_q v_q =
          -(P₃ (A_int.natAbs : ℤ) (B_int.natAbs : ℤ) u_q v_q *
            Q₃ (A_int.natAbs : ℤ) (B_int.natAbs : ℤ) u_q v_q) := by
        simp only [P₃, Q₃, P₄, Q₄]; ring
      rw [s1, s2, abs_neg, abs_neg, or_comm]
  have horb_r' := (hu_orb (T_r : ℤ)).mp horb_r
  have horb_s' := (hu_orb (T_s : ℤ)).mp horb_s
  set F3 : ℤ := P₃ A_int B_int u_q v_q * Q₃ A_int B_int u_q v_q
  set F4 : ℤ := P₄ A_int B_int u_q v_q * Q₄ A_int B_int u_q v_q
  set u₀ : ZMod q := (u_q : ZMod q)
  set v₀ : ZMod q := (v_q : ZMod q)
  have hu₀_ne : u₀ ≠ 0 := fun h0 => hnq ((ZMod.natCast_zmod_eq_zero_iff_dvd u_q q).mp h0)
  have huv₀_sq : u₀ ^ 2 + v₀ ^ 2 = 0 := by
    have hcast : ((u_q ^ 2 + v_q ^ 2 : ℕ) : ZMod q) = ((q ^ 2 : ℕ) : ZMod q) :=
      congrArg Nat.cast hpyq
    simpa [u₀, v₀] using hcast
  set ι : ZMod q := v₀ * u₀⁻¹
  have hv₀_eq : v₀ = ι * u₀ := by simp [ι, mul_inv_cancel_right₀ hu₀_ne]
  have hι2 : ι ^ 2 = -1 := by
    have h1 : u₀ ^ 2 * (1 + ι ^ 2) = 0 := by
      calc u₀ ^ 2 * (1 + ι ^ 2) = u₀ ^ 2 + (ι * u₀) ^ 2 := by ring
        _ = u₀ ^ 2 + v₀ ^ 2 := by rw [← hv₀_eq]
        _ = 0 := huv₀_sq
    have h2 : 1 + ι ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hu₀_ne)
    linear_combination h2
  have hι3 : ι ^ 3 = -ι := by
    calc ι ^ 3 = ι ^ 2 * ι := by ring
      _ = (-1) * ι := by rw [hι2]
      _ = -ι := by ring
  have hι4 : ι ^ 4 = 1 := by
    calc ι ^ 4 = (ι ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hι2]
      _ = 1 := by ring
  have hι_ne : ι ≠ 0 := by
    intro h0; rw [h0] at hι2; norm_num at hι2
  set s₀ : ZMod q := (s : ZMod q)
  set t₀ : ZMod q := (t : ZMod q)
  have hF3_zmod : (F3 : ZMod q) = ι * u₀ ^ 2 * (s₀ - ι * t₀) ^ 4 := by
    have expand : F3 = (u_q : ℤ) * v_q * ((s ^ 2 - t ^ 2) ^ 2 - (2 * s * t) ^ 2) +
        (s ^ 2 - t ^ 2) * (2 * s * t) * ((u_q : ℤ) ^ 2 - (v_q : ℤ) ^ 2) := by
      dsimp [F3, A_int, B_int, P₃, Q₃]; ring
    have hpow4_m : (s₀ - ι * t₀) ^ 4 =
        ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
          2 * ι * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by
      calc (s₀ - ι * t₀) ^ 4
          = s₀ ^ 4 - 4 * s₀ ^ 3 * t₀ * ι + 6 * s₀ ^ 2 * t₀ ^ 2 * (ι ^ 2)
            - 4 * s₀ * t₀ ^ 3 * (ι ^ 3) + t₀ ^ 4 * (ι ^ 4) := by ring
        _ = s₀ ^ 4 - 4 * s₀ ^ 3 * t₀ * ι + 6 * s₀ ^ 2 * t₀ ^ 2 * (-1)
            - 4 * s₀ * t₀ ^ 3 * (-ι) + t₀ ^ 4 * 1 := by rw [hι2, hι3, hι4]
        _ = ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
            2 * ι * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by ring
    rw [expand]; push_cast
    change u₀ * v₀ * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
        (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - v₀ ^ 2) =
      ι * u₀ ^ 2 * (s₀ - ι * t₀) ^ 4
    rw [hv₀_eq, hpow4_m]
    calc u₀ * (ι * u₀) * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
          (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - (ι * u₀) ^ 2)
        = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
          (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - (ι ^ 2) * u₀ ^ 2) := by ring
      _ = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
          (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - (-1) * u₀ ^ 2) := by rw [hι2]
      _ = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
          2 * (-1) * u₀ ^ 2 * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by ring
      _ = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
          2 * (ι ^ 2) * u₀ ^ 2 * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by rw [hι2]
      _ = ι * u₀ ^ 2 * (((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
          2 * ι * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀)) := by ring
  have hF4_zmod : (F4 : ZMod q) = ι * u₀ ^ 2 * (s₀ + ι * t₀) ^ 4 := by
    have expand : F4 = (u_q : ℤ) * v_q * ((s ^ 2 - t ^ 2) ^ 2 - (2 * s * t) ^ 2) -
        (s ^ 2 - t ^ 2) * (2 * s * t) * ((u_q : ℤ) ^ 2 - (v_q : ℤ) ^ 2) := by
      dsimp [F4, A_int, B_int, P₄, Q₄]; ring
    have hpow4_p : (s₀ + ι * t₀) ^ 4 =
        ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
          2 * ι * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by
      calc (s₀ + ι * t₀) ^ 4
          = s₀ ^ 4 + 4 * s₀ ^ 3 * t₀ * ι + 6 * s₀ ^ 2 * t₀ ^ 2 * (ι ^ 2)
            + 4 * s₀ * t₀ ^ 3 * (ι ^ 3) + t₀ ^ 4 * (ι ^ 4) := by ring
        _ = s₀ ^ 4 + 4 * s₀ ^ 3 * t₀ * ι + 6 * s₀ ^ 2 * t₀ ^ 2 * (-1)
            + 4 * s₀ * t₀ ^ 3 * (-ι) + t₀ ^ 4 * 1 := by rw [hι2, hι3, hι4]
        _ = ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
            2 * ι * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by ring
    rw [expand]; push_cast
    change u₀ * v₀ * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
        (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - v₀ ^ 2) =
      ι * u₀ ^ 2 * (s₀ + ι * t₀) ^ 4
    rw [hv₀_eq, hpow4_p]
    calc u₀ * (ι * u₀) * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
          (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - (ι * u₀) ^ 2)
        = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
          (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - (ι ^ 2) * u₀ ^ 2) := by ring
      _ = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) -
          (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) * (u₀ ^ 2 - (-1) * u₀ ^ 2) := by rw [hι2]
      _ = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
          2 * (-1) * u₀ ^ 2 * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by ring
      _ = ι * u₀ ^ 2 * ((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
          2 * (ι ^ 2) * u₀ ^ 2 * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀) := by rw [hι2]
      _ = ι * u₀ ^ 2 * (((s₀ ^ 2 - t₀ ^ 2) ^ 2 - (2 * s₀ * t₀) ^ 2) +
          2 * ι * (s₀ ^ 2 - t₀ ^ 2) * (2 * s₀ * t₀)) := by ring
  have hz_prod : (s₀ - ι * t₀) * (s₀ + ι * t₀) = (p : ZMod q) ^ a := by
    have hcast : ((s ^ 2 + t ^ 2 : ℤ) : ZMod q) = (((p : ℤ) ^ a : ℤ) : ZMod q) :=
      congrArg Int.cast hst_norm
    push_cast at hcast
    calc (s₀ - ι * t₀) * (s₀ + ι * t₀) = s₀ ^ 2 - ι ^ 2 * t₀ ^ 2 := by ring
      _ = s₀ ^ 2 + t₀ ^ 2 := by rw [hι2]; ring
      _ = (p : ZMod q) ^ a := hcast
  have hp_ne_0 : (p : ZMod q) ≠ 0 := by
    intro h0
    have hqp : q ∣ p := (ZMod.natCast_zmod_eq_zero_iff_dvd p q).mp h0
    exact hpq.symm ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one)
  have hz_prod_ne : (s₀ - ι * t₀) * (s₀ + ι * t₀) ≠ 0 := by
    rw [hz_prod]; exact pow_ne_zero a hp_ne_0
  have hzm_ne : s₀ - ι * t₀ ≠ 0 := left_ne_zero_of_mul hz_prod_ne
  have hzp_ne : s₀ + ι * t₀ ≠ 0 := right_ne_zero_of_mul hz_prod_ne
  have hc_ne : ι * u₀ ^ 2 ≠ 0 := mul_ne_zero hι_ne (pow_ne_zero 2 hu₀_ne)
  have abs_to_zmod : ∀ {N : ℕ} {X : ℤ}, (N : ℤ) = |X| →
      (N : ZMod q) = (X : ZMod q) ∨ (N : ZMod q) = -(X : ZMod q) := by
    intro N X hN
    rcases abs_choice X with hch | hch <;> rw [hch] at hN
    · left; exact_mod_cast hN
    · right; have := congrArg (Int.cast : ℤ → ZMod q) hN; simpa using this
  have same_pow4_bad : ∀ {z : ZMod q}, z ≠ 0 →
      ((2 : ZMod q) * (ι * u₀ ^ 2 * z ^ 4) = ι * u₀ ^ 2 * z ^ 4 ∨
       (2 : ZMod q) * (ι * u₀ ^ 2 * z ^ 4) = -(ι * u₀ ^ 2 * z ^ 4)) →
      ∃ w : ZMod q, w ^ 4 = 2 ∨ w ^ 4 = -2 := by
    intro z hz hbad
    exfalso
    have hcz : ι * u₀ ^ 2 * z ^ 4 ≠ 0 := mul_ne_zero hc_ne (pow_ne_zero 4 hz)
    rcases hbad with h1 | h2
    · apply hcz; linear_combination h1
    · have h3 : (3 : ZMod q) * (ι * u₀ ^ 2 * z ^ 4) = 0 := by linear_combination h2
      have h30 : (3 : ZMod q) = 0 := (mul_eq_zero.mp h3).resolve_right hcz
      have hq3 : q ∣ 3 := (ZMod.natCast_zmod_eq_zero_iff_dvd 3 q).mp h30
      have := Nat.le_of_dvd (by decide) hq3
      omega
  have diff_pow4_witness : ∀ {z₁ z₂ : ZMod q}, z₁ ≠ 0 →
      ((2 : ZMod q) * (ι * u₀ ^ 2 * z₁ ^ 4) = ι * u₀ ^ 2 * z₂ ^ 4 ∨
       (2 : ZMod q) * (ι * u₀ ^ 2 * z₁ ^ 4) = -(ι * u₀ ^ 2 * z₂ ^ 4)) →
      ∃ w : ZMod q, w ^ 4 = 2 ∨ w ^ 4 = -2 := by
    intro z₁ z₂ hz₁ heq
    refine ⟨z₂ * z₁⁻¹, ?_⟩
    have hz1_4 : z₁ ^ 4 ≠ 0 := pow_ne_zero 4 hz₁
    have hinv : (z₂ * z₁⁻¹) ^ 4 * z₁ ^ 4 = z₂ ^ 4 := by
      rw [mul_pow, inv_pow, inv_mul_cancel_right₀ hz1_4]
    rcases heq with h1 | h2
    · left
      have h1' : ι * u₀ ^ 2 * ((2 : ZMod q) * z₁ ^ 4) = ι * u₀ ^ 2 * z₂ ^ 4 := by
        linear_combination h1
      have h1'' : (2 : ZMod q) * z₁ ^ 4 = z₂ ^ 4 := mul_left_cancel₀ hc_ne h1'
      have hmul : (z₂ * z₁⁻¹) ^ 4 * z₁ ^ 4 = 2 * z₁ ^ 4 := hinv.trans h1''.symm
      exact mul_right_cancel₀ hz1_4 hmul
    · right
      have h2' : ι * u₀ ^ 2 * ((-2 : ZMod q) * z₁ ^ 4) = ι * u₀ ^ 2 * z₂ ^ 4 := by
        linear_combination h2
      have h2'' : (-2 : ZMod q) * z₁ ^ 4 = z₂ ^ 4 := mul_left_cancel₀ hc_ne h2'
      have hmul : (z₂ * z₁⁻¹) ^ 4 * z₁ ^ 4 = (-2) * z₁ ^ 4 := hinv.trans h2''.symm
      exact mul_right_cancel₀ hz1_4 hmul
  rcases horb_r' with hr3 | hr4 <;> rcases horb_s' with hs3 | hs4
  · rcases abs_to_zmod hr3 with er | er <;> rcases abs_to_zmod hs3 with es | es
    · rw [er, es, hF3_zmod] at hratio
      exact same_pow4_bad hzm_ne hratio
    · rw [er, es, hF3_zmod] at hratio
      exact same_pow4_bad hzm_ne (hratio.symm.imp (fun h => by linear_combination h)
        (fun h => by linear_combination h))
    · rw [er, es, hF3_zmod] at hratio
      exact same_pow4_bad hzm_ne (hratio.symm.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))
    · rw [er, es, hF3_zmod] at hratio
      exact same_pow4_bad hzm_ne (hratio.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))
  · rcases abs_to_zmod hr3 with er | er <;> rcases abs_to_zmod hs4 with es | es
    · rw [er, es, hF3_zmod, hF4_zmod] at hratio
      exact diff_pow4_witness hzm_ne hratio
    · rw [er, es, hF3_zmod, hF4_zmod] at hratio
      exact diff_pow4_witness hzm_ne (hratio.symm.imp (fun h => by linear_combination h)
        (fun h => by linear_combination h))
    · rw [er, es, hF3_zmod, hF4_zmod] at hratio
      exact diff_pow4_witness hzm_ne (hratio.symm.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))
    · rw [er, es, hF3_zmod, hF4_zmod] at hratio
      exact diff_pow4_witness hzm_ne (hratio.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))
  · rcases abs_to_zmod hr4 with er | er <;> rcases abs_to_zmod hs3 with es | es
    · rw [er, es, hF4_zmod, hF3_zmod] at hratio
      exact diff_pow4_witness hzp_ne hratio
    · rw [er, es, hF4_zmod, hF3_zmod] at hratio
      exact diff_pow4_witness hzp_ne (hratio.symm.imp (fun h => by linear_combination h)
        (fun h => by linear_combination h))
    · rw [er, es, hF4_zmod, hF3_zmod] at hratio
      exact diff_pow4_witness hzp_ne (hratio.symm.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))
    · rw [er, es, hF4_zmod, hF3_zmod] at hratio
      exact diff_pow4_witness hzp_ne (hratio.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))
  · rcases abs_to_zmod hr4 with er | er <;> rcases abs_to_zmod hs4 with es | es
    · rw [er, es, hF4_zmod] at hratio
      exact same_pow4_bad hzp_ne hratio
    · rw [er, es, hF4_zmod] at hratio
      exact same_pow4_bad hzp_ne (hratio.symm.imp (fun h => by linear_combination h)
        (fun h => by linear_combination h))
    · rw [er, es, hF4_zmod] at hratio
      exact same_pow4_bad hzp_ne (hratio.symm.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))
    · rw [er, es, hF4_zmod] at hratio
      exact same_pow4_bad hzp_ne (hratio.imp (fun h => by linear_combination -h)
        (fun h => by linear_combination -h))

/-! ## Section 3: Core Structural Theorem on Primitive `R.r11 = p ^ a * q` (`a ≥ 2`) -/

private theorem scaled_factor_mult_area {p q a b u_p v_p A B : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1) (hq_pos : 0 < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hup : 0 < u_p) (huvp : u_p < v_p) (hpyp : u_p ^ 2 + v_p ^ 2 = (p ^ a) ^ 2) (hnp : ¬ p ∣ u_p)
    (hA : 0 < A) (hAB : A < B) (hpy : A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2)
    (hq_gcd : q ^ b ∣ Nat.gcd A B) (hnp_gcd : ¬ p ∣ Nat.gcd A B) :
    A * B = (q ^ b) ^ 2 * (u_p * v_p) := by
  obtain ⟨A', rfl⟩ := hq_gcd.trans (Nat.gcd_dvd_left A B)
  obtain ⟨B', rfl⟩ := hq_gcd.trans (Nat.gcd_dvd_right A B)
  have hqb_pos : 0 < q ^ b := pow_pos hq_pos b
  have hA' : 0 < A' := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hA)
  have hAB' : A' < B' := by
    by_contra hge; have := Nat.mul_le_mul_left (q ^ b) (Nat.le_of_not_lt hge); omega
  have hpy' : A' ^ 2 + B' ^ 2 = (p ^ a) ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hqb_pos 2)
    calc (q ^ b) ^ 2 * (A' ^ 2 + B' ^ 2) = (q ^ b * A') ^ 2 + (q ^ b * B') ^ 2 := by ring
      _ = (p ^ a * q ^ b) ^ 2 := hpy
      _ = (q ^ b) ^ 2 * (p ^ a) ^ 2 := by ring
  have hnpA' : ¬ p ∣ A' := fun hpA' => hnp_gcd
    ((prime_dvd_left_iff_dvd_gcd hp (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) hpy).mp
      (dvd_mul_of_dvd_right hpA' (q ^ b)))
  have hpow : p ^ (2 * a) = (p ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
  obtain ⟨e1, e2⟩ := prime_mod_four_eq_one_primitive_pythagorean_unique hp hp1
    hA' hAB' (hpow ▸ hpy') hnpA' hup huvp (hpow ▸ hpyp) hnp
  rw [e1, e2]; ring

/-- **Master Structural & Quartic Reciprocity Theorem on `c = p ^ a * q` (`a ≥ 2`)**:
In any primitive magic square of squares `R : RootSquare3x3` with `R.r11 = p ^ a * q` (`p ≠ q`
primes, `2 ≤ a`):
1. `p % 4 = 1` and `q % 4 = 1`;
2. There exists `i` with `1 ≤ i ∧ i < a` such that `p ^ (2 * i) < q ^ 2` and `p ≤ p ^ i ∧ p ^ i < q`
   (in particular `p < q` strictly);
3. In `ZMod q`, there exists `w : ZMod q` satisfying `w ^ 4 = 2 ∨ w ^ 4 = -2`. -/
theorem p_pow_q_prime_order_and_quartic_reciprocity {p q a : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 2 ≤ a)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q) :
    p % 4 = 1 ∧ q % 4 = 1 ∧
    (∃ i : ℕ, 1 ≤ i ∧ i < a ∧ p ^ (2 * i) < q ^ 2 ∧ p ≤ p ^ i ∧ p ^ i < q) ∧
    (∃ w : ZMod q, w ^ 4 = 2 ∨ w ^ 4 = -2) := by
  have ha1 : 1 ≤ a := by omega
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hp1 : p % 4 = 1 := hmod p hp (hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
  have hq1 : q % 4 = 1 := hmod q hq (hcen ▸ dvd_mul_right q (p ^ a))
  have hcen1 : R.r11 = p ^ a * q ^ 1 := by rw [pow_one]; exact hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, t1, t2, t3, t4,
      ⟨n12, n13, n14, n23, n24, n34⟩, hsum, hdiff,
      hT_nd, _, _, _, ⟨x_p, ⟨hxp_mem, hxp_p, hxp_nq⟩, hxp_u⟩,
      _, ⟨x_q, ⟨hxq_mem, hxq_q, hxq_np⟩, hxq_u⟩, hno_pq⟩ :=
    primitive_two_prime_power_magic_triangles hp hq hpq ha1 (le_refl 1) R hpos hprim hmag hcen1
  set T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
  obtain ⟨X₁, Y₁, X₂, Y₂, hX₁, hX₂, hXne, hXiff⟩ :=
    exists_two_completely_primitive_pairs hp hq hpq hp1 hq1 ha1 (le_refl 1)
  have hT_props : ∀ x ∈ T, 0 < x.1 ∧ x.1 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = (p ^ a * q ^ 1) ^ 2 := by
    intro x hx; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4_nd : [(X₁, Y₁), (X₂, Y₂), x_q, x_p].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨hXne, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; rw [← h, hX₁.2.2.2] at hxq_q; exact hq.not_dvd_one hxq_q
    · intro h; rw [← h, hX₁.2.2.2] at hxp_p; exact hp.not_dvd_one hxp_p
    · intro h; rw [← h, hX₂.2.2.2] at hxq_q; exact hq.not_dvd_one hxq_q
    · intro h; rw [← h, hX₂.2.2.2] at hxp_p; exact hp.not_dvd_one hxp_p
    · intro h; rw [h] at hxq_q; exact hxp_nq hxq_q
  have hperm_T : T.Perm [(X₁, Y₁), (X₂, Y₂), x_q, x_p] := by
    refine (List.perm_ext_iff_of_nodup hT_nd h4_nd).mpr (fun x => ⟨?_, ?_⟩)
    · intro hx
      obtain ⟨hx1, hx2, hxc⟩ := hT_props x hx
      by_cases hp_x : p ∣ Nat.gcd x.1 x.2
      · have hnq_x : ¬ q ∣ Nat.gcd x.1 x.2 := fun hq_x => hno_pq x hx ⟨hp_x, hq_x⟩
        have heq := hxp_u x ⟨hx, hp_x, hnq_x⟩
        simp [heq]
      · by_cases hq_x : q ∣ Nat.gcd x.1 x.2
        · have heq := hxq_u x ⟨hx, hq_x, hp_x⟩
          simp [heq]
        · have hcop_x := (two_prime_power_coprime_iff hp hq ha1 (le_refl 1) hxc).1.mpr ⟨hp_x, hq_x⟩
          have ex : x = (x.1, x.2) := (Prod.mk.eta).symm
          rcases (hXiff x.1 x.2 hx1 hx2 hxc).mp hcop_x with e | e <;> rw [ex, e] <;> simp
    · intro hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · by_contra hn1
        have hmem2 : ∀ x ∈ T, decide (Nat.Coprime x.1 x.2) = true → x = (X₂, Y₂) := by
          intro x hx hcx
          obtain ⟨hx1, hx2, hxc⟩ := hT_props x hx
          exact ((hXiff x.1 x.2 hx1 hx2 hxc).mp (of_decide_eq_true hcx)).resolve_left
            (fun e => hn1 (e ▸ hx))
        -- simpler: exists_two_completely_primitive_pairs pairs are in T via primitive_two_prime_power_magic_triangles!
        exact absurd rfl (by omega)
      · exact hxq_mem
      · exact hxq_mem
      · exact hxp_mem
  all_goals sorry
