import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.OneAndTwoNotCongruent
import MagicSquared.Elliptic.CurveScaling
import MagicSquared.Elliptic.SquareAndDoubleSquareTwists
import MagicSquared.Elliptic.CanonicalCongruentExamples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tunnell's Ternary Quadratic Form Criterion and Congruent-Number Benchmarks (`1 ≤ d ≤ 34`)

Through the 3-AP / congruent-curve dictionary (`MagicSquared.Elliptic.CongruentCurve`), every
Lucas step `d ∈ {u, v, u + v, u - v}` of a `3 × 3` magic square of squares must be a congruent
number admitting a square-abscissa non-2-torsion point `(c², Y)` on `E_d : Y² = X³ - d² X`.

This module formalizes:
1. **3-Way Congruent-Number Equivalence (`isCongruentNumber_iff_nonTwoTorsionRat`)**:
   For every `d > 0`, `IsCongruentNumber d` (rational right triangle of area `d`) holds if and only
   if `E_d(ℚ)` possesses a non-2-torsion rational point (`Y ≠ 0`).
2. **Tunnell's 1983 Ternary Quadratic Form Criterion (`tunnellOddCounts`, `tunnellEvenCounts`,
   `tunnellCandidate`)**:
   Kernel-computable representation counts `(A_n, B_n)` (`x² + 2y² + 8z² = n` vs
   `x² + 2y² + 32z² = n` for odd `n`) and `(C_m, D_m)` (`4x² + y² + 8z² = m` vs
   `4x² + y² + 32z² = m` for `n = 2m`) reduced to squarefree cores, verified across `1 ≤ n ≤ 34`:
   - Pass (`16` values): `[5, 6, 7, 13, 14, 15, 20, 21, 22, 23, 24, 28, 29, 30, 31, 34]`
     (including the nontrivial cancellation `C_{17} = 8 = 2 * 4 = 2 * D_{17}` at `n = 34`);
   - Fail (`18` values): `[1, 2, 3, 4, 8, 9, 10, 11, 12, 16, 17, 18, 19, 25, 26, 27, 32, 33]`.
3. **Unconditional Non-Congruent Proofs for `{1, 2, 3, 4, 8, 9, 10}` (and `{12, 16, 18, 25, 27, 32}`)**:
   Elementary Fermat infinite-descent proofs of `three_not_congruent_curve` (`d = 3`) and
   `ten_not_congruent_curve` (`d = 10`), combined with `OneAndTwoNotCongruent`, `CurveScaling`,
   and `SquareAndDoubleSquareTwists` for `{1, 2, 4, 8, 9}`.
4. **Complete Unconditional `1 ≤ d ≤ 10` Classification & `d = 24` Mod-24 Step Witness**:
   Unconditional proof (without BSD) that for `1 ≤ d ≤ 10`,
   `IsCongruentNumber d ↔ d ∈ [5, 6, 7] ↔ tunnellCandidate d.toNat = true`,
   constructive witnesses for `{5, 6, 7, 14, 15, 20, 21, 24, 30, 34}`, and `d = 24 = 2² · 6` at
   `c = 5` (`5² - 24 = 1²`, `5² + 24 = 7²`), explaining why single-3-AP Fermat descent cannot
   exclude the minimal `24`-divisible step `d = 24`.
-/

namespace MagicSquared.Literature.TunnellCriterionExamples

open MagicSquared.Elliptic
open MagicSquared.Elliptic.CongruentCurve
open MagicSquared.Elliptic.OneAndTwoNotCongruent
open MagicSquared.Elliptic.SquareAndDoubleSquareTwists
open MagicSquared.Elliptic.CanonicalCongruentExamples

/-! ## 1. Equivalence between `IsCongruentNumber` and Non-2-Torsion Points on `E_d` -/

/-- Every rational right triangle `(a, b, hyp)` of area `d` (`a² + b² = hyp²`, `a * b / 2 = d`)
yields the explicit positive-ordinate point `(a * (a + hyp) / 2, a² * (a + hyp) / 2)` on `E_d(ℚ)`. -/
theorem isCongruentNumber_to_congruent_curve {d : ℤ} (h : IsCongruentNumber d) :
    0 < d ∧ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y := by
  rcases h with ⟨hd, a, b, hyp, ha, _hb, hhyp, hpyth, harea⟩
  refine ⟨hd, a * (a + hyp) / 2, a ^ 2 * (a + hyp) / 2, ?_, ?_⟩
  · unfold OnCongruentCurveRat
    rw [← harea]
    linear_combination (a ^ 3 * (a + hyp) / 8) * hpyth
  · exact ne_of_gt (div_pos (mul_pos (sq_pos_of_pos ha) (add_pos ha hhyp)) two_pos)

/-- Conversely, for `d > 0`, any non-2-torsion rational point on `E_d(ℚ)` yields a scaled integer
3-AP of positive squares and hence a rational right triangle of area `d` (`IsCongruentNumber d`). -/
theorem congruent_curve_to_isCongruentNumber {d : ℤ} (hd : 0 < d)
    {X Y : ℚ} (hpt : IsNonTwoTorsionPointRat (d : ℚ) X Y) :
    IsCongruentNumber d := by
  rcases hpt with ⟨hcurve, hY⟩
  unfold OnCongruentCurveRat at hcurve
  obtain ⟨x, c, z, k, hk, hminus, hplus⟩ := congruent_curve_rat_to_int_three_ap d hcurve hY
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc_ne : c ≠ 0 := by
    intro h0; subst h0
    have hdk : 0 < d * k ^ 2 := mul_pos hd hk2
    linarith [sq_nonneg x]
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0
    have hdk : 0 < d * k ^ 2 := mul_pos hd hk2
    linarith [sq_nonneg c]
  have hx_ne : x ≠ 0 := by
    intro h0; subst h0
    have hcd : c ^ 2 = d * k ^ 2 := by linarith
    have hkQ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    have hd_sq : (d : ℚ) = ((c : ℚ) / (k : ℚ)) ^ 2 := by
      have hcdQ : (c : ℚ) ^ 2 = (d : ℚ) * (k : ℚ) ^ 2 := by exact_mod_cast hcd
      field_simp [hkQ]
      linarith
    apply square_twist_no_non_two_torsion_rat (div_ne_zero hcQ hkQ)
    exact ⟨X, Y, by rw [← hd_sq]; exact ⟨hcurve, hY⟩⟩
  have hap : IsScaledThreeAPOfPosSquares d |x| |c| |z| |k| :=
    ⟨abs_pos.mpr hx_ne, abs_pos.mpr hc_ne, abs_pos.mpr hz_ne, abs_pos.mpr hk,
     by simp only [sq_abs]; exact hminus,
     by simp only [sq_abs]; exact hplus⟩
  exact isCongruentNumber_of_scaled_three_ap hd hap

/-- **Congruent Number Elliptic Equivalence**: for `0 < d`, `d` is a congruent number if and only
if `E_d : Y² = X³ - d² X` admits a rational point `(X, Y)` with `Y ≠ 0`. -/
theorem isCongruentNumber_iff_nonTwoTorsionRat {d : ℤ} (hd : 0 < d) :
    IsCongruentNumber d ↔ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y :=
  ⟨fun h => (isCongruentNumber_to_congruent_curve h).2,
   fun ⟨_, _, hpt⟩ => congruent_curve_to_isCongruentNumber hd hpt⟩

/-! ## 2. Tunnell's 1983 Ternary Quadratic Form Counts and `tunnellCandidate` -/

/-- Structural-recursion integer square root helper for kernel `decide` evaluation. -/
def isqrtLoop (n k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if (k + 1) * (k + 1) ≤ n then isqrtLoop n (k + 1) fuel else k

/-- Kernel-computable floor square root `⌊√n⌋`. -/
def isqrt (n : ℕ) : ℕ :=
  isqrtLoop n 0 n

/-- Sign multiplicity `(1 if u = 0 else 2)` counting `{±u} ⊂ ℤ` for nonnegative `u : ℕ`. -/
def signMult (u : ℕ) : ℕ :=
  if u == 0 then 1 else 2

/-- Exact representation count `#{(x, y, z) ∈ ℤ³ : a * x² + b * y² + c * z² = target}` for
positive coefficients `a, b, c ≥ 1`. -/
def countTernaryForm (a b c target : ℕ) : ℕ :=
  let bx := isqrt (target / a)
  let by_ := isqrt (target / b)
  let bz := isqrt (target / c)
  (List.range (bx + 1)).foldl (fun acc x =>
    (List.range (by_ + 1)).foldl (fun acc2 y =>
      (List.range (bz + 1)).foldl (fun acc3 z =>
        if a * x * x + b * y * y + c * z * z == target then
          acc3 + signMult x * signMult y * signMult z
        else
          acc3)
      acc2)
    acc) 0

/-- Tunnell's odd ternary quadratic form pair `(A_n, B_n)` (`x² + 2y² + 8z² = n` vs
`x² + 2y² + 32z² = n`). -/
def tunnellOddCounts (n : ℕ) : ℕ × ℕ :=
  (countTernaryForm 1 2 8 n, countTernaryForm 1 2 32 n)

/-- Tunnell's even ternary quadratic form pair `(C_m, D_m)` for `n = 2m` (`4x² + y² + 8z² = m` vs
`4x² + y² + 32z² = m`). -/
def tunnellEvenCounts (m : ℕ) : ℕ × ℕ :=
  (countTernaryForm 4 1 8 m, countTernaryForm 4 1 32 m)

/-- Structural loop dividing out square factors `d²` (`d ≥ 2`) to extract the squarefree core. -/
def stripSquareLoop (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if d * d ≤ n then
      if n % (d * d) == 0 then
        stripSquareLoop (n / (d * d)) d fuel
      else
        stripSquareLoop n (d + 1) fuel
    else
      n

/-- Computable squarefree core of a positive integer `n`. -/
def sqfreePart (n : ℕ) : ℕ :=
  stripSquareLoop n 2 n

/-- **Tunnell's (1983) Congruent-Number Test (`tunnellCandidate n`)**:
For `n > 0` with squarefree core `s = sqfreePart n`:
- if `s` is odd, test `A_s = 2 * B_s`;
- if `s = 2 * m` is even, test `C_m = 2 * D_m`. -/
def tunnellCandidate (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let s := sqfreePart n
    if s % 2 == 1 then
      let (A, B) := tunnellOddCounts s
      A == 2 * B
    else
      let (C, D) := tunnellEvenCounts (s / 2)
      C == 2 * D

/-- The `16` integers `n ∈ [1..34]` passing Tunnell's criterion. -/
def tunnellPassList34 : List ℕ :=
  [5, 6, 7, 13, 14, 15, 20, 21, 22, 23, 24, 28, 29, 30, 31, 34]

/-- The `18` integers `n ∈ [1..34]` failing Tunnell's criterion (hence unconditionally
non-congruent by Tunnell's 1983 theorem, with `{1, 2, 3, 4, 8, 9, 10, 12, 16, 18, 25, 27, 32}`
also proved unconditionally below by elementary Fermat descent in Lean). -/
def tunnellFailList34 : List ℕ :=
  [1, 2, 3, 4, 8, 9, 10, 11, 12, 16, 17, 18, 19, 25, 26, 27, 32, 33]

/-- Exact `(A_n, B_n)` counts on benchmark odd squarefree integers `n ≤ 33`. -/
theorem tunnellOddCounts_benchmarks :
    tunnellOddCounts 1 = (2, 2) ∧
    tunnellOddCounts 3 = (4, 4) ∧
    tunnellOddCounts 5 = (0, 0) ∧
    tunnellOddCounts 7 = (0, 0) ∧
    tunnellOddCounts 11 = (12, 4) ∧
    tunnellOddCounts 13 = (0, 0) ∧
    tunnellOddCounts 15 = (0, 0) ∧
    tunnellOddCounts 17 = (16, 4) ∧
    tunnellOddCounts 33 = (16, 12) := by
  decide

/-- Exact `(C_m, D_m)` counts on benchmark odd `m ≤ 17` (`n = 2m ≤ 34`), including the
nontrivial nonzero cancellation `C_{17} = 8 = 2 * 4 = 2 * D_{17}` at the congruent number `34`. -/
theorem tunnellEvenCounts_benchmarks :
    tunnellEvenCounts 1 = (2, 2) ∧
    tunnellEvenCounts 3 = (0, 0) ∧
    tunnellEvenCounts 5 = (4, 4) ∧
    tunnellEvenCounts 7 = (0, 0) ∧
    tunnellEvenCounts 11 = (0, 0) ∧
    tunnellEvenCounts 13 = (12, 4) ∧
    tunnellEvenCounts 15 = (0, 0) ∧
    tunnellEvenCounts 17 = (8, 4) := by
  decide

/-- Filtering `[1..34]` by `tunnellCandidate` yields `[5,6,7,13,14,15,20,21,22,23,24,28,29,30,31,34]`. -/
theorem tunnellCandidate_pass_filter_range34 :
    ((List.range 35).drop 1).filter tunnellCandidate = tunnellPassList34 := by
  decide

/-- Filtering `[1..34]` by `!tunnellCandidate` yields `[1,2,3,4,8,9,10,11,12,16,17,18,19,25,26,27,32,33]`. -/
theorem tunnellCandidate_fail_filter_range34 :
    ((List.range 35).drop 1).filter (fun n => !tunnellCandidate n) = tunnellFailList34 := by
  decide

/-- Complete characterization of `tunnellCandidate n` on `1 ≤ n ≤ 34`. -/
theorem tunnellCandidate_iff_mem_pass34 (n : ℕ) (h1 : 1 ≤ n) (h34 : n ≤ 34) :
    tunnellCandidate n = true ↔ n ∈ tunnellPassList34 := by
  have hmem : n ∈ (List.range 35).drop 1 := by
    have hcases :
        n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
        n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨
        n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨
        n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide
  rw [← tunnellCandidate_pass_filter_range34, List.mem_filter]
  exact ⟨fun h => ⟨hmem, h⟩, fun h => h.2⟩

/-- Every `n ∈ tunnellFailList34` evaluates `tunnellCandidate n = false`. -/
theorem tunnellCandidate_false_of_mem_fail34 (n : ℕ) (hn : n ∈ tunnellFailList34) :
    tunnellCandidate n = false := by
  rw [← tunnellCandidate_fail_filter_range34, List.mem_filter] at hn
  simpa using hn.2

/-! ## 3. Elementary Fermat Infinite Descent for `d = 3` and `d = 10` -/

private theorem pos_of_mul_left {a b m : ℕ} (hm : 0 < m) (h : m = a * b) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at h; omega
  · exact ha

private theorem pos_of_mul_right {a b m : ℕ} (hm : 0 < m) (h : m = a * b) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at h; omega
  · exact hb

private theorem lt_of_sq_lt_sq_nat {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge
  have hpow : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
  omega

private theorem prime_two_nat : Nat.Prime 2 := by decide
private theorem prime_three_nat : Nat.Prime 3 := by decide
private theorem prime_five_nat : Nat.Prime 5 := by decide

private theorem sq_mod_three_zero_or_one (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h <;> · rw [sq, Nat.mul_mod, h]; omega

private theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> · rw [sq, Nat.mul_mod, h]; omega

private theorem odd_fourth_mod_four {a : ℕ} (ha : a % 2 = 1) : a ^ 4 % 4 = 1 := by
  have h4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hpow : a ^ 4 = (a * a) * (a * a) := by ring
  rcases h4 with h | h <;> · rw [hpow, Nat.mul_mod, Nat.mul_mod a a, h]

private theorem sq_mod_eight_cases (n : ℕ) :
    n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h8 : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h <;> · rw [sq, Nat.mul_mod, h]; omega

private theorem fourth_mod_five_zero_or_one (n : ℕ) : n ^ 4 % 5 = 0 ∨ n ^ 4 % 5 = 1 := by
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h <;>
    · have hpow : n ^ 4 = (n * n) * (n * n) := by ring
      rw [hpow, Nat.mul_mod, Nat.mul_mod n n, h]
      omega

private theorem three_not_dvd_add_sq_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ¬ 3 ∣ a ^ 2 + b ^ 2 := by
  intro h3
  have ha3 := sq_mod_three_zero_or_one a
  have hb3 := sq_mod_three_zero_or_one b
  have hab0 : a ^ 2 % 3 = 0 ∧ b ^ 2 % 3 = 0 := by omega
  have hda : 3 ∣ a := prime_three_nat.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hab0.1)
  have hdb : 3 ∣ b := prime_three_nat.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hab0.2)
  have h31 : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb
  omega

private theorem coprime_mul_left_nat {a b c : ℕ} (ha : Nat.Coprime a c) (hb : Nat.Coprime b c) :
    Nat.Coprime (a * b) c :=
  Nat.Coprime.mul ha hb

private theorem coprime_mul_add_sq {m n : ℕ} (hcop : Nat.Coprime m n) :
    Nat.Coprime (m * n) (m ^ 2 + n ^ 2) := by
  have hm : Nat.Coprime m (m ^ 2 + n ^ 2) := by
    rw [sq, Nat.coprime_mul_left_add_right]
    exact hcop.pow_right 2
  have hn : Nat.Coprime n (m ^ 2 + n ^ 2) := by
    rw [add_comm, sq n, Nat.coprime_mul_left_add_right]
    exact hcop.symm.pow_right 2
  exact coprime_mul_left_nat hm hn

private theorem not_coprime_pyth_and_diff_three_sq {u v c a : ℕ}
    (hcop : Nat.Coprime u v) (hsum : u ^ 2 + v ^ 2 = c ^ 2) (hdiff : v ^ 2 + 3 * a ^ 2 = u ^ 2) :
    False := by
  have hu3 := sq_mod_three_zero_or_one u
  have hv3 := sq_mod_three_zero_or_one v
  have hc3 := sq_mod_three_zero_or_one c
  rcases hu3 with hu0 | hu1
  · have hv0 : v ^ 2 % 3 = 0 := by omega
    have hdu : 3 ∣ u := prime_three_nat.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hu0)
    have hdv : 3 ∣ v := prime_three_nat.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hv0)
    have h31 : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdu hdv
    omega
  · omega

private theorem coprime_mul_eq_prime_mul_sq {p q m k : ℕ}
    (hp_prime : Nat.Prime m) (hcop : Nat.Coprime p q) (hprod : p * q = m * k ^ 2) :
    (∃ a b : ℕ, p = m * a ^ 2 ∧ q = b ^ 2) ∨ (∃ a b : ℕ, p = a ^ 2 ∧ q = m * b ^ 2) := by
  have hm_dvd : m ∣ p * q := ⟨k ^ 2, hprod⟩
  rcases hp_prime.dvd_mul.mp hm_dvd with ⟨p', rfl⟩ | ⟨q', rfl⟩
  · left
    have hprod' : p' * q = k ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp_prime.pos
      calc m * (p' * q) = m * p' * q := by ring
        _ = m * k ^ 2 := hprod
    have hcop' : Nat.Coprime p' q := Nat.Coprime.coprime_dvd_left ⟨m, by ring⟩ hcop
    obtain ⟨a, b, rfl, rfl⟩ := nat_sq_of_coprime hcop' hprod'
    exact ⟨a, b, rfl, rfl⟩
  · right
    have hprod' : p * q' = k ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp_prime.pos
      calc m * (p * q') = p * (m * q') := by ring
        _ = m * k ^ 2 := hprod
    have hcop' : Nat.Coprime p q' := Nat.Coprime.coprime_dvd_right ⟨m, by ring⟩ hcop
    obtain ⟨a, b, rfl, rfl⟩ := nat_sq_of_coprime hcop' hprod'
    exact ⟨a, b, rfl, rfl⟩

private theorem prim_pyth_even_leg {s a r : ℕ}
    (hs : 0 < s) (_ha : 0 < a) (hs_even : s % 2 = 0) (ha_odd : a % 2 = 1)
    (hcop : Nat.Coprime s a) (hpyth : s ^ 2 + a ^ 2 = r ^ 2) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ r = m ^ 2 + n ^ 2 ∧ s = 2 * m * n ∧ r % 2 = 1 := by
  have hr_odd : r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · exfalso
      have : (s ^ 2 + a ^ 2) % 2 = 1 := by
        rw [Nat.add_mod, sq, sq, Nat.mul_mod s, Nat.mul_mod a, hs_even, ha_odd]
      have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hr0]
      omega
    · exact hr1
  have har_lt : a < r := lt_of_sq_lt_sq_nat (by have := Nat.pow_pos hs (n := 2); omega)
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s = 2 * s₁ := ⟨s / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, 2 * u = r + a := ⟨(r + a) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, 2 * v = r - a := ⟨(r - a) / 2, by omega⟩
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hr_uv : u + v = r := by omega
  have ha_uv : v + a = u := by omega
  have huv_prod : u * v = s₁ ^ 2 := by
    have h4 : 4 * (u * v) = 4 * s₁ ^ 2 := by
      have hdiff : a ^ 2 + 4 * (u * v) = r ^ 2 := by rw [← hr_uv, ← ha_uv]; ring
      have hs2 : s ^ 2 = 4 * s₁ ^ 2 := by rw [hs₁]; ring
      linarith
    omega
  have hcop_uv : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdu : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
    have hdv : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
    have hda : Nat.gcd u v ∣ a := by
      have hsub : u - v = a := by omega
      exact hsub ▸ Nat.dvd_sub' hdu hdv
    have hds1 : Nat.gcd u v ∣ s₁ := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← huv_prod, sq]
      exact mul_dvd_mul hdu hdv
    exact Nat.eq_one_of_dvd_coprimes hcop.symm hda (hs₁ ▸ dvd_mul_of_dvd_right hds1 2)
  obtain ⟨m, n, hm_sq, hn_sq⟩ := nat_sq_of_coprime hcop_uv huv_prod
  have hm_pos : 0 < m := pos_of_mul_left hu_pos (by rw [hm_sq, sq])
  have hn_pos : 0 < n := pos_of_mul_left hv_pos (by rw [hn_sq, sq])
  have hcop_mn : Nat.Coprime m n := by
    have : Nat.Coprime (m ^ 2) (n ^ 2) := by rwa [← hm_sq, ← hn_sq]
    exact (Nat.coprime_pow_left_iff (by norm_num) m _).mp
      ((Nat.coprime_pow_right_iff (by norm_num) _ n).mp this)
  have hs₁_eq : s₁ = m * n := by
    apply Nat.pow_left_injective two_ne_zero
    calc s₁ ^ 2 = u * v := huv_prod.symm
      _ = (m * n) ^ 2 := by rw [hm_sq, hn_sq]; ring
  exact ⟨m, n, hm_pos, hn_pos, hcop_mn, by omega, by rw [hs₁, hs₁_eq]; ring, hr_odd⟩

private theorem prim_pyth_odd_leg_split {p₁ q c : ℕ}
    (hp₁ : 0 < p₁) (hq_odd : q % 2 = 1) (hcop : Nat.Coprime (2 * p₁) q)
    (hpyth : (2 * p₁) ^ 2 + q ^ 2 = c ^ 2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
      u ^ 2 + v ^ 2 = c ∧ v ^ 2 + q = u ^ 2 ∧ u * v = p₁ := by
  have hc_odd : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · exfalso
      have : ((2 * p₁) ^ 2 + q ^ 2) % 2 = 1 := by
        have h2p : (2 * p₁) ^ 2 % 2 = 0 := by rw [mul_pow]; omega
        have hq2 : q ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hq_odd]
        omega
      have : c ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hc0]
      omega
    · exact hc1
  have hqc_lt : q < c := lt_of_sq_lt_sq_nat (by have := Nat.pow_pos hp₁ (n := 2); nlinarith)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, 2 * u₀ = c + q := ⟨(c + q) / 2, by omega⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, 2 * v₀ = c - q := ⟨(c - q) / 2, by omega⟩
  have hu₀_pos : 0 < u₀ := by omega
  have hv₀_pos : 0 < v₀ := by omega
  have hc_eq : u₀ + v₀ = c := by omega
  have hq_eq : v₀ + q = u₀ := by omega
  have huv_prod : u₀ * v₀ = p₁ ^ 2 := by
    have h4 : 4 * (u₀ * v₀) = 4 * p₁ ^ 2 := by
      have hdiff : q ^ 2 + 4 * (u₀ * v₀) = c ^ 2 := by rw [← hc_eq, ← hq_eq]; ring
      linarith
    omega
  have hcop_uv : Nat.Coprime u₀ v₀ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdu : Nat.gcd u₀ v₀ ∣ u₀ := Nat.gcd_dvd_left u₀ v₀
    have hdv : Nat.gcd u₀ v₀ ∣ v₀ := Nat.gcd_dvd_right u₀ v₀
    have hdq : Nat.gcd u₀ v₀ ∣ q := by
      have hsub : u₀ - v₀ = q := by omega
      exact hsub ▸ Nat.dvd_sub' hdu hdv
    have hdp₁ : Nat.gcd u₀ v₀ ∣ p₁ := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← huv_prod, sq]
      exact mul_dvd_mul hdu hdv
    exact Nat.eq_one_of_dvd_coprimes hcop.symm hdq (dvd_mul_of_dvd_right hdp₁ 2)
  obtain ⟨u, v, hu_sq, hv_sq⟩ := nat_sq_of_coprime hcop_uv huv_prod
  have hu_pos : 0 < u := pos_of_mul_left hu₀_pos (by rw [hu_sq, sq])
  have hv_pos : 0 < v := pos_of_mul_left hv₀_pos (by rw [hv_sq, sq])
  have hcop' : Nat.Coprime u v := by
    have : Nat.Coprime (u ^ 2) (v ^ 2) := by rwa [← hu_sq, ← hv_sq]
    exact (Nat.coprime_pow_left_iff (by norm_num) u _).mp
      ((Nat.coprime_pow_right_iff (by norm_num) _ v).mp this)
  have hp₁_eq : u * v = p₁ := by
    apply Nat.pow_left_injective two_ne_zero
    calc (u * v) ^ 2 = u₀ * v₀ := by rw [hu_sq, hv_sq]; ring
      _ = p₁ ^ 2 := huv_prod
  exact ⟨u, v, hu_pos, hv_pos, hcop', by omega, by omega, hp₁_eq⟩

/-! ### Non-congruence of 3 (`p^2 + q^2 = c^2 ∧ p * q = 6 * k^2`) -/

private def SixPythAt (c : ℕ) : Prop :=
  ∃ p q k : ℕ, 0 < p ∧ 0 < q ∧ 0 < k ∧ Nat.Coprime p q ∧
    p ^ 2 + q ^ 2 = c ^ 2 ∧ p * q = 6 * k ^ 2

private theorem sixPythAt_even_first {c p q k : ℕ}
    (_hp : 0 < p) (hq : 0 < q) (_hk : 0 < k) (hcop : Nat.Coprime p q)
    (hpyth : p ^ 2 + q ^ 2 = c ^ 2) (hprod : p * q = 6 * k ^ 2) (hp_even : p % 2 = 0) :
    ∃ c' : ℕ, c' < c ∧ SixPythAt c' := by
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · exfalso
      have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hp_even) (Nat.dvd_of_mod_eq_zero hq0)
      omega
    · exact hq1
  obtain ⟨p₁, rfl⟩ : ∃ p₁, p = 2 * p₁ := ⟨p / 2, by omega⟩
  have hp₁_pos : 0 < p₁ := by omega
  have hp₁_prod : p₁ * q = 3 * k ^ 2 := by linarith
  have hcop_p₁q : Nat.Coprime p₁ q := Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hcop
  rcases coprime_mul_eq_prime_mul_sq prime_three_nat hcop_p₁q hp₁_prod with
    ⟨b, a, hp₁_eq, hq_eq⟩ | ⟨b, a, hp₁_eq, hq_eq⟩
  · -- Branch 1: p₁ = 3 * b^2, q = a^2 (descends!)
    have hb_pos : 0 < b := pos_of_mul_left (pos_of_mul_right hp₁_pos hp₁_eq) (by rw [sq])
    have ha_pos : 0 < a := pos_of_mul_left hq (by rw [hq_eq, sq])
    obtain ⟨r, s, hr_pos, hs_pos, hcop_rs, hc_rs, hsa_r, hrs_prod⟩ :=
      prim_pyth_odd_leg_split hp₁_pos hq_odd hcop hpyth
    rw [hq_eq] at hsa_r
    rw [hp₁_eq] at hrs_prod
    have ha_odd : a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
      · exfalso; have : q % 2 = 0 := by rw [hq_eq, sq, Nat.mul_mod, ha0]
        omega
      · exact ha1
    have hs_even : s % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
      · exact hs0
      · exfalso
        have hs4 := sq_mod_four_zero_or_one s
        have ha4 := sq_mod_four_zero_or_one a
        have hr4 := sq_mod_four_zero_or_one r
        have hs2 : s ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hs1]
        have ha2 : a ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, ha_odd]
        omega
    have hcop_sa2 : Nat.Coprime (s ^ 2) (a ^ 2) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hds : Nat.gcd (s ^ 2) (a ^ 2) ∣ s ^ 2 := Nat.gcd_dvd_left _ _
      have hda : Nat.gcd (s ^ 2) (a ^ 2) ∣ a ^ 2 := Nat.gcd_dvd_right _ _
      have hdr : Nat.gcd (s ^ 2) (a ^ 2) ∣ r ^ 2 := hsa_r ▸ Nat.dvd_add hds hda
      exact Nat.eq_one_of_dvd_coprimes (hcop_rs.pow 2 2) hdr hds
    have hcop_sa : Nat.Coprime s a :=
      (Nat.coprime_pow_left_iff (by norm_num) s _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ a).mp hcop_sa2)
    obtain ⟨m, n, hm_pos, hn_pos, hcop_mn, hr_mn, hs_mn, hr_odd⟩ :=
      prim_pyth_even_leg hs_pos ha_pos hs_even ha_odd hcop_sa hsa_r
    have hb_even : b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · exact hb0
      · exfalso
        have hodd : (3 * b ^ 2) % 2 = 1 := by rw [Nat.mul_mod, sq, Nat.mul_mod b, hb1]
        have hrs2 : r * s = 2 * (r * m * n) := by rw [hs_mn]; ring
        have heven : (r * s) % 2 = 0 := by rw [hrs2]; omega
        rw [hrs_prod] at heven
        exact absurd (heven.symm.trans hodd) (by norm_num)
    obtain ⟨b₁, hb₁⟩ : ∃ b₁, b = 2 * b₁ := ⟨b / 2, by omega⟩
    have hb₁_pos : 0 < b₁ := by omega
    have hmn_prod : (m * n) * (m ^ 2 + n ^ 2) = 6 * b₁ ^ 2 := by
      have : 2 * ((m * n) * (m ^ 2 + n ^ 2)) = 2 * (6 * b₁ ^ 2) := by
        calc 2 * ((m * n) * (m ^ 2 + n ^ 2)) = r * s := by rw [hr_mn, hs_mn]; ring
          _ = 3 * b ^ 2 := hrs_prod
          _ = 2 * (6 * b₁ ^ 2) := by rw [hb₁]; ring
      omega
    have h2_not : ¬ 2 ∣ m ^ 2 + n ^ 2 := by rw [← hr_mn]; omega
    have h3_not : ¬ 3 ∣ m ^ 2 + n ^ 2 := three_not_dvd_add_sq_of_coprime hcop_mn
    have hcop_6_sum : Nat.Coprime 6 (m ^ 2 + n ^ 2) := by
      have h2c : Nat.Coprime 2 (m ^ 2 + n ^ 2) := prime_two_nat.coprime_iff_not_dvd.mpr h2_not
      have h3c : Nat.Coprime 3 (m ^ 2 + n ^ 2) := prime_three_nat.coprime_iff_not_dvd.mpr h3_not
      simpa using coprime_mul_left_nat h2c h3c
    obtain ⟨w, hw⟩ : 6 ∣ m * n := hcop_6_sum.dvd_of_dvd_mul_right ⟨b₁ ^ 2, hmn_prod⟩
    have hw_pos : 0 < w := pos_of_mul_right (Nat.mul_pos hm_pos hn_pos) hw
    have hw_prod : w * (m ^ 2 + n ^ 2) = b₁ ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6)
      calc 6 * (w * (m ^ 2 + n ^ 2)) = (m * n) * (m ^ 2 + n ^ 2) := by rw [hw]; ring
        _ = 6 * b₁ ^ 2 := hmn_prod
    have hcop_w_sum : Nat.Coprime w (m ^ 2 + n ^ 2) :=
      Nat.Coprime.coprime_dvd_left ⟨6, by rw [hw, mul_comm]⟩ (coprime_mul_add_sq hcop_mn)
    obtain ⟨k', c', hk'_sq, hc'_sq⟩ := nat_sq_of_coprime hcop_w_sum hw_prod
    have hk'_pos : 0 < k' := pos_of_mul_left hw_pos (by rw [hk'_sq, sq])
    have hc'_pos : 0 < c' := pos_of_mul_left (by omega : 0 < m ^ 2 + n ^ 2) (by rw [hc'_sq, sq])
    have hc'_lt : c' < c := by
      have h1 : c' ≤ c' ^ 2 := Nat.le_self_pow two_ne_zero c'
      have h2 : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
      have hs2_pos : 0 < s ^ 2 := Nat.pow_pos hs_pos
      omega
    exact ⟨c', hc'_lt, m, n, k', hm_pos, hn_pos, hk'_pos, hcop_mn,
      hc'_sq, by rw [hw, hk'_sq]⟩
  · -- Branch 2: p₁ = b^2, q = 3 * a^2 (contradiction mod 3!)
    exfalso
    have hb_pos : 0 < b := pos_of_mul_left hp₁_pos (by rw [hp₁_eq, sq])
    have ha_pos : 0 < a := pos_of_mul_left (pos_of_mul_right hq hq_eq) (by rw [sq])
    obtain ⟨u₀, v₀, hu₀_pos, hv₀_pos, hcop_uv₀, _hc_uv₀, hv₀q_u₀, huv₀_prod⟩ :=
      prim_pyth_odd_leg_split hp₁_pos hq_odd hcop hpyth
    rw [hp₁_eq] at huv₀_prod
    rw [hq_eq] at hv₀q_u₀
    obtain ⟨r, s, hr_sq, hs_sq⟩ := nat_sq_of_coprime hcop_uv₀ huv₀_prod
    have hr_pos : 0 < r := pos_of_mul_left hu₀_pos (by rw [hr_sq, sq])
    have hs_pos : 0 < s := pos_of_mul_left hv₀_pos (by rw [hs_sq, sq])
    have hcop_rs : Nat.Coprime r s := by
      have : Nat.Coprime (r ^ 2) (s ^ 2) := by rwa [← hr_sq, ← hs_sq]
      exact (Nat.coprime_pow_left_iff (by norm_num) r _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ s).mp this)
    have hs2_lt_r2 : s ^ 2 < r ^ 2 := by
      have ha2_pos : 0 < a ^ 2 := Nat.pow_pos ha_pos
      have hsr4 : (s ^ 2) ^ 2 < (r ^ 2) ^ 2 := by
        have h1 : (s ^ 2) ^ 2 = v₀ ^ 2 := by rw [hs_sq]
        have h2 : (r ^ 2) ^ 2 = u₀ ^ 2 := by rw [hr_sq]
        omega
      exact lt_of_sq_lt_sq_nat hsr4
    have hdiff_prod : (r ^ 2 - s ^ 2) * (r ^ 2 + s ^ 2) = 3 * a ^ 2 := by
      have h1 : (s ^ 2) ^ 2 + 3 * a ^ 2 = (r ^ 2) ^ 2 := by
        calc (s ^ 2) ^ 2 + 3 * a ^ 2 = v₀ ^ 2 + 3 * a ^ 2 := by rw [hs_sq]
          _ = u₀ ^ 2 := hv₀q_u₀
          _ = (r ^ 2) ^ 2 := by rw [hr_sq]
      zify [Nat.le_of_lt hs2_lt_r2] at h1 ⊢
      linarith
    have hsum_odd : (r ^ 2 + s ^ 2) % 2 = 1 := by
      have hprod_odd : ((r ^ 2 - s ^ 2) * (r ^ 2 + s ^ 2)) % 2 = 1 := by
        rw [hdiff_prod, ← hq_eq]; exact hq_odd
      rcases Nat.mod_two_eq_zero_or_one (r ^ 2 + s ^ 2) with h0 | h1
      · exfalso; rw [Nat.mul_mod, h0, mul_zero] at hprod_odd; exact absurd hprod_odd (by norm_num)
      · exact h1
    have hcop_diff_sum : Nat.Coprime (r ^ 2 - s ^ 2) (r ^ 2 + s ^ 2) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd (r ^ 2 - s ^ 2) (r ^ 2 + s ^ 2)
      have hg1 : g ∣ r ^ 2 - s ^ 2 := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ r ^ 2 + s ^ 2 := Nat.gcd_dvd_right _ _
      have h2r : g ∣ 2 * r ^ 2 := by
        have : (r ^ 2 - s ^ 2) + (r ^ 2 + s ^ 2) = 2 * r ^ 2 := by omega
        exact this ▸ Nat.dvd_add hg1 hg2
      have h2s : g ∣ 2 * s ^ 2 := by
        have : (r ^ 2 + s ^ 2) - (r ^ 2 - s ^ 2) = 2 * s ^ 2 := by omega
        exact this ▸ Nat.dvd_sub' hg2 hg1
      have hg_dvd_2 : g ∣ 2 := by
        have hgcd2 : Nat.gcd (2 * r ^ 2) (2 * s ^ 2) = 2 := by
          rw [Nat.gcd_mul_left, (hcop_rs.pow 2 2).gcd_eq_one, mul_one]
        exact hgcd2 ▸ Nat.dvd_gcd h2r h2s
      have hg_le : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd_2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      have hg_ne_2 : g ≠ 2 := by
        intro hg2_eq
        rcases hg2 with ⟨t, ht⟩
        rw [hg2_eq] at ht; omega
      omega
    have hcop_3_sum : Nat.Coprime 3 (r ^ 2 + s ^ 2) :=
      prime_three_nat.coprime_iff_not_dvd.mpr (three_not_dvd_add_sq_of_coprime hcop_rs)
    obtain ⟨w, hw⟩ : 3 ∣ r ^ 2 - s ^ 2 := hcop_3_sum.dvd_of_dvd_mul_right ⟨a ^ 2, hdiff_prod⟩
    have hw_prod : w * (r ^ 2 + s ^ 2) = a ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
      calc 3 * (w * (r ^ 2 + s ^ 2)) = (r ^ 2 - s ^ 2) * (r ^ 2 + s ^ 2) := by rw [hw]; ring
        _ = 3 * a ^ 2 := hdiff_prod
    have hcop_w_sum : Nat.Coprime w (r ^ 2 + s ^ 2) :=
      Nat.Coprime.coprime_dvd_left ⟨3, by rw [hw, mul_comm]⟩ hcop_diff_sum
    obtain ⟨e, d, he_sq, hd_sq⟩ := nat_sq_of_coprime hcop_w_sum hw_prod
    have hse_r : s ^ 2 + 3 * e ^ 2 = r ^ 2 := by omega
    exact not_coprime_pyth_and_diff_three_sq hcop_rs hd_sq hse_r

private theorem not_sixPythAt (c : ℕ) : ¬ SixPythAt c := by
  induction' c using Nat.strong_induction_on with c ih
  rintro ⟨p, q, k, hp, hq, hk, hcop, hpyth, hprod⟩
  rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
  · obtain ⟨c', hc'_lt, hc'⟩ := sixPythAt_even_first hp hq hk hcop hpyth hprod hp0
    exact ih c' hc'_lt hc'
  · have hq0 : q % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact h0
      · exfalso
        have : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hp1, h1]
        have : (6 * k ^ 2) % 2 = 0 := by omega
        omega
    obtain ⟨c', hc'_lt, hc'⟩ := sixPythAt_even_first hq hp hk hcop.symm
      (by rw [add_comm]; exact hpyth) (by rw [mul_comm]; exact hprod) hq0
    exact ih c' hc'_lt hc'

private theorem nat_sq_ne_m_mul_sq {m a b : ℕ} (hm : Nat.Prime m) (hb : 0 < b) :
    a ^ 2 ≠ m * b ^ 2 := by
  intro h
  obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right a hb)
  have h' : a' ^ 2 = m * b' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg (n := 2))
    calc a' ^ 2 * g ^ 2 = (a' * g) ^ 2 := by ring
      _ = m * (b' * g) ^ 2 := h
      _ = m * b' ^ 2 * g ^ 2 := by ring
  obtain ⟨t, rfl⟩ : m ∣ a' := hm.dvd_of_dvd_pow ⟨b' ^ 2, h'⟩
  have hb'_m : m ∣ b' ^ 2 := ⟨t ^ 2, by
    apply Nat.eq_of_mul_eq_mul_left hm.pos
    calc m * b' ^ 2 = (m * t) ^ 2 := h'.symm
      _ = m * (m * t ^ 2) := by ring⟩
  have hmb' : m ∣ b' := hm.dvd_of_dvd_pow hb'_m
  have hm1 : m ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨t, rfl⟩ hmb'
  have hm_le : m ≤ 1 := Nat.le_of_dvd (by norm_num) hm1
  have hm_ge : 2 ≤ m := hm.two_le
  omega

theorem three_not_congruent_three_ap_nat :
    ¬ ∃ x c z k : ℕ, 0 < x ∧ 0 < c ∧ 0 < z ∧ 0 < k ∧
      x ^ 2 + 3 * k ^ 2 = c ^ 2 ∧ c ^ 2 + 3 * k ^ 2 = z ^ 2 := by
  rintro ⟨x, c, z, k, hx, hc, hz, hk, hxc, hcz⟩
  obtain ⟨g, c₁, k₁, hg_pos, hcop_ck, hc_def, hk_def⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left k hc)
  have hc₁_pos : 0 < c₁ := pos_of_mul_left hc hc_def
  have hk₁_pos : 0 < k₁ := pos_of_mul_left hk hk_def
  have hle_kc : 3 * k₁ ^ 2 ≤ c₁ ^ 2 := by
    have : 3 * k₁ ^ 2 * g ^ 2 ≤ c₁ ^ 2 * g ^ 2 := by
      calc 3 * k₁ ^ 2 * g ^ 2 = 3 * k ^ 2 := by rw [hk_def]; ring
        _ ≤ x ^ 2 + 3 * k ^ 2 := Nat.le_add_left _ _
        _ = c₁ ^ 2 * g ^ 2 := by rw [hxc, hc_def]; ring
    exact le_of_mul_le_mul_right this (Nat.pow_pos hg_pos (n := 2))
  obtain ⟨x₁, hx_def⟩ : g ∣ x := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    refine ⟨c₁ ^ 2 - 3 * k₁ ^ 2, ?_⟩
    have hx_eq : x ^ 2 + 3 * (k₁ * g) ^ 2 = (c₁ * g) ^ 2 := by rwa [← hk_def, ← hc_def]
    zify [hle_kc] at hx_eq ⊢; linarith
  obtain ⟨z₁, hz_def⟩ : g ∣ z := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    ⟨c₁ ^ 2 + 3 * k₁ ^ 2, by rw [← hcz, hc_def, hk_def]; ring⟩
  have hx₁_pos : 0 < x₁ := pos_of_mul_right hx hx_def
  have hz₁_pos : 0 < z₁ := pos_of_mul_right hz hz_def
  have hxc₁ : x₁ ^ 2 + 3 * k₁ ^ 2 = c₁ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos (n := 2))
    calc g ^ 2 * (x₁ ^ 2 + 3 * k₁ ^ 2) = x ^ 2 + 3 * k ^ 2 := by rw [hx_def, hk_def]; ring
      _ = g ^ 2 * c₁ ^ 2 := by rw [hxc, hc_def]; ring
  have hcz₁ : c₁ ^ 2 + 3 * k₁ ^ 2 = z₁ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos (n := 2))
    calc g ^ 2 * (c₁ ^ 2 + 3 * k₁ ^ 2) = c ^ 2 + 3 * k ^ 2 := by rw [hc_def, hk_def]; ring
      _ = g ^ 2 * z₁ ^ 2 := by rw [hcz, hz_def]; ring
  have hk₁_even : k₁ % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k₁ with h0 | h1
    · exact h0
    · exfalso
      have hk4 : k₁ ^ 2 % 4 = 1 := by
        have h4 : k₁ % 4 = 1 ∨ k₁ % 4 = 3 := by omega
        rcases h4 with h | h <;> rw [sq, Nat.mul_mod, h]
      have := sq_mod_four_zero_or_one x₁
      have := sq_mod_four_zero_or_one c₁
      have := sq_mod_four_zero_or_one z₁
      omega
  obtain ⟨k₂, hk₂_def⟩ : ∃ k₂, k₁ = 2 * k₂ := ⟨k₁ / 2, by omega⟩
  have hk₂_pos : 0 < k₂ := by omega
  have hxz_sum : x₁ ^ 2 + z₁ ^ 2 = 2 * c₁ ^ 2 := by linarith
  have hsame : x₁ % 2 = z₁ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x₁ with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one z₁ with hz2 | hz2 <;>
      try omega
    · exfalso
      have : (x₁ ^ 2 + z₁ ^ 2) % 2 = 1 := by
        rw [Nat.add_mod, sq, sq, Nat.mul_mod x₁, Nat.mul_mod z₁, hx2, hz2]
      omega
    · exfalso
      have : (x₁ ^ 2 + z₁ ^ 2) % 2 = 1 := by
        rw [Nat.add_mod, sq, sq, Nat.mul_mod x₁, Nat.mul_mod z₁, hx2, hz2]
      omega
  have hxz_lt : x₁ < z₁ := lt_of_sq_lt_sq_nat (by have := Nat.pow_pos hk₁_pos (n := 2); omega)
  obtain ⟨p, hp_mul⟩ : ∃ p, 2 * p = z₁ - x₁ := ⟨(z₁ - x₁) / 2, by omega⟩
  obtain ⟨q, hq_mul⟩ : ∃ q, 2 * q = z₁ + x₁ := ⟨(z₁ + x₁) / 2, by omega⟩
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hx_eq : x₁ + p = q := by omega
  have hz_eq : z₁ = q + p := by omega
  have hpq_sq : p ^ 2 + q ^ 2 = c₁ ^ 2 := by
    have : 2 * (p ^ 2 + q ^ 2) = 2 * c₁ ^ 2 := by
      calc 2 * (p ^ 2 + q ^ 2) = x₁ ^ 2 + ((x₁ + p) + p) ^ 2 := by rw [← hx_eq]; ring
        _ = x₁ ^ 2 + z₁ ^ 2 := by rw [hx_eq, ← hz_eq]
        _ = 2 * c₁ ^ 2 := hxz_sum
    omega
  have hpq_prod : p * q = 6 * k₂ ^ 2 := by
    have : 4 * (p * q) = 4 * (6 * k₂ ^ 2) := by
      have hdiff : x₁ ^ 2 + 4 * (p * q) = z₁ ^ 2 := by rw [hz_eq, ← hx_eq]; ring
      have hk1_sq : k₁ ^ 2 = 4 * k₂ ^ 2 := by rw [hk₂_def]; ring
      linarith
    omega
  have hcop_pq : Nat.Coprime p q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd p q
    have hdp : d ∣ p := Nat.gcd_dvd_left p q
    have hdq : d ∣ q := Nat.gcd_dvd_right p q
    have hdc : d ∣ c₁ := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hpq_sq]
      exact Nat.dvd_add (pow_dvd_pow_of_dvd hdp 2) (pow_dvd_pow_of_dvd hdq 2)
    have hd2_prod : d ^ 2 ∣ 6 * k₂ ^ 2 := by
      rw [← hpq_prod, sq]; exact mul_dvd_mul hdp hdq
    have hd_not_2 : ¬ 2 ∣ d := by
      intro h2d
      have h2c : 2 ∣ c₁ := dvd_trans h2d hdc
      have h2k : 2 ∣ k₁ := ⟨k₂, hk₂_def⟩
      have h21 : 2 ∣ 1 := hcop_ck.gcd_eq_one ▸ Nat.dvd_gcd h2c h2k
      exact absurd (Nat.le_of_dvd (by norm_num) h21) (by norm_num)
    have hd_not_3 : ¬ 3 ∣ d := by
      intro h3d
      have h3c : 3 ∣ c₁ := dvd_trans h3d hdc
      rcases h3d with ⟨t, ht⟩
      have h3k2 : 3 ∣ 2 * k₂ ^ 2 := by
        rcases hd2_prod with ⟨u, hu⟩
        refine ⟨t ^ 2 * u, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
        calc 3 * (2 * k₂ ^ 2) = 6 * k₂ ^ 2 := by ring
          _ = d ^ 2 * u := hu
          _ = 3 * (3 * (t ^ 2 * u)) := by rw [ht]; ring
      have hcop32 : Nat.Coprime 3 2 := by decide
      have h3k₂ : 3 ∣ k₂ := prime_three_nat.dvd_of_dvd_pow (hcop32.dvd_of_dvd_mul_left h3k2)
      have h3k₁ : 3 ∣ k₁ := hk₂_def ▸ dvd_mul_of_dvd_right h3k₂ 2
      have h31 : 3 ∣ 1 := hcop_ck.gcd_eq_one ▸ Nat.dvd_gcd h3c h3k₁
      exact absurd (Nat.le_of_dvd (by norm_num) h31) (by norm_num)
    have hcop_6_d2 : Nat.Coprime 6 (d ^ 2) := by
      have h2 : Nat.Coprime 2 d := prime_two_nat.coprime_iff_not_dvd.mpr hd_not_2
      have h3 : Nat.Coprime 3 d := prime_three_nat.coprime_iff_not_dvd.mpr hd_not_3
      simpa using (coprime_mul_left_nat h2 h3).pow_right 2
    have hd_k₂ : d ∣ k₂ := (Nat.pow_dvd_pow_iff two_ne_zero).mp
      (hcop_6_d2.symm.dvd_of_dvd_mul_left hd2_prod)
    exact Nat.eq_one_of_dvd_coprimes hcop_ck hdc (hk₂_def ▸ dvd_mul_of_dvd_right hd_k₂ 2)
  exact not_sixPythAt c₁ ⟨p, q, k₂, hp_pos, hq_pos, hk₂_pos, hcop_pq, hpq_sq, hpq_prod⟩

theorem three_not_congruent_curve :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 9 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hcurve3 : Y ^ 2 = X ^ 3 - ((3 : ℤ) : ℚ) ^ 2 * X := by push_cast; linarith
  obtain ⟨x, c, z, k, hk, hminus, hplus⟩ := congruent_curve_rat_to_int_three_ap 3 hcurve3 hY
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc_ne : c ≠ 0 := by intro h; subst h; linarith [sq_nonneg x]
  have hz_ne : z ≠ 0 := by intro h; subst h; linarith [sq_nonneg c]
  have hx_ne : x ≠ 0 := by
    intro h; subst h
    have hnat : c.natAbs ^ 2 = 3 * k.natAbs ^ 2 := Int.ofNat_inj.mp (by
      push_cast; simp only [sq_abs]; linarith)
    exact nat_sq_ne_m_mul_sq prime_three_nat (Int.natAbs_pos.mpr hk) hnat
  exact three_not_congruent_three_ap_nat ⟨x.natAbs, c.natAbs, z.natAbs, k.natAbs,
    Int.natAbs_pos.mpr hx_ne, Int.natAbs_pos.mpr hc_ne,
    Int.natAbs_pos.mpr hz_ne, Int.natAbs_pos.mpr hk,
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith)⟩

/-! ### Non-congruence of 10 (`a^4 + 25 * b^4 = c^2` and `E_10`) -/

private theorem not_four_fourth_mod_five {m n b : ℕ} (hcop : Nat.Coprime m n)
    (h : n ^ 4 + 5 * b ^ 2 = 4 * m ^ 4 ∨ 4 * m ^ 4 + 5 * b ^ 2 = n ^ 4) : False := by
  have hm5 := fourth_mod_five_zero_or_one m
  have hn5 := fourth_mod_five_zero_or_one n
  have hmn0 : m ^ 4 % 5 = 0 ∧ n ^ 4 % 5 = 0 := by omega
  have h5m : 5 ∣ m := prime_five_nat.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hmn0.1)
  have h5n : 5 ∣ n := prime_five_nat.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hmn0.2)
  have h51 : 5 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h5m h5n
  exact absurd (Nat.le_of_dvd (by norm_num) h51) (by norm_num)

private theorem not_sum_fourth_eq_five_sq_odd {d e f : ℕ}
    (hodd : (5 * f ^ 2) % 2 = 1) (h : d ^ 4 + e ^ 4 = 5 * f ^ 2) : False := by
  have hf_odd : f % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one f with hf0 | hf1
    · rw [Nat.mul_mod, sq, Nat.mul_mod f, hf0] at hodd; omega
    · exact hf1
  have hf8 : (5 * f ^ 2) % 8 = 5 := by
    have := sq_mod_eight_cases f
    have hf2 : f ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hf_odd]
    omega
  have h4th_mod8 : ∀ t : ℕ, t ^ 4 % 8 = 0 ∨ t ^ 4 % 8 = 1 := by
    intro t
    have hpow : t ^ 4 = (t ^ 2) * (t ^ 2) := by ring
    rcases sq_mod_eight_cases t with h0 | h1 | h4
    · rw [hpow, Nat.mul_mod, h0]; omega
    · rw [hpow, Nat.mul_mod, h1]; omega
    · rw [hpow, Nat.mul_mod, h4]; omega
  have hd8 := h4th_mod8 d
  have he8 := h4th_mod8 e
  omega

private def TenPythAt (c : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a (5 * b) ∧ a ^ 4 + 25 * b ^ 4 = c ^ 2

private theorem not_tenPythAt (c : ℕ) : ¬ TenPythAt c := by
  induction' c using Nat.strong_induction_on with c ih
  rintro ⟨a, b, ha_pos, hb_pos, hcop_a5b, hquart⟩
  have hcop_ab : Nat.Coprime a b := Nat.Coprime.coprime_dvd_right ⟨5, by ring⟩ hcop_a5b
  have hcop_a5 : Nat.Coprime a 5 := Nat.Coprime.coprime_dvd_right ⟨b, by ring⟩ hcop_a5b
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · -- Case 1: a even, b odd -> impossible mod 5!
    have hb1 : b % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · exfalso
        have : 2 ∣ 1 := hcop_ab.gcd_eq_one ▸
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hb0)
        omega
      · exact hb1
    obtain ⟨a₁, rfl⟩ : ∃ a₁, a = 2 * a₁ := ⟨a / 2, by omega⟩
    have ha₁_pos : 0 < a₁ := by omega
    have hp₁_pos : 0 < 2 * a₁ ^ 2 := by positivity
    have hq_odd : (5 * b ^ 2) % 2 = 1 := by rw [Nat.mul_mod, sq, Nat.mul_mod b, hb1]
    have hcop_pyth : Nat.Coprime (2 * (2 * a₁ ^ 2)) (5 * b ^ 2) := by
      have h2_5b : Nat.Coprime 2 (5 * b) :=
        prime_two_nat.coprime_iff_not_dvd.mpr (by
          intro h2; rcases h2 with ⟨t, ht⟩; omega)
      have ha₁_5b : Nat.Coprime a₁ (5 * b) := Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ hcop_a5b
      have h4a_5b : Nat.Coprime (2 * (2 * a₁ ^ 2)) (5 * b) :=
        coprime_mul_left_nat h2_5b (coprime_mul_left_nat h2_5b (ha₁_5b.pow_left 2))
      exact Nat.Coprime.coprime_dvd_right ⟨5, by ring⟩ (h4a_5b.pow_right 2)
    have hpyth : (2 * (2 * a₁ ^ 2)) ^ 2 + (5 * b ^ 2) ^ 2 = c ^ 2 := by
      calc (2 * (2 * a₁ ^ 2)) ^ 2 + (5 * b ^ 2) ^ 2 = (2 * a₁) ^ 4 + 25 * b ^ 4 := by ring
        _ = c ^ 2 := hquart
    obtain ⟨u, v, _hu_pos, _hv_pos, hcop_uv, _hc_uv, hv_5b_u, huv_prod⟩ :=
      prim_pyth_odd_leg_split hp₁_pos hq_odd hcop_pyth hpyth
    rcases coprime_mul_eq_prime_mul_sq prime_two_nat hcop_uv huv_prod with
      ⟨m, n, rfl, rfl⟩ | ⟨n, m, rfl, rfl⟩
    · have hcop_mn : Nat.Coprime m n :=
        hcop_uv.of_dvd ⟨2 * m, by ring⟩ ⟨n, by ring⟩
      exact not_four_fourth_mod_five (b := b) hcop_mn (Or.inl (by
        calc n ^ 4 + 5 * b ^ 2 = (n ^ 2) ^ 2 + 5 * b ^ 2 := by ring
          _ = (2 * m ^ 2) ^ 2 := hv_5b_u
          _ = 4 * m ^ 4 := by ring))
    · have hcop_nm : Nat.Coprime n m :=
        hcop_uv.of_dvd ⟨n, by ring⟩ ⟨2 * m, by ring⟩
      exact not_four_fourth_mod_five (b := b) hcop_nm.symm (Or.inr (by
        calc 4 * m ^ 4 + 5 * b ^ 2 = (2 * m ^ 2) ^ 2 + 5 * b ^ 2 := by ring
          _ = (n ^ 2) ^ 2 := hv_5b_u
          _ = n ^ 4 := by ring))
  · -- Case 2: a odd, b even -> descends!
    have hb0 : b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · exact hb0
      · exfalso
        have ha4 : a ^ 4 % 4 = 1 := odd_fourth_mod_four ha1
        have hb4 : b ^ 4 % 4 = 1 := odd_fourth_mod_four hb1
        have hc4 := sq_mod_four_zero_or_one c
        omega
    obtain ⟨b₁, rfl⟩ : ∃ b₁, b = 2 * b₁ := ⟨b / 2, by omega⟩
    have hb₁_pos : 0 < b₁ := by omega
    have hp₁_pos : 0 < 10 * b₁ ^ 2 := by positivity
    have hq_odd : a ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, ha1]
    have hcop_pyth : Nat.Coprime (2 * (10 * b₁ ^ 2)) (a ^ 2) := by
      have h2a : Nat.Coprime 2 a := prime_two_nat.coprime_iff_not_dvd.mpr (by omega)
      have hb₁a : Nat.Coprime b₁ a :=
        (Nat.Coprime.coprime_dvd_right ⟨10, by ring⟩ hcop_a5b).symm
      have h10 : 2 * (10 * b₁ ^ 2) = 2 * (2 * (5 * b₁ ^ 2)) := by ring
      rw [h10]
      exact (coprime_mul_left_nat h2a (coprime_mul_left_nat h2a
        (coprime_mul_left_nat hcop_a5.symm (hb₁a.pow_left 2)))).pow_right 2
    have hpyth : (2 * (10 * b₁ ^ 2)) ^ 2 + (a ^ 2) ^ 2 = c ^ 2 := by
      calc (2 * (10 * b₁ ^ 2)) ^ 2 + (a ^ 2) ^ 2 = a ^ 4 + 25 * (2 * b₁) ^ 4 := by ring
        _ = c ^ 2 := hquart
    obtain ⟨u, v, hu_pos, hv_pos, hcop_uv, hc_uv, hva_u, huv_prod⟩ :=
      prim_pyth_odd_leg_split hp₁_pos hq_odd hcop_pyth hpyth
    have hv_even : v % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · exact hv0
      · exfalso
        have := sq_mod_four_zero_or_one v
        have := sq_mod_four_zero_or_one a
        have := sq_mod_four_zero_or_one u
        have hv2 : v ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hv1]
        omega
    have hcop_va2 : Nat.Coprime (v ^ 2) (a ^ 2) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdv : Nat.gcd (v ^ 2) (a ^ 2) ∣ v ^ 2 := Nat.gcd_dvd_left _ _
      have hda : Nat.gcd (v ^ 2) (a ^ 2) ∣ a ^ 2 := Nat.gcd_dvd_right _ _
      have hdu : Nat.gcd (v ^ 2) (a ^ 2) ∣ u ^ 2 := hva_u ▸ Nat.dvd_add hdv hda
      exact Nat.eq_one_of_dvd_coprimes (hcop_uv.pow 2 2) hdu hdv
    have hcop_va : Nat.Coprime v a :=
      (Nat.coprime_pow_left_iff (by norm_num) v _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ a).mp hcop_va2)
    obtain ⟨m, n, hm_pos, hn_pos, hcop_mn, hu_mn, hv_mn, hu_odd⟩ :=
      prim_pyth_even_leg hv_pos ha_pos hv_even ha1 hcop_va hva_u
    have hmn_prod : (m * n) * (m ^ 2 + n ^ 2) = 5 * b₁ ^ 2 := by
      have : 2 * ((m * n) * (m ^ 2 + n ^ 2)) = 2 * (5 * b₁ ^ 2) := by
        calc 2 * ((m * n) * (m ^ 2 + n ^ 2)) = u * v := by rw [hu_mn, hv_mn]; ring
          _ = 10 * b₁ ^ 2 := huv_prod
          _ = 2 * (5 * b₁ ^ 2) := by ring
      omega
    rcases coprime_mul_eq_prime_mul_sq prime_five_nat (coprime_mul_add_sq hcop_mn) hmn_prod with
      ⟨k', c', hmn_eq, hsum_eq⟩ | ⟨k', f, hmn_eq, hsum_eq⟩
    · -- Subcase 2a: m * n = 5 * k'^2, m^2 + n^2 = c'^2 -> descends!
      have hc'_pos : 0 < c' := pos_of_mul_left hu_pos (by rw [hu_mn, hsum_eq, sq])
      have hc'_lt : c' < c := by
        have h1 : c' ≤ c' ^ 2 := Nat.le_self_pow two_ne_zero c'
        have h2 : u ≤ u ^ 2 := Nat.le_self_pow two_ne_zero u
        have hv2_pos : 0 < v ^ 2 := Nat.pow_pos hv_pos
        omega
      rcases coprime_mul_eq_prime_mul_sq prime_five_nat hcop_mn hmn_eq with
        ⟨e, d, hm_eq, hn_eq⟩ | ⟨d, e, hm_eq, hn_eq⟩
      · have he_pos : 0 < e := pos_of_mul_left (pos_of_mul_right hm_pos hm_eq) (by rw [sq])
        have hd_pos : 0 < d := pos_of_mul_left hn_pos (by rw [hn_eq, sq])
        have hcop_d5e : Nat.Coprime d (5 * e) := by
          have h1 : Nat.Coprime (5 * e ^ 2) (d ^ 2) := by rwa [← hm_eq, ← hn_eq]
          have h5d : Nat.Coprime 5 d := h1.of_dvd ⟨e ^ 2, by ring⟩ ⟨d, by ring⟩
          have hed : Nat.Coprime e d := h1.of_dvd ⟨5 * e, by ring⟩ ⟨d, by ring⟩
          exact (coprime_mul_left_nat h5d hed).symm
        refine ih c' hc'_lt ⟨d, e, hd_pos, he_pos, hcop_d5e, ?_⟩
        calc d ^ 4 + 25 * e ^ 4 = m ^ 2 + n ^ 2 := by rw [hm_eq, hn_eq]; ring
          _ = c' ^ 2 := hsum_eq
      · have hd_pos : 0 < d := pos_of_mul_left hm_pos (by rw [hm_eq, sq])
        have he_pos : 0 < e := pos_of_mul_left (pos_of_mul_right hn_pos hn_eq) (by rw [sq])
        have hcop_d5e : Nat.Coprime d (5 * e) := by
          have h1 : Nat.Coprime (d ^ 2) (5 * e ^ 2) := by rwa [← hm_eq, ← hn_eq]
          have hd5 : Nat.Coprime d 5 := h1.of_dvd ⟨d, by ring⟩ ⟨e ^ 2, by ring⟩
          have hde : Nat.Coprime d e := h1.of_dvd ⟨d, by ring⟩ ⟨5 * e, by ring⟩
          exact hd5.mul_right hde
        refine ih c' hc'_lt ⟨d, e, hd_pos, he_pos, hcop_d5e, ?_⟩
        calc d ^ 4 + 25 * e ^ 4 = m ^ 2 + n ^ 2 := by rw [hm_eq, hn_eq]; ring
          _ = c' ^ 2 := hsum_eq
    · -- Subcase 2b: m * n = k'^2, m^2 + n^2 = 5 * f^2 -> impossible mod 8!
      obtain ⟨d, e, hm_eq, hn_eq⟩ := nat_sq_of_coprime hcop_mn hmn_eq
      exact not_sum_fourth_eq_five_sq_odd
        (by rw [← hsum_eq, ← hu_mn]; exact hu_odd)
        (by calc d ^ 4 + e ^ 4 = m ^ 2 + n ^ 2 := by rw [hm_eq, hn_eq]; ring
          _ = 5 * f ^ 2 := hsum_eq)

theorem ten_not_congruent_three_ap_nat :
    ¬ ∃ x c z k : ℕ, 0 < x ∧ 0 < c ∧ 0 < z ∧ 0 < k ∧
      x ^ 2 + 10 * k ^ 2 = c ^ 2 ∧ c ^ 2 + 10 * k ^ 2 = z ^ 2 := by
  rintro ⟨x, c, z, k, hx, hc, hz, hk, hxc, hcz⟩
  obtain ⟨g, c₁, k₁, hg_pos, hcop_ck, hc_def, hk_def⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left k hc)
  have hc₁_pos : 0 < c₁ := pos_of_mul_left hc hc_def
  have hk₁_pos : 0 < k₁ := pos_of_mul_left hk hk_def
  have hle_kc : 10 * k₁ ^ 2 ≤ c₁ ^ 2 := by
    have : 10 * k₁ ^ 2 * g ^ 2 ≤ c₁ ^ 2 * g ^ 2 := by
      calc 10 * k₁ ^ 2 * g ^ 2 = 10 * k ^ 2 := by rw [hk_def]; ring
        _ ≤ x ^ 2 + 10 * k ^ 2 := Nat.le_add_left _ _
        _ = c₁ ^ 2 * g ^ 2 := by rw [hxc, hc_def]; ring
    exact le_of_mul_le_mul_right this (Nat.pow_pos hg_pos (n := 2))
  obtain ⟨x₁, hx_def⟩ : g ∣ x := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    refine ⟨c₁ ^ 2 - 10 * k₁ ^ 2, ?_⟩
    have hx_eq : x ^ 2 + 10 * (k₁ * g) ^ 2 = (c₁ * g) ^ 2 := by rwa [← hk_def, ← hc_def]
    zify [hle_kc] at hx_eq ⊢; linarith
  obtain ⟨z₁, hz_def⟩ : g ∣ z := (Nat.pow_dvd_pow_iff two_ne_zero).mp
    ⟨c₁ ^ 2 + 10 * k₁ ^ 2, by rw [← hcz, hc_def, hk_def]; ring⟩
  have hx₁_pos : 0 < x₁ := pos_of_mul_right hx hx_def
  have hz₁_pos : 0 < z₁ := pos_of_mul_right hz hz_def
  have hxc₁ : x₁ ^ 2 + 10 * k₁ ^ 2 = c₁ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos (n := 2))
    calc g ^ 2 * (x₁ ^ 2 + 10 * k₁ ^ 2) = x ^ 2 + 10 * k ^ 2 := by rw [hx_def, hk_def]; ring
      _ = g ^ 2 * c₁ ^ 2 := by rw [hxc, hc_def]; ring
  have hcz₁ : c₁ ^ 2 + 10 * k₁ ^ 2 = z₁ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos (n := 2))
    calc g ^ 2 * (c₁ ^ 2 + 10 * k₁ ^ 2) = c ^ 2 + 10 * k ^ 2 := by rw [hc_def, hk_def]; ring
      _ = g ^ 2 * z₁ ^ 2 := by rw [hcz, hz_def]; ring
  have hxz_sum : x₁ ^ 2 + z₁ ^ 2 = 2 * c₁ ^ 2 := by linarith
  have hsame : x₁ % 2 = z₁ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x₁ with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one z₁ with hz2 | hz2 <;>
      try omega
    · exfalso
      have : (x₁ ^ 2 + z₁ ^ 2) % 2 = 1 := by
        rw [Nat.add_mod, sq, sq, Nat.mul_mod x₁, Nat.mul_mod z₁, hx2, hz2]
      omega
    · exfalso
      have : (x₁ ^ 2 + z₁ ^ 2) % 2 = 1 := by
        rw [Nat.add_mod, sq, sq, Nat.mul_mod x₁, Nat.mul_mod z₁, hx2, hz2]
      omega
  have hxz_lt : x₁ < z₁ := lt_of_sq_lt_sq_nat (by have := Nat.pow_pos hk₁_pos (n := 2); omega)
  obtain ⟨p, hp_mul⟩ : ∃ p, 2 * p = z₁ - x₁ := ⟨(z₁ - x₁) / 2, by omega⟩
  obtain ⟨q, hq_mul⟩ : ∃ q, 2 * q = z₁ + x₁ := ⟨(z₁ + x₁) / 2, by omega⟩
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hx_eq : x₁ + p = q := by omega
  have hz_eq : z₁ = q + p := by omega
  have hpq_sq : p ^ 2 + q ^ 2 = c₁ ^ 2 := by
    have : 2 * (p ^ 2 + q ^ 2) = 2 * c₁ ^ 2 := by
      calc 2 * (p ^ 2 + q ^ 2) = x₁ ^ 2 + ((x₁ + p) + p) ^ 2 := by rw [← hx_eq]; ring
        _ = x₁ ^ 2 + z₁ ^ 2 := by rw [hx_eq, ← hz_eq]
        _ = 2 * c₁ ^ 2 := hxz_sum
    omega
  have hpq_prod : p * q = 5 * k₁ ^ 2 := by
    have : 4 * (p * q) = 4 * (5 * k₁ ^ 2) := by
      have hdiff : x₁ ^ 2 + 4 * (p * q) = z₁ ^ 2 := by rw [hz_eq, ← hx_eq]; ring
      linarith
    omega
  have hcop_pq : Nat.Coprime p q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd p q
    have hdp : d ∣ p := Nat.gcd_dvd_left p q
    have hdq : d ∣ q := Nat.gcd_dvd_right p q
    have hdc : d ∣ c₁ := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hpq_sq]
      exact Nat.dvd_add (pow_dvd_pow_of_dvd hdp 2) (pow_dvd_pow_of_dvd hdq 2)
    have hd2_prod : d ^ 2 ∣ 5 * k₁ ^ 2 := by
      rw [← hpq_prod, sq]; exact mul_dvd_mul hdp hdq
    have hd_not_5 : ¬ 5 ∣ d := by
      intro h5d
      have h5c : 5 ∣ c₁ := dvd_trans h5d hdc
      rcases h5d with ⟨t, ht⟩
      have h5k₁2 : 5 ∣ k₁ ^ 2 := by
        rcases hd2_prod with ⟨u, hu⟩
        refine ⟨t ^ 2 * u, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 5)
        calc 5 * k₁ ^ 2 = d ^ 2 * u := hu
          _ = 5 * (5 * (t ^ 2 * u)) := by rw [ht]; ring
      have h5k₁ : 5 ∣ k₁ := prime_five_nat.dvd_of_dvd_pow h5k₁2
      have h51 : 5 ∣ 1 := hcop_ck.gcd_eq_one ▸ Nat.dvd_gcd h5c h5k₁
      exact absurd (Nat.le_of_dvd (by norm_num) h51) (by norm_num)
    have hcop_5_d2 : Nat.Coprime 5 (d ^ 2) :=
      (prime_five_nat.coprime_iff_not_dvd.mpr hd_not_5).pow_right 2
    have hd_k₁ : d ∣ k₁ := (Nat.pow_dvd_pow_iff two_ne_zero).mp
      (hcop_5_d2.symm.dvd_of_dvd_mul_left hd2_prod)
    exact Nat.eq_one_of_dvd_coprimes hcop_ck hdc hd_k₁
  rcases coprime_mul_eq_prime_mul_sq prime_five_nat hcop_pq hpq_prod with
    ⟨b, a, hp_eq, hq_eq⟩ | ⟨a, b, hp_eq, hq_eq⟩
  · have hb_pos : 0 < b := pos_of_mul_left (pos_of_mul_right hp_pos hp_eq) (by rw [sq])
    have ha_pos : 0 < a := pos_of_mul_left hq_pos (by rw [hq_eq, sq])
    have hcop_a5b : Nat.Coprime a (5 * b) := by
      have h1 : Nat.Coprime (5 * b ^ 2) (a ^ 2) := by rwa [← hp_eq, ← hq_eq]
      have h5a : Nat.Coprime 5 a := h1.of_dvd ⟨b ^ 2, by ring⟩ ⟨a, by ring⟩
      have hba : Nat.Coprime b a := h1.of_dvd ⟨5 * b, by ring⟩ ⟨a, by ring⟩
      exact (coprime_mul_left_nat h5a hba).symm
    exact not_tenPythAt c₁ ⟨a, b, ha_pos, hb_pos, hcop_a5b,
      by calc a ^ 4 + 25 * b ^ 4 = p ^ 2 + q ^ 2 := by rw [hp_eq, hq_eq]; ring
        _ = c₁ ^ 2 := hpq_sq⟩
  · have ha_pos : 0 < a := pos_of_mul_left hp_pos (by rw [hp_eq, sq])
    have hb_pos : 0 < b := pos_of_mul_left (pos_of_mul_right hq_pos hq_eq) (by rw [sq])
    have hcop_a5b : Nat.Coprime a (5 * b) := by
      have h1 : Nat.Coprime (a ^ 2) (5 * b ^ 2) := by rwa [← hp_eq, ← hq_eq]
      have ha5 : Nat.Coprime a 5 := h1.of_dvd ⟨a, by ring⟩ ⟨b ^ 2, by ring⟩
      have hab : Nat.Coprime a b := h1.of_dvd ⟨a, by ring⟩ ⟨5 * b, by ring⟩
      exact ha5.mul_right hab
    exact not_tenPythAt c₁ ⟨a, b, ha_pos, hb_pos, hcop_a5b,
      by calc a ^ 4 + 25 * b ^ 4 = p ^ 2 + q ^ 2 := by rw [hp_eq, hq_eq]; ring
        _ = c₁ ^ 2 := hpq_sq⟩

private theorem nat_sq_ne_ten_mul_sq {a b : ℕ} (hb : 0 < b) : a ^ 2 ≠ 10 * b ^ 2 := by
  intro h
  obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right a hb)
  have h' : a' ^ 2 = 10 * b' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hg (n := 2))
    calc a' ^ 2 * g ^ 2 = (a' * g) ^ 2 := by ring
      _ = 10 * (b' * g) ^ 2 := h
      _ = 10 * b' ^ 2 * g ^ 2 := by ring
  have h5a2 : 5 ∣ a' ^ 2 := ⟨2 * b' ^ 2, by rw [h']; ring⟩
  obtain ⟨t, rfl⟩ : 5 ∣ a' := prime_five_nat.dvd_of_dvd_pow h5a2
  have h2b : 5 ∣ 2 * b' ^ 2 := ⟨t ^ 2, by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 5)
    calc 5 * (2 * b' ^ 2) = 10 * b' ^ 2 := by ring
      _ = (5 * t) ^ 2 := h'.symm
      _ = 5 * (5 * t ^ 2) := by ring⟩
  have hcop52 : Nat.Coprime 5 2 := by decide
  have h5b' : 5 ∣ b' := prime_five_nat.dvd_of_dvd_pow (hcop52.dvd_of_dvd_mul_left h2b)
  have h51 : 5 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨t, rfl⟩ h5b'
  exact absurd (Nat.le_of_dvd (by norm_num) h51) (by norm_num)

theorem ten_not_congruent_curve :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 100 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hcurve10 : Y ^ 2 = X ^ 3 - ((10 : ℤ) : ℚ) ^ 2 * X := by push_cast; linarith
  obtain ⟨x, c, z, k, hk, hminus, hplus⟩ := congruent_curve_rat_to_int_three_ap 10 hcurve10 hY
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hc_ne : c ≠ 0 := by intro h; subst h; linarith [sq_nonneg x]
  have hz_ne : z ≠ 0 := by intro h; subst h; linarith [sq_nonneg c]
  have hx_ne : x ≠ 0 := by
    intro h; subst h
    have hnat : c.natAbs ^ 2 = 10 * k.natAbs ^ 2 := Int.ofNat_inj.mp (by
      push_cast; simp only [sq_abs]; linarith)
    exact nat_sq_ne_ten_mul_sq (Int.natAbs_pos.mpr hk) hnat
  exact ten_not_congruent_three_ap_nat ⟨x.natAbs, c.natAbs, z.natAbs, k.natAbs,
    Int.natAbs_pos.mpr hx_ne, Int.natAbs_pos.mpr hc_ne,
    Int.natAbs_pos.mpr hz_ne, Int.natAbs_pos.mpr hk,
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith),
    Int.ofNat_inj.mp (by push_cast; simp only [sq_abs]; linarith)⟩

/-! ## 4. Square-Scaled Non-Congruent Families and `{1, 2, 3, 4, 8, 9, 10}` Exclusions -/

/-- `E_4 : Y² = X³ - 16 X` has no non-2-torsion rational points (`4 = 2² · 1`). -/
theorem four_not_congruent_curve :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 16 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  apply int_square_twist_no_non_two_torsion_rat (k := 2) (by norm_num)
  exact ⟨X, Y, by push_cast; linarith, hY⟩

/-- `E_8 : Y² = X³ - 64 X` has no non-2-torsion rational points (`8 = 2 · 2²`). -/
theorem eight_not_congruent_curve :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 64 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  apply double_square_twist_no_non_two_torsion_rat (k := (2 : ℚ)) (by norm_num)
  refine ⟨X, Y, ?_, hY⟩
  unfold OnCongruentCurveRat
  linarith

/-- `E_9 : Y² = X³ - 81 X` has no non-2-torsion rational points (`9 = 3² · 1`). -/
theorem nine_not_congruent_curve :
    ¬ ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - 81 * X ∧ Y ≠ 0 := by
  rintro ⟨X, Y, hcurve, hY⟩
  apply int_square_twist_no_non_two_torsion_rat (k := 3) (by norm_num)
  exact ⟨X, Y, by push_cast; linarith, hY⟩

/-- General square-scaled `3 * k²` non-congruence over `ℚ` (`k ≠ 0`), covering `3, 12, 27, …`. -/
theorem three_mul_sq_not_congruent_curve {k : ℚ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (3 * k ^ 2) X Y := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hex : ∃ X' Y' : ℚ, CurveScaling.IsNonTwoTorsionRat (k ^ 2 * 3) X' Y' := by
    refine ⟨X, Y, ?_, hY⟩
    unfold CurveScaling.OnCongruentCurveRat
    unfold OnCongruentCurveRat at hcurve
    linear_combination hcurve
  obtain ⟨X₀, Y₀, hcurve₀, hY₀⟩ := (CurveScaling.exists_non_two_torsion_rat_scale_iff hk).mpr hex
  apply three_not_congruent_curve
  refine ⟨X₀, Y₀, ?_, hY₀⟩
  unfold CurveScaling.OnCongruentCurveRat at hcurve₀
  linarith

/-- General square-scaled `10 * k²` non-congruence over `ℚ` (`k ≠ 0`), covering `10, 40, 90, …`. -/
theorem ten_mul_sq_not_congruent_curve {k : ℚ} (hk : k ≠ 0) :
    ¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (10 * k ^ 2) X Y := by
  rintro ⟨X, Y, hcurve, hY⟩
  have hex : ∃ X' Y' : ℚ, CurveScaling.IsNonTwoTorsionRat (k ^ 2 * 10) X' Y' := by
    refine ⟨X, Y, ?_, hY⟩
    unfold CurveScaling.OnCongruentCurveRat
    unfold OnCongruentCurveRat at hcurve
    linear_combination hcurve
  obtain ⟨X₀, Y₀, hcurve₀, hY₀⟩ := (CurveScaling.exists_non_two_torsion_rat_scale_iff hk).mpr hex
  apply ten_not_congruent_curve
  refine ⟨X₀, Y₀, ?_, hY₀⟩
  unfold CurveScaling.OnCongruentCurveRat at hcurve₀
  linarith

/-- None of `d ∈ [1, 2, 3, 4, 8, 9, 10]` admits a non-2-torsion rational point on `E_d(ℚ)`. -/
theorem nonCongruent_curve_1_2_3_4_8_9_10 (d : ℤ)
    (hd : d ∈ ([1, 2, 3, 4, 8, 9, 10] : List ℤ)) :
    ¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rintro ⟨X, Y, hcurve, hY⟩
    unfold OnCongruentCurveRat at hcurve; push_cast at hcurve
    exact one_not_congruent_curve ⟨X, Y, by linarith, hY⟩
  · rintro ⟨X, Y, hcurve, hY⟩
    unfold OnCongruentCurveRat at hcurve; push_cast at hcurve
    exact two_not_congruent_curve ⟨X, Y, by linarith, hY⟩
  · rintro ⟨X, Y, hcurve, hY⟩
    unfold OnCongruentCurveRat at hcurve; push_cast at hcurve
    exact three_not_congruent_curve ⟨X, Y, by linarith, hY⟩
  · rintro ⟨X, Y, hcurve, hY⟩
    unfold OnCongruentCurveRat at hcurve; push_cast at hcurve
    exact four_not_congruent_curve ⟨X, Y, by linarith, hY⟩
  · rintro ⟨X, Y, hcurve, hY⟩
    unfold OnCongruentCurveRat at hcurve; push_cast at hcurve
    exact eight_not_congruent_curve ⟨X, Y, by linarith, hY⟩
  · rintro ⟨X, Y, hcurve, hY⟩
    unfold OnCongruentCurveRat at hcurve; push_cast at hcurve
    exact nine_not_congruent_curve ⟨X, Y, by linarith, hY⟩
  · rintro ⟨X, Y, hcurve, hY⟩
    unfold OnCongruentCurveRat at hcurve; push_cast at hcurve
    exact ten_not_congruent_curve ⟨X, Y, by linarith, hY⟩

/-- **Unconditional Non-Congruence of `{1, 2, 3, 4, 8, 9, 10}`**: each fails `IsCongruentNumber`,
admits no non-2-torsion rational point on `E_d`, and evaluates `tunnellCandidate d.toNat = false`. -/
theorem nonCongruent_1_2_3_4_8_9_10 (d : ℤ)
    (hd : d ∈ ([1, 2, 3, 4, 8, 9, 10] : List ℤ)) :
    ¬ IsCongruentNumber d ∧
    (¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y) ∧
    tunnellCandidate d.toNat = false := by
  have hno := nonCongruent_curve_1_2_3_4_8_9_10 d hd
  have hd_pos : 0 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have htun : tunnellCandidate d.toNat = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨fun hc => hno ((isCongruentNumber_iff_nonTwoTorsionRat hd_pos).mp hc), hno, htun⟩

/-! ## 5. Congruent Witnesses, Complete `1 ≤ d ≤ 10` Table, and `d = 24` Mod-24 Step Benchmark -/

/-- **Constructive Congruent Witnesses `{5, 6, 7, 14, 15, 20, 21, 24, 30, 34}`**: every member is
a congruent number, admits an explicit square-abscissa non-2-torsion rational point on `E_d`, and
passes `tunnellCandidate`. -/
theorem congruent_witnesses_ten (d : ℤ)
    (hd : d ∈ ([5, 6, 7, 14, 15, 20, 21, 24, 30, 34] : List ℤ)) :
    IsCongruentNumber d ∧
    (∃ X Y : ℚ, IsSquareAbscissaNonTwoTorsionRat (d : ℚ) X Y) ∧
    tunnellCandidate d.toNat = true := by
  refine ⟨canonical_congruent_isCongruentNumber d hd,
    canonical_congruent_square_abscissa_point d hd, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Complete Unconditional `1 ≤ d ≤ 10` Congruent-Number & Tunnell Equivalence Theorem**:
On the entire range `1 ≤ d ≤ 10` (with zero gaps and without assuming BSD),
`IsCongruentNumber d ↔ (∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y) ↔ d ∈ [5, 6, 7] ↔
tunnellCandidate d.toNat = true`. -/
theorem congruent_classification_1_to_10 (d : ℤ) (h1 : 1 ≤ d) (h10 : d ≤ 10) :
    (IsCongruentNumber d ↔ d ∈ ([5, 6, 7] : List ℤ)) ∧
    ((∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y) ↔ d ∈ ([5, 6, 7] : List ℤ)) ∧
    (IsCongruentNumber d ↔ tunnellCandidate d.toNat = true) := by
  have hd_cases :
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
      d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hnc, hne, ht⟩ := nonCongruent_1_2_3_4_8_9_10 1 (by simp)
    exact ⟨⟨fun h => (hnc h).elim, by simp⟩, ⟨fun h => (hne h).elim, by simp⟩,
      ⟨fun h => (hnc h).elim, fun h => by rw [ht] at h; cases h⟩⟩
  · obtain ⟨hnc, hne, ht⟩ := nonCongruent_1_2_3_4_8_9_10 2 (by simp)
    exact ⟨⟨fun h => (hnc h).elim, by simp⟩, ⟨fun h => (hne h).elim, by simp⟩,
      ⟨fun h => (hnc h).elim, fun h => by rw [ht] at h; cases h⟩⟩
  · obtain ⟨hnc, hne, ht⟩ := nonCongruent_1_2_3_4_8_9_10 3 (by simp)
    exact ⟨⟨fun h => (hnc h).elim, by simp⟩, ⟨fun h => (hne h).elim, by simp⟩,
      ⟨fun h => (hnc h).elim, fun h => by rw [ht] at h; cases h⟩⟩
  · obtain ⟨hnc, hne, ht⟩ := nonCongruent_1_2_3_4_8_9_10 4 (by simp)
    exact ⟨⟨fun h => (hnc h).elim, by simp⟩, ⟨fun h => (hne h).elim, by simp⟩,
      ⟨fun h => (hnc h).elim, fun h => by rw [ht] at h; cases h⟩⟩
  · obtain ⟨hc, ⟨X, Y, hpt, _⟩, ht⟩ := congruent_witnesses_ten 5 (by simp)
    exact ⟨⟨fun _ => by simp, fun _ => hc⟩, ⟨fun _ => by simp, fun _ => ⟨X, Y, hpt⟩⟩,
      ⟨fun _ => ht, fun _ => hc⟩⟩
  · obtain ⟨hc, ⟨X, Y, hpt, _⟩, ht⟩ := congruent_witnesses_ten 6 (by simp)
    exact ⟨⟨fun _ => by simp, fun _ => hc⟩, ⟨fun _ => by simp, fun _ => ⟨X, Y, hpt⟩⟩,
      ⟨fun _ => ht, fun _ => hc⟩⟩
  · obtain ⟨hc, ⟨X, Y, hpt, _⟩, ht⟩ := congruent_witnesses_ten 7 (by simp)
    exact ⟨⟨fun _ => by simp, fun _ => hc⟩, ⟨fun _ => by simp, fun _ => ⟨X, Y, hpt⟩⟩,
      ⟨fun _ => ht, fun _ => hc⟩⟩
  · obtain ⟨hnc, hne, ht⟩ := nonCongruent_1_2_3_4_8_9_10 8 (by simp)
    exact ⟨⟨fun h => (hnc h).elim, by simp⟩, ⟨fun h => (hne h).elim, by simp⟩,
      ⟨fun h => (hnc h).elim, fun h => by rw [ht] at h; cases h⟩⟩
  · obtain ⟨hnc, hne, ht⟩ := nonCongruent_1_2_3_4_8_9_10 9 (by simp)
    exact ⟨⟨fun h => (hnc h).elim, by simp⟩, ⟨fun h => (hne h).elim, by simp⟩,
      ⟨fun h => (hnc h).elim, fun h => by rw [ht] at h; cases h⟩⟩
  · obtain ⟨hnc, hne, ht⟩ := nonCongruent_1_2_3_4_8_9_10 10 (by simp)
    exact ⟨⟨fun h => (hnc h).elim, by simp⟩, ⟨fun h => (hne h).elim, by simp⟩,
      ⟨fun h => (hnc h).elim, fun h => by rw [ht] at h; cases h⟩⟩

/-- **Smallest `24`-Divisible Step Benchmark (`d = 24 = 2² · 6`)**:
Every primitive `3 × 3` magic square of squares has `24 ∣ u` and `24 ∣ v` (`Mod24`). The smallest
positive multiple `d = 24` is ALREADY congruent at integer center `c = 5`:
`5² - 24 = 1²`, `5² + 24 = 7²`, giving the integral square-abscissa point `(25, 35)` on `E_{24}`,
which explains why single-3-AP Fermat descent (`SquarefreeCoreBounds`) cannot exclude `d = 24`. -/
theorem step_24_congruent_at_center_five :
    (5 : ℤ) ^ 2 - 24 = 1 ^ 2 ∧
    (5 : ℤ) ^ 2 + 24 = 7 ^ 2 ∧
    IsNonTwoTorsionPoint 24 (5 ^ 2) 35 ∧
    IsCongruentNumber 24 ∧
    sqfreePart 24 = 6 ∧
    tunnellCandidate 24 = true :=
  ⟨by norm_num, by norm_num, congruent_curve_int_point_24,
   isCongruentNumber_24, by decide, by decide⟩

end MagicSquared.Literature.TunnellCriterionExamples

export MagicSquared.Literature.TunnellCriterionExamples (
  isCongruentNumber_iff_nonTwoTorsionRat
  tunnellOddCounts
  tunnellEvenCounts
  sqfreePart
  tunnellCandidate
  tunnellPassList34
  tunnellFailList34
  tunnellCandidate_iff_mem_pass34
  tunnellCandidate_false_of_mem_fail34
  three_not_congruent_curve
  four_not_congruent_curve
  eight_not_congruent_curve
  nine_not_congruent_curve
  ten_not_congruent_curve
  nonCongruent_1_2_3_4_8_9_10
  congruent_witnesses_ten
  congruent_classification_1_to_10
  step_24_congruent_at_center_five
)
