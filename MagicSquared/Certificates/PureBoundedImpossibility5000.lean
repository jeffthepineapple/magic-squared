import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pure-Kernel Bounded Impossibility (`c > 5,000`, `a₁₁ > 25,000,000`, `M > 75,000,000`)

Without invoking `native_decide` (`VERIFIED`, standard axioms `{propext, Classical.choice, Quot.sound}`
only), this module replaces the first computational certificate shard (`Shard01`, `1 ≤ c ≤ 5,000`)
with a 100% pure-kernel, search-free algebraic proof that **every** `3×3` magic square of 9 distinct
positive squares satisfies `5,124 < c` (`5,125 ≤ c`, hence `5,000 < c`), `25,000,000 < S.a11`
(`26,265,625 ≤ S.a11`), and `75,000,000 < M` (`78,796,875 ≤ M`):

1. **Octic Sum-of-Squares Envelope (`octic_step_prod_bound_of_dvd`)**:
   `(u + v)^8 - 108 * (u * v * (u + v) * (u - v))^2 = (u + v)^2 * (u^2 - 4*u*v + v^2)^2 * (u^2 + 14*u*v + v^2) ≥ 0`,
   so for normalized `0 < v < u` with `u + v < c^2`, any divisor `D ∣ |u*v*(u+v)*(u-v)|` satisfies
   `108 * D^2 < c^16`.
2. **Five-Prime Modular Dichotomy (`{29, 37, 41, 53, 61}` + `MasterStepDivisor`)**:
   Combining `D_master = 10,874,305,049,245,244,006,400` with `Mod29`, `Mod37`, `Mod41`, `Mod53`,
   `Mod61`, `PrimeMod4`, `PrimePowerImpossibility`, and `SemiprimeCenterImpossibility` rules out
   all `c ≤ 5,124` (with `5,125 = 5^3 × 41` the minimal algebraic survivor).
-/

namespace MagicSquared.Certificates.PureBoundedImpossibility5000

open MagicSquared.Core.CenterParityAndSign
open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Modular.Mod29
open MagicSquared.Modular.Mod37
open MagicSquared.Modular.Mod41
open MagicSquared.Modular.Mod53
open MagicSquared.Modular.Mod61
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility

/-! ## Arithmetic & Divisibility Helpers -/

private theorem split_prime_five_or_ge_thirteen {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    p = 5 ∨ 13 ≤ p := by
  by_cases h13 : 13 ≤ p
  · exact Or.inr h13
  · left
    have h2 := hp.two_le
    rcases (by omega : p = 5 ∨ p = 9) with rfl | rfl
    · rfl
    · exact absurd hp (by decide)

private theorem split_prime_le_28_cases {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (hle : p ≤ 28) : p = 5 ∨ p = 13 ∨ p = 17 := by
  have h2 := hp.two_le
  have hmod : p = 5 ∨ p = 9 ∨ p = 13 ∨ p = 17 ∨ p = 21 ∨ p = 25 := by omega
  revert hp
  rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Any composite `1 (mod 4)`-only integer `m > 1` is in `{25, 65, 85, 125}` or satisfies `145 ≤ m`. -/
private theorem composite_split_factor_cases {m : ℕ} (hm1 : 1 < m) (hnprim : ¬ Nat.Prime m)
    (hall : ∀ q : ℕ, Nat.Prime q → q ∣ m → q % 4 = 1) :
    m = 25 ∨ m = 65 ∨ m = 85 ∨ m = 125 ∨ 145 ≤ m := by
  by_cases h145 : 145 ≤ m
  · exact Or.inr (Or.inr (Or.inr (Or.inr h145)))
  have hm_le : m ≤ 144 := by omega
  let q₁ := m.minFac
  have hq₁ : Nat.Prime q₁ := Nat.minFac_prime (by omega)
  obtain ⟨k₁, hk₁⟩ : q₁ ∣ m := Nat.minFac_dvd m
  have hq₁_mod : q₁ % 4 = 1 := hall q₁ hq₁ ⟨k₁, hk₁⟩
  have hk₁_gt1 : 1 < k₁ := by
    rcases eq_or_ne k₁ 0 with rfl | _
    · omega
    · rcases eq_or_ne k₁ 1 with rfl | _
      · exact absurd (by simpa using hk₁ : m = q₁) (fun h => hnprim (h ▸ hq₁))
      · omega
  let q₂ := k₁.minFac
  have hq₂ : Nat.Prime q₂ := Nat.minFac_prime (by omega)
  obtain ⟨k₂, hk₂⟩ : q₂ ∣ k₁ := Nat.minFac_dvd k₁
  have hq₂_dvd_m : q₂ ∣ m := ⟨q₁ * k₂, by rw [hk₁, hk₂]; ring⟩
  have hq₂_mod : q₂ % 4 = 1 := hall q₂ hq₂ hq₂_dvd_m
  have hq₁_le_q₂ : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂.two_le hq₂_dvd_m
  have hk₂_pos : 1 ≤ k₂ := by
    rcases eq_or_ne k₂ 0 with rfl | _ <;> [rw [mul_zero] at hk₂; skip] <;> omega
  have hq₁_eq5 : q₁ = 5 := by
    rcases split_prime_five_or_ge_thirteen hq₁ hq₁_mod with h5 | h13
    · exact h5
    · exfalso
      have hq₂13 : 13 ≤ q₂ := le_trans h13 hq₁_le_q₂
      have hprod : 13 * (13 * 1) ≤ q₁ * (q₂ * k₂) :=
        Nat.mul_le_mul h13 (Nat.mul_le_mul hq₂13 hk₂_pos)
      rw [← hk₂, ← hk₁] at hprod
      omega
  have hm_eq : m = 5 * (q₂ * k₂) := by rw [hk₁, hq₁_eq5, hk₂]
  have hk₁_le : q₂ * k₂ ≤ 28 := by omega
  have hq₂_le28 : q₂ ≤ 28 := by
    have := Nat.mul_le_mul_left q₂ hk₂_pos
    omega
  by_cases hk₂1 : k₂ = 1
  · rcases split_prime_le_28_cases hq₂ hq₂_mod hq₂_le28 with h5 | h13 | h17
    · exact Or.inl (by rw [hm_eq, h5, hk₂1])
    · exact Or.inr (Or.inl (by rw [hm_eq, h13, hk₂1]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hm_eq, h17, hk₂1])))
  · let q₃ := k₂.minFac
    have hq₃ : Nat.Prime q₃ := Nat.minFac_prime (by omega)
    obtain ⟨k₃, hk₃⟩ : q₃ ∣ k₂ := Nat.minFac_dvd k₂
    have hq₃_mod : q₃ % 4 = 1 := hall q₃ hq₃ ⟨5 * q₂ * k₃, by rw [hm_eq, hk₃]; ring⟩
    have hq₃_ge5 : 5 ≤ q₃ := by have := hq₃.two_le; omega
    have hk₂_ge5 : 5 ≤ k₂ := le_trans hq₃_ge5 (Nat.minFac_le (by omega))
    have hq₂_ge5 : 5 ≤ q₂ := hq₁_eq5 ▸ hq₁_le_q₂
    have hq₂_eq5 : q₂ = 5 := by
      have h5q : q₂ * 5 ≤ 28 := le_trans (Nat.mul_le_mul_left q₂ hk₂_ge5) hk₁_le
      omega
    have hk₂_eq5 : k₂ = 5 := by rw [hq₂_eq5] at hk₁_le; omega
    exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hm_eq, hq₂_eq5, hk₂_eq5]))))

private theorem prime_dvd_natAbs_of_dvd_center_sq_mul {p c : ℕ} {P : ℤ}
    (hp : Nat.Prime p) (hnc : ¬ p ∣ c) (hdvd : (p : ℤ) ∣ ((c : ℤ) ^ 2) * P) :
    p ∣ P.natAbs := by
  have hnat : p ∣ (((c : ℤ) ^ 2) * P).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  rw [Int.natAbs_mul] at hnat
  have hc2 : (((c : ℤ) ^ 2)).natAbs = c * c := by
    rw [sq, Int.natAbs_mul, Int.natAbs_ofNat]
  rw [hc2, mul_assoc] at hnat
  have h1 : p ∣ c * P.natAbs := (hp.dvd_mul.mp hnat).resolve_left hnc
  exact (hp.dvd_mul.mp h1).resolve_left hnc

private theorem not_dvd_of_quot_rem {p d q r : ℕ} (hr0 : 0 < r) (hrp : r < p)
    (heq : p * q + r = d) : ¬ p ∣ d := by
  rintro ⟨k, hk⟩
  rcases le_or_lt k q with hle | hgt
  · exact Nat.ne_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left p hle)
      (heq ▸ Nat.lt_add_of_pos_right hr0)) hk.symm
  · have hq1 : q + 1 ≤ k := hgt
    exact Nat.ne_of_gt (lt_of_lt_of_le
      (by rw [← heq, mul_add, mul_one]; exact Nat.add_lt_add_left hrp (p * q))
      (Nat.mul_le_mul_left p hq1)) hk.symm

private theorem not_29_dvd_D0 : ¬ 29 ∣ 10874305049245244006400 :=
  not_dvd_of_quot_rem (q := 374976036180870482979) (r := 9) (by norm_num) (by norm_num) (by norm_num)
private theorem not_37_dvd_D0 : ¬ 37 ∣ 10874305049245244006400 :=
  not_dvd_of_quot_rem (q := 293900136466087675848) (r := 24) (by norm_num) (by norm_num) (by norm_num)
private theorem not_41_dvd_D0 : ¬ 41 ∣ 10874305049245244006400 :=
  not_dvd_of_quot_rem (q := 265226952420615707473) (r := 7) (by norm_num) (by norm_num) (by norm_num)
private theorem not_53_dvd_D0 : ¬ 53 ∣ 10874305049245244006400 :=
  not_dvd_of_quot_rem (q := 205175566966891396347) (r := 9) (by norm_num) (by norm_num) (by norm_num)
private theorem not_61_dvd_D0 : ¬ 61 ∣ 10874305049245244006400 :=
  not_dvd_of_quot_rem (q := 178267295889266295186) (r := 54) (by norm_num) (by norm_num) (by norm_num)

private theorem mul_prime_dvd_of_not_dvd_left {d p n : ℕ} (hp : Nat.Prime p)
    (hnd : ¬ p ∣ d) (hd : d ∣ n) (hp_n : p ∣ n) : d * p ∣ n :=
  ((hp.coprime_iff_not_dvd.mpr hnd).symm).mul_dvd_of_dvd_of_dvd hd hp_n

private theorem two_primes_dvd_gt_5124 {R : RootSquare3x3} {p q : ℕ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq_ne : p ≠ q)
    (hge : 5124 < 5 * p * q) (hpdvd : p ∣ R.r11) (hqdvd : q ∣ R.r11) :
    5124 < R.r11 := by
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h =>
    hpq_ne ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
  have hk_ne0 : k ≠ 0 := by
    intro hk0; rw [hk0, mul_zero] at hk
    exact Nat.ne_of_gt hpos.2.2.2.2.1 hk
  have hk_ne1 : k ≠ 1 := by
    intro hk1; rw [hk1, mul_one] at hk
    apply no_magic_square_semiprime_center p q hp hq R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2
    rw [hk]
  let r := k.minFac
  have hr : Nat.Prime r := Nat.minFac_prime hk_ne1
  have hr_mod : r % 4 = 1 := (primitive_center_primes_one_mod_four R hpos hprim hmag).1 r hr
    (dvd_trans (Nat.minFac_dvd k) ⟨p * q, by rw [hk, mul_comm]⟩)
  have hr_ge5 : 5 ≤ r := by have := hr.two_le; omega
  have hk_ge5 : 5 ≤ k := le_trans hr_ge5 (Nat.minFac_le (Nat.pos_of_ne_zero hk_ne0))
  have hle : 5 * p * q ≤ R.r11 := by
    calc
      5 * p * q = (p * q) * 5 := by ring
      _ ≤ (p * q) * k := Nat.mul_le_mul_left (p * q) hk_ge5
      _ = R.r11 := hk.symm
  exact lt_of_lt_of_le hge hle

/-! ## Octic Sum-of-Squares Envelope (`108 * D^2 < c^16`) -/

/-- For normalized Lucas parameters `0 < v < u` with `u + v < c^2`, any natural divisor `D` of
`(u * v * (u + v) * (u - v)).natAbs` satisfies the octic envelope `108 * D^2 < c^16`. -/
theorem octic_step_prod_bound_of_dvd {c D : ℕ} {u v : ℤ}
    (hv : 0 < v) (hvu : v < u) (hsum : u + v < (c : ℤ) ^ 2)
    (hdvd : D ∣ (u * v * (u + v) * (u - v)).natAbs) :
    108 * D ^ 2 < c ^ 16 := by
  set P : ℤ := u * v * (u + v) * (u - v)
  have hu : 0 < u := lt_trans hv hvu
  have huv_pos : 0 < u + v := by linarith
  have hsub_pos : 0 < u - v := by linarith
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hsos : (u + v) ^ 8 - 108 * P ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by
    dsimp [P]; ring
  have hrhs_nonneg :
      0 ≤ (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by
    positivity
  have hle_int : 108 * P ^ 2 ≤ (u + v) ^ 8 := by linarith
  let S_uv : ℕ := (u + v).natAbs
  let Pn : ℕ := P.natAbs
  have hS_cast : (S_uv : ℤ) = u + v := Int.natAbs_of_nonneg huv_pos.le
  have hP_cast : (Pn : ℤ) = P := Int.natAbs_of_nonneg hP_pos.le
  have hle_nat : 108 * Pn ^ 2 ≤ S_uv ^ 8 := by
    have h1 : ((108 * Pn ^ 2 : ℕ) : ℤ) ≤ ((S_uv ^ 8 : ℕ) : ℤ) := by
      calc ((108 * Pn ^ 2 : ℕ) : ℤ) = 108 * (Pn : ℤ) ^ 2 := by push_cast; ring
        _ = 108 * P ^ 2 := by rw [hP_cast]
        _ ≤ (u + v) ^ 8 := hle_int
        _ = (S_uv : ℤ) ^ 8 := by rw [hS_cast]
        _ = ((S_uv ^ 8 : ℕ) : ℤ) := by push_cast; ring
    exact_mod_cast h1
  have hS_lt : S_uv < c ^ 2 := by
    have h1 : (S_uv : ℤ) < ((c ^ 2 : ℕ) : ℤ) := by push_cast; rw [hS_cast]; exact hsum
    exact_mod_cast h1
  have hpow_lt : S_uv ^ 8 < (c ^ 2) ^ 8 := Nat.pow_lt_pow_left hS_lt (by decide)
  have hP_nat_pos : 0 < Pn := Int.natAbs_pos.mpr hP_pos.ne'
  have hD_le : D ≤ Pn := Nat.le_of_dvd hP_nat_pos hdvd
  have hD2_le : 108 * D ^ 2 ≤ 108 * Pn ^ 2 :=
    Nat.mul_le_mul_left 108 (Nat.pow_le_pow_left hD_le 2)
  have hc16 : (c ^ 2) ^ 8 = c ^ 16 := by ring
  exact lt_of_le_of_lt (le_trans hD2_le hle_nat) (hc16 ▸ hpow_lt)

/-- Isolated octic 4-prime helper using pairwise prime distinctness (zero large `decide`). -/
private theorem octic_4primes_gt {c B p₁ p₂ p₃ p₄ : ℕ} {u v : ℤ}
    (hv : 0 < v) (hvu : v < u) (hsum : u + v < (c : ℤ) ^ 2)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃) (hp₄ : Nat.Prime p₄)
    (hn1 : ¬ p₁ ∣ 10874305049245244006400)
    (hn2 : ¬ p₂ ∣ 10874305049245244006400)
    (hn3 : ¬ p₃ ∣ 10874305049245244006400)
    (hn4 : ¬ p₄ ∣ 10874305049245244006400)
    (hne12 : p₁ ≠ p₂) (hne13 : p₁ ≠ p₃) (hne23 : p₂ ≠ p₃)
    (hne14 : p₁ ≠ p₄) (hne24 : p₂ ≠ p₄) (hne34 : p₃ ≠ p₄)
    (hD0 : 10874305049245244006400 ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d1 : p₁ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d2 : p₂ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d3 : p₃ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (d4 : p₄ ∣ (u * v * (u + v) * (u - v)).natAbs)
    (hB : B ^ 16 ≤ 108 * (10874305049245244006400 * p₁ * p₂ * p₃ * p₄) ^ 2) :
    B < c := by
  have np_prime : ∀ {q r : ℕ}, Nat.Prime q → Nat.Prime r → r ≠ q → ¬ q ∣ r :=
    fun hq hr hne h => hne ((hr.eq_one_or_self_of_dvd _ h).resolve_left hq.ne_one).symm
  have h2 : ¬ p₂ ∣ 10874305049245244006400 * p₁ := fun h =>
    (hp₂.dvd_mul.mp h).elim hn2 (np_prime hp₂ hp₁ hne12)
  have h3 : ¬ p₃ ∣ 10874305049245244006400 * p₁ * p₂ := fun h =>
    (hp₃.dvd_mul.mp h).elim
      (fun h' => (hp₃.dvd_mul.mp h').elim hn3 (np_prime hp₃ hp₁ hne13))
      (np_prime hp₃ hp₂ hne23)
  have h4 : ¬ p₄ ∣ 10874305049245244006400 * p₁ * p₂ * p₃ := fun h =>
    (hp₄.dvd_mul.mp h).elim
      (fun h' => (hp₄.dvd_mul.mp h').elim
        (fun h'' => (hp₄.dvd_mul.mp h'').elim hn4 (np_prime hp₄ hp₁ hne14))
        (np_prime hp₄ hp₂ hne24))
      (np_prime hp₄ hp₃ hne34)
  have hdvd := mul_prime_dvd_of_not_dvd_left hp₄ h4
    (mul_prime_dvd_of_not_dvd_left hp₃ h3
      (mul_prime_dvd_of_not_dvd_left hp₂ h2
        (mul_prime_dvd_of_not_dvd_left hp₁ hn1 hD0 d1) d2) d3) d4
  have hoct := octic_step_prod_bound_of_dvd hv hvu hsum hdvd
  by_contra hnot
  have hle : c ≤ B := Nat.le_of_not_lt hnot
  exact absurd (le_trans (Nat.pow_le_pow_left hle 16) hB) (not_le_of_gt hoct)

private theorem single_prime_gt_5124 {R : RootSquare3x3} {p B : ℕ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hp : Nat.Prime p) (hdvd : p ∣ R.r11) (hB : B < R.r11)
    (h25 : p * 25 ≤ B) (h65 : p * 65 ≤ B)
    (h85 : p * 85 ≤ B ∨ 5124 < p * 85)
    (h125 : p * 125 ≤ B ∨ 5124 < p * 125)
    (h145 : 5124 < p * 145) :
    5124 < R.r11 := by
  obtain ⟨m, hm, hm_ne0, hm_ne1, hm_np, hall_m⟩ :
      ∃ m : ℕ, R.r11 = p * m ∧ m ≠ 0 ∧ m ≠ 1 ∧ ¬ Nat.Prime m ∧
        (∀ q : ℕ, Nat.Prime q → q ∣ m → q % 4 = 1) := by
    obtain ⟨m, hm⟩ := hdvd
    have hall_c := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
    refine ⟨m, hm, ?_, ?_, ?_, fun q hq hqm => hall_c q hq (hm ▸ dvd_mul_of_dvd_right hqm p)⟩
    · intro hm0; rw [hm0, mul_zero] at hm; exact Nat.ne_of_gt hpos.2.2.2.2.1 hm
    · intro hm1; rw [hm1, mul_one] at hm
      apply no_magic_square_prime_center_of_prime_power p hp R.toSquare hmag
      change (R.r11 : ℤ) ^ 2 = (p : ℤ) ^ 2; rw [hm]
    · intro hmp
      apply no_magic_square_semiprime_center p m hp hmp R.toSquare hmag
      change (R.r11 : ℤ) ^ 2 = ((p * m : ℕ) : ℤ) ^ 2; rw [hm]
  rcases composite_split_factor_cases (by omega) hm_np hall_m with rfl | rfl | rfl | rfl | hm145
  · exfalso; omega
  · exfalso; omega
  · rcases h85 with hle | hgt <;> omega
  · rcases h125 with hle | hgt <;> omega
  · exact lt_of_lt_of_le h145 (hm ▸ Nat.mul_le_mul_left p hm145)

/-! ## Pure-Kernel Bounded Impossibility Theorems (`c > 5,000`, `5,124 < c`) -/

/-- **Pure-Kernel Primitive Center Root Lower Bound (`5,124 < R.r11`, i.e., `5,125 ≤ R.r11`).**
Proved by pure algebra (`MasterStepDivisor` + `Mod29/37/41/53/61` + octic SOS + `SemiprimeCenterImpossibility`)
with zero `native_decide` and zero `checkCenterCandidate` loops. -/
theorem pure_no_primitive_magic_center_le_5124 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      5124 < R.r11 := by
  intro R₀ hpos₀ hprim₀ hmag₀
  obtain ⟨R, u, v, hpos, hprim, hmag, hr_eq, hv, hvu, _hu2v, hsum, hluc, _⟩ :=
    exists_primitive_normalized_rootSquare R₀ hpos₀ hprim₀ hmag₀
  rw [← hr_eq]
  have hmagL : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc ▸ hmag
  have hD0 := master_step_prod_divisor_natAbs R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  have hp29 : Nat.Prime 29 := by decide
  have hp37 : Nat.Prime 37 := by decide
  have hp41 : Nat.Prime 41 := by decide
  have hp53 : Nat.Prime 53 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hdvd29 : ¬ 29 ∣ R.r11 → 29 ∣ (u * v * (u + v) * (u - v)).natAbs := fun hnc =>
    prime_dvd_natAbs_of_dvd_center_sq_mul hp29 hnc (by
      obtain ⟨k, hk⟩ := lucas_dvd_29_product_of_magic ((R.r11 : ℤ) ^ 2) u v hmagL
      exact ⟨k * ((u + v) * (u - v)), by rw [show ((R.r11 : ℤ) ^ 2) * (u * v * (u + v) * (u - v)) =
        (((R.r11 : ℤ) ^ 2) * u * v) * ((u + v) * (u - v)) by ring, hk]; ring⟩)
  have hdvd37 : ¬ 37 ∣ R.r11 → 37 ∣ (u * v * (u + v) * (u - v)).natAbs := fun hnc =>
    prime_dvd_natAbs_of_dvd_center_sq_mul hp37 hnc (by
      obtain ⟨k, hk⟩ := lucas_dvd_37_product_of_magic ((R.r11 : ℤ) ^ 2) u v hmagL
      exact ⟨k * ((u + v) * (u - v)), by rw [show ((R.r11 : ℤ) ^ 2) * (u * v * (u + v) * (u - v)) =
        (((R.r11 : ℤ) ^ 2) * u * v) * ((u + v) * (u - v)) by ring, hk]; ring⟩)
  have hdvd41 : ¬ 41 ∣ R.r11 → 41 ∣ (u * v * (u + v) * (u - v)).natAbs := fun hnc =>
    prime_dvd_natAbs_of_dvd_center_sq_mul hp41 hnc (by
      obtain ⟨k, hk⟩ := (lucas_mod41_dvd_products ((R.r11 : ℤ) ^ 2) u v hmagL.2.2).1
      exact ⟨k, by rw [show ((R.r11 : ℤ) ^ 2) * (u * v * (u + v) * (u - v)) =
        ((R.r11 : ℤ) ^ 2) * u * v * (u + v) * (u - v) by ring, hk]; push_cast; ring⟩)
  have hdvd53 : ¬ 53 ∣ R.r11 → 53 ∣ (u * v * (u + v) * (u - v)).natAbs := fun hnc =>
    prime_dvd_natAbs_of_dvd_center_sq_mul hp53 hnc (by
      obtain ⟨k, hk⟩ := lucas_dvd_53_product_of_magic ((R.r11 : ℤ) ^ 2) u v hmagL
      exact ⟨k, by rw [show ((R.r11 : ℤ) ^ 2) * (u * v * (u + v) * (u - v)) =
        ((R.r11 : ℤ) ^ 2) * u * v * (u + v) * (u - v) by ring, hk]; push_cast; ring⟩)
  have hdvd61 : ¬ 61 ∣ R.r11 → 61 ∣ (u * v * (u + v) * (u - v)).natAbs := fun hnc =>
    prime_dvd_natAbs_of_dvd_center_sq_mul hp61 hnc (by
      obtain ⟨k, hk⟩ := lucas_dvd_61_product_of_magic ((R.r11 : ℤ) ^ 2) u v hmagL
      exact ⟨k, by rw [show ((R.r11 : ℤ) ^ 2) * (u * v * (u + v) * (u - v)) =
        ((R.r11 : ℤ) ^ 2) * u * v * (u + v) * (u - v) by ring, hk]; push_cast; ring⟩)
  by_cases h29 : 29 ∣ R.r11
  · by_cases h37 : 37 ∣ R.r11
    · exact two_primes_dvd_gt_5124 hpos hprim hmag hp29 hp37 (by decide) (by norm_num) h29 h37
    · by_cases h41 : 41 ∣ R.r11
      · exact two_primes_dvd_gt_5124 hpos hprim hmag hp29 hp41 (by decide) (by norm_num) h29 h41
      · by_cases h53 : 53 ∣ R.r11
        · exact two_primes_dvd_gt_5124 hpos hprim hmag hp29 hp53 (by decide) (by norm_num) h29 h53
        · by_cases h61 : 61 ∣ R.r11
          · exact two_primes_dvd_gt_5124 hpos hprim hmag hp29 hp61 (by decide) (by norm_num) h29 h61
          · exact lt_trans (by decide : 5124 < 5223) (octic_4primes_gt (B := 5223) hv hvu hsum hp37 hp41 hp53 hp61
              not_37_dvd_D0 not_41_dvd_D0 not_53_dvd_D0 not_61_dvd_D0
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD0
              (hdvd37 h37) (hdvd41 h41) (hdvd53 h53) (hdvd61 h61) (by norm_num))
  · by_cases h37 : 37 ∣ R.r11
    · by_cases h41 : 41 ∣ R.r11
      · exact two_primes_dvd_gt_5124 hpos hprim hmag hp37 hp41 (by decide) (by norm_num) h37 h41
      · by_cases h53 : 53 ∣ R.r11
        · exact two_primes_dvd_gt_5124 hpos hprim hmag hp37 hp53 (by decide) (by norm_num) h37 h53
        · by_cases h61 : 61 ∣ R.r11
          · exact two_primes_dvd_gt_5124 hpos hprim hmag hp37 hp61 (by decide) (by norm_num) h37 h61
          · exact single_prime_gt_5124 hpos hprim hmag hp37 h37
              (octic_4primes_gt (B := 5066) hv hvu hsum hp29 hp41 hp53 hp61
                not_29_dvd_D0 not_41_dvd_D0 not_53_dvd_D0 not_61_dvd_D0
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD0
                (hdvd29 h29) (hdvd41 h41) (hdvd53 h53) (hdvd61 h61) (by norm_num))
              (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (by norm_num)
    · by_cases h41 : 41 ∣ R.r11
      · by_cases h53 : 53 ∣ R.r11
        · exact two_primes_dvd_gt_5124 hpos hprim hmag hp41 hp53 (by decide) (by norm_num) h41 h53
        · by_cases h61 : 61 ∣ R.r11
          · exact two_primes_dvd_gt_5124 hpos hprim hmag hp41 hp61 (by decide) (by norm_num) h41 h61
          · exact single_prime_gt_5124 hpos hprim hmag hp41 h41
              (octic_4primes_gt (B := 5002) hv hvu hsum hp29 hp37 hp53 hp61
                not_29_dvd_D0 not_37_dvd_D0 not_53_dvd_D0 not_61_dvd_D0
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD0
                (hdvd29 h29) (hdvd37 h37) (hdvd53 h53) (hdvd61 h61) (by norm_num))
              (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inr (by norm_num)) (by norm_num)
      · by_cases h53 : 53 ∣ R.r11
        · by_cases h61 : 61 ∣ R.r11
          · exact two_primes_dvd_gt_5124 hpos hprim hmag hp53 hp61 (by decide) (by norm_num) h53 h61
          · exact single_prime_gt_5124 hpos hprim hmag hp53 h53
              (octic_4primes_gt (B := 4844) hv hvu hsum hp29 hp37 hp41 hp61
                not_29_dvd_D0 not_37_dvd_D0 not_41_dvd_D0 not_61_dvd_D0
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD0
                (hdvd29 h29) (hdvd37 h37) (hdvd41 h41) (hdvd61 h61) (by norm_num))
              (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inr (by norm_num)) (by norm_num)
        · by_cases h61 : 61 ∣ R.r11
          · exact single_prime_gt_5124 hpos hprim hmag hp61 h61
              (octic_4primes_gt (B := 4759) hv hvu hsum hp29 hp37 hp41 hp53
                not_29_dvd_D0 not_37_dvd_D0 not_41_dvd_D0 not_53_dvd_D0
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD0
                (hdvd29 h29) (hdvd37 h37) (hdvd41 h41) (hdvd53 h53) (by norm_num))
              (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inr (by norm_num)) (by norm_num)
          · exact lt_trans (by decide : 5124 < 5223) (octic_4primes_gt (B := 5223) hv hvu hsum hp37 hp41 hp53 hp61
              not_37_dvd_D0 not_41_dvd_D0 not_53_dvd_D0 not_61_dvd_D0
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hD0
              (hdvd37 h37) (hdvd41 h41) (hdvd53 h53) (hdvd61 h61) (by norm_num))

/-- **Pure-Kernel Primitive Center Root Bound (`5,000 < R.r11`)** — pure `VERIFIED` replacement of
`Shard01` on primitive grids. -/
theorem pure_no_primitive_magic_center_le_5000 :
    ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      5000 < R.r11 := by
  intro R hpos hprim hmag
  exact lt_trans (by decide : 5000 < 5124) (pure_no_primitive_magic_center_le_5124 R hpos hprim hmag)

/-- **Pure-Kernel Universal Center Root Lower Bound (`5,124 < c`, i.e., `5,125 ≤ c`).**
Every `3×3` magic square of 9 distinct positive squares (primitive or scaled) with center
`S.a11 = c²` satisfies `5,124 < c`, proved with standard axioms only (`VERIFIED`, zero `native_decide`). -/
theorem pure_no_magic_square_center_root_le_5124 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5124 < c := by
  intro S hS c hc
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr : 5124 < R.r11 := pure_no_primitive_magic_center_le_5124 R hpos hprim hmagic
  have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  rw [ha11, hc] at hscale
  have hsq : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by push_cast; linarith
  have hsq_nat : (g * R.r11) ^ 2 = c ^ 2 := by exact_mod_cast hsq
  have hgc : g * R.r11 = c := by
    rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  exact lt_of_lt_of_le hr (hgc ▸ Nat.le_mul_of_pos_left R.r11 hg)

/-- **Pure-Kernel Universal Center Root Bound (`5,000 < c`)** — pure `VERIFIED` replacement of
`Shard01` across all primitive and non-primitive `3×3` magic squares of squares. -/
theorem pure_no_magic_square_center_root_le_5000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 5000 < c := by
  intro S hS c hc
  exact lt_trans (by decide : 5000 < 5124) (pure_no_magic_square_center_root_le_5124 S hS c hc)

/-- **Pure-Kernel Universal Center Entry Bound (`25,000,000 < S.a11`)** (`5,000² = 25,000,000`). -/
theorem pure_center_entry_gt_25000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 25000000 < S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 5124 < R.r11 := pure_no_magic_square_center_root_le_5124 S hS R.r11 ha11
  have hc_int : (5125 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Sharp Pure-Kernel Center Entry Bound (`26,265,625 ≤ S.a11`)** (`5,125² = 26,265,625`). -/
theorem pure_center_entry_ge_26265625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 26265625 ≤ S.a11 := by
  intro S hS
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 5124 < R.r11 := pure_no_magic_square_center_root_le_5124 S hS R.r11 ha11
  have hc_int : (5125 : ℤ) ≤ (R.r11 : ℤ) := by omega
  rw [ha11]; nlinarith

/-- **Pure-Kernel Universal Magic Sum Bound (`75,000,000 < M`)** (`3 × 5,000² = 75,000,000`). -/
theorem pure_magic_sum_gt_75000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 75000000 < M := by
  intro S M hS hM
  have hcen : 25000000 < S.a11 := pure_center_entry_gt_25000000 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- **Sharp Pure-Kernel Magic Sum Bound (`78,796,875 ≤ M`)** (`3 × 5,125² = 78,796,875`). -/
theorem pure_magic_sum_ge_78796875 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 78796875 ≤ M := by
  intro S M hS hM
  have hcen : 26265625 ≤ S.a11 := pure_center_entry_ge_26265625 S hS
  have hsum : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  linarith

/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has
`S.a11 ≤ 25,000,000` (`5,000²`), proved with standard axioms only. -/
theorem pure_not_exists_magic_square_center_le_25000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 25000000 := by
  rintro ⟨S, hS, hle⟩
  have hgt : 25000000 < S.a11 := pure_center_entry_gt_25000000 S hS
  linarith

/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has magic sum
`M ≤ 75,000,000` (`3 × 5,000²`), proved with standard axioms only. -/
theorem pure_not_exists_magic_square_sum_le_75000000 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ, IsMagicSquareOfSquares S ∧ IsMagicSum S M ∧ M ≤ 75000000 := by
  rintro ⟨S, M, hS, hM, hle⟩
  have hgt : 75000000 < M := pure_magic_sum_gt_75000000 S M hS hM
  linarith

end MagicSquared.Certificates.PureBoundedImpossibility5000

namespace MagicSquared.Certificates
export PureBoundedImpossibility5000 (
  octic_step_prod_bound_of_dvd
  pure_no_primitive_magic_center_le_5124
  pure_no_primitive_magic_center_le_5000
  pure_no_magic_square_center_root_le_5124
  pure_no_magic_square_center_root_le_5000
  pure_center_entry_gt_25000000
  pure_center_entry_ge_26265625
  pure_magic_sum_gt_75000000
  pure_magic_sum_ge_78796875
  pure_not_exists_magic_square_center_le_25000000
  pure_not_exists_magic_square_sum_le_75000000
)
end MagicSquared.Certificates
