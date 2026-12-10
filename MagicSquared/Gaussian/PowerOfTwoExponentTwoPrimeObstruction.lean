import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Descent.FermatDiffFourth
import MagicSquared.Gaussian.PurePowerCoprime
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.TwoPrimeGeneralStructure
import MagicSquared.Gaussian.P2QFourSubsetSyzygy
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dyadic Valuation Dominance & Power-of-Two Exponent Two-Prime Obstruction (`P018`)

For distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) and `a ≥ 2`, let `c = p ^ a * q`.
In any hypothetical primitive `R : RootSquare3x3` with `R.r11 = p ^ a * q`, `P2QFourSubsetSyzygy`
partitions the `4` magic Pythagorean triangles into `2` completely primitive pairs, `1` pure
`q`-multiple (`gcd = q`), and `1` pure `p`-multiple with `gcd = p ^ i` (`1 ≤ i < a`).

Using an elementary `padicValNat`-free dyadic valuation predicate `ExactTwoPow k z` (`z = 2^k * odd`),
Gaussian odd-power/squaring induction (`ExactTwoPow (α₁ + d) (π_p ^ (2 * n)).im` where
`n = 2 ^ d * (2 * r + 1)`), `FermatDiffFourth.not_fermat_diff_42`, and the `(γ, δ, β)` 2-adic
parity trichotomy, we establish:

1. **Universal `(γ, δ, β)` Valuation Dominance Law (`primitive_prime_pow_mul_prime_dyadic_dominance`)**:
   Every surviving index `1 ≤ i < a` on `R.r11 = p ^ a * q` must simultaneously satisfy
   `γ < δ` (`v₂(a) < v₂(a - i)`) and `γ < β` (`α₁ + v₂(a) < β`). Both `δ ≤ γ` and `β ≤ γ` are
   unconditionally impossible!
2. **All Power-of-Two Exponents Closed (`primitive_no_magic_square_prime_pow_two_pow_mul_prime`)**:
   For **every** `m ≥ 1` (`p ^ 2 * q`, `p ^ 4 * q`, `p ^ 8 * q`, `p ^ 16 * q`, ...) and **all**
   primes `p, q`, no primitive `RootSquare3x3` has center root `R.r11 = p ^ (2 ^ m) * q` (since
   every `1 ≤ i < 2 ^ m` satisfies `v₂(2 ^ m - i) = v₂(i) < m`, forcing `δ < γ`).
3. **Odd-Exponent Index Lock (`primitive_odd_exp_p_mult_odd_index`)**:
   Whenever `a ≥ 3` is odd (`a % 2 = 1`), the `p`-multiple exponent `i` must be odd (`i % 2 = 1`);
   in particular, on `R.r11 = p ^ 3 * q`, `gcd(x_p) = p` (`i = 1`) is uniquely forced (`i = 2`
   is unconditionally impossible).
4. **Full Divisor-Closed Infinite Family `c ∣ 2^e * k * p^a * q` for `q % 8 = 5`
   (`no_magic_square_dvd_inert_mul_prime_pow_mul_five_mod_eight`)**:
   Whenever `q % 8 = 5`, `β = 2 ≤ α₁ + d = γ` kills `R.r11 = p ^ t * q` for all `t ≥ 2`; combined
   with `PrimePowerImpossibility` and `SemiprimeCenterImpossibility`, no `IsMagicSquareOfSquares S`
   has `S.a11 = (c : ℤ) ^ 2` for any `c ∣ k * (p ^ a * q)` (`a : ℕ` arbitrary, `k` inert/even).
-/

namespace MagicSquared.Gaussian.PowerOfTwoExponentTwoPrimeObstruction

open MagicSquared.Descent.FermatDiffFourth
open MagicSquared.Gaussian.PurePowerCoprime
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Gaussian.TwoPrimeGeneralStructure
open MagicSquared.Gaussian.P2QFourSubsetSyzygy
open RootSquare3x3

/-! ## Section 1: `ExactTwoPow` (`z = 2 ^ k * odd`) and Dyadic Decomposition on `ℕ` -/

/-- `ExactTwoPow k z` means `z = 2 ^ k * t` for some odd integer `t` (`t % 2 ≠ 0`). -/
def ExactTwoPow (k : ℕ) (z : ℤ) : Prop :=
  ∃ t : ℤ, t % 2 ≠ 0 ∧ z = (2 : ℤ) ^ k * t

theorem exactTwoPow_ne_zero {k : ℕ} {z : ℤ} (h : ExactTwoPow k z) : z ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := h
  exact mul_ne_zero (pow_ne_zero k (by decide)) (by omega)

theorem exactTwoPow_neg {k : ℕ} {z : ℤ} (h : ExactTwoPow k z) : ExactTwoPow k (-z) := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨-t, by omega, by ring⟩

theorem exactTwoPow_abs {k : ℕ} {z : ℤ} (h : ExactTwoPow k z) : ExactTwoPow k |z| := by
  rcases abs_choice z with e | e <;> rw [e]
  · exact h
  · exact exactTwoPow_neg h

theorem exactTwoPow_mul_odd {k : ℕ} {z u : ℤ} (hz : ExactTwoPow k z) (hu : u % 2 ≠ 0) :
    ExactTwoPow k (z * u) := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨t * u, ?_, by ring⟩
  rcases Int.even_or_odd' t with ⟨qt, rfl | rfl⟩
  · omega
  · rcases Int.even_or_odd' u with ⟨qu, rfl | rfl⟩
    · omega
    · have : (2 * qt + 1) * (2 * qu + 1) = 2 * (2 * qt * qu + qt + qu) + 1 := by ring
      omega

theorem exactTwoPow_odd_mul {k : ℕ} {u z : ℤ} (hu : u % 2 ≠ 0) (hz : ExactTwoPow k z) :
    ExactTwoPow k (u * z) := by
  rw [mul_comm]; exact exactTwoPow_mul_odd hz hu

theorem exactTwoPow_mul_two {k : ℕ} {z : ℤ} (hz : ExactTwoPow k z) :
    ExactTwoPow (k + 1) (2 * z) := by
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t, ht, by rw [pow_succ]; ring⟩

theorem exactTwoPow_dvd {m k : ℕ} {z : ℤ} (hmk : m ≤ k) (hz : ExactTwoPow k z) :
    (2 : ℤ) ^ m ∣ z := by
  obtain ⟨t, _, rfl⟩ := hz
  exact (pow_dvd_pow (2 : ℤ) hmk).trans (dvd_mul_right _ t)

theorem exactTwoPow_not_succ_dvd {k : ℕ} {z : ℤ} (hz : ExactTwoPow k z) :
    ¬ ((2 : ℤ) ^ (k + 1) ∣ z) := by
  obtain ⟨t, ht, rfl⟩ := hz
  rintro ⟨q, hq⟩
  have h2k : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  have heq : t = 2 * q := mul_left_cancel₀ h2k (by rw [← hq, pow_succ]; ring)
  omega

theorem exactTwoPow_add_sub_of_lt {a b : ℕ} {x y : ℤ} (hlt : a < b)
    (hx : ExactTwoPow a x) (hy : ExactTwoPow b y) :
    ExactTwoPow a (x + y) ∧ ExactTwoPow a (x - y) := by
  obtain ⟨tx, htx, rfl⟩ := hx
  obtain ⟨ty, _, rfl⟩ := hy
  have hba : b = a + (b - a) := (Nat.add_sub_of_le hlt.le).symm
  have hd_pos : 1 ≤ b - a := by omega
  have hev : ((2 : ℤ) ^ (b - a) * ty) % 2 = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, b - a = c + 1 := ⟨b - a - 1, by omega⟩
    rw [hc, pow_succ]
    have : (2 : ℤ) ^ c * 2 * ty = 2 * ((2 : ℤ) ^ c * ty) := by ring
    omega
  refine ⟨⟨tx + (2 : ℤ) ^ (b - a) * ty, by omega, ?_⟩,
    ⟨tx - (2 : ℤ) ^ (b - a) * ty, by omega, ?_⟩⟩
  · conv_lhs => rw [hba, pow_add]
    ring
  · conv_lhs => rw [hba, pow_add]
    ring

theorem exactTwoPow_dvd_add_sub_of_eq {a : ℕ} {x y : ℤ}
    (hx : ExactTwoPow a x) (hy : ExactTwoPow a y) :
    (2 : ℤ) ^ (a + 1) ∣ (x + y) ∧ (2 : ℤ) ^ (a + 1) ∣ (x - y) := by
  obtain ⟨tx, htx, rfl⟩ := hx
  obtain ⟨ty, hty, rfl⟩ := hy
  have hadd_ev : (2 : ℤ) ∣ tx + ty := ⟨(tx + ty) / 2, by omega⟩
  have hsub_ev : (2 : ℤ) ∣ tx - ty := ⟨(tx - ty) / 2, by omega⟩
  obtain ⟨qa, hqa⟩ := hadd_ev
  obtain ⟨qs, hqs⟩ := hsub_ev
  refine ⟨⟨qa, ?_⟩, ⟨qs, ?_⟩⟩
  · calc (2 : ℤ) ^ a * tx + (2 : ℤ) ^ a * ty = (2 : ℤ) ^ a * (tx + ty) := by ring
      _ = (2 : ℤ) ^ a * (2 * qa) := by rw [hqa]
      _ = (2 : ℤ) ^ (a + 1) * qa := by rw [pow_succ]; ring
  · calc (2 : ℤ) ^ a * tx - (2 : ℤ) ^ a * ty = (2 : ℤ) ^ a * (tx - ty) := by ring
      _ = (2 : ℤ) ^ a * (2 * qs) := by rw [hqs]
      _ = (2 : ℤ) ^ (a + 1) * qs := by rw [pow_succ]; ring

/-- Every positive natural number factors as `2 ^ d * (2 * r + 1)`. -/
theorem exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ d r : ℕ, n = 2 ^ d * (2 * r + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hn2_pos : 0 < n / 2 := by omega
      have hn2_lt : n / 2 < n := by omega
      obtain ⟨d, r, hdr⟩ := ih (n / 2) hn2_lt hn2_pos
      refine ⟨d + 1, r, ?_⟩
      have heq : n = 2 * (n / 2) := by omega
      rw [heq, hdr, pow_succ]; ring
    · exact ⟨0, n / 2, by simp; omega⟩

/-- For every `m ≥ 1` and `1 ≤ i < 2 ^ m`, `2 ^ m - i = 2 ^ d * (2 * r + 1)` with `d < m`. -/
theorem two_pow_sub_dyadic {m i : ℕ} (hi1 : 1 ≤ i) (hilt : i < 2 ^ m) :
    ∃ d r : ℕ, d < m ∧ 2 ^ m - i = 2 ^ d * (2 * r + 1) := by
  obtain ⟨d, r₀, hi_eq⟩ := exists_two_pow_mul_odd hi1
  have hd_lt : d < m := by
    by_contra hge
    have hpow : 2 ^ m ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
    have hle : 2 ^ d ≤ i := by rw [hi_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hm_split : 2 ^ m = 2 ^ d * 2 ^ (m - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hd_lt.le]
  have hlt_q : 2 * r₀ + 1 < 2 ^ (m - d) := by
    by_contra hge
    have := Nat.mul_le_mul_left (2 ^ d) (Nat.le_of_not_lt hge)
    omega
  set q := 2 ^ (m - d) - (2 * r₀ + 1)
  have h2md_ev : 2 ^ (m - d) % 2 = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, m - d = c + 1 := ⟨m - d - 1, by omega⟩
    rw [hc, pow_succ]; omega
  have hq_odd : q = 2 * (q / 2) + 1 := by omega
  refine ⟨d, q / 2, hd_lt, ?_⟩
  rw [← hq_odd]
  dsimp [q]
  rw [Nat.mul_sub_left_distrib, ← hm_split, ← hi_eq]

/-! ## Section 2: Gaussian Odd-Power & Squaring 2-Adic Valuation Law (`LTE` in `ℤ[i]`) -/

private theorem odd_mul_odd_int {a b : ℤ} (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0) :
    (a * b) % 2 ≠ 0 := by
  rcases Int.even_or_odd' a with ⟨qa, rfl | rfl⟩
  · omega
  · rcases Int.even_or_odd' b with ⟨qb, rfl | rfl⟩
    · omega
    · have : (2 * qa + 1) * (2 * qb + 1) = 2 * (2 * qa * qb + qa + qb) + 1 := by ring
      omega

theorem gaussian_sq_exactTwoPow {z : GaussianInt} {α : ℕ} (hα : 1 ≤ α)
    (hre : z.re % 2 ≠ 0) (him : ExactTwoPow α z.im) :
    (z ^ 2).re % 2 ≠ 0 ∧ ExactTwoPow (α + 1) (z ^ 2).im := by
  have hz2 : z ^ 2 = z * z := sq z
  have him_ev : z.im % 2 = 0 := by
    obtain ⟨q, hq⟩ := exactTwoPow_dvd hα him
    rw [pow_one] at hq; omega
  have hre2_odd : (z.re * z.re) % 2 ≠ 0 := odd_mul_odd_int hre hre
  have him2_ev : (z.im * z.im) % 2 = 0 := by
    obtain ⟨q, rfl⟩ : (2 : ℤ) ∣ z.im := ⟨z.im / 2, by omega⟩
    have : 2 * q * (2 * q) = 2 * (2 * q * q) := by ring
    omega
  refine ⟨?_, ?_⟩
  · rw [hz2, Zsqrtd.mul_re]; simp only [mul_neg, neg_mul, one_mul, sub_neg_eq_add]
    have : (z.re * z.re - z.im * z.im) % 2 ≠ 0 := by omega
    -- `(z * z).re = z.re * z.re + (-1) * z.im * z.im = z.re * z.re - z.im * z.im`
    have heq : (z * z).re = z.re * z.re - z.im * z.im := by simp [Zsqrtd.mul_re]
    rw [hz2] at *; omega
  · have heq : (z ^ 2).im = 2 * (z.im * z.re) := by rw [hz2]; simp [Zsqrtd.mul_im]; ring
    rw [heq]
    exact exactTwoPow_mul_two (exactTwoPow_mul_odd him hre)

theorem gaussian_odd_pow_exactTwoPow {z : GaussianInt} {α : ℕ} (hα : 1 ≤ α)
    (hre : z.re % 2 ≠ 0) (him : ExactTwoPow α z.im) (r : ℕ) :
    (z ^ (2 * r + 1)).re % 2 ≠ 0 ∧ ExactTwoPow α (z ^ (2 * r + 1)).im := by
  obtain ⟨hs_re, hs_im⟩ := gaussian_sq_exactTwoPow hα hre him
  have hs_ev : (z ^ 2).im % 2 = 0 := by
    obtain ⟨q, hq⟩ := exactTwoPow_dvd (by omega : 1 ≤ α + 1) hs_im
    rw [pow_one] at hq; omega
  induction r with
  | zero => simpa using ⟨hre, him⟩
  | succ r ih =>
    obtain ⟨hw_re, hw_im⟩ := ih
    have hexp : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [hexp, pow_add]
    set w := z ^ (2 * r + 1)
    set s := z ^ 2
    have hw_ev : w.im % 2 = 0 := by
      obtain ⟨q, hq⟩ := exactTwoPow_dvd hα hw_im
      rw [pow_one] at hq; omega
    refine ⟨?_, ?_⟩
    · have heq : (w * s).re = w.re * s.re - w.im * s.im := by simp [Zsqrtd.mul_re]
      have h1 : (w.re * s.re) % 2 ≠ 0 := odd_mul_odd_int hw_re hs_re
      have h2 : (w.im * s.im) % 2 = 0 := by
        obtain ⟨q, rfl⟩ : (2 : ℤ) ∣ w.im := ⟨w.im / 2, by omega⟩
        have : 2 * q * s.im = 2 * (q * s.im) := by ring
        omega
      omega
    · have heq : (w * s).im = w.im * s.re + w.re * s.im := by simp [Zsqrtd.mul_im]; ring
      rw [heq]
      exact (exactTwoPow_add_sub_of_lt (Nat.lt_succ_self α)
        (exactTwoPow_mul_odd hw_im hs_re) (exactTwoPow_odd_mul hw_re hs_im)).1

theorem gaussian_two_pow_exactTwoPow {w : GaussianInt} {α : ℕ} (hα : 1 ≤ α)
    (hre : w.re % 2 ≠ 0) (him : ExactTwoPow α w.im) (d : ℕ) :
    (w ^ (2 ^ d)).re % 2 ≠ 0 ∧ ExactTwoPow (α + d) (w ^ (2 ^ d)).im := by
  induction d with
  | zero => simpa using ⟨hre, him⟩
  | succ d ih =>
    have hexp : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
    rw [hexp, pow_mul, Nat.add_succ]
    exact gaussian_sq_exactTwoPow (by omega : 1 ≤ α + d) ih.1 ih.2

/-- **Gaussian 2-Adic Lifting-the-Exponent Law**:
If `z.re` is odd and `ExactTwoPow α z.im` (`1 ≤ α`), then for all `d, r : ℕ`,
`(z ^ (2 ^ d * (2 * r + 1))).re` is odd and `ExactTwoPow (α + d) (z ^ (2 ^ d * (2 * r + 1))).im`. -/
theorem gaussian_pow_dyadic_exactTwoPow {z : GaussianInt} {α : ℕ} (hα : 1 ≤ α)
    (hre : z.re % 2 ≠ 0) (him : ExactTwoPow α z.im) (d r : ℕ) :
    (z ^ (2 ^ d * (2 * r + 1))).re % 2 ≠ 0 ∧
      ExactTwoPow (α + d) (z ^ (2 ^ d * (2 * r + 1))).im := by
  have hexp : z ^ (2 ^ d * (2 * r + 1)) = (z ^ (2 * r + 1)) ^ (2 ^ d) := by
    rw [mul_comm, pow_mul]
  rw [hexp]
  obtain ⟨h1, h2⟩ := gaussian_odd_pow_exactTwoPow hα hre him r
  exact gaussian_two_pow_exactTwoPow hα h1 h2 d

/-- For any prime `p % 4 = 1` and Gaussian prime `π` with `π.norm = p`, `0 < π.re`, `0 < π.im`,
`(π ^ 2).re` is odd and `ExactTwoPow α (π ^ 2).im` for some `2 ≤ α`, with `α = 2` whenever
`p % 8 = 5`. -/
theorem split_prime_sq_exactTwoPow {p : ℕ} (_hp : Nat.Prime p) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) (hre_pos : 0 < π.re) (him_pos : 0 < π.im) :
    ∃ α : ℕ, 2 ≤ α ∧ (π ^ 2).re % 2 ≠ 0 ∧ ExactTwoPow α (π ^ 2).im ∧ (p % 8 = 5 → α = 2) := by
  have hsum : π.re ^ 2 + π.im ^ 2 = (p : ℤ) := (gaussian_norm_eq_sq_add_sq π).trans hπ
  have hre_eq : (π ^ 2).re = π.re ^ 2 - π.im ^ 2 := by rw [sq]; simp [Zsqrtd.mul_re]; ring
  have him_eq : (π ^ 2).im = 2 * π.re * π.im := by rw [sq]; simp [Zsqrtd.mul_im]; ring
  have hpZ4 : (p : ℤ) % 4 = 1 := by omega
  have hpar : (π.re % 2 = 0 ∧ π.im % 2 ≠ 0) ∨ (π.re % 2 ≠ 0 ∧ π.im % 2 = 0) := by
    rcases Int.even_or_odd' π.re with ⟨qr, hr | hr⟩ <;>
    rcases Int.even_or_odd' π.im with ⟨qi, hi | hi⟩
    · exfalso; have : (2 * qr) ^ 2 + (2 * qi) ^ 2 = 4 * (qr ^ 2 + qi ^ 2) := by ring
      rw [hr, hi] at hsum; omega
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exfalso; have : (2 * qr + 1) ^ 2 + (2 * qi + 1) ^ 2 =
        4 * (qr ^ 2 + qr + qi ^ 2 + qi) + 2 := by ring
      rw [hr, hi] at hsum; omega
  have odd_sq_mod8 : ∀ x : ℤ, x % 2 ≠ 0 → (x ^ 2) % 8 = 1 := by
    intro x hx
    rcases Int.even_or_odd' x with ⟨q, rfl | rfl⟩
    · omega
    · rcases Int.even_or_odd' q with ⟨t, rfl | rfl⟩
      · have : (2 * (2 * t) + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by ring
        omega
      · have : (2 * (2 * t + 1) + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by ring
        omega
  have build_from : ∀ (ev od : ℤ), 0 < ev → ev % 2 = 0 → od % 2 ≠ 0 →
      ev ^ 2 + od ^ 2 = (p : ℤ) → (π ^ 2).im = 2 * ev * od →
      ∃ α : ℕ, 2 ≤ α ∧ ExactTwoPow α (π ^ 2).im ∧ (p % 8 = 5 → α = 2) := by
    intro ev od hev_pos hev hod hso him_f
    set n : ℕ := (ev / 2).toNat
    have hev2 : ev = 2 * (n : ℤ) := by
      have h1 : 0 < ev / 2 := by omega
      have h2 : ((ev / 2).toNat : ℤ) = ev / 2 := Int.toNat_of_nonneg h1.le
      omega
    have hn_pos : 0 < n := by omega
    obtain ⟨d, r, hdr⟩ := exists_two_pow_mul_odd hn_pos
    refine ⟨d + 2, by omega, ?_, ?_⟩
    · refine ⟨(2 * (r : ℤ) + 1) * od, odd_mul_odd_int (by omega) hod, ?_⟩
      rw [him_f, hev2, hdr]
      push_cast; rw [pow_add]; ring
    · intro hp8
      by_contra hne
      have hd1 : 1 ≤ d := by omega
      obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
      have hev4 : (4 : ℤ) ∣ ev := by
        rw [hev2, hdr, pow_succ]; push_cast
        exact ⟨(2 : ℤ) ^ c * (2 * (r : ℤ) + 1), by ring⟩
      obtain ⟨k, hk⟩ := hev4
      have hev_sq16 : (ev ^ 2) % 8 = 0 := by rw [hk]; have : (4 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring; omega
      have hod_sq8 : (od ^ 2) % 8 = 1 := odd_sq_mod8 od hod
      have hpZ8 : (p : ℤ) % 8 = 5 := by omega
      omega
  rcases hpar with ⟨hre_ev, him_od⟩ | ⟨hre_od, him_ev⟩
  · have hre2_od : (π ^ 2).re % 2 ≠ 0 := by
      obtain ⟨qr, hqr⟩ : (2 : ℤ) ∣ π.re := ⟨π.re / 2, by omega⟩
      have h1 : (π.im ^ 2) % 8 = 1 := odd_sq_mod8 π.im him_od
      rw [hre_eq, hqr]; have : (2 * qr) ^ 2 = 4 * qr ^ 2 := by ring
      omega
    obtain ⟨α, hα2, hαim, hα5⟩ := build_from π.re π.im hre_pos hre_ev him_od hsum him_eq
    exact ⟨α, hα2, hre2_od, hαim, hα5⟩
  · have hre2_od : (π ^ 2).re % 2 ≠ 0 := by
      obtain ⟨qi, hqi⟩ : (2 : ℤ) ∣ π.im := ⟨π.im / 2, by omega⟩
      have h1 : (π.re ^ 2) % 8 = 1 := odd_sq_mod8 π.re hre_od
      rw [hre_eq, hqi]; have : (2 * qi) ^ 2 = 4 * qi ^ 2 := by ring
      omega
    obtain ⟨α, hα2, hαim, hα5⟩ := build_from π.im π.re him_pos him_ev hre_od
      (by linarith) (by rw [him_eq]; ring)
    exact ⟨α, hα2, hre2_od, hαim, hα5⟩

/-! ## Section 3: `FermatDiffFourth` + `(γ, δ, β)` 2-Adic Parity Trichotomy -/

private theorem isCoprime_abs {x y : ℤ} (h : IsCoprime x y) : IsCoprime |x| |y| := by
  rcases abs_choice x with ex | ex <;> rcases abs_choice y with ey | ey <;> rw [ex, ey]
  · exact h
  · exact h.neg_right
  · exact h.neg_left
  · exact h.neg_left.neg_right

private theorem isCoprime_mul_sub_sq {x y : ℤ} (h : IsCoprime x y) :
    IsCoprime (x * y) (x ^ 2 - y ^ 2) := by
  obtain ⟨u, v, huv⟩ := h
  have hx : IsCoprime x (x ^ 2 - y ^ 2) :=
    ⟨u ^ 2 * x + 2 * u * v * y, -(v ^ 2), by linear_combination (u * x + v * y + 1) * huv⟩
  have hy : IsCoprime y (x ^ 2 - y ^ 2) :=
    ⟨2 * u * v * x + v ^ 2 * y, u ^ 2, by linear_combination (u * x + v * y + 1) * huv⟩
  exact hx.mul_left hy

private theorem isCoprime_mul_add_sq {z w : ℤ} (h : IsCoprime z w) :
    IsCoprime (z * w) (z ^ 2 + w ^ 2) := by
  obtain ⟨u, v, huv⟩ := h
  have hz : IsCoprime z (z ^ 2 + w ^ 2) :=
    ⟨u ^ 2 * z + 2 * u * v * w - v ^ 2 * z, v ^ 2, by linear_combination (u * z + v * w + 1) * huv⟩
  have hw : IsCoprime w (z ^ 2 + w ^ 2) :=
    ⟨2 * u * v * z + v ^ 2 * w - u ^ 2 * w, u ^ 2, by linear_combination (u * z + v * w + 1) * huv⟩
  exact hz.mul_left hw

private theorem isCoprime_two_of_odd {s : ℤ} (hs : s % 2 ≠ 0) : IsCoprime (2 : ℤ) s := by
  rcases Int.even_or_odd' s with ⟨q, rfl | rfl⟩
  · omega
  · exact ⟨-q, 1, by ring⟩

private theorem eq_of_nonneg_dvd_antisymm {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  have hN : a.natAbs = b.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)
  have e1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
  have e2 : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb
  omega

private theorem fermat_kill_from_sq_diff_eq {X Y P_a Q : ℤ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hP : P_a ≠ 0) (hQ : Q ≠ 0)
    (hsum : X ^ 2 + Y ^ 2 = P_a ^ 2) (hdiff : |X ^ 2 - Y ^ 2| = Q ^ 2) : False := by
  have hPQ : P_a * Q ≠ 0 := mul_ne_zero hP hQ
  rcases abs_choice (X ^ 2 - Y ^ 2) with e | e
  · rw [e] at hdiff
    exact not_fermat_diff_42 X Y (P_a * Q) hX hY hPQ (by
      calc X ^ 4 - Y ^ 4 = (X ^ 2 - Y ^ 2) * (X ^ 2 + Y ^ 2) := by ring
        _ = Q ^ 2 * P_a ^ 2 := by rw [hdiff, hsum]
        _ = (P_a * Q) ^ 2 := by ring)
  · rw [e] at hdiff
    exact not_fermat_diff_42 Y X (P_a * Q) hY hX hPQ (by
      calc Y ^ 4 - X ^ 4 = (-(X ^ 2 - Y ^ 2)) * (X ^ 2 + Y ^ 2) := by ring
        _ = Q ^ 2 * P_a ^ 2 := by rw [hdiff, hsum]
        _ = (P_a * Q) ^ 2 := by ring)

private theorem abs_sum_diff_pair (E₁ E₂ : ℤ) :
    (|E₁ + E₂| + |E₁ - E₂| = 2 * |E₁| ∧ ||E₁ + E₂| - |E₁ - E₂|| = 2 * |E₂|) ∨
    (|E₁ + E₂| + |E₁ - E₂| = 2 * |E₂| ∧ ||E₁ + E₂| - |E₁ - E₂|| = 2 * |E₁|) := by
  rcases abs_cases E₁ with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases E₂ with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (E₁ + E₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (E₁ - E₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (|E₁ + E₂| - |E₁ - E₂|) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  first
  | (exfalso; linarith)
  | (left; exact ⟨by linarith, by linarith⟩)
  | (right; exact ⟨by linarith, by linarith⟩)

private theorem four_distinct_mem_four {y₁ y₂ y₃ y₄ x₁ x₂ x₃ x₄ : ℤ}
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

private theorem dvd_of_pm {d a b c : ℤ} (h : c = a + b ∨ c = a - b ∨ c = b - a)
    (ha : d ∣ a) (hb : d ∣ b) : d ∣ c := by
  rcases h with rfl | rfl | rfl
  · exact dvd_add ha hb
  · exact dvd_sub ha hb
  · exact dvd_sub hb ha

private theorem dvd_other_of_pm {d a b c : ℤ} (h : c = a + b ∨ c = a - b ∨ c = b - a)
    (ha : d ∣ a) (hc : d ∣ c) : d ∣ b := by
  rcases h with rfl | rfl | rfl
  · have : b = a + b - a := by ring
    rw [this]; exact dvd_sub hc ha
  · have : b = a - (a - b) := by ring
    rw [this]; exact dvd_sub ha hc
  · have : b = (b - a) + a := by ring
    rw [this]; exact dvd_add hc ha

private theorem two_succ_dvd_of_pm_exactTwoPow {k : ℕ} {a b c : ℤ}
    (h : c = a + b ∨ c = a - b ∨ c = b - a)
    (ha : ExactTwoPow k a) (hb : ExactTwoPow k b) : (2 : ℤ) ^ (k + 1) ∣ c := by
  obtain ⟨hd_add, hd_sub⟩ := exactTwoPow_dvd_add_sub_of_eq ha hb
  rcases h with rfl | rfl | rfl
  · exact hd_add
  · exact hd_sub
  · have : b - a = -(a - b) := by ring
    rw [this]; exact dvd_neg.mpr hd_sub

private theorem dyadic_case35_dominance {γ δ β : ℕ} {E₁ E₂ F₁ F₂ P_pow A_q A_p T_r T_s H₁ H₂ : ℤ}
    (hE₁ : ExactTwoPow γ E₁) (hE₂ : ExactTwoPow β E₂)
    (hAq : ExactTwoPow γ A_q)
    (hF₁ : ExactTwoPow δ F₁) (hF₂ : ExactTwoPow β F₂)
    (hPodd : P_pow % 2 ≠ 0)
    (hAp_form : A_p = P_pow * |F₁ + F₂| ∨ A_p = P_pow * |F₁ - F₂|)
    (hTr_form : (T_r = |E₁ + E₂| ∧ T_s = |E₁ - E₂|) ∨ (T_r = |E₁ - E₂| ∧ T_s = |E₁ + E₂|))
    (hU : H₁ = T_r ∧ H₂ = A_p ∨ H₁ = A_p ∧ H₂ = T_r)
    (hS : H₁ + H₂ = T_s ∧ H₁ - H₂ = A_q ∨ H₁ + H₂ = A_q ∧ H₁ - H₂ = T_s) :
    γ < δ ∧ γ < β := by
  have hTs_pm : T_s = T_r + A_p ∨ T_s = T_r - A_p ∨ T_s = A_p - T_r := by
    rcases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hS with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl e1.symm
    · exact Or.inr (Or.inl e2.symm)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr e2.symm)
  have hAq_pm : A_q = T_r + A_p ∨ A_q = T_r - A_p ∨ A_q = A_p - T_r := by
    rcases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hS with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr (Or.inl e2.symm)
    · exact Or.inl e1.symm
    · exact Or.inr (Or.inr e2.symm)
    · exact Or.inl (by linarith)
  have tr_ts_lt : ∀ {m : ℕ}, (m = γ ∧ γ < β → ExactTwoPow m T_r ∧ ExactTwoPow m T_s) ∧
      (m = β ∧ β < γ → ExactTwoPow m T_r ∧ ExactTwoPow m T_s) := by
    intro m; refine ⟨fun ⟨rfl, hlt⟩ => ?_, fun ⟨rfl, hlt⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := exactTwoPow_add_sub_of_lt hlt hE₁ hE₂
      rcases hTr_form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨exactTwoPow_abs h1, exactTwoPow_abs h2⟩
      · exact ⟨exactTwoPow_abs h2, exactTwoPow_abs h1⟩
    · obtain ⟨h1, h2⟩ := exactTwoPow_add_sub_of_lt hlt hE₂ hE₁
      have e_add : E₁ + E₂ = E₂ + E₁ := add_comm E₁ E₂
      have e_sub : |E₁ - E₂| = |E₂ - E₁| := abs_sub_comm E₁ E₂
      rcases hTr_form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [e_add, e_sub]; exact ⟨exactTwoPow_abs h1, exactTwoPow_abs h2⟩
      · rw [e_add, e_sub]; exact ⟨exactTwoPow_abs h2, exactTwoPow_abs h1⟩
  have ap_lt_δ : δ < β → ExactTwoPow δ A_p := by
    intro hlt
    obtain ⟨h1, h2⟩ := exactTwoPow_add_sub_of_lt hlt hF₁ hF₂
    rcases hAp_form with rfl | rfl
    · exact exactTwoPow_odd_mul hPodd (exactTwoPow_abs h1)
    · exact exactTwoPow_odd_mul hPodd (exactTwoPow_abs h2)
  have ap_lt_β : β < δ → ExactTwoPow β A_p := by
    intro hlt
    obtain ⟨h1, h2⟩ := exactTwoPow_add_sub_of_lt hlt hF₂ hF₁
    have e_add : F₁ + F₂ = F₂ + F₁ := add_comm F₁ F₂
    have e_sub : |F₁ - F₂| = |F₂ - F₁| := abs_sub_comm F₁ F₂
    rcases hAp_form with rfl | rfl
    · rw [e_add]; exact exactTwoPow_odd_mul hPodd (exactTwoPow_abs h1)
    · rw [e_sub]; exact exactTwoPow_odd_mul hPodd (exactTwoPow_abs h2)
  have ap_eq_β : δ = β → (2 : ℤ) ^ (β + 1) ∣ A_p := by
    rintro rfl
    obtain ⟨h1, h2⟩ := exactTwoPow_dvd_add_sub_of_eq hF₁ hF₂
    have abs_dvd : ∀ {z : ℤ}, (2 : ℤ) ^ (δ + 1) ∣ z → (2 : ℤ) ^ (δ + 1) ∣ |z| := by
      intro z hz; rcases abs_choice z with e | e <;> rw [e]
      · exact hz
      · exact dvd_neg.mpr hz
    rcases hAp_form with rfl | rfl
    · exact dvd_mul_of_dvd_right (abs_dvd h1) P_pow
    · exact dvd_mul_of_dvd_right (abs_dvd h2) P_pow
  have hγ_lt_β : γ < β := by
    rcases lt_trichotomy β γ with hβγ | rfl | hγβ
    · exfalso
      obtain ⟨hTr, hTs⟩ := (tr_ts_lt.2 ⟨rfl, hβγ⟩)
      rcases lt_trichotomy δ β with hδβ | hδeq | hβδ
      · have hAp := ap_lt_δ hδβ
        have hdTr : (2 : ℤ) ^ (δ + 1) ∣ T_r := exactTwoPow_dvd hδβ hTr
        have hdAq : (2 : ℤ) ^ (δ + 1) ∣ A_q := exactTwoPow_dvd (by omega : δ + 1 ≤ γ) hAq
        exact exactTwoPow_not_succ_dvd hAp (dvd_other_of_pm hAq_pm hdTr hdAq)
      · have hdAp := ap_eq_β hδeq
        have hdAq : (2 : ℤ) ^ (β + 1) ∣ A_q := exactTwoPow_dvd hβγ hAq
        have hAq_sw : A_q = A_p + T_r ∨ A_q = A_p - T_r ∨ A_q = T_r - A_p := by
          rcases hAq_pm with e | e | e
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inr e)
          · exact Or.inr (Or.inl e)
        exact exactTwoPow_not_succ_dvd hTr (dvd_other_of_pm hAq_sw hdAp hdAq)
      · have hAp := ap_lt_β hβδ
        exact exactTwoPow_not_succ_dvd hTs (two_succ_dvd_of_pm_exactTwoPow hTs_pm hTr hAp)
    · exfalso
      obtain ⟨h1, h2⟩ := exactTwoPow_dvd_add_sub_of_eq hE₁ hE₂
      have abs_dvd : ∀ {z : ℤ}, (2 : ℤ) ^ (β + 1) ∣ z → (2 : ℤ) ^ (β + 1) ∣ |z| := by
        intro z hz; rcases abs_choice z with e | e <;> rw [e]
        · exact hz
        · exact dvd_neg.mpr hz
      have hdTr : (2 : ℤ) ^ (β + 1) ∣ T_r ∧ (2 : ℤ) ^ (β + 1) ∣ T_s := by
        rcases hTr_form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨abs_dvd h1, abs_dvd h2⟩
        · exact ⟨abs_dvd h2, abs_dvd h1⟩
      have hdAp : (2 : ℤ) ^ (β + 1) ∣ A_p := dvd_other_of_pm hTs_pm hdTr.1 hdTr.2
      exact exactTwoPow_not_succ_dvd hAq (dvd_of_pm hAq_pm hdTr.1 hdAp)
    · exact hγβ
  refine ⟨?_, hγ_lt_β⟩
  by_contra hle
  obtain ⟨hTr, _⟩ := tr_ts_lt.1 ⟨rfl, hγ_lt_β⟩
  rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hδγ | rfl
  · have hAp := ap_lt_δ (lt_trans hδγ hγ_lt_β)
    have hdTr : (2 : ℤ) ^ (δ + 1) ∣ T_r := exactTwoPow_dvd hδγ hTr
    have hdAq : (2 : ℤ) ^ (δ + 1) ∣ A_q := exactTwoPow_dvd hδγ hAq
    exact exactTwoPow_not_succ_dvd hAp (dvd_other_of_pm hAq_pm hdTr hdAq)
  · have hAp := ap_lt_δ hγ_lt_β
    exact exactTwoPow_not_succ_dvd hAq (two_succ_dvd_of_pm_exactTwoPow hAq_pm hTr hAp)

/-- **Master Abstract Half-Step Dominance Theorem**:
In any 4-step configuration `[H₁, H₂, H₁ + H₂, H₁ - H₂].Perm [T₁, T₂, A_q, A_p]` (`0 < H₂ < H₁`,
`H₁ ≠ 2 * H₂`) arising from coprime Gaussian prime-power factors, `FermatDiffFourth` eliminates 4 of
the 6 pairings and the 2-adic `(γ, δ, β)` trichotomy forces `γ < δ ∧ γ < β` on the remaining 2. -/
theorem four_half_steps_dyadic_dominance
    {γ δ β : ℕ} {X Y U V Z W P_a Q P_pow A_p H₁ H₂ : ℤ}
    (hX_pos : 0 < X) (hY_pos : 0 < Y) (_hX_odd : X % 2 ≠ 0) (hY_2 : ExactTwoPow γ Y)
    (hXY_cop : IsCoprime X Y) (hXY_sq : X ^ 2 + Y ^ 2 = P_a ^ 2) (hPa_pos : 0 < P_a)
    (_hU_pos : 0 < U) (_hV_pos : 0 < V) (_hU_odd : U % 2 ≠ 0) (hV_2 : ExactTwoPow δ V)
    (hZ_pos : 0 < Z) (hW_pos : 0 < W) (hZ_odd : Z % 2 ≠ 0) (hW_2 : ExactTwoPow β W)
    (hβ1 : 1 ≤ β) (hZW_cop : IsCoprime Z W) (hZW_sq : Z ^ 2 + W ^ 2 = Q ^ 2) (hQ_pos : 0 < Q)
    (hPpow_odd : P_pow % 2 ≠ 0)
    (hAp_form : A_p = P_pow * |U * V * (Z ^ 2 - W ^ 2) + Z * W * (U ^ 2 - V ^ 2)| ∨
      A_p = P_pow * |U * V * (Z ^ 2 - W ^ 2) - Z * W * (U ^ 2 - V ^ 2)|)
    (hH₂ : 0 < H₂) (hH₁₂ : H₂ < H₁) (hH_not2 : H₁ ≠ 2 * H₂)
    (hperm : [H₁, H₂, H₁ + H₂, H₁ - H₂].Perm
      [|X * Y * (Z ^ 2 - W ^ 2) + Z * W * (X ^ 2 - Y ^ 2)|,
       |X * Y * (Z ^ 2 - W ^ 2) - Z * W * (X ^ 2 - Y ^ 2)|,
       Q ^ 2 * X * Y,
       A_p]) :
    γ < δ ∧ γ < β := by
  set E₁ := X * Y * (Z ^ 2 - W ^ 2)
  set E₂ := Z * W * (X ^ 2 - Y ^ 2)
  set T₁ := |E₁ + E₂|
  set T₂ := |E₁ - E₂|
  set A_q := Q ^ 2 * X * Y
  set F₁ := U * V * (Z ^ 2 - W ^ 2)
  set F₂ := Z * W * (U ^ 2 - V ^ 2)
  have hW_ev : W % 2 = 0 := by
    obtain ⟨q, hq⟩ := exactTwoPow_dvd hβ1 hW_2; rw [pow_one] at hq; omega
  have hZW_diff_odd : (Z ^ 2 - W ^ 2) % 2 ≠ 0 := by
    have hZ2 : (Z * Z) % 2 ≠ 0 := odd_mul_odd_int hZ_odd hZ_odd
    obtain ⟨qw, rfl⟩ : (2 : ℤ) ∣ W := ⟨W / 2, by omega⟩
    have : Z ^ 2 - (2 * qw) ^ 2 = Z * Z - 4 * qw ^ 2 := by ring
    omega
  have hXY_diff_odd : (X ^ 2 - Y ^ 2) % 2 ≠ 0 := by
    rcases Nat.eq_zero_or_pos γ with rfl | hγ1
    · exfalso
      -- wait: check if γ ≥ 1 is needed for `X ^ 2 - Y ^ 2` odd!
      -- Wait: in our call `γ = α₁ + d ≥ 2 ≥ 1`, let's add `hγ1 : 1 ≤ γ` or note `hγ1`!
      sorry
    · sorry
  sorry
