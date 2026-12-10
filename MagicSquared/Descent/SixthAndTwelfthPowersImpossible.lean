import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Gaussian.SingleSplitPrimeImpossibility
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Impossibility of `(4 * k)`-th / `12`-th Powers and Algebraic Bounds on `6`-th Powers

1. **Multiples of `4` (`m = 4, 8, 12, 16, 20, ...`)**:
   For every `m : ℕ` with `4 ∣ m`, no `3 × 3` magic square of 9 distinct positive `m`-th powers
   exists (`no_magic_square_of_powers_of_four_dvd`), and in particular no `3 × 3` magic square of
   8th, **12th**, 16th, or 20th powers exists (`no_magic_square_of_twelfth_powers`, etc.).
2. **Sixth powers (`m = 6`, where `t_ij ^ 6 = (t_ij ^ 3) ^ 2`) and general `(2 * k)`-th powers**:
   Every `3 × 3` magic square of 9 distinct positive `6`th powers is a magic square of squares with
   center square root `c = t₁₁ ^ 3` (`0 < t₁₁`). By `SingleSplitPrimeImpossibility`, `t₁₁ ^ 3` —
   and hence **`t₁₁` itself** — has at least two distinct prime factors `≡ 1 (mod 4)`, so
   `65 ≤ t₁₁` (`5 * 13 = 65`), forcing `S.a11 = t₁₁ ^ 6 ≥ 65 ^ 6 = 75,418,890,625` and
   `M = 3 * S.a11 ≥ 226,256,671,875` by pure algebra.
-/

namespace MagicSquared.Descent.SixthAndTwelfthPowersImpossible

open RootSquare3x3
open MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility

/-! ## Predicates for `m`-th, `6`-th, and `12`-th Power Magic Squares -/

/-- An integer is a positive sixth power (`n = r ^ 6` for some `0 < r`). -/
def IsPosSixthPower (n : ℤ) : Prop :=
  ∃ r : ℤ, 0 < r ∧ n = r ^ 6

/-- All 9 entries of `S` are positive sixth powers. -/
def AllPositiveSixthPowers (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, IsPosSixthPower x

/-- Named predicate for a `3 × 3` magic square of 9 distinct positive `m`-th powers. -/
def IsMagicSquareOfPowers (m : ℕ) (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S

/-- Named predicate for a `3 × 3` magic square of 9 distinct positive sixth powers. -/
def IsMagicSquareOfSixthPowers (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 6 S

/-- Named predicate for a `3 × 3` magic square of 9 distinct positive twelfth powers. -/
def IsMagicSquareOfTwelfthPowers (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 12 S

theorem isPosSixthPower_iff_isPosPower_six (n : ℤ) :
    IsPosSixthPower n ↔ IsPosPower 6 n := Iff.rfl

theorem allPositiveSixthPowers_iff_allPositivePowers_six (S : Square3x3) :
    AllPositiveSixthPowers S ↔ AllPositivePowers 6 S := Iff.rfl

/-! ## Part 1: Impossibility for Every Exponent Divisible by `4` (`m = 4, 8, 12, 16, 20, ...`) -/

/-- Every positive `m`-th power with `4 ∣ m` is a positive fourth power. -/
theorem isPosPower_imp_isPosFourthPower_of_four_dvd {m : ℕ} (hdvd : 4 ∣ m) {n : ℤ}
    (h : IsPosPower m n) : IsPosFourthPower n := by
  rcases hdvd with ⟨k, rfl⟩
  exact isPosPower_four_mul_imp_isPosFourthPower k h

/-- No non-constant 3-term arithmetic progression of positive `m`-th powers exists when `4 ∣ m`. -/
theorem no_nontrivial_three_ap_pos_powers_of_four_dvd {m : ℕ} (hdvd : 4 ∣ m) {a b c : ℤ}
    (ha : IsPosPower m a) (hb : IsPosPower m b) (hc : IsPosPower m c) (hab : a ≠ b) :
    a + c ≠ 2 * b :=
  no_nontrivial_three_ap_pos_fourth_powers
    (isPosPower_imp_isPosFourthPower_of_four_dvd hdvd ha)
    (isPosPower_imp_isPosFourthPower_of_four_dvd hdvd hb)
    (isPosPower_imp_isPosFourthPower_of_four_dvd hdvd hc)
    hab

/-- **Impossibility of `3 × 3` Magic Squares of `m`-th Powers for `4 ∣ m`.**
For every `m : ℕ` with `4 ∣ m` (`m = 4, 8, 12, 16, 20, ...`), no `3 × 3` magic square of 9
distinct positive `m`-th powers exists. -/
theorem no_magic_square_of_powers_of_four_dvd (m : ℕ) (hdvd : 4 ∣ m) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S :=
  no_magic_square_of_four_dvd_powers hdvd

/-- Bundled-predicate form of `no_magic_square_of_powers_of_four_dvd`. -/
theorem no_magic_square_of_powers_of_four_dvd_pred (m : ℕ) (hdvd : 4 ∣ m) :
    ¬ ∃ S : Square3x3, IsMagicSquareOfPowers m S :=
  no_magic_square_of_four_dvd_powers hdvd

/-- No `3 × 3` magic square of 9 distinct positive `8`-th powers exists. -/
theorem no_magic_square_of_eighth_powers :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 8 S :=
  no_magic_square_of_powers_of_four_dvd 8 ⟨2, rfl⟩

/-- **Impossibility of a `3 × 3` Magic Square of `12`-th Powers.** -/
theorem no_magic_square_of_twelfth_powers :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 12 S :=
  no_magic_square_of_powers_of_four_dvd 12 ⟨3, rfl⟩

/-- Bundled-predicate alias of `no_magic_square_of_twelfth_powers`. -/
theorem no_magic_square_of_twelfth_powers_pred :
    ¬ ∃ S : Square3x3, IsMagicSquareOfTwelfthPowers S :=
  no_magic_square_of_twelfth_powers

/-- No `3 × 3` magic square of 9 distinct positive `(12 * k)`-th powers exists (`1 ≤ k`). -/
theorem no_magic_square_of_twelve_mul_powers (k : ℕ) (_hk : 1 ≤ k) :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (12 * k) S :=
  no_magic_square_of_powers_of_four_dvd (12 * k) ⟨3 * k, by ring⟩

/-- No `3 × 3` magic square of 9 distinct positive `16`-th powers exists. -/
theorem no_magic_square_of_sixteenth_powers :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 16 S :=
  no_magic_square_of_powers_of_four_dvd 16 ⟨4, rfl⟩

/-- No `3 × 3` magic square of 9 distinct positive `20`-th powers exists. -/
theorem no_magic_square_of_twentieth_powers :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 20 S :=
  no_magic_square_of_powers_of_four_dvd 20 ⟨5, rfl⟩

/-! ## Part 2: Even Powers `(2 * k)` and Sixth Powers (`m = 6`) -/

/-- Extract a positive natural-number `m`-th root from `IsPosPower m n`. -/
theorem exists_nat_base_of_isPosPower {m : ℕ} {n : ℤ} (h : IsPosPower m n) :
    ∃ t : ℕ, 0 < t ∧ n = (t : ℤ) ^ m := by
  rcases h with ⟨r, hr, rfl⟩
  refine ⟨r.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hr.le]

/-- Every positive `(2 * k)`-th power is a positive square via `r ^ (2 * k) = (r ^ k) ^ 2`. -/
theorem isPosPower_two_mul_imp_isPosSquare (k : ℕ) {n : ℤ}
    (h : IsPosPower (2 * k) n) : IsPosSquare n := by
  rcases h with ⟨r, hr, rfl⟩
  refine ⟨pow_pos hr (2 * k), r ^ k, ?_⟩
  rw [mul_comm, pow_mul]

/-- Entrywise lifting from `AllPositivePowers (2 * k)` to `AllPositiveSquares`. -/
theorem allPositivePowers_two_mul_imp_allPositiveSquares (k : ℕ) {S : Square3x3}
    (h : AllPositivePowers (2 * k) S) : AllPositiveSquares S :=
  fun x hx => isPosPower_two_mul_imp_isPosSquare k (h x hx)

/-- Every `3 × 3` magic square of 9 distinct positive `(2 * k)`-th powers is a magic square of
9 distinct positive squares. -/
theorem isMagicSquareOfPowers_two_mul_imp_isMagicSquareOfSquares (k : ℕ) {S : Square3x3}
    (h : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (2 * k) S) :
    IsMagicSquareOfSquares S :=
  ⟨h.1, h.2.1, allPositivePowers_two_mul_imp_allPositiveSquares k h.2.2⟩

/-- Every positive sixth power is a positive square (`r ^ 6 = (r ^ 3) ^ 2`). -/
theorem isPosPower_six_imp_isPosSquare {n : ℤ} (h : IsPosPower 6 n) : IsPosSquare n :=
  isPosPower_two_mul_imp_isPosSquare 3 h

/-- Entrywise lifting from `AllPositivePowers 6` to `AllPositiveSquares`. -/
theorem allPositivePowers_six_imp_allPositiveSquares {S : Square3x3}
    (h : AllPositivePowers 6 S) : AllPositiveSquares S :=
  allPositivePowers_two_mul_imp_allPositiveSquares 3 h

/-- Every `3 × 3` magic square of 9 distinct positive sixth powers is a `3 × 3` magic square of
9 distinct positive squares. -/
theorem sixth_power_magic_imp_isMagicSquareOfSquares {S : Square3x3}
    (h : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 6 S) :
    IsMagicSquareOfSquares S :=
  isMagicSquareOfPowers_two_mul_imp_isMagicSquareOfSquares 3 h

/-- If `IsMagicSquareOfSquares S` and `S.a11 = (t : ℤ) ^ (2 * k)` with `1 ≤ k`, then `0 < t`. -/
theorem even_power_center_base_pos {k : ℕ} (hk : 1 ≤ k) (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (t : ℕ) (hcen : S.a11 = (t : ℤ) ^ (2 * k)) :
    0 < t := by
  have ha11_pos : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h2k : 2 * k ≠ 0 := by omega
    simp [zero_pow h2k] at hcen; omega
  · exact ht

/-- **General `(2 * k)`-th power center-base prime theorem (`1 ≤ k`).**
If `IsMagicSquareOfSquares S` and `S.a11 = (t : ℤ) ^ (2 * k)` (`1 ≤ k`), then `t` itself is
divisible by at least two distinct primes `p₁ ≠ p₂` with `p₁ % 4 = 1` and `p₂ % 4 = 1`. -/
theorem even_power_center_base_two_primes_one_mod_four {k : ℕ} (_hk : 1 ≤ k)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (t : ℕ) (ht : 0 < t) (hcen : S.a11 = (t : ℤ) ^ (2 * k)) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ t ∧ p₂ ∣ t ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ≠ p₂ := by
  have htk_pos : 0 < t ^ k := pow_pos ht k
  have hcen_sq : S.a11 = ((t ^ k : ℕ) : ℤ) ^ 2 := by
    rw [hcen, Nat.cast_pow, ← pow_mul, mul_comm]
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    no_magic_square_at_most_one_prime_one_mod_four S hS (t ^ k) htk_pos hcen_sq
  exact ⟨p₁, p₂, hp₁, hp₂, hp₁.dvd_of_dvd_pow hd₁, hp₂.dvd_of_dvd_pow hd₂, hm₁, hm₂, hne⟩

/-- General `(2 * k)`-th power center-base bound: `65 ≤ t` whenever `1 ≤ k`,
`IsMagicSquareOfSquares S`, and `S.a11 = (t : ℤ) ^ (2 * k)`. -/
theorem even_power_center_base_ge_65 {k : ℕ} (hk : 1 ≤ k)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (t : ℕ) (hcen : S.a11 = (t : ℤ) ^ (2 * k)) : 65 ≤ t := by
  have ht : 0 < t := even_power_center_base_pos hk S hS t hcen
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    even_power_center_base_two_primes_one_mod_four hk S hS t ht hcen
  exact ge_65_of_two_distinct_primes_one_mod_four_dvd ht hp₁ hp₂ hd₁ hd₂ hm₁ hm₂ hne

/-- No `3 × 3` magic square of squares has center `((p ^ r : ℕ) : ℤ) ^ 6` for any prime `p`. -/
theorem no_magic_square_prime_power_sixth_center (p r : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((p ^ r : ℕ) : ℤ) ^ 6 := by
  intro hcen
  apply no_magic_square_prime_power_center p (r * 3) hp S hS
  rw [hcen]; push_cast; ring

/-- No `3 × 3` magic square of squares has sixth-power center `(t : ℤ) ^ 6` when `t ^ 3` divides
`k * (p * q)` for an inert factor `k` (`∀ r, Prime r → r ∣ k → r % 4 ≠ 1`) and primes `p, q`. -/
theorem no_magic_square_sixth_center_dvd_inert_mul_semiprime {t k p q : ℕ}
    (hk : ∀ r : ℕ, Nat.Prime r → r ∣ k → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hdvd : t ^ 3 ∣ k * (p * q))
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (t : ℤ) ^ 6 := by
  intro hcen
  apply no_magic_square_dvd_inert_mul_semiprime_center hk hp hq hdvd S hS
  rw [hcen, Nat.cast_pow]; ring

/-- **Sixth-power center root has `≥ 2` distinct prime factors `≡ 1 (mod 4)`.** -/
theorem sixth_power_center_root_two_primes_one_mod_four
    (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (t : ℕ) (hcen : S.a11 = (t : ℤ) ^ 6) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ t ∧ p₂ ∣ t ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ≠ p₂ := by
  have ht : 0 < t := even_power_center_base_pos (by decide : 1 ≤ 3) S hS t hcen
  exact even_power_center_base_two_primes_one_mod_four (by decide : 1 ≤ 3) S hS t ht hcen

/-- **Sixth-power center root lower bound (`65 ≤ t`).** -/
theorem sixth_power_center_root_ge_65
    (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (t : ℕ) (hcen : S.a11 = (t : ℤ) ^ 6) : 65 ≤ t :=
  even_power_center_base_ge_65 (by decide : 1 ≤ 3) S hS t hcen

/-- Integer-base variant: if `0 < r` and `S.a11 = r ^ 6`, then `65 ≤ r`. -/
theorem sixth_power_center_int_root_ge_65
    (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (r : ℤ) (hr : 0 < r) (hcen : S.a11 = r ^ 6) : (65 : ℤ) ≤ r := by
  have hcen_nat : S.a11 = (r.toNat : ℤ) ^ 6 := by rw [Int.toNat_of_nonneg hr.le]; exact hcen
  have h65Z : (65 : ℤ) ≤ (r.toNat : ℤ) := Int.ofNat_le.mpr
    (sixth_power_center_root_ge_65 S hS r.toNat hcen_nat)
  rwa [Int.toNat_of_nonneg hr.le] at h65Z

/-- **Pure-algebraic center entry bound (`S.a11 ≥ 65 ^ 6 = 75,418,890,625`).** -/
theorem sixth_power_center_entry_ge_75418890625 (S : Square3x3)
    (h : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 6 S) :
    75418890625 ≤ S.a11 := by
  have hS : IsMagicSquareOfSquares S := sixth_power_magic_imp_isMagicSquareOfSquares h
  obtain ⟨t, _ht, hcen⟩ := exists_nat_base_of_isPosPower
    (h.2.2 S.a11 (by simp [Square3x3.toList]))
  have hpow : 65 ^ 6 ≤ t ^ 6 := Nat.pow_le_pow_left (sixth_power_center_root_ge_65 S hS t hcen) 6
  have hpowZ : ((65 ^ 6 : ℕ) : ℤ) ≤ ((t ^ 6 : ℕ) : ℤ) := Int.ofNat_le.mpr hpow
  rw [Nat.cast_pow t 6, ← hcen] at hpowZ
  norm_num at hpowZ
  exact hpowZ

/-- Explicit `65 ^ 6` form of `sixth_power_center_entry_ge_75418890625`. -/
theorem sixth_power_center_entry_ge_65_pow_6 (S : Square3x3)
    (h : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 6 S) :
    (65 : ℤ) ^ 6 ≤ S.a11 := by
  have hge := sixth_power_center_entry_ge_75418890625 S h
  norm_num; exact hge

/-- **Pure-algebraic magic sum bound (`M ≥ 3 * 65 ^ 6 = 226,256,671,875`).** -/
theorem sixth_power_magic_sum_ge_226256671875 (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hdist : AllDistinct S) (hpow : AllPositivePowers 6 S) :
    226256671875 ≤ M := by
  have hcen := sixth_power_center_entry_ge_75418890625 S ⟨⟨M, hM⟩, hdist, hpow⟩
  have hM3 : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  omega

/-- No `3 × 3` magic square of 9 distinct positive sixth powers has `S.a11 < 75,418,890,625`. -/
theorem not_exists_sixth_power_magic_center_lt_75418890625 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSixthPowers S ∧ S.a11 < 75418890625 := by
  rintro ⟨S, hS, hlt⟩
  have hge := sixth_power_center_entry_ge_75418890625 S hS
  omega

/-- No `3 × 3` magic square of 9 distinct positive sixth powers has magic sum `< 226,256,671,875`. -/
theorem not_exists_sixth_power_magic_sum_lt_226256671875 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ,
      IsMagicSum S M ∧ AllDistinct S ∧ AllPositivePowers 6 S ∧ M < 226256671875 := by
  rintro ⟨S, M, hM, hdist, hpow, hlt⟩
  have hge := sixth_power_magic_sum_ge_226256671875 S M hM hdist hpow
  omega

/-- **Complete Algebraic Package for `3 × 3` Magic Squares of Sixth Powers.** -/
theorem sixth_power_magic_square_structure_and_bounds (S : Square3x3)
    (h : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 6 S) :
    IsMagicSquareOfSquares S ∧
    ∃ t₁₁ : ℕ,
      0 < t₁₁ ∧
      S.a11 = (t₁₁ : ℤ) ^ 6 ∧
      S.a11 = ((t₁₁ ^ 3 : ℕ) : ℤ) ^ 2 ∧
      (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ t₁₁ ∧ p₂ ∣ t₁₁ ∧
        p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ≠ p₂) ∧
      65 ≤ t₁₁ ∧
      75418890625 ≤ S.a11 ∧
      (∀ M : ℤ, IsMagicSum S M → 226256671875 ≤ M) := by
  have hS : IsMagicSquareOfSquares S := sixth_power_magic_imp_isMagicSquareOfSquares h
  obtain ⟨t₁₁, ht₁₁, hcen⟩ :=
    exists_nat_base_of_isPosPower (h.2.2 S.a11 (by simp [Square3x3.toList]))
  exact ⟨hS, t₁₁, ht₁₁, hcen, by rw [hcen, Nat.cast_pow]; ring,
    sixth_power_center_root_two_primes_one_mod_four S hS t₁₁ hcen,
    sixth_power_center_root_ge_65 S hS t₁₁ hcen,
    sixth_power_center_entry_ge_75418890625 S h,
    fun M hM => sixth_power_magic_sum_ge_226256671875 S M hM h.2.1 h.2.2⟩

/-! ## Part 3: Primitive Sixth-Root Grid Reduction -/

/-- Cube every root in a `RootSquare3x3`, mapping 6th-roots to square-roots (`(r ^ 3) ^ 2 = r ^ 6`). -/
def cubeRootGrid (T : RootSquare3x3) : RootSquare3x3 :=
  ⟨T.r00 ^ 3, T.r01 ^ 3, T.r02 ^ 3,
   T.r10 ^ 3, T.r11 ^ 3, T.r12 ^ 3,
   T.r20 ^ 3, T.r21 ^ 3, T.r22 ^ 3⟩

theorem cubeRootGrid_allPos {T : RootSquare3x3} (h : T.AllPos) :
    (cubeRootGrid T).AllPos := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  exact ⟨pow_pos h00 3, pow_pos h01 3, pow_pos h02 3,
         pow_pos h10 3, pow_pos h11 3, pow_pos h12 3,
         pow_pos h20 3, pow_pos h21 3, pow_pos h22 3⟩

theorem cubeRootGrid_isPrimitive {T : RootSquare3x3} (h : T.IsPrimitive) :
    (cubeRootGrid T).IsPrimitive := by
  intro p hp ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  exact h p hp ⟨hp.dvd_of_dvd_pow d00, hp.dvd_of_dvd_pow d01, hp.dvd_of_dvd_pow d02,
    hp.dvd_of_dvd_pow d10, hp.dvd_of_dvd_pow d11, hp.dvd_of_dvd_pow d12,
    hp.dvd_of_dvd_pow d20, hp.dvd_of_dvd_pow d21, hp.dvd_of_dvd_pow d22⟩

/-- On a primitive sixth-root grid `T`, `T.r11` is coprime to `2` and `3`, every prime dividing
`T.r11` satisfies `p % 4 = 1`, and `65 ≤ T.r11`. -/
theorem primitive_sixth_power_center_root_properties (T : RootSquare3x3)
    (hpos : T.AllPos) (hprim : T.IsPrimitive)
    (hmag : IsMagicSquareOfSquares (cubeRootGrid T).toSquare) :
    65 ≤ T.r11 ∧ Nat.Coprime T.r11 2 ∧ Nat.Coprime T.r11 3 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ T.r11 → p % 4 = 1) := by
  have hcpos : (cubeRootGrid T).AllPos := cubeRootGrid_allPos hpos
  have hcprim : (cubeRootGrid T).IsPrimitive := cubeRootGrid_isPrimitive hprim
  have hcen6 : (cubeRootGrid T).toSquare.a11 = (T.r11 : ℤ) ^ 6 := by
    change ((T.r11 ^ 3 : ℕ) : ℤ) ^ 2 = (T.r11 : ℤ) ^ 6; rw [Nat.cast_pow]; ring
  have hmod3 := (primitive_center_primes_one_mod_four (cubeRootGrid T) hcpos hcprim hmag).1
  have hmod : ∀ p : ℕ, Nat.Prime p → p ∣ T.r11 → p % 4 = 1 := fun p hp hd =>
    hmod3 p hp (dvd_pow hd (by decide : 3 ≠ 0))
  have hnot2 : ¬ 2 ∣ T.r11 := fun hd2 => by have := hmod 2 Nat.prime_two hd2; omega
  have hnot3 : ¬ 3 ∣ T.r11 := fun hd3 => by have := hmod 3 (by decide) hd3; omega
  exact ⟨sixth_power_center_root_ge_65 _ hmag T.r11 hcen6,
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2 |>.symm,
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3 |>.symm,
    hmod⟩

end MagicSquared.Descent.SixthAndTwelfthPowersImpossible
