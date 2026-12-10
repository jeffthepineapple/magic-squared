import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.Center65Impossibility

/-!
# Single Split-Prime Center Impossibility (`ω_{1 mod 4}(c) ≥ 2` and `c ≥ 65`)

Combining primitive reduction (`exists_primitive_divisor_of_magic`), the `3 mod 4` and `2`-adic
center-prime obstruction (`primitive_center_primes_one_mod_four`), and Milestone A's prime-power
center impossibility (`no_magic_square_prime_power_center`), we establish:

1. `no_magic_square_no_prime_one_mod_four`: for every `3 × 3` magic square of 9 distinct positive
   squares `S` with `S.a11 = (c : ℤ) ^ 2` (`0 < c`), `c` has at least one prime divisor
   `p ≡ 1 (mod 4)`.
2. `no_magic_square_at_most_one_prime_one_mod_four`: `c` must have at least **two distinct**
   prime divisors `p₁ ≠ p₂` with `p₁ % 4 = 1` and `p₂ % 4 = 1` (since every prime dividing the
   primitive core's center root `R.r11` is `≡ 1 (mod 4)` and divides `c`, whereas `≤ 1` prime
   divisor of `R.r11` would make `R.r11 = p ^ k`, contradicting `no_magic_square_prime_power_center`).
3. `center_root_ge_65`: `65 ≤ c` for every `3 × 3` magic square of distinct positive squares with
   center `c ^ 2` (`0 < c`), since the two smallest primes `≡ 1 (mod 4)` are `5` and `13`
   (`5 * 13 = 65`). Together with `Center65Impossibility`, this immediately strengthens to
   `65 < c` (`center_root_gt_65`), `4225 < S.a11` (`center_entry_gt_4225`), and `85 ≤ R.r11`
   on primitive squares (`primitive_center_root_ge_85`).
-/

namespace MagicSquared.Gaussian.SingleSplitPrimeImpossibility

open RootSquare3x3
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.Center65Impossibility

/-! ## Elementary Prime-Divisor and `1 mod 4` Bounds -/

/-- Any nonzero natural number whose prime divisors are pairwise equal is a prime power `p ^ k`
(with `k = 0` covering `n = 1` via `2 ^ 0 = 1`). -/
theorem exists_prime_pow_of_subsingleton_prime_dvd :
    ∀ n : ℕ, n ≠ 0 →
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ∣ n → q ∣ n → p = q) →
      ∃ p k : ℕ, Nat.Prime p ∧ n = p ^ k := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro hn0 huniq
  by_cases hn1 : n = 1
  · exact ⟨2, 0, Nat.prime_two, by omega⟩
  · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨m, rfl⟩ := hdvd
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
    by_cases hm1 : m = 1
    · exact ⟨p, 1, hp, by simp [hm1]⟩
    · have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have huniq_m : ∀ q₁ q₂ : ℕ, Nat.Prime q₁ → Nat.Prime q₂ → q₁ ∣ m → q₂ ∣ m → q₁ = q₂ :=
        fun q₁ q₂ hq₁ hq₂ d₁ d₂ =>
          huniq q₁ q₂ hq₁ hq₂ (dvd_mul_of_dvd_right d₁ p) (dvd_mul_of_dvd_right d₂ p)
      obtain ⟨q, k, hq, hmk⟩ := ih m hlt hm0 huniq_m
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hmk
        exact absurd hmk hm1
      · have hqm : q ∣ m := by
          rw [hmk]
          exact dvd_pow_self q (Nat.ne_of_gt hk)
        have hpq : p = q := huniq p q hp hq (dvd_mul_right p m) (dvd_mul_of_dvd_right hqm p)
        subst hpq
        refine ⟨p, k + 1, hp, ?_⟩
        rw [hmk, pow_succ']

/-- Any `n ≠ 0` that is not of the form `p ^ k` for any prime `p` admits two distinct prime
divisors. -/
theorem exists_two_distinct_prime_divisors_of_not_prime_pow {n : ℕ} (hn0 : n ≠ 0)
    (hnot : ∀ p k : ℕ, Nat.Prime p → n ≠ p ^ k) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ n ∧ p₂ ∣ n ∧ p₁ ≠ p₂ := by
  by_contra hall
  push_neg at hall
  obtain ⟨p, k, hp, hnk⟩ := exists_prime_pow_of_subsingleton_prime_dvd n hn0 hall
  exact hnot p k hp hnk

/-- Every prime `p ≡ 1 (mod 4)` satisfies `p = 5` or `13 ≤ p` (since `9` is composite). -/
theorem prime_one_mod_four_eq_five_or_ge_thirteen {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    p = 5 ∨ 13 ≤ p := by
  by_contra h
  push_neg at h
  obtain ⟨hne5, hlt13⟩ := h
  have h2 : 2 ≤ p := hp.two_le
  have hp9 : p = 9 := by omega
  subst hp9
  exact absurd hp (by decide)

/-- Every prime `p ≡ 1 (mod 4)` is at least `5`. -/
theorem five_le_of_prime_one_mod_four {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    5 ≤ p := by
  rcases prime_one_mod_four_eq_five_or_ge_thirteen hp hp1 with rfl | h13 <;> omega

/-- The product of any two distinct primes `≡ 1 (mod 4)` is at least `5 * 13 = 65`. -/
theorem mul_ge_65_of_distinct_primes_one_mod_four {p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hmod₁ : p₁ % 4 = 1) (hmod₂ : p₂ % 4 = 1) (hne : p₁ ≠ p₂) :
    65 ≤ p₁ * p₂ := by
  rcases prime_one_mod_four_eq_five_or_ge_thirteen hp₁ hmod₁ with rfl | h13₁ <;>
    rcases prime_one_mod_four_eq_five_or_ge_thirteen hp₂ hmod₂ with rfl | h13₂
  · exact absurd rfl hne
  · omega
  · omega
  · nlinarith

/-- Any positive natural number divisible by two distinct primes `≡ 1 (mod 4)` is at least `65`. -/
theorem ge_65_of_two_distinct_primes_one_mod_four_dvd {n p₁ p₂ : ℕ} (hn : 0 < n)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hd₁ : p₁ ∣ n) (hd₂ : p₂ ∣ n)
    (hmod₁ : p₁ % 4 = 1) (hmod₂ : p₂ % 4 = 1) (hne : p₁ ≠ p₂) :
    65 ≤ n := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hmul_dvd : p₁ * p₂ ∣ n := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hle : p₁ * p₂ ≤ n := Nat.le_of_dvd hn hmul_dvd
  have h65 : 65 ≤ p₁ * p₂ := mul_ge_65_of_distinct_primes_one_mod_four hp₁ hp₂ hmod₁ hmod₂ hne
  omega

/-- From `(g : ℤ) ^ 2 * (r : ℤ) ^ 2 = (c : ℤ) ^ 2`, deduce `r ∣ c`. -/
private theorem dvd_of_scale_center_sq {g r c : ℕ}
    (h : (g : ℤ) ^ 2 * (r : ℤ) ^ 2 = (c : ℤ) ^ 2) : r ∣ c := by
  have hsq : ((g * r : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
    push_cast
    linear_combination h
  have hnat : (g * r) ^ 2 = c ^ 2 := by exact_mod_cast hsq
  have heq : g * r = c := by
    rcases lt_trichotomy (g * r) c with hlt | heq | hgt
    · exact absurd hnat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hnat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  exact ⟨g, by rw [← heq, mul_comm]⟩

/-! ## Main Theorems: Two Distinct Split Primes and `65 ≤ c` -/

/-- On any primitive magic square of squares `R`, the center root `R.r11` has at least two
distinct prime divisors `p₁ ≠ p₂`, both `≡ 1 (mod 4)`. -/
theorem primitive_center_two_primes_one_mod_four (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ R.r11 ∧ p₂ ∣ R.r11 ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ≠ p₂ := by
  have hr_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hnot_pp : ∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k := by
    intro p k hp hrek
    apply no_magic_square_prime_power_center p k hp R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2
    rw [hrek]
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hne⟩ :=
    exists_two_distinct_prime_divisors_of_not_prime_pow hr_pos.ne' hnot_pp
  exact ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hmod p₁ hp₁ hd₁, hmod p₂ hp₂ hd₂, hne⟩

/-- **Single split-prime center impossibility (`ω_{1 mod 4}(c) ≥ 2`).**
For any `3 × 3` magic square of 9 distinct positive squares `S` with center `S.a11 = (c : ℤ) ^ 2`
(`0 < c`), `c` is divisible by at least two distinct primes `p₁ ≠ p₂` congruent to `1 (mod 4)`. -/
theorem no_magic_square_at_most_one_prime_one_mod_four (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (c : ℕ) (_hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ c ∧ p₂ ∣ c ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ≠ p₂ := by
  obtain ⟨R, hpos, hprim, hmag, g, _hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hrdvd : R.r11 ∣ c := by
    apply dvd_of_scale_center_sq (g := g)
    calc (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 = (g : ℤ) ^ 2 * R.toSquare.a11 := rfl
      _ = S.a11 := hscale
      _ = (c : ℤ) ^ 2 := hcen
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    primitive_center_two_primes_one_mod_four R hpos hprim hmag
  exact ⟨p₁, p₂, hp₁, hp₂, dvd_trans hd₁ hrdvd, dvd_trans hd₂ hrdvd, hm₁, hm₂, hne⟩

/-- Alternate conjunct ordering of `no_magic_square_at_most_one_prime_one_mod_four` for synthesis
modules (`p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ p ∣ c ∧ q ∣ c`). -/
theorem exists_two_primes_one_mod_four_dvd_center (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
      p % 4 = 1 ∧ q % 4 = 1 ∧ p ∣ c ∧ q ∣ c := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    no_magic_square_at_most_one_prime_one_mod_four S hS c hc hcen
  exact ⟨p₁, p₂, hp₁, hp₂, hne, hm₁, hm₂, hd₁, hd₂⟩

/-- **Inert/ramified center impossibility (`ω_{1 mod 4}(c) ≥ 1`).**
For any `3 × 3` magic square of 9 distinct positive squares `S` with center `S.a11 = (c : ℤ) ^ 2`
(`0 < c`), `c` has at least one prime divisor `p ≡ 1 (mod 4)`. -/
theorem no_magic_square_no_prime_one_mod_four (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ c ∧ p % 4 = 1 := by
  obtain ⟨p₁, _, hp₁, _, hd₁, _, hm₁, _, _⟩ :=
    no_magic_square_at_most_one_prime_one_mod_four S hS c hc hcen
  exact ⟨p₁, hp₁, hd₁, hm₁⟩

/-- Contrapositive form: if `c > 0` has no prime divisor `≡ 1 (mod 4)`, no magic square of squares
can have center `c ^ 2`. -/
theorem not_isMagicSquareOfSquares_of_no_prime_one_mod_four (S : Square3x3) (c : ℕ) (hc : 0 < c)
    (hcen : S.a11 = (c : ℤ) ^ 2) (hnone : ∀ p : ℕ, Nat.Prime p → p ∣ c → p % 4 ≠ 1) :
    ¬ IsMagicSquareOfSquares S := by
  intro hS
  obtain ⟨p, hp, hd, hm⟩ := no_magic_square_no_prime_one_mod_four S hS c hc hcen
  exact hnone p hp hd hm

/-- Contrapositive form: if all prime divisors `≡ 1 (mod 4)` of `c > 0` are equal, no magic square
of squares can have center `c ^ 2`. -/
theorem not_isMagicSquareOfSquares_of_at_most_one_prime_one_mod_four (S : Square3x3)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2)
    (hle1 : ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
      p₁ ∣ c → p₂ ∣ c → p₁ % 4 = 1 → p₂ % 4 = 1 → p₁ = p₂) :
    ¬ IsMagicSquareOfSquares S := by
  intro hS
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    no_magic_square_at_most_one_prime_one_mod_four S hS c hc hcen
  exact hne (hle1 p₁ p₂ hp₁ hp₂ hd₁ hd₂ hm₁ hm₂)

/-- **Unconditional split-prime center root bound (`65 ≤ c`).**
Every `3 × 3` magic square of distinct positive squares with `S.a11 = (c : ℤ) ^ 2` (`0 < c`)
satisfies `65 ≤ c` (`5 * 13 = 65`). -/
theorem center_root_ge_65 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) : 65 ≤ c := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hm₁, hm₂, hne⟩ :=
    no_magic_square_at_most_one_prime_one_mod_four S hS c hc hcen
  exact ge_65_of_two_distinct_primes_one_mod_four_dvd hc hp₁ hp₂ hd₁ hd₂ hm₁ hm₂ hne

/-- Strict lower bound `65 < c` (`66 ≤ c`), combining `center_root_ge_65` with
`Center65Impossibility.no_magic_square_center_65`. -/
theorem center_root_gt_65 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) : 65 < c := by
  have hge : 65 ≤ c := center_root_ge_65 S hS c hc hcen
  have hne : c ≠ 65 := by
    rintro rfl
    exact no_magic_square_center_65 S hS hcen
  omega

/-- Center entry lower bound `4225 ≤ S.a11` (`65 ^ 2 = 4225`). -/
theorem center_entry_ge_4225 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    4225 ≤ S.a11 := by
  have ha11 : IsPosSquare S.a11 := hS.2.2 S.a11 (by simp [Square3x3.toList])
  obtain ⟨r, hr, hcen⟩ := (isPosSquare_iff_exists_pos_root S.a11).mp ha11
  have hrc : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr.le
  have hc0 : 0 < r.natAbs := Int.natAbs_pos.mpr (by omega)
  have hcen' : S.a11 = (r.natAbs : ℤ) ^ 2 := by rw [hrc]; exact hcen
  have hge : 65 ≤ r.natAbs := center_root_ge_65 S hS r.natAbs hc0 hcen'
  have hgeZ : (65 : ℤ) ≤ (r.natAbs : ℤ) := by exact_mod_cast hge
  nlinarith

/-- Strict center entry lower bound `4225 < S.a11`. -/
theorem center_entry_gt_4225 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    4225 < S.a11 := by
  have hge : 4225 ≤ S.a11 := center_entry_ge_4225 S hS
  have hne : S.a11 ≠ 4225 := no_magic_square_center_4225 S hS
  omega

/-- On any primitive magic square of squares `R`, `65 ≤ R.r11` and `R.r11` is coprime to `2` and `3`. -/
theorem center_root_ge_65_and_coprime_two_three_on_primitive (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    65 ≤ R.r11 ∧ Nat.Coprime R.r11 2 ∧ Nat.Coprime R.r11 3 := by
  have hr_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have h65 : 65 ≤ R.r11 := center_root_ge_65 R.toSquare hmag R.r11 hr_pos rfl
  have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have hnot2 : ¬ 2 ∣ R.r11 := fun hd2 => by
    have := hmod 2 Nat.prime_two hd2
    omega
  have hnot3 : ¬ 3 ∣ R.r11 := fun hd3 => by
    have := hmod 3 (by decide) hd3
    omega
  exact ⟨h65, (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2 |>.symm,
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3 |>.symm⟩

/-- On any primitive magic square of squares `R`, `85 ≤ R.r11` (`5 * 17 = 85`, excluding
`69, 73, 77, 81` via `1 mod 4` primes and `73` prime). -/
theorem primitive_center_root_ge_85 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    85 ≤ R.r11 := by
  have hr_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hgt65 : 65 < R.r11 := center_root_gt_65 R.toSquare hmag R.r11 hr_pos rfl
  obtain ⟨hall, _hmod4⟩ := primitive_center_primes_one_mod_four R hpos hprim hmag
  by_contra hlt
  have hcases : R.r11 = 69 ∨ R.r11 = 73 ∨ R.r11 = 77 ∨ R.r11 = 81 := by omega
  rcases hcases with h69 | h73 | h77 | h81
  · have := hall 3 (by decide) (h69 ▸ (by decide : 3 ∣ 69)); omega
  · apply no_magic_square_prime_power_center 73 1 (by decide) R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((73 ^ 1 : ℕ) : ℤ) ^ 2
    rw [h73]; norm_num
  · have := hall 7 (by decide) (h77 ▸ (by decide : 7 ∣ 77)); omega
  · have := hall 3 (by decide) (h81 ▸ (by decide : 3 ∣ 81)); omega

end MagicSquared.Gaussian.SingleSplitPrimeImpossibility
