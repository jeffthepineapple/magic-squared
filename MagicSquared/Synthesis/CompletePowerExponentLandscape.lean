import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.EulerCubicThreeAP
import MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
import MagicSquared.Descent.NonNegativeSquaresPrimePower
import MagicSquared.Descent.SixthAndTwelfthPowersImpossible
import MagicSquared.Descent.FourthPowerSubpatternBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complete Exponent Landscape for `3 × 3` Magic Squares of Powers

This synthesis module (`Path P007`) unites `EulerCubicThreeAP`, `MagicSquareOfFourthPowersImpossible`,
`NonNegativeSquaresPrimePower`, `SixthAndTwelfthPowersImpossible`, and `FourthPowerSubpatternBounds`:

1. **Unconditional Impossibility for All `3 ∣ m ∨ 4 ∣ m` (Positive, Non-Negative, and Signed)**:
   closes `m = 3` (cubes), `m = 6` (sixth powers — upgrading `S.a11 ≥ 65^6` to full impossibility),
   `m = 9, 12, 15, 16, 18, 20, 24, ...`, even over arbitrary signed/zero `m`-th powers (`AllIntPowers`).
2. **Modulo-12 Sieve & `m = 2` Even Isolation**: any surviving exponent satisfies
   `m % 12 ∈ [1, 2, 5, 7, 10, 11]`; any surviving even exponent `m > 2` has `10 ≤ m`,
   `S.a11 ≥ 65 ^ 10`, and `M ≥ 3 * 65 ^ 10`, while `m = 2` contains `≤ 4` fourth-power entries.
-/

namespace MagicSquared.Synthesis.CompletePowerExponentLandscape

open MagicSquared.Descent.EulerCubicThreeAP
open MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
open MagicSquared.Descent.NonNegativeSquaresPrimePower
open MagicSquared.Descent.SixthAndTwelfthPowersImpossible
open MagicSquared.Descent.FourthPowerSubpatternBounds

/-! ## 1. Arbitrary Integer `m`-th Powers (`IsIntPower`, `AllIntPowers`) -/

/-- An integer `n` is an arbitrary (positive, zero, or negative) `m`-th power (`∃ r, n = r ^ m`). -/
def IsIntPower (m : ℕ) (n : ℤ) : Prop := ∃ r : ℤ, n = r ^ m

/-- All 9 entries of `S` are arbitrary integer `m`-th powers. -/
def AllIntPowers (m : ℕ) (S : Square3x3) : Prop := ∀ x ∈ S.toList, IsIntPower m x

/-- Named predicate for a `3 × 3` magic square of 9 distinct positive cubes (`m = 3`). -/
def IsMagicSquareOfCubes (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 3 S

theorem isPosPower_imp_isIntPower {m : ℕ} {n : ℤ} (h : IsPosPower m n) : IsIntPower m n :=
  let ⟨r, _, hr⟩ := h; ⟨r, hr⟩

theorem allPositivePowers_imp_allIntPowers {m : ℕ} {S : Square3x3}
    (h : AllPositivePowers m S) : AllIntPowers m S :=
  fun x hx => isPosPower_imp_isIntPower (h x hx)

theorem isIntPower_imp_cube_of_three_dvd {m : ℕ} (hdvd : 3 ∣ m) {n : ℤ}
    (h : IsIntPower m n) : IsIntPower 3 n := by
  rcases hdvd with ⟨k, rfl⟩; rcases h with ⟨r, rfl⟩
  exact ⟨r ^ k, by rw [mul_comm, pow_mul]⟩

theorem allIntPowers_imp_cubes_of_three_dvd {m : ℕ} (hdvd : 3 ∣ m) {S : Square3x3}
    (h : AllIntPowers m S) : AllIntPowers 3 S :=
  fun x hx => isIntPower_imp_cube_of_three_dvd hdvd (h x hx)

/-! ## 2. Base Exponents `m = 0`, `m = 1`, and `m = 2` (Even-Exponent Sign Elimination) -/

private theorem nodup_distinct_pairs {S : Square3x3} (hd : AllDistinct S) :
    S.a00 ≠ S.a22 ∧ S.a01 ≠ S.a10 ∧ S.a11 ≠ S.a22 ∧ S.a00 ≠ S.a11 := by
  unfold AllDistinct Square3x3.toList at hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or] at hd
  exact ⟨hd.1.2.2.2.2.2.2.2, hd.2.1.2.1, hd.2.2.2.2.1.2.2.2, hd.1.2.2.2.1⟩

/-- Exponent `m = 0` is impossible (`r ^ 0 = 1` forces constant entries). -/
theorem no_magic_square_of_zero_powers :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 0 S := by
  rintro ⟨S, _, hdist, h0⟩
  rcases nodup_distinct_pairs hdist with ⟨_, _, _, h00_11⟩
  obtain ⟨r₁, hr₁⟩ := h0 S.a00 (by simp [Square3x3.toList])
  obtain ⟨r₂, hr₂⟩ := h0 S.a11 (by simp [Square3x3.toList])
  simp [pow_zero] at hr₁ hr₂
  exact h00_11 (hr₁.trans hr₂.symm)

/-- Exponent `m = 1` constructively admits `3 × 3` magic squares of 9 distinct positive first powers
(witnessed by the Lo Shu square `lucasSquare 5 1 3` with magic sum `15`). -/
theorem exists_magic_square_of_pos_first_powers :
    ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 1 S := by
  refine ⟨lucasSquare 5 1 3, ⟨15, by simpa using lucasSquare_isMagicSum 5 1 3⟩, ?_, ?_⟩
  · rw [distinct_lucas_iff]; omega
  · intro x hx
    simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hx_pos : 0 < x := by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨x, hx_pos, (pow_one x).symm⟩

/-- For every positive even exponent `2 * k` (`1 ≤ k`), allowing zero or negative bases in a
distinct `3 × 3` magic square is equivalent to requiring strictly positive `(2 * k)`-th powers. -/
theorem magic_intPowers_two_mul_iff_posPowers {k : ℕ} (hk : 1 ≤ k) (S : Square3x3) :
    ((∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers (2 * k) S) ↔
      ((∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (2 * k) S) := by
  constructor
  · rintro ⟨hmag, hdist, hint⟩
    have hsqInt : ∀ x ∈ S.toList, IsSquareInt x := by
      intro x hx
      rcases hint x hx with ⟨r, rfl⟩
      exact ⟨r ^ k, by rw [mul_comm, pow_mul]⟩
    have hmagSq : IsMagicSquareOfSquares S :=
      (isMagicSquareOfSquares_iff_allSquaresInt S).mp ⟨hmag, hdist, hsqInt⟩
    refine ⟨hmag, hdist, fun x hx => ?_⟩
    have hx_pos : 0 < x := (hmagSq.2.2 x hx).1
    rcases hint x hx with ⟨r, rfl⟩
    have hr_ne : r ≠ 0 := by
      intro hr0
      have h2k : 2 * k ≠ 0 := by omega
      simp [hr0, zero_pow h2k] at hx_pos
    refine ⟨|r|, abs_pos.mpr hr_ne, ?_⟩
    rw [pow_mul, ← sq_abs, ← pow_mul]
  · rintro ⟨hmag, hdist, hpos⟩
    exact ⟨hmag, hdist, allPositivePowers_imp_allIntPowers hpos⟩

/-- Exponent `m = 2` (both `AllPositivePowers 2` and `AllIntPowers 2`) is canonically equivalent
to `IsMagicSquareOfSquares`. -/
theorem isMagicSquareOfSquares_iff_powers_two (S : Square3x3) :
    (IsMagicSquareOfSquares S ↔
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 2 S) ∧
    (IsMagicSquareOfSquares S ↔
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 2 S) := by
  have hpos : IsMagicSquareOfSquares S ↔
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 2 S := by
    unfold IsMagicSquareOfSquares AllPositiveSquares AllPositivePowers IsPosPower
    simp only [isPosSquare_iff_exists_pos_root]
  have hint := magic_intPowers_two_mul_iff_posPowers (by decide : 1 ≤ 1) S
  simp only [Nat.mul_one] at hint
  exact ⟨hpos, hpos.trans hint.symm⟩

/-! ## 3. Unconditional Impossibility for All `3 ∣ m ∨ 4 ∣ m` (Closing Cubes & Sixth Powers) -/

/-- Main-diagonal and knight's-move 3-AP identities on any `3 × 3` magic square:
`S.a00 + S.a22 = 2 * S.a11` and `S.a01 + S.a10 = 2 * S.a22`. -/
theorem magic_diag_and_knight_three_ap (S : Square3x3) (M : ℤ) (hmag : IsMagicSum S M) :
    S.a00 + S.a22 = 2 * S.a11 ∧ S.a01 + S.a10 = 2 * S.a22 := by
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hmag
  set L := lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)
  have hd : L.a00 + L.a22 = 2 * L.a11 := by dsimp [L, lucasSquare]; ring
  have hk : L.a01 + L.a10 = 2 * L.a22 := by dsimp [L, lucasSquare]; ring
  rw [← hS] at hd hk; exact ⟨hd, hk⟩

/-- **Unconditional Signed Cubic Impossibility (`m = 3`)**: no `3 × 3` magic square of 9 distinct
integer cubes exists — even allowing negative cubes and `0³`. -/
theorem no_magic_square_of_int_cubes :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 3 S := by
  rintro ⟨S, ⟨M, hmag⟩, hdist, hcubes⟩
  rcases magic_diag_and_knight_three_ap S M hmag with ⟨hdiag, hknight⟩
  rcases nodup_distinct_pairs hdist with ⟨h00_22, h01_10, h11_22, _⟩
  by_cases ha11 : S.a11 = 0
  · have ha22_ne : S.a22 ≠ 0 := fun h22 => h11_22 (ha11.trans h22.symm)
    obtain ⟨x, hx⟩ := hcubes S.a01 (by simp [Square3x3.toList])
    obtain ⟨z, hz⟩ := hcubes S.a10 (by simp [Square3x3.toList])
    obtain ⟨c, hc⟩ := hcubes S.a22 (by simp [Square3x3.toList])
    have hc_ne : c ≠ 0 := fun hc0 => ha22_ne (by rw [hc, hc0]; ring)
    have hap : x ^ 3 + z ^ 3 = 2 * c ^ 3 := by linarith
    have hxz : x = z := euler_cubic_three_ap_eq hc_ne hap
    exact h01_10 (by rw [hx, hz, hxz])
  · obtain ⟨x, hx⟩ := hcubes S.a00 (by simp [Square3x3.toList])
    obtain ⟨z, hz⟩ := hcubes S.a22 (by simp [Square3x3.toList])
    obtain ⟨c, hc⟩ := hcubes S.a11 (by simp [Square3x3.toList])
    have hc_ne : c ≠ 0 := fun hc0 => ha11 (by rw [hc, hc0]; ring)
    have hap : x ^ 3 + z ^ 3 = 2 * c ^ 3 := by linarith
    have hxz : x = z := euler_cubic_three_ap_eq hc_ne hap
    exact h00_22 (by rw [hx, hz, hxz])

/-- **Unconditional Positive Cubic Impossibility (`m = 3`)**. -/
theorem no_magic_square_of_cubes :
    ¬ ∃ S : Square3x3, IsMagicSquareOfCubes S := by
  rintro ⟨S, hmag, hdist, hpos⟩
  exact no_magic_square_of_int_cubes ⟨S, hmag, hdist, allPositivePowers_imp_allIntPowers hpos⟩

/-- No `3 × 3` magic square of 9 distinct arbitrary integer `m`-th powers exists when `3 ∣ m`. -/
theorem no_magic_square_of_int_powers_of_three_dvd {m : ℕ} (hdvd : 3 ∣ m) :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S := by
  rintro ⟨S, hmag, hdist, hm⟩
  exact no_magic_square_of_int_cubes
    ⟨S, hmag, hdist, allIntPowers_imp_cubes_of_three_dvd hdvd hm⟩

/-- No `3 × 3` magic square of 9 distinct positive `m`-th powers exists when `3 ∣ m`. -/
theorem no_magic_square_of_powers_of_three_dvd (m : ℕ) (hdvd : 3 ∣ m) :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S := by
  rintro ⟨S, hmag, hdist, hpos⟩
  exact no_magic_square_of_int_powers_of_three_dvd hdvd
    ⟨S, hmag, hdist, allPositivePowers_imp_allIntPowers hpos⟩

/-- No `3 × 3` magic square of 9 distinct arbitrary integer `m`-th powers exists when `4 ∣ m`. -/
theorem no_magic_square_of_int_powers_of_four_dvd {m : ℕ} (hdvd : 4 ∣ m) :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S := by
  rcases hdvd with ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact no_magic_square_of_zero_powers
  · rintro ⟨S, hS⟩
    have h4eq : 4 * k = 2 * (2 * k) := by ring
    rw [h4eq] at hS
    have h2 : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers (2 * (2 * k)) S :=
      (magic_intPowers_two_mul_iff_posPowers (by omega : 1 ≤ 2 * k) S).mp hS
    rw [← h4eq] at h2
    exact no_magic_square_of_four_mul_powers k hk ⟨S, h2⟩

/-- **Unified `3 ∣ m ∨ 4 ∣ m` Signed/Zero Impossibility**: for every `m : ℕ` divisible by `3` or
by `4`, no `3 × 3` magic square of 9 distinct integer `m`-th powers exists. -/
theorem no_magic_square_of_int_powers_of_three_or_four_dvd {m : ℕ} (h : 3 ∣ m ∨ 4 ∣ m) :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S := by
  rcases h with h3 | h4
  · exact no_magic_square_of_int_powers_of_three_dvd h3
  · exact no_magic_square_of_int_powers_of_four_dvd h4

/-- **Unified `3 ∣ m ∨ 4 ∣ m` Positive-Power Impossibility**: for every `m : ℕ` divisible by `3`
or by `4` (`m = 3, 4, 6, 8, 9, 12, 15, 16, 18, 20, ...`), no `3 × 3` magic square of 9 distinct
positive `m`-th powers exists. -/
theorem no_magic_square_of_powers_of_three_or_four_dvd (m : ℕ) (h : 3 ∣ m ∨ 4 ∣ m) :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S := by
  rintro ⟨S, hmag, hdist, hpos⟩
  exact no_magic_square_of_int_powers_of_three_or_four_dvd h
    ⟨S, hmag, hdist, allPositivePowers_imp_allIntPowers hpos⟩

/-- **Unconditional Impossibility of a `3 × 3` Magic Square of Sixth Powers (`m = 6`)**,
closing `SixthAndTwelfthPowersImpossible` (`IsMagicSquareOfSixthPowers`, `AllPositiveSixthPowers`,
`AllPositivePowers 6`, and arbitrary integer sixth powers `AllIntPowers 6`). -/
theorem no_magic_square_of_sixth_powers :
    (¬ ∃ S : Square3x3, IsMagicSquareOfSixthPowers S) ∧
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSixthPowers S) ∧
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 6 S) ∧
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 6 S) :=
  ⟨no_magic_square_of_powers_of_three_dvd 6 ⟨2, rfl⟩,
   no_magic_square_of_powers_of_three_dvd 6 ⟨2, rfl⟩,
   no_magic_square_of_powers_of_three_dvd 6 ⟨2, rfl⟩,
   no_magic_square_of_int_powers_of_three_dvd ⟨2, rfl⟩⟩

/-- Explicit corollary for `m = 9` (ninth powers) and `m = 18` (eighteenth powers). -/
theorem no_magic_square_of_ninth_and_eighteenth_powers :
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 9 S) ∧
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 18 S) :=
  ⟨no_magic_square_of_powers_of_three_dvd 9 ⟨3, rfl⟩,
   no_magic_square_of_powers_of_three_dvd 18 ⟨6, rfl⟩⟩

/-! ## 4. Modulo-12 Sieve, Isolation of `m = 2`, and Master Landscape Theorem -/

/-- Any exponent `m` admitting a `3 × 3` magic square of 9 distinct integer `m`-th powers must avoid
all multiples of `3` and `4`, hence satisfies `m % 12 ∈ [1, 2, 5, 7, 10, 11]`. -/
theorem exponent_mod12_of_magic_square_of_powers {m : ℕ}
    (hex : ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S) :
    ¬ (3 ∣ m) ∧ ¬ (4 ∣ m) ∧ m % 12 ∈ ([1, 2, 5, 7, 10, 11] : List ℕ) := by
  have h3 : ¬ (3 ∣ m) := fun hd =>
    no_magic_square_of_int_powers_of_three_or_four_dvd (Or.inl hd) hex
  have h4 : ¬ (4 ∣ m) := fun hd =>
    no_magic_square_of_int_powers_of_three_or_four_dvd (Or.inr hd) hex
  refine ⟨h3, h4, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- **Isolation of `m = 2` Among Even Exponents**: for any even exponent `m` strictly greater than
`2` (`2 ∣ m`, `2 < m`), if a `3 × 3` magic square of 9 distinct `m`-th powers exists at all, then
`m % 12 ∈ [2, 10]`, `10 ≤ m`, `IsMagicSquareOfSquares S` holds, `S.a11 ≥ 65 ^ 10 =
1,346,274,334,462,890,625`, and `M ≥ 4,038,823,003,388,671,875`. -/
theorem higher_even_exponent_isolation {m : ℕ} (heven : 2 ∣ m) (hgt2 : 2 < m) (S : Square3x3)
    (hS : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S) :
    m % 12 ∈ ([2, 10] : List ℕ) ∧
    10 ≤ m ∧
    IsMagicSquareOfSquares S ∧
    1346274334462890625 ≤ S.a11 ∧
    (∀ M : ℤ, IsMagicSum S M → 4038823003388671875 ≤ M) := by
  obtain ⟨hnot3, hnot4, _⟩ := exponent_mod12_of_magic_square_of_powers ⟨S, hS⟩
  have hm_mod : m % 12 ∈ ([2, 10] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hm10 : 10 ≤ m := by omega
  rcases heven with ⟨k, rfl⟩
  have hpos := (magic_intPowers_two_mul_iff_posPowers (by omega : 1 ≤ k) S).mp hS
  have hmagSq : IsMagicSquareOfSquares S :=
    isMagicSquareOfPowers_two_mul_imp_isMagicSquareOfSquares k hpos
  obtain ⟨t, _ht, hcen⟩ :=
    exists_nat_base_of_isPosPower (hpos.2.2 S.a11 (by simp [Square3x3.toList]))
  have ht65 : 65 ≤ t := even_power_center_base_ge_65 (by omega : 1 ≤ k) S hmagSq t hcen
  have hpow10 : 65 ^ 10 ≤ t ^ (2 * k) :=
    le_trans (Nat.pow_le_pow_left ht65 10)
      (Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 10 ≤ 2 * k))
  have hcen_ge : (1346274334462890625 : ℤ) ≤ S.a11 := by
    have hZ : ((65 ^ 10 : ℕ) : ℤ) ≤ ((t ^ (2 * k) : ℕ) : ℤ) := Int.ofNat_le.mpr hpow10
    rw [Nat.cast_pow t (2 * k), ← hcen] at hZ
    norm_num at hZ; exact hZ
  refine ⟨hm_mod, hm10, hmagSq, hcen_ge, fun M hM => ?_⟩
  have hM3 : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  omega

/-- **Complete Power Exponent Landscape (`complete_power_exponent_landscape`)**:
places `m = 0` (impossible), `m = 1` (`lucasSquare 5 1 3`), `m = 2` (`IsMagicSquareOfSquares`,
sign/zero-invariant, `≤ 4` fourth-power entries), `m = 3, 4, 6` & all `3 ∣ m ∨ 4 ∣ m` (impossible
over both positive and signed/zero integer powers), and surviving `m % 12 ∈ [1, 2, 5, 7, 10, 11]`
(`10 ≤ m` and `S.a11 ≥ 65 ^ 10` on even `m > 2`) on one unified exponent scale. -/
theorem complete_power_exponent_landscape :
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 0 S) ∧
    (∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 1 S) ∧
    ((∀ S : Square3x3,
        (IsMagicSquareOfSquares S ↔
          (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 2 S) ∧
        (IsMagicSquareOfSquares S ↔
          (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 2 S)) ∧
      (∀ S : Square3x3, IsMagicSquareOfSquares S →
        ∀ L : List ℤ, L.Nodup → (∀ x ∈ L, x ∈ S.toList) → (∀ x ∈ L, ∃ r : ℤ, x = r ^ 4) →
        L.length ≤ 4)) ∧
    ((¬ ∃ S : Square3x3, IsMagicSquareOfCubes S) ∧
      (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 3 S) ∧
      (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 4 S) ∧
      (¬ ∃ S : Square3x3, IsMagicSquareOfSixthPowers S) ∧
      (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 6 S)) ∧
    ((∀ m : ℕ, 3 ∣ m ∨ 4 ∣ m →
        ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S) ∧
      (∀ m : ℕ, 3 ∣ m ∨ 4 ∣ m →
        ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S)) ∧
    ((∀ m : ℕ,
        (∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S) →
        m % 12 ∈ ([1, 2, 5, 7, 10, 11] : List ℕ)) ∧
      (∀ m : ℕ, 2 ∣ m → 2 < m → ∀ S : Square3x3,
        ((∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S) →
        m % 12 ∈ ([2, 10] : List ℕ) ∧ 10 ≤ m ∧ IsMagicSquareOfSquares S ∧
        1346274334462890625 ≤ S.a11 ∧ (∀ M : ℤ, IsMagicSum S M → 4038823003388671875 ≤ M))) :=
  ⟨no_magic_square_of_zero_powers,
   exists_magic_square_of_pos_first_powers,
   ⟨isMagicSquareOfSquares_iff_powers_two, fourth_power_entries_length_le_four⟩,
   ⟨no_magic_square_of_cubes,
    no_magic_square_of_int_cubes,
    no_magic_square_of_int_powers_of_four_dvd ⟨1, rfl⟩,
    no_magic_square_of_sixth_powers.1,
    no_magic_square_of_sixth_powers.2.2.2⟩,
   ⟨no_magic_square_of_powers_of_three_or_four_dvd,
    fun _ h => no_magic_square_of_int_powers_of_three_or_four_dvd h⟩,
   ⟨fun _ hex => (exponent_mod12_of_magic_square_of_powers hex).2.2,
    fun _ heven hgt2 S hS => higher_even_exponent_isolation heven hgt2 S hS⟩⟩

end MagicSquared.Synthesis.CompletePowerExponentLandscape

namespace MagicSquared.Synthesis
export CompletePowerExponentLandscape (
  IsIntPower AllIntPowers IsMagicSquareOfCubes
  no_magic_square_of_cubes no_magic_square_of_int_cubes no_magic_square_of_sixth_powers
  no_magic_square_of_powers_of_three_or_four_dvd no_magic_square_of_int_powers_of_three_or_four_dvd
  exponent_mod12_of_magic_square_of_powers higher_even_exponent_isolation
  complete_power_exponent_landscape
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.CompletePowerExponentLandscape (
  no_magic_square_of_sixth_powers
  no_magic_square_of_powers_of_three_or_four_dvd
  complete_power_exponent_landscape
)
