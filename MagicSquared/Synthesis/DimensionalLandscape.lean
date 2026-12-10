import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Synthesis.ReducedConjectureEquivalence
import MagicSquared.Literature.TwoByTwoImpossibility
import MagicSquared.Geometry.FourByFourEulerMagicSquares
import MagicSquared.Literature.BoyerMagicOfSquares5x5
import Mathlib.Data.Nat.Factors

/-!
# Dimensional Landscape of `n × n` Magic Squares of Distinct Positive Squares (`n = 1 .. 5`)

This Wave-4 synthesis module situates the open `3 × 3` Magic Square of Squares problem within the
complete `n × n` dimensional landscape (`n = 1, 2, 3, 4, 5`) over `ℤ`, combining:
- **`n = 1` (`TwoByTwoImpossibility`)**: constructive existence (`unitSquare1x1 = [[1]]`);
- **`n = 2` (`TwoByTwoImpossibility`)**: unconditional impossibility (even semi-magic / over `ℤ`);
- **`n = 3` (`ReducedConjectureEquivalence` + `SemiprimeCenterImpossibility`)**: exact reduction to
  `OpenFrontierWitness` and its Wave-4 refinement `OpenFrontierWitnessOmega3`, proving that every
  `3 × 3` magic square of 9 distinct positive squares with `S.a11 = c²` satisfies
  `Ω_{1 mod 4}(c) ≥ 3` (`3 ≤ omegaOneModFour c`), witnessed by `p₁ * p₂ * p₃ ∣ c` with `p₁ ≠ p₂`
  and `p₁, p₂, p₃ ≡ 1 (mod 4)`;
- **`n = 4` (`FourByFourEulerMagicSquares`)**: Euler's 1770 `4 × 4` magic square of 16 strictly
  distinct positive squares (`euler1770Square4x4`, `M = 8515`);
- **`n = 5` (`BoyerMagicOfSquares5x5`)**: Christian Boyer's 2004 `5 × 5` magic square of 25
  strictly distinct positive squares (`boyerCB4Square5x5`, `M = 1375`);
and unifies all five orders under the single indexed predicate `IsMagicGridOfSquares n` on
`GridNxN n = Fin n → Fin n → ℤ`.
-/

namespace MagicSquared.Synthesis.DimensionalLandscape

open MagicSquared.Core.PythagoreanEquiv
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Synthesis.ReducedConjectureEquivalence
open MagicSquared.Literature.TwoByTwoImpossibility
open MagicSquared.Geometry.FourByFourEulerMagicSquares
open MagicSquared.Literature.BoyerMagicOfSquares5x5

/-! ## 1. Split-Prime Multiplicity `Ω_{1 mod 4}(n)` and the `n = 3` Three-Factor Law -/

/-- Total prime factor count with multiplicity `Ω(n)`, via `Nat.primeFactorsList`. -/
def bigOmega (n : ℕ) : ℕ :=
  n.primeFactorsList.length

/-- Number of prime factors `≡ 1 (mod 4)` counted with multiplicity (`Ω_{1 mod 4}(n)`). -/
def omegaOneModFour (n : ℕ) : ℕ :=
  n.primeFactorsList.countP (fun p => p % 4 == 1)

theorem omegaOneModFour_le_bigOmega (n : ℕ) :
    omegaOneModFour n ≤ bigOmega n :=
  List.countP_le_length _

private theorem countP_le_of_sublist {α : Type*} (P : α → Bool) {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : l₁.countP P ≤ l₂.countP P := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact le_trans ih (by simp [List.countP_cons])
  | cons₂ a _ ih => simp only [List.countP_cons]; omega

private theorem countP_eq_of_perm {α : Type*} (P : α → Bool) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : l₁.countP P = l₂.countP P := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.countP_cons, ih]
  | swap x y l => simp [List.countP_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Monotonicity of `omegaOneModFour` under divisibility for positive integers. -/
theorem omegaOneModFour_mono_of_dvd {d c : ℕ} (hd : d ∣ c) (hc : 0 < c) :
    omegaOneModFour d ≤ omegaOneModFour c :=
  countP_le_of_sublist _ (Nat.primeFactorsList_sublist_of_dvd hd hc.ne')

/-- For any three primes `p₁, p₂, p₃ ≡ 1 (mod 4)`, `omegaOneModFour (p₁ * p₂ * p₃) = 3`. -/
theorem omegaOneModFour_mul_three_split_primes {p₁ p₂ p₃ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hm₁ : p₁ % 4 = 1) (hm₂ : p₂ % 4 = 1) (hm₃ : p₃ % 4 = 1) :
    omegaOneModFour (p₁ * p₂ * p₃) = 3 := by
  have hperm : [p₁, p₂, p₃].Perm (p₁ * p₂ * p₃).primeFactorsList := by
    refine Nat.primeFactorsList_unique (by simp [Nat.mul_assoc]) fun q hq => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcnt : [p₁, p₂, p₃].countP (fun p => p % 4 == 1) = 3 := by
    simp [List.countP_cons, hm₁, hm₂, hm₃]
  exact (countP_eq_of_perm _ hperm).symm.trans hcnt

/-- Every primitive `3 × 3` magic square of distinct positive squares has center root `R.r11`
divisible by `p₁ * p₂ * p₃` for primes `p₁, p₂, p₃ ≡ 1 (mod 4)` with `p₁ ≠ p₂`. -/
theorem exists_three_split_prime_factors_of_primitive_magic (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ∃ p₁ p₂ p₃ : ℕ,
      Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Nat.Prime p₃ ∧ p₁ ≠ p₂ ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₃ % 4 = 1 ∧ p₁ * p₂ * p₃ ∣ R.r11 := by
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hall_mod4 := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, hm₁, hm₂, hd₁, hd₂⟩ :=
    exists_two_primes_one_mod_four_dvd_center R.toSquare hmag R.r11 hc_pos rfl
  have hcop : Nat.Coprime p₁ p₂ :=
    hp₁.coprime_iff_not_dvd.mpr fun h => hne ((hp₂.eq_one_or_self_of_dvd p₁ h).resolve_left hp₁.ne_one)
  obtain ⟨m, hm_eq⟩ := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hm_ne_one : m ≠ 1 := by
    intro hm1; rw [hm1, mul_one] at hm_eq
    apply no_magic_square_semiprime_center p₁ p₂ hp₁ hp₂ R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p₁ * p₂ : ℕ) : ℤ) ^ 2; rw [hm_eq]
  obtain ⟨p₃, hp₃, k, hk⟩ := Nat.exists_prime_and_dvd hm_ne_one
  have hm₃ : p₃ % 4 = 1 := hall_mod4 p₃ hp₃ ⟨p₁ * p₂ * k, by rw [hm_eq, hk]; ring⟩
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hne, hm₁, hm₂, hm₃, ⟨k, by rw [hm_eq, hk]; ring⟩⟩

/-- On any primitive `3 × 3` magic square of squares, `omegaOneModFour R.r11 = bigOmega R.r11` and
`3 ≤ omegaOneModFour R.r11`. -/
theorem primitive_omegaOneModFour_eq_and_ge_three (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    omegaOneModFour R.r11 = bigOmega R.r11 ∧ 3 ≤ omegaOneModFour R.r11 := by
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hall_mod4 := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have heq : omegaOneModFour R.r11 = bigOmega R.r11 := by
    unfold omegaOneModFour bigOmega; rw [List.countP_eq_length]
    exact fun p hp => decide_eq_true
      (hall_mod4 p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, _, hm₁, hm₂, hm₃, hdvd⟩ :=
    exists_three_split_prime_factors_of_primitive_magic R hpos hprim hmag
  have hprod3 := omegaOneModFour_mul_three_split_primes hp₁ hp₂ hp₃ hm₁ hm₂ hm₃
  have hle := omegaOneModFour_mono_of_dvd hdvd hc_pos
  exact ⟨heq, by omega⟩

private theorem dvd_of_scale_center_sq {g r c : ℕ}
    (h : (g : ℤ) ^ 2 * (r : ℤ) ^ 2 = (c : ℤ) ^ 2) : r ∣ c := by
  have hnat : (g * r) ^ 2 = c ^ 2 := by
    exact_mod_cast (show ((g * r : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 by push_cast; linarith)
  have heq : g * r = c := by
    rcases lt_trichotomy (g * r) c with hlt | heq | hgt
    · exact absurd hnat (Nat.pow_lt_pow_left hlt (by decide)).ne
    · exact heq
    · exact absurd hnat (Nat.pow_lt_pow_left hgt (by decide)).ne'
  exact ⟨g, by rw [← heq, mul_comm]⟩

/-- **Unconditional `Ω_{1 mod 4}(c) ≥ 3` Law (`three_le_omegaOneModFour_of_magic`)**:
Every `3 × 3` magic square of 9 distinct positive squares with `S.a11 = (c : ℤ) ^ 2` satisfies
`3 ≤ omegaOneModFour c`, witnessed by `p₁ * p₂ * p₃ ∣ c` (`p₁ ≠ p₂`, `p₁, p₂, p₃ ≡ 1 (mod 4)`). -/
theorem three_le_omegaOneModFour_of_magic (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) :
    3 ≤ omegaOneModFour c ∧
    ∃ p₁ p₂ p₃ : ℕ,
      Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Nat.Prime p₃ ∧ p₁ ≠ p₂ ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₃ % 4 = 1 ∧ p₁ * p₂ * p₃ ∣ c := by
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
      norm_num at hc; omega
    · exact hpos
  obtain ⟨R, hpos, hprim, hmag, g, _hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hrdvd : R.r11 ∣ c := dvd_of_scale_center_sq (g := g) (hscale.trans hc)
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hne, hm₁, hm₂, hm₃, hdvdR⟩ :=
    exists_three_split_prime_factors_of_primitive_magic R hpos hprim hmag
  have hge3_R := (primitive_omegaOneModFour_eq_and_ge_three R hpos hprim hmag).2
  exact ⟨le_trans hge3_R (omegaOneModFour_mono_of_dvd hrdvd hc_pos),
    p₁, p₂, p₃, hp₁, hp₂, hp₃, hne, hm₁, hm₂, hm₃, dvd_trans hdvdR hrdvd⟩

/-- Non-circular Wave-4 open frontier predicate upgrading `OpenFrontierWitness` with
`3 ≤ omegaOneModFour R.r11`, `omegaOneModFour R.r11 = bigOmega R.r11`, and `r₁ * r₂ * r₃ ∣ R.r11`. -/
def OpenFrontierWitnessOmega3 : Prop :=
  ∃ (R : RootSquare3x3) (u v : ℤ) (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ),
    R.AllPos ∧ R.IsPrimitive ∧
    3 ≤ omegaOneModFour R.r11 ∧ omegaOneModFour R.r11 = bigOmega R.r11 ∧ R.r11 % 4 = 1 ∧
    (∃ r₁ r₂ r₃ : ℕ, Nat.Prime r₁ ∧ Nat.Prime r₂ ∧ Nat.Prime r₃ ∧ r₁ ≠ r₂ ∧
      r₁ % 4 = 1 ∧ r₂ % 4 = 1 ∧ r₃ % 4 = 1 ∧ r₁ * r₂ * r₃ ∣ R.r11) ∧
    0 < v ∧ v < u ∧ u ≠ 2 * v ∧
    R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v ∧
    ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
    (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2) ∧
    (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
      2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
      2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
    u = 2 * (p₁ : ℤ) * (q₁ : ℤ) ∧ v = 2 * (p₂ : ℤ) * (q₂ : ℤ) ∧
    p₂ * q₂ < p₁ * q₁ ∧ p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧ p₄ * q₄ = p₁ * q₁ - p₂ * q₂

theorem openFrontierWitness_iff_omega3 :
    OpenFrontierWitness ↔ OpenFrontierWitnessOmega3 := by
  constructor
  · rintro ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      hpos, hprim, _h65, hmod4, _hprimes, hv, hvu, hu2v, hluc,
      h24, h3317760, hnosq, h1, h2, h3, h4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩
    have hc : 0 < R.r11 := hpos.2.2.2.2.1
    have hmag : IsMagicSquareOfSquares R.toSquare := by
      rw [hluc, hu_eq, hv_eq]
      exact magic_of_four_pythagorean_triangles R.r11 p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄
        hc h1 h2 h3 h4 hsteps hlt hsum hdiff
    obtain ⟨heq_om, hge3⟩ := primitive_omegaOneModFour_eq_and_ge_three R hpos hprim hmag
    exact ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      hpos, hprim, hge3, heq_om, hmod4,
      exists_three_split_prime_factors_of_primitive_magic R hpos hprim hmag,
      hv, hvu, hu2v, hluc, h24, h3317760, hnosq, h1, h2, h3, h4, hsteps,
      hu_eq, hv_eq, hlt, hsum, hdiff⟩
  · rintro ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      hpos, hprim, _hge3, _heq_om, hmod4, hthree, hv, hvu, hu2v, hluc,
      h24, h3317760, hnosq, h1, h2, h3, h4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩
    have hc : 0 < R.r11 := hpos.2.2.2.2.1
    have hmag : IsMagicSquareOfSquares R.toSquare := by
      rw [hluc, hu_eq, hv_eq]
      exact magic_of_four_pythagorean_triangles R.r11 p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄
        hc h1 h2 h3 h4 hsteps hlt hsum hdiff
    rcases hthree with ⟨r₁, r₂, r₃, hr₁, hr₂, _hr₃, hne, hm₁, hm₂, _hm₃, hdvd⟩
    exact ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      hpos, hprim, center_root_ge_65 R.toSquare hmag R.r11 hc rfl, hmod4,
      ⟨r₁, r₂, hr₁, hr₂, hne, hm₁, hm₂,
        dvd_trans ⟨r₂ * r₃, by ring⟩ hdvd, dvd_trans ⟨r₁ * r₃, by ring⟩ hdvd⟩,
      hv, hvu, hu2v, hluc, h24, h3317760, hnosq, h1, h2, h3, h4, hsteps,
      hu_eq, hv_eq, hlt, hsum, hdiff⟩

theorem exists_magic_square_iff_open_frontier_omega3 :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ OpenFrontierWitnessOmega3 :=
  exists_magic_square_iff_open_frontier.trans openFrontierWitness_iff_omega3

/-! ## 2. Uniform `n × n` Grid Predicate `IsMagicGridOfSquares n` (`n = 1 .. 5`) -/

/-- Uniform `n × n` integer grid indexed by `Fin n × Fin n`. -/
abbrev GridNxN (n : ℕ) : Type := Fin n → Fin n → ℤ

/-- All `n` rows, `n` columns, main diagonal, and anti-diagonal of `G` sum to `M`. -/
def IsMagicSumNxN {n : ℕ} (G : GridNxN n) (M : ℤ) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, G i j = M) ∧
  (∀ j : Fin n, ∑ i : Fin n, G i j = M) ∧
  (∑ i : Fin n, G i i = M) ∧
  (∑ i : Fin n, G i ⟨n - 1 - i.1, by omega⟩ = M)

/-- All `n^2` entries of `G` are pairwise distinct across `Fin n × Fin n`. -/
def AllDistinctNxN {n : ℕ} (G : GridNxN n) : Prop :=
  Function.Injective (fun p : Fin n × Fin n => G p.1 p.2)

/-- Every entry `G i j` of `G` is a positive perfect square (`IsPosSquare`). -/
def AllPositiveSquaresNxN {n : ℕ} (G : GridNxN n) : Prop :=
  ∀ i j : Fin n, IsPosSquare (G i j)

/-- Uniform `n × n` magic square of `n^2` distinct positive squares. -/
def IsMagicGridOfSquares (n : ℕ) (G : GridNxN n) : Prop :=
  (∃ M : ℤ, IsMagicSumNxN G M) ∧ AllDistinctNxN G ∧ AllPositiveSquaresNxN G

private theorem nodup_map_iff_injective {α β : Type*} {l : List α}
    (hl : l.Nodup) (hall : ∀ a : α, a ∈ l) (f : α → β) :
    (l.map f).Nodup ↔ Function.Injective f := by
  rw [List.nodup_map_iff_inj_on hl]
  exact ⟨fun h a₁ a₂ hf => h a₁ (hall a₁) a₂ (hall a₂) hf, fun h a₁ _ a₂ _ hf => h hf⟩

/-- `n = 1`: `unitSquare1x1.entry` (`[[1]]`) satisfies `IsMagicGridOfSquares 1`. -/
theorem unitSquare1x1_isMagicGrid1x1 : IsMagicGridOfSquares 1 unitSquare1x1.entry := by
  refine ⟨⟨1, by unfold IsMagicSumNxN Square1x1.entry unitSquare1x1 Square1x1.ofRoot; simp⟩,
    fun ⟨⟨i₁, _⟩, ⟨j₁, _⟩⟩ ⟨⟨i₂, _⟩, ⟨j₂, _⟩⟩ _ => ?_,
    fun _ _ => ⟨by norm_num [Square1x1.entry, unitSquare1x1, Square1x1.ofRoot],
      1, by norm_num [Square1x1.entry, unitSquare1x1, Square1x1.ofRoot]⟩⟩
  have : i₁ = 0 := by omega
  have : j₁ = 0 := by omega
  have : i₂ = 0 := by omega
  have : j₂ = 0 := by omega
  subst_vars; rfl

theorem exists_magicGridOfSquares_one : ∃ G : GridNxN 1, IsMagicGridOfSquares 1 G :=
  ⟨unitSquare1x1.entry, unitSquare1x1_isMagicGrid1x1⟩

/-- `n = 2`: no `2 × 2` grid satisfies `IsMagicGridOfSquares 2`, via `TwoByTwoImpossibility`. -/
theorem not_exists_magicGridOfSquares_two : ¬ ∃ G : GridNxN 2, IsMagicGridOfSquares 2 G := by
  rintro ⟨G, ⟨M, hrows, hcols, _, _⟩, hdist, _⟩
  let S : Square2x2 := ⟨G 0 0, G 0 1, G 1 0, G 1 1⟩
  have hsemi : IsSemiMagicSum2x2 S M :=
    ⟨by simpa [S, Fin.sum_univ_two] using hrows 0, by simpa [S, Fin.sum_univ_two] using hrows 1,
     by simpa [S, Fin.sum_univ_two] using hcols 0, by simpa [S, Fin.sum_univ_two] using hcols 1⟩
  have hSdist : AllDistinct2x2 S := by
    rw [allDistinct2x2_iff_pairwise]
    exact ⟨fun h => absurd (hdist (a₁ := (0, 0)) (a₂ := (0, 1)) h) (by decide),
           fun h => absurd (hdist (a₁ := (0, 0)) (a₂ := (1, 0)) h) (by decide),
           fun h => absurd (hdist (a₁ := (0, 0)) (a₂ := (1, 1)) h) (by decide),
           fun h => absurd (hdist (a₁ := (0, 1)) (a₂ := (1, 0)) h) (by decide),
           fun h => absurd (hdist (a₁ := (0, 1)) (a₂ := (1, 1)) h) (by decide),
           fun h => absurd (hdist (a₁ := (1, 0)) (a₂ := (1, 1)) h) (by decide)⟩
  exact no_distinct_2x2_semi_magic_square ⟨S, ⟨M, hsemi⟩, hSdist⟩

/-! ### `n = 3`: Exact Equivalence with `Square3x3` (`IsMagicSquareOfSquares`) -/

private def gridToSquare3x3 (G : GridNxN 3) : Square3x3 :=
  ⟨G 0 0, G 0 1, G 0 2, G 1 0, G 1 1, G 1 2, G 2 0, G 2 1, G 2 2⟩

private theorem gridToSquare3x3_entry (G : GridNxN 3) : (gridToSquare3x3 G).entry = G := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl
  | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl
  | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl

private def positions3x3 : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

private theorem mem_positions3x3 : ∀ p : Fin 3 × Fin 3, p ∈ positions3x3 :=
  have h : ∀ i j : Fin 3, (i, j) ∈ positions3x3 := by decide
  fun (i, j) => h i j

theorem isMagicSquareOfSquares_iff_grid3x3 (S : Square3x3) :
    IsMagicSquareOfSquares S ↔ IsMagicGridOfSquares 3 S.entry := by
  unfold IsMagicSquareOfSquares IsMagicGridOfSquares
  have hsum : (∃ M : ℤ, IsMagicSum S M) ↔ (∃ M : ℤ, IsMagicSumNxN S.entry M) :=
    exists_congr fun M => isMagicSum_iff_isMagicSumFin S M
  have hdist : AllDistinct S ↔ AllDistinctNxN S.entry := by
    unfold AllDistinct AllDistinctNxN
    have hmap : positions3x3.map (fun p => S.entry p.1 p.2) = S.toList := rfl
    rw [← hmap]
    exact nodup_map_iff_injective (by decide : positions3x3.Nodup) mem_positions3x3 _
  have hpos : AllPositiveSquares S ↔ AllPositiveSquaresNxN S.entry :=
    allPositiveSquares_iff_entry S
  rw [hsum, hdist, hpos]

theorem exists_magicGridOfSquares_three_iff :
    (∃ G : GridNxN 3, IsMagicGridOfSquares 3 G) ↔ (∃ S : Square3x3, IsMagicSquareOfSquares S) :=
  ⟨fun ⟨G, hG⟩ => ⟨gridToSquare3x3 G,
      (isMagicSquareOfSquares_iff_grid3x3 _).mpr ((gridToSquare3x3_entry G).symm ▸ hG)⟩,
   fun ⟨S, hS⟩ => ⟨S.entry, (isMagicSquareOfSquares_iff_grid3x3 S).mp hS⟩⟩

/-! ### `n = 4` and `n = 5`: Constructive Bridges from Euler (`4 × 4`) and Boyer (`5 × 5`) -/

private def positions4x4 : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
   (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ ⟨i, hi⟩ =>
    match i, hi with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3⟩

private theorem mem_positions4x4 : ∀ p : Fin 4 × Fin 4, p ∈ positions4x4 :=
  have h : ∀ i j : Fin 4, (i, j) ∈ positions4x4 := by decide
  fun (i, j) => h i j

theorem isMagic4x4OfSquares_imp_grid4x4 {S : Square4x4} (h : IsMagic4x4OfSquares S) :
    IsMagicGridOfSquares 4 S.entry := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  refine ⟨⟨M, by unfold IsMagicSumNxN; simp only [forall_fin_four, Fin.sum_univ_four,
      Square4x4.entry]; unfold IsMagicSum4x4 at hM; tauto⟩,
    (nodup_map_iff_injective (by decide : positions4x4.Nodup) mem_positions4x4 _).mp hdist,
    fun i j => hpos _ ?_⟩
  have hmap : positions4x4.map (fun p => S.entry p.1 p.2) = S.toList := rfl
  rw [← hmap]; exact List.mem_map_of_mem _ (mem_positions4x4 (i, j))

theorem exists_magicGridOfSquares_four : ∃ G : GridNxN 4, IsMagicGridOfSquares 4 G :=
  ⟨euler1770Square4x4.entry, isMagic4x4OfSquares_imp_grid4x4 euler1770Square4x4_isMagic4x4OfSquares⟩

private def positions5x5 : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
   (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
   (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]

private theorem mem_positions5x5 : ∀ p : Fin 5 × Fin 5, p ∈ positions5x5 :=
  have h : ∀ i j : Fin 5, (i, j) ∈ positions5x5 := by decide
  fun (i, j) => h i j

private theorem sum_fin_five (f : Fin 5 → ℤ) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_four]; rfl

theorem isMagic5x5OfSquares_imp_grid5x5 {S : Square5x5} (h : IsMagic5x5OfSquares S) :
    IsMagicGridOfSquares 5 S.entry := by
  rcases h with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hfin := (isMagicSum5x5_iff_isMagicSumFin5x5 S M).mp hM
  refine ⟨⟨M, ?_⟩,
    (nodup_map_iff_injective (by decide : positions5x5.Nodup) mem_positions5x5 _).mp hdist,
    fun i j => hpos _ ?_⟩
  · unfold IsMagicSumNxN; simp only [sum_fin_five]
    exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
  · have hmap : positions5x5.map (fun p => S.entry p.1 p.2) = S.toList := rfl
    rw [← hmap]; exact List.mem_map_of_mem _ (mem_positions5x5 (i, j))

theorem exists_magicGridOfSquares_five : ∃ G : GridNxN 5, IsMagicGridOfSquares 5 G :=
  ⟨boyerCB4Square5x5.entry, isMagic5x5OfSquares_imp_grid5x5 boyerCB4Square5x5_isMagic5x5OfSquares⟩

/-! ## 3. Master Synthesis Theorem: `magic_squares_of_squares_dimensional_landscape` -/

/-- **Master Dimensional Landscape (`magic_squares_of_squares_dimensional_landscape`)**:
for `n × n` grids of `n^2` pairwise distinct positive squares:
- `n = 1` constructively **EXISTS** (`unitSquare1x1 = [[1]]`);
- `n = 2` is unconditionally **IMPOSSIBLE** (even semi-magic or over `ℤ`);
- `n = 3` reduces equivalently to `OpenFrontierWitness` and `OpenFrontierWitnessOmega3`, with
  `Ω_{1 mod 4}(c) ≥ 3` (`3 ≤ omegaOneModFour c`) on every solution;
- `n = 4` constructively **EXISTS** (Euler 1770, `M = 8515`); and
- `n = 5` constructively **EXISTS** (Boyer 2004, `M = 1375`). -/
theorem magic_squares_of_squares_dimensional_landscape :
    (IsMagic1x1OfSquares unitSquare1x1 ∧ ∃ G : GridNxN 1, IsMagicGridOfSquares 1 G) ∧
    ((¬ ∃ S : Square2x2, (∃ M : ℤ, IsSemiMagicSum2x2 S M) ∧ AllDistinct2x2 S) ∧
     (¬ ∃ S : Square2x2, IsMagic2x2OfSquares S) ∧
     (¬ ∃ G : GridNxN 2, IsMagicGridOfSquares 2 G)) ∧
    (((∃ G : GridNxN 3, IsMagicGridOfSquares 3 G) ↔
       (∃ S : Square3x3, IsMagicSquareOfSquares S)) ∧
     ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ OpenFrontierWitness) ∧
     (OpenFrontierWitness ↔ OpenFrontierWitnessOmega3) ∧
     (∀ S : Square3x3, IsMagicSquareOfSquares S →
       ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 3 ≤ omegaOneModFour c)) ∧
    ((∃ S : Square4x4, IsMagic4x4OfSquares S) ∧
     (∃ G : GridNxN 4, IsMagicGridOfSquares 4 G)) ∧
    ((∃ S : Square5x5, IsMagic5x5OfSquares S) ∧
     (∃ G : GridNxN 5, IsMagicGridOfSquares 5 G)) :=
  ⟨⟨unitSquare1x1_isMagic1x1OfSquares, exists_magicGridOfSquares_one⟩,
   ⟨no_distinct_2x2_semi_magic_square, no_2x2_magic_square_of_distinct_pos_squares,
    not_exists_magicGridOfSquares_two⟩,
   ⟨exists_magicGridOfSquares_three_iff, exists_magic_square_iff_open_frontier,
    openFrontierWitness_iff_omega3,
    fun S hS c hc => (three_le_omegaOneModFour_of_magic S hS c hc).1⟩,
   ⟨exists_4x4_magic_square_of_16_distinct_pos_squares, exists_magicGridOfSquares_four⟩,
   ⟨exists_5x5_magic_square_of_25_distinct_pos_squares, exists_magicGridOfSquares_five⟩⟩

/-- Uniform `GridNxN n` corollary across orders `n = 1, 2, 3, 4, 5`. -/
theorem uniform_grid_dimensional_landscape :
    (∃ G : GridNxN 1, IsMagicGridOfSquares 1 G) ∧
    (¬ ∃ G : GridNxN 2, IsMagicGridOfSquares 2 G) ∧
    (((∃ G : GridNxN 3, IsMagicGridOfSquares 3 G) ↔ OpenFrontierWitnessOmega3) ∧
     ((∃ G : GridNxN 3, IsMagicGridOfSquares 3 G) ↔ OpenFrontierWitness)) ∧
    (∃ G : GridNxN 4, IsMagicGridOfSquares 4 G) ∧
    (∃ G : GridNxN 5, IsMagicGridOfSquares 5 G) :=
  ⟨exists_magicGridOfSquares_one,
   not_exists_magicGridOfSquares_two,
   ⟨exists_magicGridOfSquares_three_iff.trans exists_magic_square_iff_open_frontier_omega3,
    exists_magicGridOfSquares_three_iff.trans exists_magic_square_iff_open_frontier⟩,
   exists_magicGridOfSquares_four,
   exists_magicGridOfSquares_five⟩

end MagicSquared.Synthesis.DimensionalLandscape

namespace MagicSquared.Synthesis
export DimensionalLandscape (
  bigOmega
  omegaOneModFour
  three_le_omegaOneModFour_of_magic
  OpenFrontierWitnessOmega3
  openFrontierWitness_iff_omega3
  exists_magic_square_iff_open_frontier_omega3
  GridNxN
  IsMagicSumNxN
  AllDistinctNxN
  AllPositiveSquaresNxN
  IsMagicGridOfSquares
  magic_squares_of_squares_dimensional_landscape
  uniform_grid_dimensional_landscape
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.DimensionalLandscape (magic_squares_of_squares_dimensional_landscape)
