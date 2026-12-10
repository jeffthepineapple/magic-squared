import MagicSquared.Synthesis.GrandObstructions
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Certificates.BoundedImpossibility150k

/-!
# Ultimate Certified Obstructions to a `3 × 3` Magic Square of Squares (`c > 150,000`)

This Wave-4 synthesis module combines:
- `MagicSquared.Certificates.BoundedImpossibility150k` (`Shard01`..`Shard30` + `CheckerSoundness`),
- `MagicSquared.Modular.MasterStepDivisor` (`masterUVDivisor = 59,430,571,200` and
  `masterStepProdDivisor = 10,874,305,049,245,244,006,400`),
- `MagicSquared.Gaussian.SemiprimeCenterImpossibility` (`2 ^ a * m * p * q` impossibility), and
- `MagicSquared.Synthesis.GrandObstructions` (Milestone-A prime-power impossibility, split-prime
  multiplicity, Fermat descent `d ≠ w ^ 2, 2 * w ^ 2`, antipodal fourth-power exclusion, and the
  shared-abscissa congruent-number elliptic curve linkage)

into unified certified theorems:

1. `no_magic_square_two_pow_inert_prime_power_center`: eliminates the entire infinite family of
   inert-scaled prime-power centers `S.a11 = ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2` where every prime
   dividing `m` is `≡ 3 (mod 4)` and `p` is any prime.
2. `ultimate_certified_magic_square_obstructions`: master Wave-4 theorem packaging for every
   `S : Square3x3` satisfying `IsMagicSquareOfSquares S`:
   - Certified universal bounds `150,000 < c` whenever `S.a11 = (c : ℤ) ^ 2`,
     `22,500,000,000 < S.a11`, and `67,500,000,000 < M` for every magic sum `M`,
   - Infinite family exclusions `S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2`,
     `S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2`, `S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2`, and
     `S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2`,
   - Coordinate-free step-product divisibility by
     `D_master = 10,874,305,049,245,244,006,400` and antipodal fourth-power impossibility on `S`,
   - `D₄`-normalized primitive core `R` (`(g : ℤ) ^ 2 * R.toSquare.a11 = S.a11`) with
     `150,000 < R.r11`, `22,500,000,000 < R.toSquare.a11`, `R.r11 % 4 = 1`, all prime factors of
     `R.r11` congruent to `1 (mod 4)`, `R.r11 ≠ p ^ k`, `R.r11 ≠ p * q`, at least two distinct
     `1 (mod 4)` prime factors, `24` dividing each step, `59,430,571,200 ∣ u * v`,
     `D_master ∣ u * v * (u + v) * (u - v)`, `d ≠ w ^ 2, 2 * w ^ 2`, no opposite fourth powers,
     and four non-2-torsion integral points sharing abscissa `X = (R.r11 : ℤ) ^ 2` across
     `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`.
3. `ultimate_primitive_magic_square_obstructions` and `ultimate_lucas_magic_square_obstructions`:
   direct corollaries on primitive root grids `R` and on `S = lucasSquare ((c : ℤ) ^ 2) u v`.
-/

namespace MagicSquared.Synthesis.UltimateObstructions150k

open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Elliptic.CongruentCurve
open MagicSquared.Descent.NoSquareStep
open MagicSquared.Descent.NoDoubleSquareStep
open MagicSquared.Descent.NoOppositeFourthPowers
open MagicSquared.Synthesis.GrandObstructions
open MagicSquared.Certificates

/-- Canonical alias `D_master = 10,874,305,049,245,244,006,400` for the master unconditional
four-step product divisor `2 ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67`. -/
abbrev D_master : ℤ := masterStepProdDivisor

/-- Explicit decimal and prime-power identity for `D_master`. -/
theorem D_master_eq :
    D_master = 10874305049245244006400 ∧
    (2 : ℤ) ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67 = D_master :=
  ⟨rfl, masterStepProdDivisor_factorization⟩

/-! ## Inert-Scaled Prime-Power Center Family Impossibility -/

/-- If `n : ℕ` has no prime divisor `≡ 1 (mod 4)` and `p : ℕ` is prime, then for every `k : ℕ`,
no `3 × 3` magic square of 9 distinct positive squares has center `((n * p ^ k : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_inert_mul_prime_power_center {n p k : ℕ}
    (hn : ∀ r : ℕ, Nat.Prime r → r ∣ n → r % 4 ≠ 1)
    (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((n * p ^ k : ℕ) : ℤ) ^ 2 := by
  intro hcen
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    simp at hcen; omega
  · have hc_pos : 0 < n * p ^ k := mul_pos hn_pos (pow_pos hp.pos k)
    refine not_isMagicSquareOfSquares_of_at_most_one_prime_one_mod_four
      S (n * p ^ k) hc_pos hcen ?_ hS
    intro p₁ p₂ hp₁ hp₂ hd₁ hd₂ hm₁ hm₂
    have eq_p : ∀ {r : ℕ}, Nat.Prime r → r ∣ n * p ^ k → r % 4 = 1 → r = p := by
      intro r hr hd hmr
      rcases hr.dvd_mul.mp hd with hrn | hrpk
      · exact absurd hmr (hn r hr hrn)
      · exact (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrpk)).resolve_left hr.ne_one
    exact (eq_p hp₁ hd₁ hm₁).trans (eq_p hp₂ hd₂ hm₂).symm

/-- **Infinite `2 ^ a * m * p ^ k` family impossibility.**
For any `a, m, k : ℕ` where every prime dividing `m` satisfies `r % 4 = 3` and any prime `p : ℕ`,
no `3 × 3` magic square of 9 distinct positive squares has center
`((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_two_pow_inert_prime_power_center (a m p k : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3)
    (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
  · intro hcen
    have ha11 : 0 < S.a11 := (hS.2.2 S.a11 (by simp [Square3x3.toList])).1
    simp at hcen; omega
  · refine no_magic_square_inert_mul_prime_power_center (n := 2 ^ a * m) ?_ hp S hS
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hr2 | hrm
    · have hr_eq_2 : r = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
      subst hr_eq_2; decide
    · have hr3 := hm r hr hrm
      omega

/-! ## Master Certified Synthesis Theorem -/

/-- **Ultimate Certified Obstructions Theorem (`ultimate_certified_magic_square_obstructions`).**
For every `S : Square3x3` satisfying `IsMagicSquareOfSquares S`:
- `150000 < c` whenever `S.a11 = (c : ℤ) ^ 2`, `22500000000 < S.a11`, and `67500000000 < M` for
  every magic sum `M` (`BoundedImpossibility150k`),
- `S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2`, `S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2`,
  `S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2`, and `S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2`
  for all primes `p, q` and `3 (mod 4)`-only `m`,
- `D_master ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11)` and no
  antipodal entry pair of `S` equals `(r ^ 4, s ^ 4)`,
- `S` admits a `D₄`-normalized primitive divisor `R : RootSquare3x3` (`c = R.r11`, `0 < g`,
  `(g : ℤ) ^ 2 * R.toSquare.a11 = S.a11`) with `150000 < R.r11`, `22500000000 < R.toSquare.a11`,
  `R.r11 % 4 = 1`, all prime factors `≡ 1 (mod 4)`, `R.r11 ≠ p ^ k`, `R.r11 ≠ p * q`, at least two
  distinct split prime divisors, normalized Lucas form `R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v`
  (`0 < v < u`, `u ≠ 2 * v`), `(24 : ℤ)` dividing all four steps, `masterUVDivisor ∣ u * v`,
  `D_master ∣ u * v * (u + v) * (u - v)`, `d ≠ w ^ 2` and `d ≠ 2 * w ^ 2` on all four step
  magnitudes, no opposite fourth powers on `R.toSquare`, and four non-2-torsion integral points
  sharing abscissa `X = (R.r11 : ℤ) ^ 2` across `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`. -/
theorem ultimate_certified_magic_square_obstructions
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 150000 < c) ∧
    22500000000 < S.a11 ∧
    (∀ M : ℤ, IsMagicSum S M → 67500000000 < M) ∧
    (∀ p k : ℕ, Nat.Prime p → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2) ∧
    (∀ a m p k : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2) ∧
    (∀ a m p q : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → Nat.Prime q → S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2) ∧
    D_master ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) ∧
    (∀ r s : ℤ,
      (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
      (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
      (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
      (S.a10, S.a12) ≠ (r ^ 4, s ^ 4)) ∧
    ∃ (R : RootSquare3x3) (g : ℕ) (u v : ℤ),
      R.AllPos ∧
      R.IsPrimitive ∧
      IsMagicSquareOfSquares R.toSquare ∧
      0 < g ∧
      (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 ∧
      150000 < R.r11 ∧
      22500000000 < R.toSquare.a11 ∧
      (∀ M : ℤ, IsMagicSum R.toSquare M → 67500000000 < M) ∧
      R.r11 % 4 = 1 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
      (∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k) ∧
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → R.r11 ≠ p * q) ∧
      (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧
        p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ∣ R.r11 ∧ p₂ ∣ R.r11) ∧
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v ∧
      ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
      masterUVDivisor ∣ u * v ∧
      D_master ∣ u * v * (u + v) * (u - v) ∧
      (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
        ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
      (∀ r s : ℤ,
        (R.toSquare.a00, R.toSquare.a22) ≠ (r ^ 4, s ^ 4) ∧
        (R.toSquare.a01, R.toSquare.a21) ≠ (r ^ 4, s ^ 4) ∧
        (R.toSquare.a02, R.toSquare.a20) ≠ (r ^ 4, s ^ 4) ∧
        (R.toSquare.a10, R.toSquare.a12) ≠ (r ^ 4, s ^ 4)) ∧
      (∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
        IsNonTwoTorsionPoint u ((R.r11 : ℤ) ^ 2) Y₁ ∧
        IsNonTwoTorsionPoint v ((R.r11 : ℤ) ^ 2) Y₂ ∧
        IsNonTwoTorsionPoint (u + v) ((R.r11 : ℤ) ^ 2) Y₃ ∧
        IsNonTwoTorsionPoint (u - v) ((R.r11 : ℤ) ^ 2) Y₄) := by
  obtain ⟨hppS, hoppS, R, g, u, v, hpos, hprim, hmag, hg, hcen,
      _hge65, hmod4_c, hmod4_p, hnot_ppR, htwo_primes, hv, hvu, hu2v,
      hluc, h24, _hprod3317760, hsteps, hoppR, Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4⟩ :=
    grand_magic_square_obstructions S hS
  have hcS : ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 150000 < c :=
    no_magic_square_center_root_le_150000 S hS
  have ha11S : 22500000000 < S.a11 := center_entry_gt_22500000000 S hS
  have hMS : ∀ M : ℤ, IsMagicSum S M → 67500000000 < M :=
    fun M hM => magic_sum_gt_67500000000 S M hS hM
  have hsemiS : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 :=
    fun p q hp hq => no_magic_square_semiprime_center p q hp hq S hS
  have hfam_pp : ∀ a m p k : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2 :=
    fun a m p k hm hp => no_magic_square_two_pow_inert_prime_power_center a m p k hm hp S hS
  have hfam_semi : ∀ a m p q : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → Nat.Prime q → S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2 :=
    fun a m p q hm hp hq => no_magic_square_two_pow_inert_semiprime_center a m p q hm hp hq S hS
  have hdvdS : D_master ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) :=
    master_step_prod_divisor_entries S hS
  have hcR : 150000 < R.r11 := no_primitive_magic_center_le_150000 R hpos hprim hmag
  have ha11R : 22500000000 < R.toSquare.a11 := center_entry_gt_22500000000 R.toSquare hmag
  have hMR : ∀ M : ℤ, IsMagicSum R.toSquare M → 67500000000 < M :=
    fun M hM => magic_sum_gt_67500000000 R.toSquare M hmag hM
  have hnot_semiR : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → R.r11 ≠ p * q := by
    intro p q hp hq hpq
    apply no_magic_square_semiprime_center p q hp hq R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2
    rw [hpq]
  have huvR : masterUVDivisor ∣ u * v :=
    master_uv_divisor R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  have hprodR : D_master ∣ u * v * (u + v) * (u - v) :=
    master_step_prod_divisor R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  exact ⟨hcS, ha11S, hMS, hppS, hsemiS, hfam_pp, hfam_semi, hdvdS, hoppS,
    R, g, u, v, hpos, hprim, hmag, hg, hcen,
    hcR, ha11R, hMR, hmod4_c, hmod4_p, hnot_ppR, hnot_semiR, htwo_primes,
    hv, hvu, hu2v, hluc, h24, huvR, hprodR, hsteps, hoppR,
    Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4⟩

/-! ## Specialized Primitive and Direct-Lucas Corollaries -/

/-- Specialized certified obstruction package on any primitive root grid `R : RootSquare3x3`,
upgrading `primitive_magic_square_obstructions` with `150,000 < R.r11`, semiprime exclusion
`R.r11 ≠ p * q`, `59,430,571,200 ∣ u * v`, and `D_master ∣ u * v * (u + v) * (u - v)`. -/
theorem ultimate_primitive_magic_square_obstructions (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    let C : ℤ := (R.r11 : ℤ) ^ 2
    let u : ℤ := R.toSquare.a22 - R.toSquare.a11
    let v : ℤ := R.toSquare.a20 - R.toSquare.a11
    150000 < R.r11 ∧
    22500000000 < R.toSquare.a11 ∧
    R.r11 % 4 = 1 ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
    (∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → R.r11 ≠ p * q) ∧
    (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ∣ R.r11 ∧ p₂ ∣ R.r11) ∧
    R.toSquare = lucasSquare C u v ∧
    ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
    masterUVDivisor ∣ u * v ∧
    D_master ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (∀ r s : ℤ,
      (R.toSquare.a00, R.toSquare.a22) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a01, R.toSquare.a21) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a02, R.toSquare.a20) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a10, R.toSquare.a12) ≠ (r ^ 4, s ^ 4)) ∧
    (∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u C Y₁ ∧
      IsNonTwoTorsionPoint v C Y₂ ∧
      IsNonTwoTorsionPoint (u + v) C Y₃ ∧
      IsNonTwoTorsionPoint (u - v) C Y₄) := by
  dsimp only
  obtain ⟨_h85, hmod4_c, hmod4_p, htwo, hluc, h24, _hprod3317760, hsteps, hopp,
      Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4⟩ :=
    primitive_magic_square_obstructions R hpos hprim hmag
  set C : ℤ := (R.r11 : ℤ) ^ 2
  set u : ℤ := R.toSquare.a22 - R.toSquare.a11
  set v : ℤ := R.toSquare.a20 - R.toSquare.a11
  have h150k : 150000 < R.r11 := no_primitive_magic_center_le_150000 R hpos hprim hmag
  have ha11 : 22500000000 < R.toSquare.a11 := center_entry_gt_22500000000 R.toSquare hmag
  have hnot_pp : ∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k := by
    intro p k hp hrek
    apply no_magic_square_prime_power_center p k hp R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2
    rw [hrek]
  have hnot_semi : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → R.r11 ≠ p * q := by
    intro p q hp hq hpq
    apply no_magic_square_semiprime_center p q hp hq R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2
    rw [hpq]
  have huv : masterUVDivisor ∣ u * v := master_uv_divisor R C u v hpos hprim hmag hluc
  have hprod : D_master ∣ u * v * (u + v) * (u - v) :=
    master_step_prod_divisor R C u v hpos hprim hmag hluc
  exact ⟨h150k, ha11, hmod4_c, hmod4_p, hnot_pp, hnot_semi, htwo, hluc, h24, huv, hprod,
    hsteps, hopp, Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4⟩

/-- Direct Lucas-form certified obstructions on any (not necessarily primitive) magic square of
squares `S = lucasSquare ((c : ℤ) ^ 2) u v`. -/
theorem ultimate_lucas_magic_square_obstructions (S : Square3x3) (c : ℕ) (u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hluc : S = lucasSquare ((c : ℤ) ^ 2) u v) :
    150000 < c ∧
    22500000000 < S.a11 ∧
    (∀ M : ℤ, IsMagicSum S M → 67500000000 < M) ∧
    (∀ a m p k : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → c ≠ 2 ^ a * m * p ^ k) ∧
    (∀ a m p q : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → Nat.Prime q → c ≠ 2 ^ a * m * p * q) ∧
    masterUVDivisor ∣ u * v ∧
    D_master ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (∀ r s : ℤ,
      (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
      (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
      (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
      (S.a10, S.a12) ≠ (r ^ 4, s ^ 4)) ∧
    (∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
      IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
      IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
      IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄) := by
  have ha11_eq : S.a11 = (c : ℤ) ^ 2 := by
    simpa [lucasSquare] using congrArg Square3x3.a11 hluc
  have hc : 150000 < c := no_magic_square_center_root_le_150000 S hS c ha11_eq
  have hc_pos : 0 < c := by omega
  have ha11 : 22500000000 < S.a11 := center_entry_gt_22500000000 S hS
  have hM : ∀ M : ℤ, IsMagicSum S M → 67500000000 < M :=
    fun M hM => magic_sum_gt_67500000000 S M hS hM
  have hfam_pp : ∀ a m p k : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → c ≠ 2 ^ a * m * p ^ k := by
    intro a m p k hm hp hceq
    apply no_magic_square_two_pow_inert_prime_power_center a m p k hm hp S hS
    rw [ha11_eq, hceq]
  have hfam_semi : ∀ a m p q : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → Nat.Prime q → c ≠ 2 ^ a * m * p * q := by
    intro a m p q hm hp hq hceq
    apply no_magic_square_two_pow_inert_semiprime_center a m p q hm hp hq S hS
    rw [ha11_eq, hceq]
  have huv : masterUVDivisor ∣ u * v := master_uv_divisor_of_magic S ((c : ℤ) ^ 2) u v hS hluc
  have hprod : D_master ∣ u * v * (u + v) * (u - v) :=
    master_step_prod_divisor_of_magic S ((c : ℤ) ^ 2) u v hS hluc
  have hsteps : ∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 :=
    fun d hd w =>
      ⟨no_step_is_square S ((c : ℤ) ^ 2) u v hS hluc d hd w,
       no_step_is_double_square S ((c : ℤ) ^ 2) u v hS hluc d hd w⟩
  have hopp : ∀ r s : ℤ,
      (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
      (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
      (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
      (S.a10, S.a12) ≠ (r ^ 4, s ^ 4) :=
    fun r s => no_opposite_fourth_powers S hS r s
  have hmag_luc : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v) := hluc ▸ hS
  obtain ⟨Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4, _⟩ :=
    magic_square_to_four_congruent_curves c hc_pos u v hmag_luc
  exact ⟨hc, ha11, hM, hfam_pp, hfam_semi, huv, hprod, hsteps, hopp,
    Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4⟩

end MagicSquared.Synthesis.UltimateObstructions150k

namespace MagicSquared.Synthesis
export UltimateObstructions150k (
  D_master
  D_master_eq
  no_magic_square_inert_mul_prime_power_center
  no_magic_square_two_pow_inert_prime_power_center
  ultimate_certified_magic_square_obstructions
  ultimate_primitive_magic_square_obstructions
  ultimate_lucas_magic_square_obstructions
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.UltimateObstructions150k (
  ultimate_certified_magic_square_obstructions
)
