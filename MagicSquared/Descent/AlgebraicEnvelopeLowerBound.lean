import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Descent.StepSumAndDifferenceBounds
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.FiveAdicValuations
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zero-Search Pure-Algebraic Octic Envelope Lower Bound (`5,125 ≤ c`, `5,000 < c`)

Combining the universal sum-of-squares octic step-product envelope
`(u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 = (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) ≥ 0`
(`108 * D ^ 2 < C ^ 8 = c ^ 16`) with `MasterStepDivisor` (`10,874,305,049,245,244,006,400 ∣ P`),
`FiveAdicValuations` (`¬ 5 ∣ c₀ ⇒ 625 ∣ P`), local dichotomy laws at `p ∈ {29, 37, 41, 53, 61}`,
`PrimeMod4` (`p ∣ c₀ ⇒ p % 4 = 1`), and `SemiprimeCenterImpossibility` (`c₀ ≠ p * q`), this module
proves — with **zero** `checkCenterCandidate` search loops and **zero** `native_decide`:

1. **Octic step-product envelope**: `108 * (u * v * (u + v) * (u - v)) ^ 2 < C ^ 8` and
   `108 * D ^ 2 < C ^ 8 = c ^ 16` for every nonzero divisor `D` of the four-step product.
2. **Exact 6-element survivor list below `7,585`** (`algebraic_primitive_center_lt_7585_mem`,
   `algebraic_center_root_lt_7585_mem`): any center root `c < 7,585` must lie in
   `[5125, 5185, 5365, 5945, 6625, 6845]`.
3. **Zero-search universal bounds**: `5125 ≤ c` (`5000 < c`, surpassing `Shard01` purely by
   algebra!), `26,265,625 ≤ S.a11`, and `78,796,875 ≤ M`.
-/

namespace MagicSquared.Descent.AlgebraicEnvelopeLowerBound

open MagicSquared.Descent.StepSumAndDifferenceBounds
open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Gaussian.SemiprimeCenterImpossibility

/-! ### Part 1: Universal Octic Sum-of-Squares Step-Product Envelope (`108 * D ^ 2 < C ^ 8 = c ^ 16`) -/

private theorem sq_lt_sq_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  linarith [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring,
    mul_pos (show 0 < b - a by linarith) (show 0 < b + a by linarith)]

private theorem sq_le_sq_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  linarith [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring,
    mul_nonneg (show 0 ≤ b - a by linarith) (show 0 ≤ b + a by linarith)]

private theorem pow_eight_lt_pow_eight_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 8 < b ^ 8 := by
  have h2 := sq_lt_sq_nonneg ha hab
  have h4 := sq_lt_sq_nonneg (sq_nonneg a) h2
  have h8 := sq_lt_sq_nonneg (sq_nonneg (a ^ 2)) h4
  linarith [show ((a ^ 2) ^ 2) ^ 2 = a ^ 8 by ring, show ((b ^ 2) ^ 2) ^ 2 = b ^ 8 by ring]

private theorem abs_sq_eq_int (x : ℤ) : |x| ^ 2 = x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]; ring

/-- Exact sum-of-squares polynomial identity behind the sharp `108` octic envelope. -/
theorem step_sum_pow_eight_sub_108_step_prod_sq (u v : ℤ) :
    (u + v) ^ 8 - 108 * (u * v * (u + v) * (u - v)) ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) := by
  ring

/-- For nonnegative `u, v : ℤ`, `108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8`. -/
theorem octic_step_prod_le_step_sum_pow_eight {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (u + v) ^ 8 := by
  have hid := step_sum_pow_eight_sub_108_step_prod_sq u v
  have huv : 0 ≤ 14 * (u * v) := mul_nonneg (by omega) (mul_nonneg hu hv)
  have hfac3 : 0 ≤ u ^ 2 + 14 * u * v + v ^ 2 := by
    linarith [sq_nonneg u, sq_nonneg v, show 14 * u * v = 14 * (u * v) by ring]
  have hprod : 0 ≤ (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * (u ^ 2 + 14 * u * v + v ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hfac3
  linarith

/-- Magnitude form for arbitrary `u, v : ℤ`: `108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (|u| + |v|) ^ 8`. -/
theorem octic_step_prod_le_abs_sum_pow_eight (u v : ℤ) :
    108 * (u * v * (u + v) * (u - v)) ^ 2 ≤ (|u| + |v|) ^ 8 := by
  have hle := octic_step_prod_le_step_sum_pow_eight (abs_nonneg u) (abs_nonneg v)
  have heq : (|u| * |v| * (|u| + |v|) * (|u| - |v|)) ^ 2 =
      (u * v * (u + v) * (u - v)) ^ 2 := by
    calc (|u| * |v| * (|u| + |v|) * (|u| - |v|)) ^ 2
        = |u| ^ 2 * |v| ^ 2 * (|u| ^ 2 - |v| ^ 2) ^ 2 := by ring
      _ = u ^ 2 * v ^ 2 * (u ^ 2 - v ^ 2) ^ 2 := by rw [abs_sq_eq_int, abs_sq_eq_int]
      _ = (u * v * (u + v) * (u - v)) ^ 2 := by ring
  linarith

/-- **Octic Step-Product Envelope (`108 * P ^ 2 < C ^ 8`)**: holds on every `lucasSquare C u v`
that is a magic square of distinct positive squares (normalized or unnormalized). -/
theorem octic_step_prod_lt_center_pow_eight (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    108 * (u * v * (u + v) * (u - v)) ^ 2 < C ^ 8 := by
  obtain ⟨habs_le, _, _, _⟩ := unnormalized_quadratic_step_bounds C u v h
  have h1 := octic_step_prod_le_abs_sum_pow_eight u v
  have h2 : (|u| + |v|) ^ 8 < C ^ 8 :=
    pow_eight_lt_pow_eight_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg v)) (by omega)
  linarith

/-- Divisor form of the octic envelope: whenever `D` divides `u * v * (u + v) * (u - v)` on
`IsMagicSquareOfSquares S` (`S = lucasSquare C u v`, `S.a11 = (c : ℤ) ^ 2`),
`108 * D ^ 2 < C ^ 8 = (c : ℤ) ^ 16`. -/
theorem octic_dvd_step_prod_lt_center_root_pow_sixteen
    (S : Square3x3) (C u v D : ℤ) (c : ℕ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (hc : S.a11 = (c : ℤ) ^ 2) (hD_dvd : D ∣ u * v * (u + v) * (u - v)) :
    108 * D ^ 2 < C ^ 8 ∧ C ^ 8 = (c : ℤ) ^ 16 ∧ 108 * D ^ 2 < (c : ℤ) ^ 16 := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hL ▸ hS
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hmagL.2.1
  have hP_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) huv0) hsub0
  rcases hD_dvd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := fun hk0 => hP_ne (by rw [hk, hk0, mul_zero])
  have hk2_ge : 1 ≤ k ^ 2 := by
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · have hsq := sq_le_sq_nonneg (by omega) (show (1 : ℤ) ≤ -k by omega)
      linarith [show (-k) ^ 2 = k ^ 2 by ring, show (1 : ℤ) ^ 2 = 1 by ring]
    · exact absurd rfl hk_ne
    · have hsq := sq_le_sq_nonneg (by omega) (show (1 : ℤ) ≤ k by omega)
      linarith [show (1 : ℤ) ^ 2 = 1 by ring]
  have hD_le_P2 : D ^ 2 ≤ (u * v * (u + v) * (u - v)) ^ 2 := by
    rw [hk]
    have hnn : 0 ≤ D ^ 2 * (k ^ 2 - 1) := mul_nonneg (sq_nonneg D) (by linarith)
    linarith [show (D * k) ^ 2 - D ^ 2 = D ^ 2 * (k ^ 2 - 1) by ring]
  have hoctic := octic_step_prod_lt_center_pow_eight C u v hmagL
  have hltC8 : 108 * D ^ 2 < C ^ 8 := by linarith
  have hC : C = (c : ℤ) ^ 2 := by
    have ha11 : S.a11 = C := by rw [hL]; rfl
    linarith
  have hpow : C ^ 8 = (c : ℤ) ^ 16 := by rw [hC]; ring
  exact ⟨hltC8, hpow, by linarith⟩

private theorem center_ge_of_octic_divisor {C u v D : ℤ} {c b : ℕ}
    (hmagL : IsMagicSquareOfSquares (lucasSquare C u v))
    (hc : C = (c : ℤ) ^ 2)
    (hD_dvd : D ∣ u * v * (u + v) * (u - v))
    (hbound : ((b - 1 : ℕ) : ℤ) ^ 16 ≤ 108 * D ^ 2) :
    b ≤ c := by
  rcases Nat.eq_zero_or_pos b with rfl | _
  · exact Nat.zero_le c
  · obtain ⟨_, _, hlt16⟩ := octic_dvd_step_prod_lt_center_root_pow_sixteen
      (lucasSquare C u v) C u v D c hmagL rfl hc hD_dvd
    by_contra hlt
    have hle_int : (c : ℤ) ≤ ((b - 1 : ℕ) : ℤ) := by exact_mod_cast (show c ≤ b - 1 by omega)
    have h2 := sq_le_sq_nonneg (Nat.cast_nonneg c) hle_int
    have h4 := sq_le_sq_nonneg (sq_nonneg _) h2
    have h8 := sq_le_sq_nonneg (sq_nonneg _) h4
    have h16 := sq_le_sq_nonneg (sq_nonneg _) h8
    linarith [show ((((c : ℤ) ^ 2) ^ 2) ^ 2) ^ 2 = (c : ℤ) ^ 16 by ring,
      show (((((b - 1 : ℕ) : ℤ) ^ 2) ^ 2) ^ 2) ^ 2 = ((b - 1 : ℕ) : ℤ) ^ 16 by ring]

/-! ### Part 2: Bezout Coprime Step-Divisor Upgrades (`5`-adic and `{29, 37, 41, 53, 61}`) -/

private theorem mul_dvd_of_bezout {m k n x y : ℤ} (hbez : x * m + y * k = 1)
    (hm : m ∣ n) (hk : k ∣ n) : (m * k) ∣ n := by
  rcases hm with ⟨a, ha⟩
  rcases hk with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  have h1 : x * m * n = x * m * (k * b) := congrArg (x * m * ·) hb
  have h2 : y * k * n = y * k * (m * a) := congrArg (y * k * ·) ha
  calc n = (x * m + y * k) * n := by rw [hbez]; ring
    _ = x * m * n + y * k * n := by ring
    _ = x * m * (k * b) + y * k * (m * a) := congrArg₂ (· + ·) h1 h2
    _ = m * k * (x * b + y * a) := by ring

private theorem not_int_dvd_sq_of_not_nat_dvd {p c : ℕ} (hp : Nat.Prime p) (hnc : ¬ (p ∣ c)) :
    ¬ ((p : ℤ) ∣ (c : ℤ) ^ 2) := by
  intro hd
  exact hnc (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hd)))

private theorem dvd_step_prod_29 {C u v : ℤ} (h : AllPositiveSquares (lucasSquare C u v))
    (hC : ¬ (29 : ℤ) ∣ C) : (29 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases (MagicSquared.Modular.Mod29.lucas_dvd_29_of_allPositiveSquares C u v h).resolve_left hC
    with hu | hv
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u + v)) (u - v)

private theorem dvd_step_prod_41 {C u v : ℤ} (h : AllPositiveSquares (lucasSquare C u v))
    (hC : ¬ (41 : ℤ) ∣ C) : (41 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases MagicSquared.Modular.Mod41.lucas_mod41_step_dvd_of_not_dvd_center C u v h hC
    with hu | hv | huv | hsub
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huv (u * v)) (u - v)
  · exact dvd_mul_of_dvd_right hsub (u * v * (u + v))

private theorem twentyfive_mul_master_dvd_of_not_five {R : RootSquare3x3} {C u v : ℤ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hluc : R.toSquare = lucasSquare C u v)
    (hn5 : ¬ (5 ∣ R.r11)) :
    (271857626231131100160000 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have e11 : (R.r11 : ℤ) ^ 2 = C := by
    simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a11 hluc
  have hC5 : ¬ ((5 : ℤ) ∣ C) := e11 ▸ not_int_dvd_sq_of_not_nat_dvd (by decide) hn5
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hmagL.2.1
  have hP_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) huv0) hsub0
  have hsum4 := (MagicSquared.Modular.FiveAdicValuations.five_adic_steps_of_not_five_dvd_center hmagL hC5).2
  have hvp4 : 4 ≤ MagicSquared.Ultrametric.vp 5 (u * v * (u + v) * (u - v)) := by
    rwa [MagicSquared.Modular.FiveAdicValuations.vp_five_step_prod hu0 hv0 huv0 hsub0]
  have h625 : (625 : ℤ) ∣ u * v * (u + v) * (u - v) := by
    have hp := (MagicSquared.Ultrametric.pow_dvd_iff_le_vp (by decide : Nat.Prime 5) hP_ne 4).mpr hvp4
    simpa using hp
  have hd_no5 : (434972201969809760256 : ℤ) ∣ u * v * (u + v) * (u - v) :=
    dvd_trans ⟨25, rfl⟩ (master_step_prod_divisor R C u v hpos hprim hmag hluc)
  simpa using mul_dvd_of_bezout (x := 271) (y := -188603946774109512047) (by rfl) hd_no5 h625

/-! ### Part 3: Inert/Even Factor Filter and Singleton / Pairwise Branch Eliminators -/

private def hasInertOrEvenFactor (k : ℕ) : Bool :=
  k % 2 == 0 || k % 3 == 0 || k % 7 == 0 || k % 11 == 0 ||
  k % 19 == 0 || k % 23 == 0 || k % 31 == 0 || k % 43 == 0 ||
  k % 47 == 0 || k % 139 == 0

private theorem hasInertOrEvenFactor_false_of_mul {R : RootSquare3x3}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {m k : ℕ} (hc : R.r11 = m * k) :
    hasInertOrEvenFactor k = false := by
  have hall := (primitive_center_primes_one_mod_four R hpos hprim hmag).1
  have no_p : ∀ r : ℕ, Nat.Prime r → r % 4 ≠ 1 → (k % r == 0) = false := fun r hr hm => by
    by_cases hmod : k % r = 0
    · exact False.elim (hm (hall r hr (hc ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) m)))
    · exact beq_false_of_ne hmod
  unfold hasInertOrEvenFactor
  rw [no_p 2 (by decide) (by decide), no_p 3 (by decide) (by decide),
    no_p 7 (by decide) (by decide), no_p 11 (by decide) (by decide),
    no_p 19 (by decide) (by decide), no_p 23 (by decide) (by decide),
    no_p 31 (by decide) (by decide), no_p 43 (by decide) (by decide),
    no_p 47 (by decide) (by decide), no_p 139 (by decide) (by decide)]
  rfl

private theorem pair_branch_lt_7585 {R : RootSquare3x3}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hcop : Nat.Coprime p q)
    (hp29 : 29 ≤ p) (hq37 : 37 ≤ q)
    (hdp : p ∣ R.r11) (hdq : q ∣ R.r11) (hlt : R.r11 < 7585) :
    R.r11 = 5 * p * q := by
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
  have hr11_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hmp
    · simp at hm; omega
    · exact hmp
  have hm_ne_1 : m ≠ 1 := by
    rintro rfl; rw [mul_one] at hm
    apply no_magic_square_semiprime_center p q hp hq R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2; rw [hm]
  have hr_prime : Nat.Prime m.minFac := Nat.minFac_prime hm_ne_1
  have hr_dvd : m.minFac ∣ R.r11 := hm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) (p * q)
  have hr_mod := (primitive_center_primes_one_mod_four R hpos hprim hmag).1 m.minFac hr_prime hr_dvd
  have hr_ge2 := hr_prime.two_le
  have hm_ge5 : 5 ≤ m := le_trans (by omega : 5 ≤ m.minFac) (Nat.minFac_le hm_pos)
  have hpq_ge : 1073 ≤ p * q := by nlinarith
  have hm_le7 : m ≤ 7 := by nlinarith
  have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hm
  interval_cases m
  · ring_nf at hm ⊢; exact hm
  · exfalso; revert hbad; decide
  · exfalso; revert hbad; decide

private theorem prod4_dvd {n a b c d x1 y1 x2 y2 x3 y3 : ℤ}
    (hb1 : x1 * a + y1 * b = 1) (hb2 : x2 * (a * b) + y2 * c = 1)
    (hb3 : x3 * (a * b * c) + y3 * d = 1)
    (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) (hd : d ∣ n) :
    (a * b * c * d) ∣ n :=
  mul_dvd_of_bezout hb3 (mul_dvd_of_bezout hb2 (mul_dvd_of_bezout hb1 ha hb) hc) hd

private theorem singleton_29_elim {R : RootSquare3x3} {C u v : ℤ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (hmagL : IsMagicSquareOfSquares (lucasSquare C u v))
    (hC_eq : C = (R.r11 : ℤ) ^ 2)
    (hDm : (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v))
    (h29 : 29 ∣ R.r11) (hn37 : ¬ 37 ∣ R.r11) (hn41 : ¬ 41 ∣ R.r11)
    (hQ : (4904461 : ℤ) ∣ u * v * (u + v) * (u - v)) (hlt : R.r11 < 7585) : False := by
  by_cases h5 : 5 ∣ R.r11
  · have hD : (53332605016126378664872550400 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := 182538) (y := -404728245382954080059) (by rfl) hDm hQ
    have hge : 5224 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ : 145 ∣ R.r11 := (by decide : Nat.Coprime 5 29).mul_dvd_of_dvd_of_dvd h5 h29
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hk37 : ¬ (37 ∣ k) := fun hd => hn37 (hk ▸ dvd_mul_of_dvd_right hd 145)
    have hk41 : ¬ (41 ∣ k) := fun hd => hn41 (hk ▸ dvd_mul_of_dvd_right hd 145)
    have hlo : 37 ≤ k := by linarith
    have hhi : k ≤ 52 := by linarith
    interval_cases k <;>
      first | (exact hk37 (by decide)) | (exact hk41 (by decide)) | (revert hbad; decide)
  · have hD25 := twentyfive_mul_master_dvd_of_not_five hpos hprim hmag hluc h5
    have hD : (1333315125403159466621813760000 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := -1562126) (y := 86589712148578997971141) (by rfl) hD25 hQ
    have hge : 7811 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    linarith
  
private theorem singleton_37_elim {R : RootSquare3x3} {C u v : ℤ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (hmagL : IsMagicSquareOfSquares (lucasSquare C u v))
    (hC_eq : C = (R.r11 : ℤ) ^ 2)
    (hDm : (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v))
    (hn29 : ¬ 29 ∣ R.r11) (h37 : 37 ∣ R.r11)
    (hQ : (3844037 : ℤ) ∣ u * v * (u + v) * (u - v)) (hlt : R.r11 < 7585) :
    R.r11 = 6845 := by
  by_cases h5 : 5 ∣ R.r11
  · have hD : (41801230958585540034629836800 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := -480227) (y := 1358502764381273071373) (by rfl) hDm hQ
    have hge : 5067 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ : 185 ∣ R.r11 := (by decide : Nat.Coprime 5 37).mul_dvd_of_dvd_of_dvd h5 h37
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hk29 : ¬ (29 ∣ k) := fun hd => hn29 (hk ▸ dvd_mul_of_dvd_right hd 185)
    have hlo : 28 ≤ k := by linarith
    have hhi : k ≤ 40 := by linarith
    interval_cases k <;>
      first | (linarith) | (exfalso; exact hk29 (by decide)) | (exfalso; revert hbad; decide)
  · have hD25 := twentyfive_mul_master_dvd_of_not_five hpos hprim hmag hluc h5
    have hD : (1045030773964638500865745920000 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := -634255) (y := 44855722961362249096973) (by rfl) hD25 hQ
    have hge : 7577 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ := h37
    rcases le_or_gt k 204 with hle | hgt <;> linarith

private theorem singleton_41_elim {R : RootSquare3x3} {C u v : ℤ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (hmagL : IsMagicSquareOfSquares (lucasSquare C u v))
    (hC_eq : C = (R.r11 : ℤ) ^ 2)
    (hDm : (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v))
    (hn29 : ¬ 29 ∣ R.r11) (h41 : 41 ∣ R.r11)
    (hQ : (3469009 : ℤ) ∣ u * v * (u + v) * (u - v)) (hlt : R.r11 < 7585) :
    R.r11 = 5125 := by
  by_cases h5 : 5 ∣ R.r11
  · have hD : (37723062084577194665397657600 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := 1019885) (y := -3197034255359235356111) (by rfl) hDm hQ
    have hge : 5003 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ : 205 ∣ R.r11 := (by decide : Nat.Coprime 5 41).mul_dvd_of_dvd_of_dvd h5 h41
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hk29 : ¬ (29 ∣ k) := fun hd => hn29 (hk ▸ dvd_mul_of_dvd_right hd 205)
    have hlo : 25 ≤ k := by linarith
    have hhi : k ≤ 36 := by linarith
    interval_cases k <;>
      first | (linarith) | (exfalso; exact hk29 (by decide)) | (exfalso; revert hbad; decide)
  · have hD25 := twentyfive_mul_master_dvd_of_not_five hpos hprim hmag hluc h5
    have hD : (943076552114429866634941440000 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := 1428399) (y := -111940084747811675420111) (by rfl) hD25 hQ
    have hge : 7481 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ := h41
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hlo : 183 ≤ k := by linarith
    have hhi : k ≤ 184 := by linarith
    exfalso; interval_cases k <;> (revert hbad; decide)

private theorem singleton_53_elim {R : RootSquare3x3} {C u v : ℤ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (hmagL : IsMagicSquareOfSquares (lucasSquare C u v))
    (hC_eq : C = (R.r11 : ℤ) ^ 2)
    (hDm : (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v))
    (h53 : 53 ∣ R.r11)
    (hQ : (2683573 : ℤ) ∣ u * v * (u + v) * (u - v)) (hlt : R.r11 < 7585) :
    R.r11 = 6625 := by
  by_cases h5 : 5 ∣ R.r11
  · have hD : (29181991423918207193986867200 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := -1205517) (y := 4884964783909727374237) (by rfl) hDm hQ
    have hge : 4845 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ : 265 ∣ R.r11 := (by decide : Nat.Coprime 5 53).mul_dvd_of_dvd_of_dvd h5 h53
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hlo : 19 ≤ k := by linarith
    have hhi : k ≤ 28 := by linarith
    interval_cases k <;>
      first | (linarith) | (exfalso; revert hbad; decide)
  · have hD25 := twentyfive_mul_master_dvd_of_not_five hpos hprim hmag hluc h5
    have hD : (729549785597955179849671680000 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := 381151) (y := -38612255413071248651363) (by rfl) hD25 hQ
    have hge : 7244 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ := h53
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hk137 : k ≠ 137 := by
      rintro rfl
      apply no_magic_square_semiprime_center 53 137 (by decide) (by decide) R.toSquare hmag
      change (R.r11 : ℤ) ^ 2 = ((53 * 137 : ℕ) : ℤ) ^ 2; rw [hk]
    have hlo : 137 ≤ k := by linarith
    have hhi : k ≤ 143 := by linarith
    exfalso
    interval_cases k <;> first | (exact hk137 rfl) | (revert hbad; decide)

private theorem singleton_61_elim {R : RootSquare3x3} {C u v : ℤ}
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) (hmagL : IsMagicSquareOfSquares (lucasSquare C u v))
    (hC_eq : C = (R.r11 : ℤ) ^ 2)
    (hDm : (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v))
    (h61 : 61 ∣ R.r11)
    (hQ : (2331629 : ℤ) ∣ u * v * (u + v) * (u - v)) (hlt : R.r11 < 7585) :
    R.r11 = 5185 := by
  by_cases h5 : 5 ∣ R.r11
  · have hD : (25354845007666639037398425600 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := 906147) (y := -4226109255571289480731) (by rfl) hDm hQ
    have hge : 4760 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ : 305 ∣ R.r11 := (by decide : Nat.Coprime 5 61).mul_dvd_of_dvd_of_dvd h5 h61
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hlo : 16 ≤ k := by linarith
    have hhi : k ≤ 24 := by linarith
    interval_cases k <;>
      first | (linarith) | (exfalso; revert hbad; decide)
  · have hD25 := twentyfive_mul_master_dvd_of_not_five hpos hprim hmag hluc h5
    have hD : (633871125191665975934960640000 : ℤ) ∣ u * v * (u + v) * (u - v) :=
      mul_dvd_of_bezout (x := 689102) (y := -80346244600287997525531) (by rfl) hD25 hQ
    have hge : 7118 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
    obtain ⟨k, hk⟩ := h61
    have hbad := hasInertOrEvenFactor_false_of_mul hpos hprim hmag hk
    have hlo : 117 ≤ k := by linarith
    have hhi : k ≤ 124 := by linarith
    exfalso; interval_cases k <;> (revert hbad; decide)

/-! ### Part 4: Exact Pure-Algebraic Survivor Classification and Universal Lower Bounds -/

/-- **Exact Pure-Algebraic Survivor Classification Below `7,585`.**
For any primitive `3 × 3` magic square of distinct positive squares `R`, if `R.r11 < 7585`,
then `R.r11` must belong to `[5125, 5185, 5365, 5945, 6625, 6845]`. -/
theorem algebraic_primitive_center_lt_7585_mem (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hlt : R.r11 < 7585) :
    R.r11 ∈ ([5125, 5185, 5365, 5945, 6625, 6845] : List ℕ) := by
  rcases hmag.1 with ⟨M, hM⟩
  have hluc := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  let C := R.toSquare.a11
  let u := R.toSquare.a22 - R.toSquare.a11
  let v := R.toSquare.a20 - R.toSquare.a11
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hall : AllPositiveSquares (lucasSquare C u v) := hmagL.2.2
  have hC_eq : C = (R.r11 : ℤ) ^ 2 := rfl
  have hDm := master_step_prod_divisor R C u v hpos hprim hmag hluc
  have s29 : ¬ 29 ∣ R.r11 → (29 : ℤ) ∣ u * v * (u + v) * (u - v) := fun hn =>
    dvd_step_prod_29 hall (hC_eq ▸ not_int_dvd_sq_of_not_nat_dvd (by decide) hn)
  have s37 : ¬ 37 ∣ R.r11 → (37 : ℤ) ∣ u * v * (u + v) * (u - v) := fun hn =>
    MagicSquared.Modular.Mod37.lucas_dvd_37_step_prod_of_not_dvd_center C u v hall
      (hC_eq ▸ not_int_dvd_sq_of_not_nat_dvd (by decide) hn)
  have s41 : ¬ 41 ∣ R.r11 → (41 : ℤ) ∣ u * v * (u + v) * (u - v) := fun hn =>
    dvd_step_prod_41 hall (hC_eq ▸ not_int_dvd_sq_of_not_nat_dvd (by decide) hn)
  have s53 : ¬ 53 ∣ R.r11 → (53 : ℤ) ∣ u * v * (u + v) * (u - v) := fun hn =>
    MagicSquared.Modular.Mod53.lucas_dvd_53_step_prod_of_not_dvd_center C u v hall
      (hC_eq ▸ not_int_dvd_sq_of_not_nat_dvd (by decide) hn)
  have s61 : ¬ 61 ∣ R.r11 → (61 : ℤ) ∣ u * v * (u + v) * (u - v) := fun hn =>
    MagicSquared.Modular.Mod61.lucas_dvd_61_step_prod_of_not_dvd_center C u v hall
      (hC_eq ▸ not_int_dvd_sq_of_not_nat_dvd (by decide) hn)
  by_cases h29 : 29 ∣ R.r11
  · by_cases h37 : 37 ∣ R.r11
    · simp [pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h29 h37 hlt]
    · by_cases h41 : 41 ∣ R.r11
      · simp [pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h29 h41 hlt]
      · by_cases h53 : 53 ∣ R.r11
        · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h29 h53 hlt
          omega
        · by_cases h61 : 61 ∣ R.r11
          · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h29 h61 hlt
            omega
          · exact False.elim (singleton_29_elim hpos hprim hmag hluc hmagL hC_eq hDm h29 h37 h41
              (prod4_dvd (x1 := 10) (y1 := -9) (x2 := -8) (y2 := 229) (x3 := -20) (y3 := 26361)
                (by rfl) (by rfl) (by rfl) (s37 h37) (s41 h41) (s53 h53) (s61 h61)) hlt)
  · by_cases h37 : 37 ∣ R.r11
    · by_cases h41 : 41 ∣ R.r11
      · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h37 h41 hlt
        omega
      · by_cases h53 : 53 ∣ R.r11
        · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h37 h53 hlt
          omega
        · by_cases h61 : 61 ∣ R.r11
          · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h37 h61 hlt
            omega
          · simp [singleton_37_elim hpos hprim hmag hluc hmagL hC_eq hDm h29 h37
              (prod4_dvd (x1 := 17) (y1 := -12) (x2 := -23) (y2 := 516) (x3 := -15) (y3 := 15496)
                (by rfl) (by rfl) (by rfl) (s29 h29) (s41 h41) (s53 h53) (s61 h61)) hlt]
    · by_cases h41 : 41 ∣ R.r11
      · by_cases h53 : 53 ∣ R.r11
        · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h41 h53 hlt
          omega
        · by_cases h61 : 61 ∣ R.r11
          · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h41 h61 hlt
            omega
          · simp [singleton_41_elim hpos hprim hmag hluc hmagL hC_eq hDm h29 h41
              (prod4_dvd (x1 := -14) (y1 := 11) (x2 := -4) (y2 := 81) (x3 := 18) (y3 := -16781)
                (by rfl) (by rfl) (by rfl) (s29 h29) (s37 h37) (s53 h53) (s61 h61)) hlt]
      · by_cases h53 : 53 ∣ R.r11
        · by_cases h61 : 61 ∣ R.r11
          · have := pair_branch_lt_7585 hpos hprim hmag (by decide) (by decide) (by decide) (by decide) (by decide) h53 h61 hlt
            omega
          · simp [singleton_53_elim hpos hprim hmag hluc hmagL hC_eq hDm h53
              (prod4_dvd (x1 := -14) (y1 := 11) (x2 := 6) (y2 := -157) (x3 := -5) (y3 := 3606)
                (by rfl) (by rfl) (by rfl) (s29 h29) (s37 h37) (s41 h41) (s61 h61)) hlt]
        · by_cases h61 : 61 ∣ R.r11
          · simp [singleton_61_elim hpos hprim hmag hluc hmagL hC_eq hDm h61
              (prod4_dvd (x1 := -14) (y1 := 11) (x2 := 6) (y2 := -157) (x3 := 18) (y3 := -14941)
                (by rfl) (by rfl) (by rfl) (s29 h29) (s37 h37) (s41 h41) (s53 h53)) hlt]
          · have hQ4 := prod4_dvd (x1 := -14) (y1 := 11) (x2 := 6) (y2 := -157) (x3 := 18) (y3 := -14941)
              (by rfl) (by rfl) (by rfl) (s29 h29) (s37 h37) (s41 h41) (s53 h53)
            have hQ5 := mul_dvd_of_bezout (x := -7) (y := 267564) (by rfl) hQ4 (s61 h61)
            have hD : (1546645545467664981281303961600 : ℤ) ∣ u * v * (u + v) * (u - v) :=
              mul_dvd_of_bezout (x := 14895921) (y := -1138884254935127106871) (by rfl) hDm hQ5
            have hge : 7958 ≤ R.r11 := center_ge_of_octic_divisor hmagL hC_eq hD (by norm_num)
            linarith

/-- **Zero-Search Primitive Center Lower Bound (`5,125 ≤ R.r11`).** -/
theorem algebraic_primitive_center_ge_5125 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    5125 ≤ R.r11 := by
  rcases lt_or_ge R.r11 7585 with hlt | hge
  · have hmem := algebraic_primitive_center_lt_7585_mem R hpos hprim hmag hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h <;> omega
  · omega

private theorem eq_mul_of_scale_center {g r c : ℕ}
    (h : (g : ℤ) ^ 2 * (r : ℤ) ^ 2 = (c : ℤ) ^ 2) : c = g * r := by
  have hsq : ((g * r : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by push_cast; linarith
  have hnat : (g * r) ^ 2 = c ^ 2 := by exact_mod_cast hsq
  rcases lt_trichotomy (g * r) c with hlt | heq | hgt
  · exact absurd hnat (Nat.pow_lt_pow_left hlt (by decide)).ne
  · exact heq.symm
  · exact absurd hnat (Nat.pow_lt_pow_left hgt (by decide)).ne'

/-- **Exact Survivor Classification Below `7,585` for Arbitrary Magic Squares of Squares.** -/
theorem algebraic_center_root_lt_7585_mem (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) (hlt : c < 7585) :
    c ∈ ([5125, 5185, 5365, 5945, 6625, 6845] : List ℕ) := by
  obtain ⟨R, hpos, hprim, hmag, g, hg_pos, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hc_eq : c = g * R.r11 := eq_mul_of_scale_center
    (by calc (g : ℤ) ^ 2 * (R.r11 : ℤ) ^ 2 = (g : ℤ) ^ 2 * R.toSquare.a11 := rfl
      _ = S.a11 := hscale
      _ = (c : ℤ) ^ 2 := hc)
  have hr_ge : 5125 ≤ R.r11 := algebraic_primitive_center_ge_5125 R hpos hprim hmag
  have hg1 : g = 1 := by nlinarith
  rw [hg1, one_mul] at hc_eq
  rw [hc_eq] at hlt ⊢
  exact algebraic_primitive_center_lt_7585_mem R hpos hprim hmag hlt

/-- **Zero-Search Universal Center Root Lower Bound (`5,125 ≤ c`).** -/
theorem algebraic_center_root_ge_5125 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) :
    5125 ≤ c := by
  rcases lt_or_ge c 7585 with hlt | hge
  · have hmem := algebraic_center_root_lt_7585_mem S hS c hc hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h <;> omega
  · omega

/-- **Zero-Search Replacement of `Shard01` (`5,000 < c`).** -/
theorem algebraic_center_root_gt_5000 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) :
    5000 < c := by
  have hge := algebraic_center_root_ge_5125 S hS c hc
  omega

/-- **Zero-Search Universal Center Entry Lower Bound (`26,265,625 ≤ S.a11`).** -/
theorem algebraic_center_entry_ge_26265625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    26265625 ≤ S.a11 := by
  have ha11_sq : IsPosSquare S.a11 := hS.2.2 S.a11 (by simp [Square3x3.toList])
  rcases (isPosSquare_iff_exists_pos_root S.a11).mp ha11_sq with ⟨r, hr_pos, hr_eq⟩
  have hc_eq : S.a11 = (r.natAbs : ℤ) ^ 2 := by
    rw [hr_eq, Int.natAbs_of_nonneg (le_of_lt hr_pos)]
  have hge : 5125 ≤ r.natAbs := algebraic_center_root_ge_5125 S hS r.natAbs hc_eq
  have hge_int : (5125 : ℤ) ≤ (r.natAbs : ℤ) := by exact_mod_cast hge
  have hsq := sq_le_sq_nonneg (by omega) hge_int
  linarith [show (5125 : ℤ) ^ 2 = 26265625 by ring]

/-- **Zero-Search Universal Magic Sum Lower Bound (`78,796,875 ≤ M`).** -/
theorem algebraic_magic_sum_ge_78796875 (S : Square3x3) (M : ℤ)
    (hS : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) :
    78796875 ≤ M := by
  have hM3 : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  have ha11 := algebraic_center_entry_ge_26265625 S hS
  linarith

end MagicSquared.Descent.AlgebraicEnvelopeLowerBound
