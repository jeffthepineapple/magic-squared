import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.EntryBounds
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Mod25
import MagicSquared.Modular.FiveAdicValuations
import MagicSquared.Modular.Mod17
import MagicSquared.Modular.Mod29
import MagicSquared.Modular.Mod37
import MagicSquared.Modular.Mod41
import MagicSquared.Modular.Mod53
import MagicSquared.Modular.Mod61
import MagicSquared.Modular.Mod67
import MagicSquared.Modular.MasterStepDivisor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Center-Dependent Master Step-Product Divisor Lemma (`P017`)

For any `3 × 3` magic square of 9 distinct positive squares `lucasSquare ((c : ℤ) ^ 2) u v` with
center `C = c ^ 2` and four-step product `P = u * v * (u + v) * (u - v)`, local obstructions
across all 18 obstructed primes `p ≤ 83` (`{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
47, 53, 61, 67}`) split into three exact arithmetic regimes:

1. **Unconditional Master Divisor `masterD2 = 10,874,305,049,245,244,006,400`**
   (`MasterStepDivisor` + `Mod67`):
   `2 ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67 ∣ P`
   (with constructive `ZMod (67 ^ 2)` witness `(C, u, v) = (1, 3, 67)` proving `v_67(masterD3) = 1`
   is sharp).
2. **Center-Coprime Split-Prime & 5-Adic Multiplier `centerSplitModulus = 3,555,734,225`**
   (`= 25 * 29 * 37 * 41 * 53 * 61`, and `centerModulusWith67 = 67 * centerSplitModulus = 238,234,193,075`):
   Setting `masterD3 = centerSplitModulus * masterD2 = 38,666,138,636,691,624,532,032,599,040,000`
   (`≈ 3.8666 × 10 ^ 31`), the 3-tier 5-adic law `(625 / gcd(25, c)) ∣ P.natAbs` (including the
   intermediate jump `5 ∥ c → 125 ∣ P`) and split-prime laws `(p / gcd(p, c)) ∣ P.natAbs` assemble
   multiplicatively with zero case explosion into
   `masterD3 / Nat.gcd centerSplitModulus c ∣ P.natAbs`
   (and `masterD3 / Nat.gcd centerModulusWith67 c ∣ P.natAbs`, with
   `Nat.gcd centerModulusWith67 R.r11 = Nat.gcd centerSplitModulus R.r11` on primitives).
3. **Ramified `13 × 17 = 221` Square-Center Gain (`Nat.gcd 221 c`)**:
   Whenever `p ∈ {13, 17}` divides `c`, `p ^ 2 ∣ c ^ 2` bumps `p ∣ P` to `p ^ 2 ∣ P`, yielding the
   two-sided master law
   `(masterD3 / Nat.gcd centerSplitModulus c) * Nat.gcd 221 c ∣ P.natAbs`,
   the `5×`-upgraded center-times-step-product law
   `masterD3 * Nat.gcd 221 c ∣ c * P.natAbs`,
   and the zero-search pure-SOS universal lower bound `4,200 < c` (`4,201 ≤ c`, `17,648,401 ≤ S.a11`,
   `52,945,203 ≤ M`).
-/

namespace MagicSquared.Modular.CenterDependentMasterDivisor

open MagicSquared.Ultrametric
open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Modular.FiveAdicValuations

/-! ## Part 1: Master Divisor Constants, Factorizations, and `67²` Sharpness -/

/-- Unconditional 13-prime master divisor `D₂ = 10,874,305,049,245,244,006,400`
(`2^13 * 3^5 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67`). -/
def masterD2 : ℕ := 10874305049245244006400

/-- Pre-`67` unconditional factor `masterD2 / 67 = 162,303,060,436,496,179,200`. -/
def masterPre67 : ℕ := 162303060436496179200

/-- Fixed prime-power core `masterD2 / (25 * 13 * 17) = 1,968,200,008,913,166,336`
(`2^13 * 3^5 * 7^2 * 11 * 19 * 23 * 31 * 43 * 47 * 67`). -/
def masterFixedCore : ℕ := 1968200008913166336

/-- Center-dependent modulus over `{5², 29, 37, 41, 53, 61}`:
`25 * 29 * 37 * 41 * 53 * 61 = 3,555,734,225`. -/
def centerSplitModulus : ℕ := 3555734225

/-- Extended center modulus including `67`:
`25 * 29 * 37 * 41 * 53 * 61 * 67 = 67 * centerSplitModulus = 238,234,193,075`. -/
def centerModulusWith67 : ℕ := 238234193075

/-- Ramified square-center gain modulus `13 * 17 = 221`. -/
def ramifiedGainModulus : ℕ := 221

/-- Full 18-prime master step-product numerator
`D₃ = centerSplitModulus * masterD2 = centerModulusWith67 * masterPre67`
`= 38,666,138,636,691,624,532,032,599,040,000`. -/
def masterD3 : ℕ := 38666138636691624532032599040000

theorem masterD3_eq_split_mul_d2 : centerSplitModulus * masterD2 = masterD3 := rfl

theorem masterD3_eq_with67_mul_pre67 : centerModulusWith67 * masterPre67 = masterD3 := rfl

theorem masterD3_prime_power_factorization :
    2 ^ 13 * 3 ^ 5 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 *
      29 * 31 * 37 * 41 * 43 * 47 * 53 * 61 * 67 = masterD3 := rfl

/-- Constructive `ZMod (67 ^ 2)` (`ZMod 4489`) sharpness witness `(C, u, v) = (1, 3, 67)`:
all 9 entries of `lucasSquare 1 3 67` are unit squares in `ZMod 4489`, while
`u * v * (u + v) * (u - v) ≡ 1809 = 27 * 67 ≢ 0 (mod 4489)`. Thus `67 ^ 2` is **not** a local
divisor of `P` even at `C = 1`, proving `v_67(masterD3) = 1` is sharp. -/
theorem mod67_sq_exponent_one_sharp :
    (∃ r00 r01 r02 r10 r11 r12 r20 r21 r22 : ZMod 4489,
      r00 ^ 2 = (1 - 3 : ZMod 4489) ∧
      r01 ^ 2 = (1 + 3 + 67 : ZMod 4489) ∧
      r02 ^ 2 = (1 - 67 : ZMod 4489) ∧
      r10 ^ 2 = (1 + 3 - 67 : ZMod 4489) ∧
      r11 ^ 2 = (1 : ZMod 4489) ∧
      r12 ^ 2 = (1 - 3 + 67 : ZMod 4489) ∧
      r20 ^ 2 = (1 + 67 : ZMod 4489) ∧
      r21 ^ 2 = (1 - 3 - 67 : ZMod 4489) ∧
      r22 ^ 2 = (1 + 3 : ZMod 4489)) ∧
    ((3 : ZMod 4489) * 67 * (3 + 67) * (3 - 67)) ≠ 0 := by
  refine ⟨⟨2030, 1141, 2212, 1137, 1, 1695, 2210, 2124, 2, ?_⟩, by decide⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-! ## Part 2: Multiplicative Coprime GCD & Exact Division Algebra -/

private theorem coprime_mul_left {a b k : ℕ}
    (ha : Nat.Coprime a k) (hb : Nat.Coprime b k) : Nat.Coprime (a * b) k := by
  rw [Nat.Coprime, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hpg
  have hpab : p ∣ a * b := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpk : p ∣ k := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · exact hp.not_dvd_one (ha ▸ Nat.dvd_gcd hpa hpk)
  · exact hp.not_dvd_one (hb ▸ Nat.dvd_gcd hpb hpk)

private theorem coprime_mul_right {k a b : ℕ}
    (ha : Nat.Coprime k a) (hb : Nat.Coprime k b) : Nat.Coprime k (a * b) := by
  rw [Nat.coprime_comm]
  exact coprime_mul_left ha.symm hb.symm

/-- Multiplicativity of `Nat.gcd · c` across coprime left factors. -/
theorem gcd_mul_left_of_coprime {a b c : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) c = Nat.gcd a c * Nat.gcd b c := by
  apply Nat.dvd_antisymm
  · set g := Nat.gcd (a * b) c
    have hgab : g ∣ a * b := Nat.gcd_dvd_left (a * b) c
    have hgc : g ∣ c := Nat.gcd_dvd_right (a * b) c
    have hg_prod : g ∣ Nat.gcd g a * Nat.gcd g b :=
      Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hgab
    have hga : Nat.gcd g a ∣ Nat.gcd a c :=
      Nat.dvd_gcd (Nat.gcd_dvd_right g a) (dvd_trans (Nat.gcd_dvd_left g a) hgc)
    have hgb : Nat.gcd g b ∣ Nat.gcd b c :=
      Nat.dvd_gcd (Nat.gcd_dvd_right g b) (dvd_trans (Nat.gcd_dvd_left g b) hgc)
    exact dvd_trans hg_prod (Nat.mul_dvd_mul hga hgb)
  · have hcop' : Nat.Coprime (Nat.gcd a c) (Nat.gcd b c) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left a c)).coprime_dvd_right (Nat.gcd_dvd_left b c)
    exact hcop'.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a c) b) (Nat.gcd_dvd_right a c))
      (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b c) a) (Nat.gcd_dvd_right b c))

private theorem div_mul_div_of_dvd {a b g1 g2 : ℕ}
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hd1 : g1 ∣ a) (hd2 : g2 ∣ b) :
    (a / g1) * (b / g2) = (a * b) / (g1 * g2) := by
  rcases hd1 with ⟨q1, rfl⟩
  rcases hd2 with ⟨q2, rfl⟩
  rw [Nat.mul_div_right q1 hg1, Nat.mul_div_right q2 hg2,
    show g1 * q1 * (g2 * q2) = (g1 * g2) * (q1 * q2) by ring,
    Nat.mul_div_right (q1 * q2) (Nat.mul_pos hg1 hg2)]

private theorem div_dvd_div_of_dvd {N g1 g2 : ℕ}
    (hg2 : 0 < g2) (h12 : g1 ∣ g2) (h2N : g2 ∣ N) :
    N / g2 ∣ N / g1 := by
  have hg1 : 0 < g1 := by
    rcases Nat.eq_zero_or_pos g1 with rfl | hp
    · exfalso; rcases h12 with ⟨k, hk⟩; simp at hk; omega
    · exact hp
  rcases h12 with ⟨k, rfl⟩
  rcases h2N with ⟨m, rfl⟩
  rw [Nat.mul_div_right m hg2, mul_assoc, Nat.mul_div_right (k * m) hg1]
  exact ⟨k, by ring⟩

private theorem gcd_pos_of_pos_left {a c : ℕ} (ha : 0 < a) : 0 < Nat.gcd a c :=
  Nat.pos_of_ne_zero fun h0 => by
    have := Nat.gcd_eq_zero_iff.mp h0
    omega

/-! ## Part 3: Local 3-Tier 5-Adic, Split-Prime, and Ramified `13 × 17` Step Laws -/

private theorem zmod5_sq_eq_zero : ∀ r : ZMod 5, r ^ 2 = 0 → r = 0 := by decide
private theorem zmod13_sq_eq_zero : ∀ r : ZMod 13, r ^ 2 = 0 → r = 0 := by decide
private theorem zmod17_sq_eq_zero : ∀ r : ZMod 17, r ^ 2 = 0 → r = 0 := by decide
private theorem zmod29_sq_eq_zero : ∀ r : ZMod 29, r ^ 2 = 0 → r = 0 := by decide
private theorem zmod37_sq_eq_zero : ∀ r : ZMod 37, r ^ 2 = 0 → r = 0 := by decide
private theorem zmod41_sq_eq_zero : ∀ r : ZMod 41, r ^ 2 = 0 → r = 0 := by decide
private theorem zmod53_sq_eq_zero : ∀ r : ZMod 53, r ^ 2 = 0 → r = 0 := by decide
private theorem zmod61_sq_eq_zero : ∀ r : ZMod 61, r ^ 2 = 0 → r = 0 := by decide

private theorem zmod5_three_ap_step_zero :
    ∀ c₁ s₁ s₂ w : ZMod 5, s₁ ^ 2 = c₁ ^ 2 - w → s₂ ^ 2 = c₁ ^ 2 + w → c₁ = 0 ∨ w = 0 := by
  decide

private theorem zmod13_mul_eq_zero :
    ∀ a b : ZMod 13, a * b = 0 → a = 0 ∨ b = 0 := by
  decide

private theorem zmod13_four_prod_zero (a b x y : ZMod 13)
    (h : a * b * x * y = 0) : a = 0 ∨ b = 0 ∨ x = 0 ∨ y = 0 := by
  rcases zmod13_mul_eq_zero _ _ h with habx | hy
  · rcases zmod13_mul_eq_zero _ _ habx with hab | hx
    · rcases zmod13_mul_eq_zero _ _ hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hx))
  · exact Or.inr (Or.inr (Or.inr hy))

private theorem not_int_dvd_sq_of_not_dvd {p c : ℕ}
    (hsq0 : ∀ r : ZMod p, r ^ 2 = 0 → r = 0) (hnot : ¬ p ∣ c) :
    ¬ ((p : ℤ) ∣ (c : ℤ) ^ 2) := by
  intro hdvd
  have hz : (((c : ℤ) ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hc0 : (c : ZMod p) = 0 := hsq0 (c : ZMod p) (by simpa using hz)
  exact hnot ((ZMod.natCast_zmod_eq_zero_iff_dvd c p).mp hc0)

/-- When `c = 5 * c₁` (`¬ 5 ∣ c₁`) and a step `d` satisfies `25 ∣ d` with both `c² - d` and
`c² + d` positive squares, dividing by `25` yields a 3-AP of squares `(s₁², c₁², s₂²)` with
nonzero center mod `5`, forcing `5 ∣ (d / 25)` and hence `125 = 5 ^ 3 ∣ d`. -/
private theorem hundred_twenty_five_dvd_step_of_five_exact_center {c₁ : ℕ} {d : ℤ}
    (hc₁ : ¬ 5 ∣ c₁) (hd25 : (25 : ℤ) ∣ d)
    (hsub : IsPosSquare (((5 * c₁ : ℕ) : ℤ) ^ 2 - d))
    (hadd : IsPosSquare (((5 * c₁ : ℕ) : ℤ) ^ 2 + d)) :
    (125 : ℤ) ∣ d := by
  rcases hd25 with ⟨w, rfl⟩
  rcases hsub.2 with ⟨r₁, hr₁⟩
  rcases hadd.2 with ⟨r₂, hr₂⟩
  have hr₁_5 : (5 : ℤ) ∣ r₁ := by
    have hdvd : (5 : ℤ) ∣ r₁ ^ 2 := ⟨5 * (c₁ : ℤ) ^ 2 - 5 * w, by push_cast at hr₁; linarith⟩
    have hz : (r₁ : ZMod 5) = 0 :=
      zmod5_sq_eq_zero _ (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hdvd)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r₁ 5).mp hz
  have hr₂_5 : (5 : ℤ) ∣ r₂ := by
    have hdvd : (5 : ℤ) ∣ r₂ ^ 2 := ⟨5 * (c₁ : ℤ) ^ 2 + 5 * w, by push_cast at hr₂; linarith⟩
    have hz : (r₂ : ZMod 5) = 0 :=
      zmod5_sq_eq_zero _ (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hdvd)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r₂ 5).mp hz
  rcases hr₁_5 with ⟨s₁, rfl⟩
  rcases hr₂_5 with ⟨s₂, rfl⟩
  have heq₁ : s₁ ^ 2 = (c₁ : ℤ) ^ 2 - w := by push_cast at hr₁; nlinarith
  have heq₂ : s₂ ^ 2 = (c₁ : ℤ) ^ 2 + w := by push_cast at hr₂; nlinarith
  have hmod₁ : (s₁ : ZMod 5) ^ 2 = (c₁ : ZMod 5) ^ 2 - (w : ZMod 5) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod 5)) heq₁
  have hmod₂ : (s₂ : ZMod 5) ^ 2 = (c₁ : ZMod 5) ^ 2 + (w : ZMod 5) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod 5)) heq₂
  rcases zmod5_three_ap_step_zero (c₁ : ZMod 5) (s₁ : ZMod 5) (s₂ : ZMod 5) (w : ZMod 5)
      hmod₁ hmod₂ with hc0 | hw0
  · exact absurd ((ZMod.natCast_zmod_eq_zero_iff_dvd c₁ 5).mp hc0) hc₁
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp hw0 with ⟨t, rfl⟩
    exact ⟨t, by ring⟩

/-- **Exact 3-Tier 5-Adic Step-Product Divisor Law**:
For every `c : ℕ` and `u, v : ℤ` with `IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)`,
`625 / Nat.gcd 25 c` divides `(u * v * (u + v) * (u - v)).natAbs` (`625` when `5 ∤ c`, `125` when
`5 ∥ c`, and `25` when `25 ∣ c`). -/
theorem five_pow_four_div_gcd_dvd_step_prod (c : ℕ) (u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    (625 / Nat.gcd 25 c) ∣ (u * v * (u + v) * (u - v)).natAbs := by
  set C : ℤ := (c : ℤ) ^ 2
  set P : ℤ := u * v * (u + v) * (u - v)
  have hall : AllPositiveSquares (lucasSquare C u v) := hmag.2.2
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := fun x hx => (hall x hx).2
  have hp5 : Nat.Prime 5 := by decide
  by_cases h5 : 5 ∣ c
  · by_cases h25 : 25 ∣ c
    · have hgcd : Nat.gcd 25 c = 25 := Nat.gcd_eq_left h25
      rw [hgcd, show 625 / 25 = 25 by decide]
      have hm := master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl
      exact Int.natCast_dvd.mp (dvd_trans ⟨434972201969809760256, rfl⟩ hm)
    · rcases h5 with ⟨c₁, rfl⟩
      have hc₁ : ¬ 5 ∣ c₁ := fun ⟨k, hk⟩ => h25 ⟨k, by rw [hk]; ring⟩
      have hcop5 : Nat.Coprime 5 c₁ := hp5.coprime_iff_not_dvd.mpr hc₁
      have hgcd : Nat.gcd 25 (5 * c₁) = 5 := by
        rw [show (25 : ℕ) = 5 * 5 by rfl, Nat.gcd_mul_left, hcop5, mul_one]
      rw [hgcd, show 625 / 5 = 125 by decide]
      obtain ⟨hu_ne, hv_ne, _, _⟩ := (lucas_four_steps_distinct C u v hmag.2.1).2
      have hmem := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp hall
      have h00 : IsPosSquare (C - u) := by simpa [Square3x3.entry, lucasSquare] using hmem 0 0
      have h22 : IsPosSquare (C + u) := by simpa [Square3x3.entry, lucasSquare] using hmem 2 2
      have h02 : IsPosSquare (C - v) := by simpa [Square3x3.entry, lucasSquare] using hmem 0 2
      have h20 : IsPosSquare (C + v) := by simpa [Square3x3.entry, lucasSquare] using hmem 2 0
      rcases five_adic_mod25_dichotomy hmag with ⟨hmin1, _⟩ | ⟨_, _, _, _, hcases⟩
      · have hall_min := (five_adic_steps_three_min hmag).2
        have d_u : (5 : ℤ) ∣ u := (five_dvd_iff_one_le_vp hu_ne).mpr
          (le_trans hmin1 (hall_min (vp 5 u) (by simp)))
        have d_v : (5 : ℤ) ∣ v := (five_dvd_iff_one_le_vp hv_ne).mpr
          (le_trans hmin1 (hall_min (vp 5 v) (by simp)))
        rcases d_u with ⟨au, hau⟩; rcases d_v with ⟨av, hav⟩
        have h125 : (125 : ℤ) ∣ P :=
          ⟨5 * au * av * (au + av) * (au - av), by dsimp [P]; rw [hau, hav]; ring⟩
        exact Int.natCast_dvd.mp h125
      · rcases hcases with ⟨_, hv2⟩ | ⟨hu2, _⟩
        · have hv25 : (25 : ℤ) ∣ v := (twentyfive_dvd_iff_two_le_vp hv_ne).mpr hv2
          have hv125 : (125 : ℤ) ∣ v :=
            hundred_twenty_five_dvd_step_of_five_exact_center hc₁ hv25 h02 h20
          exact Int.natCast_dvd.mp
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv125 u) _) _)
        · have hu25 : (25 : ℤ) ∣ u := (twentyfive_dvd_iff_two_le_vp hu_ne).mpr hu2
          have hu125 : (125 : ℤ) ∣ u :=
            hundred_twenty_five_dvd_step_of_five_exact_center hc₁ hu25 h00 h22
          exact Int.natCast_dvd.mp
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu125 v) _) _)
  · have hcop25 : Nat.Coprime 25 c := (hp5.coprime_iff_not_dvd.mpr h5).pow_left 2
    rw [show Nat.gcd 25 c = 1 from hcop25, Nat.div_one]
    have hnot5 : ¬ ((5 : ℤ) ∣ C) := not_int_dvd_sq_of_not_dvd zmod5_sq_eq_zero h5
    exact Int.natCast_dvd.mp (MagicSquared.Modular.Mod25.lucas_625_dvd_four_steps_of_not_five_dvd_C hsq hnot5)

private theorem prime_div_gcd_dvd_of_not_dvd_imp {p c : ℕ} {n : ℕ}
    (hp : Nat.Prime p) (himp : ¬ p ∣ c → p ∣ n) : (p / Nat.gcd p c) ∣ n := by
  by_cases hpc : p ∣ c
  · rw [Nat.gcd_eq_left hpc, Nat.div_self hp.pos]
    exact one_dvd n
  · rw [show Nat.gcd p c = 1 from hp.coprime_iff_not_dvd.mpr hpc, Nat.div_one]
    exact himp hpc

private theorem ramified_prime_sq_dvd_step {p c : ℕ} {d : ℤ}
    (hsq0 : ∀ r : ZMod p, r ^ 2 = 0 → r = 0)
    (hpc : p ∣ c) (hpd : (p : ℤ) ∣ d) (hpos_sq : IsPosSquare ((c : ℤ) ^ 2 + d)) :
    ((p * p : ℕ) : ℤ) ∣ d := by
  rcases hpc with ⟨c₁, rfl⟩
  rcases hpd with ⟨d₁, hd₁⟩
  rcases hpos_sq.2 with ⟨r, hr⟩
  have hr_p : (p : ℤ) ∣ r := by
    have hdvd : (p : ℤ) ∣ r ^ 2 := ⟨(p : ℤ) * (c₁ : ℤ) ^ 2 + d₁, by push_cast at hr; linarith⟩
    have hz : (r : ZMod p) = 0 :=
      hsq0 _ (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hz
  rcases hr_p with ⟨s, rfl⟩
  refine ⟨s ^ 2 - (c₁ : ℤ) ^ 2, ?_⟩
  push_cast at hr ⊢
  linarith

/-- **Ramified `13`- and `17`-Adic Square-Center Step-Product Law**:
On `lucasSquare ((c : ℤ) ^ 2) u v`, `13 * Nat.gcd 13 c` and `17 * Nat.gcd 17 c` both divide
`(u * v * (u + v) * (u - v)).natAbs` (in particular, `13 ∣ c → 169 ∣ P` and `17 ∣ c → 289 ∣ P`). -/
theorem ramified_13_and_17_dvd_step_prod (c : ℕ) (u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    (13 * Nat.gcd 13 c) ∣ (u * v * (u + v) * (u - v)).natAbs ∧
    (17 * Nat.gcd 17 c) ∣ (u * v * (u + v) * (u - v)).natAbs := by
  set C : ℤ := (c : ℤ) ^ 2
  set P : ℤ := u * v * (u + v) * (u - v)
  have hall : AllPositiveSquares (lucasSquare C u v) := hmag.2.2
  have hmem := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp hall
  have h22 : IsPosSquare (C + u) := by simpa [Square3x3.entry, lucasSquare] using hmem 2 2
  have h20 : IsPosSquare (C + v) := by simpa [Square3x3.entry, lucasSquare] using hmem 2 0
  have h01 : IsPosSquare (C + (u + v)) := by
    simpa [Square3x3.entry, lucasSquare, add_assoc] using hmem 0 1
  have h10 : IsPosSquare (C + (u - v)) := by
    simpa [Square3x3.entry, lucasSquare, add_sub_assoc] using hmem 1 0
  have hm := master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl
  refine ⟨?_, ?_⟩
  · have hp13 : Nat.Prime 13 := by decide
    by_cases h13 : 13 ∣ c
    · rw [Nat.gcd_eq_left h13]
      have h13P : (13 : ℤ) ∣ P := dvd_trans ⟨836485003788095692800, rfl⟩ hm
      have hz0 : ((P : ℤ) : ZMod 13) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd P 13).mpr h13P
      have hz_prod : (u : ZMod 13) * (v : ZMod 13) * ((u + v : ℤ) : ZMod 13) *
          ((u - v : ℤ) : ZMod 13) = 0 := by
        dsimp [P] at hz0; push_cast at hz0 ⊢; exact hz0
      rcases zmod13_four_prod_zero _ _ _ _ hz_prod with hu0 | hv0 | ha0 | hs0
      · have hd := ramified_prime_sq_dvd_step zmod13_sq_eq_zero h13
          ((ZMod.intCast_zmod_eq_zero_iff_dvd u 13).mp hu0) h22
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
      · have hd := ramified_prime_sq_dvd_step zmod13_sq_eq_zero h13
          ((ZMod.intCast_zmod_eq_zero_iff_dvd v 13).mp hv0) h20
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
      · have hd := ramified_prime_sq_dvd_step zmod13_sq_eq_zero h13
          ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 13).mp ha0) h01
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
      · have hd := ramified_prime_sq_dvd_step zmod13_sq_eq_zero h13
          ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) 13).mp hs0) h10
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right hd _)
    · rw [show Nat.gcd 13 c = 1 from hp13.coprime_iff_not_dvd.mpr h13, mul_one]
      exact Int.natCast_dvd.mp (dvd_trans ⟨836485003788095692800, rfl⟩ hm)
  · have hp17 : Nat.Prime 17 := by decide
    by_cases h17 : 17 ∣ c
    · rw [Nat.gcd_eq_left h17]
      rcases MagicSquared.Modular.Mod17.lucas_mod17_dvd_step C u v hall with hu | hv | hs | ha
      · have hd := ramified_prime_sq_dvd_step zmod17_sq_eq_zero h17 hu h22
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)
      · have hd := ramified_prime_sq_dvd_step zmod17_sq_eq_zero h17 hv h20
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
      · have hd := ramified_prime_sq_dvd_step zmod17_sq_eq_zero h17 hs h10
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right hd _)
      · have hd := ramified_prime_sq_dvd_step zmod17_sq_eq_zero h17 ha h01
        exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    · rw [show Nat.gcd 17 c = 1 from hp17.coprime_iff_not_dvd.mpr h17, mul_one]
      exact Int.natCast_dvd.mp (dvd_trans ⟨639665002896779059200, rfl⟩ hm)

/-! ## Part 4: Master Center-Dependent Divisor Theorems (`D₃ / gcd(R, c) ∣ P`) -/

/-- **Master Two-Sided Center-Dependent Step-Product Divisor Theorem (Lucas Form)**:
For every `c : ℕ` and `u, v : ℤ` with `IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)`:
- `(masterD3 / Nat.gcd centerSplitModulus c) * Nat.gcd ramifiedGainModulus c` divides
  `(u * v * (u + v) * (u - v)).natAbs`;
- `masterD3 / Nat.gcd centerSplitModulus c` divides `(u * v * (u + v) * (u - v)).natAbs`;
- `masterD3 / Nat.gcd centerModulusWith67 c` divides `(u * v * (u + v) * (u - v)).natAbs`. -/
theorem center_dependent_master_divisor_lucas (c : ℕ) (u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    ((masterD3 / Nat.gcd centerSplitModulus c) * Nat.gcd ramifiedGainModulus c) ∣
        (u * v * (u + v) * (u - v)).natAbs ∧
      (masterD3 / Nat.gcd centerSplitModulus c) ∣ (u * v * (u + v) * (u - v)).natAbs ∧
      (masterD3 / Nat.gcd centerModulusWith67 c) ∣ (u * v * (u + v) * (u - v)).natAbs := by
  set C : ℤ := (c : ℤ) ^ 2
  set P : ℤ := u * v * (u + v) * (u - v)
  have hall : AllPositiveSquares (lucasSquare C u v) := hmag.2.2
  have hm_nat : masterD2 ∣ P.natAbs :=
    Int.natCast_dvd.mp (master_step_prod_divisor_of_magic (lucasSquare C u v) C u v hmag rfl)
  have hd_core : masterFixedCore ∣ P.natAbs := dvd_trans ⟨5525, rfl⟩ hm_nat
  have hd_5 : (625 / Nat.gcd 25 c) ∣ P.natAbs := five_pow_four_div_gcd_dvd_step_prod c u v hmag
  obtain ⟨hd_13, hd_17⟩ := ramified_13_and_17_dvd_step_prod c u v hmag
  have hd_29 : (29 / Nat.gcd 29 c) ∣ P.natAbs :=
    prime_div_gcd_dvd_of_not_dvd_imp (by decide) fun hnot => by
      rcases MagicSquared.Modular.Mod29.lucas_dvd_29_of_magic C u v hmag with hC | hu | hv
      · exact absurd hC (not_int_dvd_sq_of_not_dvd zmod29_sq_eq_zero hnot)
      · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _) _)
      · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _) _)
  have hd_37 : (37 / Nat.gcd 37 c) ∣ P.natAbs :=
    prime_div_gcd_dvd_of_not_dvd_imp (by decide) fun hnot =>
      Int.natCast_dvd.mp (MagicSquared.Modular.Mod37.lucas_dvd_37_step_prod_of_not_dvd_center
        C u v hall (not_int_dvd_sq_of_not_dvd zmod37_sq_eq_zero hnot))
  have hd_41 : (41 / Nat.gcd 41 c) ∣ P.natAbs :=
    prime_div_gcd_dvd_of_not_dvd_imp (by decide) fun hnot => by
      rcases MagicSquared.Modular.Mod41.lucas_mod41_step_dvd_of_not_dvd_center
          C u v hall (not_int_dvd_sq_of_not_dvd zmod41_sq_eq_zero hnot) with hu | hv | ha | hs
      · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _) _)
      · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _) _)
      · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
      · exact Int.natCast_dvd.mp (dvd_mul_of_dvd_right hs _)
  have hd_53 : (53 / Nat.gcd 53 c) ∣ P.natAbs :=
    prime_div_gcd_dvd_of_not_dvd_imp (by decide) fun hnot =>
      Int.natCast_dvd.mp (MagicSquared.Modular.Mod53.lucas_dvd_53_step_prod_of_not_dvd_center
        C u v hall (not_int_dvd_sq_of_not_dvd zmod53_sq_eq_zero hnot))
  have hd_61 : (61 / Nat.gcd 61 c) ∣ P.natAbs :=
    prime_div_gcd_dvd_of_not_dvd_imp (by decide) fun hnot =>
      Int.natCast_dvd.mp (MagicSquared.Modular.Mod61.lucas_dvd_61_step_prod_of_not_dvd_center
        C u v hall (not_int_dvd_sq_of_not_dvd zmod61_sq_eq_zero hnot))
  -- Assemble the ramified `13 * 17` block: `(13 * gcd 13 c) * (17 * gcd 17 c) = 221 * gcd 221 c`
  have h13_dvd_169 : 13 * Nat.gcd 13 c ∣ 169 :=
    show 13 * Nat.gcd 13 c ∣ 13 * 13 from Nat.mul_dvd_mul_left 13 (Nat.gcd_dvd_left 13 c)
  have h17_dvd_289 : 17 * Nat.gcd 17 c ∣ 289 :=
    show 17 * Nat.gcd 17 c ∣ 17 * 17 from Nat.mul_dvd_mul_left 17 (Nat.gcd_dvd_left 17 c)
  have hcop_13_17 : Nat.Coprime (13 * Nat.gcd 13 c) (17 * Nat.gcd 17 c) :=
    ((by decide : Nat.Coprime 169 289).coprime_dvd_left h13_dvd_169).coprime_dvd_right h17_dvd_289
  have hd_ram : (221 * Nat.gcd ramifiedGainModulus c) ∣ P.natAbs := by
    have hprod := hcop_13_17.mul_dvd_of_dvd_of_dvd hd_13 hd_17
    have heq : (13 * Nat.gcd 13 c) * (17 * Nat.gcd 17 c) = 221 * Nat.gcd ramifiedGainModulus c := by
      rw [show ramifiedGainModulus = 13 * 17 by rfl, gcd_mul_left_of_coprime (by decide)]
      ring
    rwa [heq] at hprod
  -- Assemble `masterFixedCore * (221 * gcd 221 c)`:
  have hram_dvd : 221 * Nat.gcd ramifiedGainModulus c ∣ 48841 := by
    rw [show (48841 : ℕ) = 221 * 221 by decide]
    exact Nat.mul_dvd_mul_left 221 (Nat.gcd_dvd_left _ c)
  have hcop_core_ram : Nat.Coprime masterFixedCore (221 * Nat.gcd ramifiedGainModulus c) :=
    (by decide : Nat.Coprime masterFixedCore 48841).coprime_dvd_right hram_dvd
  have hd_core_ram : (masterFixedCore * (221 * Nat.gcd ramifiedGainModulus c)) ∣ P.natAbs :=
    hcop_core_ram.mul_dvd_of_dvd_of_dvd hd_core hd_ram
  -- Assemble the 6 center-coprime blocks into `(25 * centerSplitModulus) / gcd centerSplitModulus c`:
  have div_dvd_self : ∀ (m : ℕ), 0 < m → m / Nat.gcd m c ∣ m := fun m hm => by
    have hgm : Nat.gcd m c ∣ m := Nat.gcd_dvd_left m c
    exact ⟨Nat.gcd m c, (Nat.div_mul_cancel hgm).symm⟩
  have h5_625 : 625 / Nat.gcd 25 c ∣ 625 := by
    have hgm : Nat.gcd 25 c ∣ 625 := dvd_trans (Nat.gcd_dvd_left 25 c) ⟨25, by decide⟩
    exact ⟨Nat.gcd 25 c, (Nat.div_mul_cancel hgm).symm⟩
  have hcop_split_step : ∀ {A p : ℕ} {x y : ℕ},
      Nat.Coprime A p → x ∣ A → y ∣ p → Nat.Coprime x y :=
    fun hAp hx hy => (hAp.coprime_dvd_left hx).coprime_dvd_right hy
  have s1 : (625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c) ∣ P.natAbs :=
    (hcop_split_step (by decide : Nat.Coprime 625 29) h5_625 (div_dvd_self 29 (by decide))).mul_dvd_of_dvd_of_dvd hd_5 hd_29
  have hs1_dvd : (625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c) ∣ 625 * 29 :=
    Nat.mul_dvd_mul h5_625 (div_dvd_self 29 (by decide))
  have s2 : ((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c) ∣ P.natAbs :=
    (hcop_split_step (by decide : Nat.Coprime (625 * 29) 37) hs1_dvd (div_dvd_self 37 (by decide))).mul_dvd_of_dvd_of_dvd s1 hd_37
  have hs2_dvd : ((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c) ∣ 625 * 29 * 37 :=
    Nat.mul_dvd_mul hs1_dvd (div_dvd_self 37 (by decide))
  have s3 : (((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c)) * (41 / Nat.gcd 41 c) ∣ P.natAbs :=
    (hcop_split_step (by decide : Nat.Coprime (625 * 29 * 37) 41) hs2_dvd (div_dvd_self 41 (by decide))).mul_dvd_of_dvd_of_dvd s2 hd_41
  have hs3_dvd : (((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c)) * (41 / Nat.gcd 41 c) ∣ 625 * 29 * 37 * 41 :=
    Nat.mul_dvd_mul hs2_dvd (div_dvd_self 41 (by decide))
  have s4 : ((((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c)) * (41 / Nat.gcd 41 c)) * (53 / Nat.gcd 53 c) ∣ P.natAbs :=
    (hcop_split_step (by decide : Nat.Coprime (625 * 29 * 37 * 41) 53) hs3_dvd (div_dvd_self 53 (by decide))).mul_dvd_of_dvd_of_dvd s3 hd_53
  have hs4_dvd : ((((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c)) * (41 / Nat.gcd 41 c)) * (53 / Nat.gcd 53 c) ∣ 625 * 29 * 37 * 41 * 53 :=
    Nat.mul_dvd_mul hs3_dvd (div_dvd_self 53 (by decide))
  have s5 : (((((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c)) * (41 / Nat.gcd 41 c)) * (53 / Nat.gcd 53 c)) * (61 / Nat.gcd 61 c) ∣ P.natAbs :=
    (hcop_split_step (by decide : Nat.Coprime (625 * 29 * 37 * 41 * 53) 61) hs4_dvd (div_dvd_self 61 (by decide))).mul_dvd_of_dvd_of_dvd s4 hd_61
  have hs5_dvd : (((((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c)) * (41 / Nat.gcd 41 c)) * (53 / Nat.gcd 53 c)) * (61 / Nat.gcd 61 c) ∣ 25 * centerSplitModulus := by
    rw [show 25 * centerSplitModulus = 625 * 29 * 37 * 41 * 53 * 61 by decide]
    exact Nat.mul_dvd_mul hs4_dvd (div_dvd_self 61 (by decide))
  -- Identify the 6-block product with `(25 * centerSplitModulus) / Nat.gcd centerSplitModulus c`:
  have hs5_eq : (((((625 / Nat.gcd 25 c) * (29 / Nat.gcd 29 c)) * (37 / Nat.gcd 37 c)) *
      (41 / Nat.gcd 41 c)) * (53 / Nat.gcd 53 c)) * (61 / Nat.gcd 61 c) =
      (25 * centerSplitModulus) / Nat.gcd centerSplitModulus c := by
    have e1 := div_mul_div_of_dvd (a := 625) (b := 29)
      (gcd_pos_of_pos_left (by decide)) (gcd_pos_of_pos_left (by decide))
      (dvd_trans (Nat.gcd_dvd_left 25 c) (show 25 ∣ 625 from ⟨25, rfl⟩)) (Nat.gcd_dvd_left 29 c)
    rw [← gcd_mul_left_of_coprime (by decide : Nat.Coprime 25 29)] at e1
    have e2 := div_mul_div_of_dvd (a := 625 * 29) (b := 37)
      (gcd_pos_of_pos_left (by decide)) (gcd_pos_of_pos_left (by decide))
      (dvd_trans (Nat.gcd_dvd_left (25 * 29) c) (show 25 * 29 ∣ 625 * 29 from ⟨25, rfl⟩))
      (Nat.gcd_dvd_left 37 c)
    rw [← gcd_mul_left_of_coprime (by decide : Nat.Coprime (25 * 29) 37)] at e2
    have e3 := div_mul_div_of_dvd (a := 625 * 29 * 37) (b := 41)
      (gcd_pos_of_pos_left (by decide)) (gcd_pos_of_pos_left (by decide))
      (dvd_trans (Nat.gcd_dvd_left (25 * 29 * 37) c)
        (show 25 * 29 * 37 ∣ 625 * 29 * 37 from ⟨25, rfl⟩))
      (Nat.gcd_dvd_left 41 c)
    rw [← gcd_mul_left_of_coprime (by decide : Nat.Coprime (25 * 29 * 37) 41)] at e3
    have e4 := div_mul_div_of_dvd (a := 625 * 29 * 37 * 41) (b := 53)
      (gcd_pos_of_pos_left (by decide)) (gcd_pos_of_pos_left (by decide))
      (dvd_trans (Nat.gcd_dvd_left (25 * 29 * 37 * 41) c)
        (show 25 * 29 * 37 * 41 ∣ 625 * 29 * 37 * 41 from ⟨25, rfl⟩))
      (Nat.gcd_dvd_left 53 c)
    rw [← gcd_mul_left_of_coprime (by decide : Nat.Coprime (25 * 29 * 37 * 41) 53)] at e4
    have e5 := div_mul_div_of_dvd (a := 625 * 29 * 37 * 41 * 53) (b := 61)
      (gcd_pos_of_pos_left (by decide)) (gcd_pos_of_pos_left (by decide))
      (dvd_trans (Nat.gcd_dvd_left (25 * 29 * 37 * 41 * 53) c)
        (show 25 * 29 * 37 * 41 * 53 ∣ 625 * 29 * 37 * 41 * 53 from ⟨25, rfl⟩))
      (Nat.gcd_dvd_left 61 c)
    rw [← gcd_mul_left_of_coprime (by decide : Nat.Coprime (25 * 29 * 37 * 41 * 53) 61)] at e5
    rw [e1, e2, e3, e4, e5]
    rfl
  rw [hs5_eq] at s5 hs5_dvd
  -- Combine `(masterFixedCore * (221 * gcd 221 c))` with `(25 * centerSplitModulus) / gcd`:
  have hcop_final : Nat.Coprime (masterFixedCore * (221 * Nat.gcd ramifiedGainModulus c))
      ((25 * centerSplitModulus) / Nat.gcd centerSplitModulus c) := by
    have hleft_dvd : masterFixedCore * (221 * Nat.gcd ramifiedGainModulus c) ∣ masterFixedCore * 48841 :=
      Nat.mul_dvd_mul_left _ hram_dvd
    exact hcop_split_step (by decide : Nat.Coprime (masterFixedCore * 48841) (25 * centerSplitModulus))
      hleft_dvd hs5_dvd
  have hcomb := hcop_final.mul_dvd_of_dvd_of_dvd hd_core_ram s5
  have hcomb_eq : (masterFixedCore * (221 * Nat.gcd ramifiedGainModulus c)) *
      ((25 * centerSplitModulus) / Nat.gcd centerSplitModulus c) =
      (masterD3 / Nat.gcd centerSplitModulus c) * Nat.gcd ramifiedGainModulus c := by
    have hg_dvd : Nat.gcd centerSplitModulus c ∣ 25 * centerSplitModulus :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left centerSplitModulus c) 25
    calc
      (masterFixedCore * (221 * Nat.gcd ramifiedGainModulus c)) *
          ((25 * centerSplitModulus) / Nat.gcd centerSplitModulus c)
        = ((masterFixedCore * 221) * ((25 * centerSplitModulus) / Nat.gcd centerSplitModulus c)) *
            Nat.gcd ramifiedGainModulus c := by ring
      _ = (((masterFixedCore * 221) * (25 * centerSplitModulus)) / Nat.gcd centerSplitModulus c) *
            Nat.gcd ramifiedGainModulus c := by rw [← Nat.mul_div_assoc _ hg_dvd]
      _ = (masterD3 / Nat.gcd centerSplitModulus c) * Nat.gcd ramifiedGainModulus c := by
            rw [show (masterFixedCore * 221) * (25 * centerSplitModulus) = masterD3 by decide]
  rw [hcomb_eq] at hcomb
  have hd_split : (masterD3 / Nat.gcd centerSplitModulus c) ∣ P.natAbs :=
    dvd_trans (dvd_mul_right _ _) hcomb
  have hd_with67 : (masterD3 / Nat.gcd centerModulusWith67 c) ∣ P.natAbs := by
    have hg12 : Nat.gcd centerSplitModulus c ∣ Nat.gcd centerModulusWith67 c :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ c) ⟨67, by decide⟩) (Nat.gcd_dvd_right _ c)
    have hg2_D3 : Nat.gcd centerModulusWith67 c ∣ masterD3 :=
      dvd_trans (Nat.gcd_dvd_left _ c) ⟨masterPre67, by decide⟩
    exact dvd_trans (div_dvd_div_of_dvd (gcd_pos_of_pos_left (by decide)) hg12 hg2_D3) hd_split
  exact ⟨hcomb, hd_split, hd_with67⟩

/-- **Primitive Center-Dependent Master Step-Product Divisor Theorem**:
On every primitive `R : RootSquare3x3` (`c = R.r11`), `Nat.gcd centerModulusWith67 R.r11 =
Nat.gcd centerSplitModulus R.r11` (`67 ∤ R.r11`), and `(masterD3 / Nat.gcd centerModulusWith67 R.r11) *
Nat.gcd 221 R.r11` divides `(u * v * (u + v) * (u - v)).natAbs`. -/
theorem center_dependent_master_divisor_primitive (R : RootSquare3x3) (u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v) :
    Nat.gcd centerModulusWith67 R.r11 = Nat.gcd centerSplitModulus R.r11 ∧
      ((masterD3 / Nat.gcd centerModulusWith67 R.r11) * Nat.gcd ramifiedGainModulus R.r11) ∣
        (u * v * (u + v) * (u - v)).natAbs ∧
      (masterD3 / Nat.gcd centerModulusWith67 R.r11) ∣ (u * v * (u + v) * (u - v)).natAbs := by
  have hcop67 : Nat.Coprime 67 R.r11 :=
    (MagicSquared.Modular.Mod67.not_sixty_seven_dvd_primitive_root R hpos hprim hmag).2
  have hgcd_eq : Nat.gcd centerModulusWith67 R.r11 = Nat.gcd centerSplitModulus R.r11 := by
    rw [show centerModulusWith67 = 67 * centerSplitModulus by decide,
      gcd_mul_left_of_coprime (by decide : Nat.Coprime 67 centerSplitModulus),
      show Nat.gcd 67 R.r11 = 1 from hcop67, one_mul]
  have hmagL : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc ▸ hmag
  obtain ⟨h1, h2, _⟩ := center_dependent_master_divisor_lucas R.r11 u v hmagL
  rw [← hgcd_eq] at h1 h2
  exact ⟨hgcd_eq, h1, h2⟩

/-- **Homogeneous Scaled Center-Dependent Master Step-Product Divisor Theorem**:
For every `3 × 3` magic square of 9 distinct positive squares `S : Square3x3` with `S.a11 = (c : ℤ) ^ 2`
and `S = lucasSquare ((c : ℤ) ^ 2) u v`, both
`(masterD3 / Nat.gcd centerSplitModulus c) * Nat.gcd 221 c` and
`masterD3 / Nat.gcd centerModulusWith67 c` divide `(u * v * (u + v) * (u - v)).natAbs`. -/
theorem center_dependent_master_divisor_of_magic (S : Square3x3) (c : ℕ) (u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hluc : S = lucasSquare ((c : ℤ) ^ 2) u v) :
    ((masterD3 / Nat.gcd centerSplitModulus c) * Nat.gcd ramifiedGainModulus c) ∣
        (u * v * (u + v) * (u - v)).natAbs ∧
      (masterD3 / Nat.gcd centerSplitModulus c) ∣ (u * v * (u + v) * (u - v)).natAbs ∧
      (masterD3 / Nat.gcd centerModulusWith67 c) ∣ (u * v * (u + v) * (u - v)).natAbs :=
  center_dependent_master_divisor_lucas c u v (hluc ▸ hS)

/-! ## Part 5: `5×`-Upgraded `c * P` Divisor (`masterD3 ∣ c * P`) & Zero-Search SOS Bound -/

/-- **Unconditional `masterD3 * gcd(221, c) ∣ c * P.natAbs` Theorem**:
Upgrades `ExtendedMasterDivisor61.extendedCenterRootStepDivisor` (`7.733 × 10 ^ 30`) by a full
factor of `5` (and by an extra `gcd(221, c)` when `13 ∣ c` or `17 ∣ c`):
`38,666,138,636,691,624,532,032,599,040,000 * Nat.gcd 221 c ∣ c * (u * v * (u + v) * (u - v)).natAbs`. -/
theorem masterD3_dvd_center_root_mul_step_prod (c : ℕ) (u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    (masterD3 * Nat.gcd ramifiedGainModulus c) ∣ c * (u * v * (u + v) * (u - v)).natAbs ∧
      masterD3 ∣ c * (u * v * (u + v) * (u - v)).natAbs ∧
      (masterD3 : ℤ) ∣ (c : ℤ) * u * v * (u + v) * (u - v) := by
  obtain ⟨h1, _, _⟩ := center_dependent_master_divisor_lucas c u v hmag
  set g := Nat.gcd centerSplitModulus c
  have hg_D3 : g ∣ masterD3 :=
    dvd_trans (Nat.gcd_dvd_left centerSplitModulus c) ⟨masterD2, by decide⟩
  have hg_c : g ∣ c := Nat.gcd_dvd_right centerSplitModulus c
  have hmul : g * ((masterD3 / g) * Nat.gcd ramifiedGainModulus c) ∣
      c * (u * v * (u + v) * (u - v)).natAbs :=
    Nat.mul_dvd_mul hg_c h1
  have heq : g * ((masterD3 / g) * Nat.gcd ramifiedGainModulus c) =
      masterD3 * Nat.gcd ramifiedGainModulus c := by
    calc
      g * ((masterD3 / g) * Nat.gcd ramifiedGainModulus c)
        = ((masterD3 / g) * g) * Nat.gcd ramifiedGainModulus c := by ring
      _ = masterD3 * Nat.gcd ramifiedGainModulus c := by rw [Nat.div_mul_cancel hg_D3]
  rw [heq] at hmul
  have hd3 : masterD3 ∣ c * (u * v * (u + v) * (u - v)).natAbs :=
    dvd_trans (dvd_mul_right _ _) hmul
  have hd3_int : (masterD3 : ℤ) ∣ (c : ℤ) * u * v * (u + v) * (u - v) := by
    have habs : ((c * (u * v * (u + v) * (u - v)).natAbs : ℕ) : ℤ) =
        ((c : ℤ) * (u * v * (u + v) * (u - v))).natAbs := by
      rw [Int.natAbs_mul (c : ℤ) _, Int.natAbs_ofNat, Nat.cast_mul]
    have hd_abs : (masterD3 : ℤ) ∣ (((c : ℤ) * (u * v * (u + v) * (u - v))).natAbs : ℤ) :=
      habs ▸ Int.natCast_dvd_natCast.mpr hd3
    have hd_prod : (masterD3 : ℤ) ∣ (c : ℤ) * (u * v * (u + v) * (u - v)) :=
      Int.dvd_natAbs.mp hd_abs
    simpa [mul_assoc] using hd_prod
  exact ⟨hmul, hd3, hd3_int⟩

private theorem octic_sos_step_prod_bound {c : ℕ} {u v : ℤ}
    (hv : 0 < v) (hvu : v < u) (hsum : u + v < (c : ℤ) ^ 2) :
    108 * (u * v * (u + v) * (u - v)).natAbs ^ 2 < c ^ 16 := by
  set P : ℤ := u * v * (u + v) * (u - v)
  have hP_pos : 0 < P :=
    mul_pos (mul_pos (mul_pos (lt_trans hv hvu) hv) (by linarith)) (by linarith)
  have hsos : (u + v) ^ 8 - 108 * P ^ 2 =
      (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 * ((u + v) ^ 2 + 12 * u * v) := by
    dsimp [P]; ring
  have hle_int : 108 * P ^ 2 ≤ (u + v) ^ 8 := by
    have h1 : 0 ≤ (u + v) ^ 2 * (u ^ 2 - 4 * u * v + v ^ 2) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 : 0 ≤ (u + v) ^ 2 + 12 * u * v :=
      add_nonneg (sq_nonneg _) (by nlinarith)
    linarith [mul_nonneg h1 h2]
  have hsum_pos : 0 < u + v := by linarith
  have hlt_pow : (u + v) ^ 8 < ((c : ℤ) ^ 2) ^ 8 := by
    have h2 : (u + v) ^ 2 < ((c : ℤ) ^ 2) ^ 2 := by nlinarith
    have h4 : (u + v) ^ 4 < ((c : ℤ) ^ 2) ^ 4 := by
      have hp : 0 < (u + v) ^ 2 := sq_pos_of_pos hsum_pos
      nlinarith
    have hp4 : 0 < (u + v) ^ 4 := by
      have hp2 : 0 < (u + v) ^ 2 := sq_pos_of_pos hsum_pos
      nlinarith
    nlinarith
  have hlt_int : 108 * P ^ 2 < (c : ℤ) ^ 16 := by
    calc 108 * P ^ 2 ≤ (u + v) ^ 8 := hle_int
      _ < ((c : ℤ) ^ 2) ^ 8 := hlt_pow
      _ = (c : ℤ) ^ 16 := by ring
  have hcast : ((108 * P.natAbs ^ 2 : ℕ) : ℤ) = 108 * P ^ 2 := by
    push_cast; rw [sq_abs]
  rw [← hcast] at hlt_int
  exact_mod_cast hlt_int

/-- **Zero-Case-Split Pure-Modular Universal Bound (`4,200 < c`, `17,648,401 ≤ S.a11`, `52,945,203 ≤ M`)**:
Using **only** `masterD3 ∣ c * P.natAbs`, the octic sum-of-squares envelope `108 * P² < c¹⁶`, and
`PrimeMod4` (zero candidate enumeration, zero Gaussian / semiprime descent!), every `3 × 3` magic
square of 9 distinct positive squares satisfies `4,200 < c` (`4,201 ≤ c`), upgrading
`ExtendedMasterDivisor61` (`3,508 ≤ c`). -/
theorem pure_modular_center_root_gt_4200 :
    (∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      4200 < R.r11) ∧
    (∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 4200 < c) ∧
    (∀ S : Square3x3, IsMagicSquareOfSquares S → 17648401 ≤ S.a11 ∧
      ∀ M : ℤ, IsMagicSum S M → 52945203 ≤ M) := by
  have hprim_bound : ∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive →
      IsMagicSquareOfSquares R.toSquare → 4200 < R.r11 := by
    intro R hpos hprim hmag
    obtain ⟨R', u, v, _hpos', _hprim', hmag', hr11, hv_pos, hvu, _hu2v, hsum_lt, hluc'⟩ :=
      MagicSquared.Core.CenterParityAndSign.exists_primitive_normalized_rootSquare R hpos hprim hmag
    have hmagL : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := by
      have h1 : IsMagicSquareOfSquares (lucasSquare ((R'.r11 : ℤ) ^ 2) u v) := hluc'.1 ▸ hmag'
      rwa [hr11] at h1
    rw [hr11] at hsum_lt
    have hd3 : masterD3 ∣ R.r11 * (u * v * (u + v) * (u - v)).natAbs :=
      (masterD3_dvd_center_root_mul_step_prod R.r11 u v hmagL).2.1
    set P_abs := (u * v * (u + v) * (u - v)).natAbs
    have hP_pos : 0 < P_abs := Int.natAbs_pos.mpr
      (ne_of_gt (mul_pos (mul_pos (mul_pos (lt_trans hv_pos hvu) hv_pos) (by linarith)) (by linarith)))
    have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
    have hle_prod : masterD3 ≤ R.r11 * P_abs :=
      Nat.le_of_dvd (Nat.mul_pos hc_pos hP_pos) hd3
    have hsos : 108 * P_abs ^ 2 < R.r11 ^ 16 :=
      octic_sos_step_prod_bound hv_pos hvu hsum_lt
    have hc18 : 108 * masterD3 ^ 2 < R.r11 ^ 18 := by
      have hsq_le : masterD3 ^ 2 ≤ (R.r11 * P_abs) ^ 2 := Nat.pow_le_pow_left hle_prod 2
      calc 108 * masterD3 ^ 2
        _ ≤ 108 * (R.r11 * P_abs) ^ 2 := Nat.mul_le_mul_left 108 hsq_le
        _ = R.r11 ^ 2 * (108 * P_abs ^ 2) := by ring
        _ < R.r11 ^ 2 * R.r11 ^ 16 :=
            Nat.mul_lt_mul_of_pos_left hsos (Nat.pow_pos hc_pos)
        _ = R.r11 ^ 18 := by ring
    have hgt4194 : 4194 < R.r11 := by
      by_contra hle
      have hle' : R.r11 ≤ 4194 := Nat.le_of_not_lt hle
      have hp18 : R.r11 ^ 18 ≤ 4194 ^ 18 := Nat.pow_le_pow_left hle' 18
      have hnum : (4194 : ℕ) ^ 18 < 108 * masterD3 ^ 2 := by
        unfold masterD3; norm_num
      omega
    obtain ⟨hp_mod4, hc_mod4⟩ := primitive_center_primes_one_mod_four R hpos hprim hmag
    have hne_4197 : R.r11 ≠ 4197 := by
      intro heq
      have h3 : 3 % 4 = 1 := hp_mod4 3 (by decide) (by rw [heq]; decide)
      omega
    omega
  have huniv_bound : ∀ S : Square3x3, IsMagicSquareOfSquares S →
      ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 4200 < c := by
    intro S hS c hc
    obtain ⟨R, hpos, hprim, hmagR, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
    have hr11_sq : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
    rw [hr11_sq, hc] at hscale
    have hsq_nat : (g * R.r11) ^ 2 = c ^ 2 := by
      exact_mod_cast (by push_cast; linarith : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2)
    have hgc : g * R.r11 = c := by
      rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
      · exfalso
        have h1 := Nat.mul_le_mul_left (g * R.r11) hlt.le
        have h2 := Nat.mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt (Nat.zero_le _) hlt)
        have hsq' : (g * R.r11) * (g * R.r11) = c * c := by simpa only [sq] using hsq_nat
        omega
      · exact heq
      · exfalso
        have h1 := Nat.mul_le_mul_left c hgt.le
        have h2 := Nat.mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt (Nat.zero_le _) hgt)
        have hsq' : (g * R.r11) * (g * R.r11) = c * c := by simpa only [sq] using hsq_nat
        omega
    have h4200 := hprim_bound R hpos hprim hmagR
    have hle : R.r11 ≤ c := by rw [← hgc]; exact Nat.le_mul_of_pos_left R.r11 hg
    omega
  refine ⟨hprim_bound, huniv_bound, fun S hS => ?_⟩
  obtain ⟨R, _hpos, hS_eq, _hmag⟩ := exists_roots_of_magic S hS
  have ha11 : S.a11 = (R.r11 : ℤ) ^ 2 := by rw [← hS_eq]; rfl
  have hc : 4200 < R.r11 := huniv_bound S hS R.r11 ha11
  have hc_int : (4201 : ℤ) ≤ (R.r11 : ℤ) := by omega
  have hcen_ge : 17648401 ≤ S.a11 := by rw [ha11]; nlinarith
  refine ⟨hcen_ge, fun M hM => ?_⟩
  have hsum := magic_sum_eq_three_center S M hM
  linarith

end MagicSquared.Modular.CenterDependentMasterDivisor
