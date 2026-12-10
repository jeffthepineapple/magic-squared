import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Ultrametric
import MagicSquared.Descent.FermatDiffFourth
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SingleSplitPrimeImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Literature.MorgensternBremnerParam
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unconditional Prime-Power, Semiprime, and Inert-Scaled Impossibility for Boyer's Magic Hourglass

Upgrades the finite `c ∈ {65, 85, 145, 185, 205, 221}` exclusions in `MorgensternBremnerParam`
to **infinite-family theorems** on Boyer's open Magic Hourglass (`IsHourglassSevenSquares`):

1. **Three-Triangle Split Prime-Power Obstruction (`no_three_pythagorean_sum_split_prime_power`)**:
   On `c = p ^ k` (`p % 4 = 1`), distinct ordered Pythagorean pairs have pairwise distinct `p`-adic
   valuations `2 * vᵢ` (`prime_mod_four_eq_one_pythagorean_unique_of_vp`), violating the strict
   ultrametric equality `vp_add_eq_min_of_ne` on `2 * p₃ * q₃ = 2 * p₁ * q₁ + 2 * p₂ * q₂`.
2. **Three-Triangle Split Semiprime Obstruction (`no_three_pythagorean_sum_distinct_split_semiprime`)**:
   On `c = p * q` (`p ≠ q` primes `≡ 1 (mod 4)`), every ordered Pythagorean pair has area product in
   `{A₁ = U + V, A₂ = |U - V|, A₃ = p₁ * q₁ * (s² + t²), A₄ = s * t * (p₁² + q₁²)}`. All 12 sum
   relations `Aᵢ + Aⱼ = Aₖ` fail via strict positivity, coprime `t² ≠ 3 * s²`, `q₁ * s ≠ p₁ * t`,
   and Fermat's `t⁴ - s⁴ ≠ (p * q)²` (`FermatDiffFourth.not_fermat_diff_42`) on `2 * U = A₄` and
   its `p ↔ q` dual `2 * V = A₃`.
3. **Inert/Even Scaling Descent (`hourglass_inert_prime_descent`, `exists_split_only_hourglass_divisor`)**:
   Any prime `r = 2` or `r ≡ 3 (mod 4)` dividing `c` divides all 7 hourglass roots and hence `r²`
   divides `a10 = 3 * a11 - a00 - a20` and `a12 = 3 * a11 - a02 - a22` as well, descending `S` to
   center `(c / r)²` and stripping all non-split prime factors of `c`.
4. **Consequences**: No hourglass `7-of-9` magic square with `AllDistinct` exists at center
   `(p ^ k)²`, `(p * q)²`, `(2 ^ a * m * p ^ k)²`, or `(2 ^ a * m * p * q)²`; unconditionally,
   every Boyer Magic Hourglass satisfies `325 ≤ c`, `105625 ≤ S.a11`, and `316875 ≤ M`.
-/

namespace MagicSquared.Literature.HourglassSemiprimeImpossibility

open MagicSquared.Ultrametric
open MagicSquared.Descent.FermatDiffFourth
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Literature.MorgensternBremnerParam

/-! ## Part I: General Three-Triangle Sum Obstructions (`p₃ * q₃ = p₁ * q₁ + p₂ * q₂`) -/

/-- No three ordered positive Pythagorean pairs on `p ^ k` (`p` prime, `p % 4 = 1`) with
`p₁ * q₁ ≠ p₂ * q₂` satisfy `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`. -/
theorem no_three_pythagorean_sum_split_prime_power {p k p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    (ht1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p ^ k) ^ 2)
    (ht2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p ^ k) ^ 2)
    (ht3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p ^ k) ^ 2)
    (hne12 : p₁ * q₁ ≠ p₂ * q₂) (hsum : p₃ * q₃ = p₁ * q₁ + p₂ * q₂) : False := by
  rcases ht1 with ⟨hp1_pos, hpq1, hc1⟩
  rcases ht2 with ⟨hp2_pos, hpq2, hc2⟩
  rcases ht3 with ⟨hp3_pos, hpq3, hc3⟩
  have ha1_pos : 0 < p₁ * q₁ := Nat.mul_pos hp1_pos (lt_trans hp1_pos hpq1)
  have ha2_pos : 0 < p₂ * q₂ := Nat.mul_pos hp2_pos (lt_trans hp2_pos hpq2)
  have ha3_pos : 0 < p₃ * q₃ := Nat.mul_pos hp3_pos (lt_trans hp3_pos hpq3)
  have hne13 : p₁ * q₁ ≠ p₃ * q₃ := ne_of_lt (by linarith)
  have hne23 : p₂ * q₂ ≠ p₃ * q₃ := ne_of_lt (by linarith)
  set u : ℤ := ((2 * (p₁ * q₁) : ℕ) : ℤ)
  set v : ℤ := ((2 * (p₂ * q₂) : ℕ) : ℤ)
  have huv_eq : u + v = ((2 * (p₃ * q₃) : ℕ) : ℤ) := by
    dsimp [u, v]
    have h2 : 2 * (p₃ * q₃) = 2 * (p₁ * q₁) + 2 * (p₂ * q₂) := by rw [hsum, mul_add]
    rw [h2, Nat.cast_add]
  have hu0 : u ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (by decide) ha1_pos).ne'
  have hv0 : v ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (by decide) ha2_pos).ne'
  have huv0 : u + v ≠ 0 := by
    rw [huv_eq]; exact Nat.cast_ne_zero.mpr (Nat.mul_pos (by decide) ha3_pos).ne'
  have hvp1 : vp p u = padicValNat p (2 * p₁ * q₁) := by
    change padicValNat p (2 * (p₁ * q₁)) = padicValNat p (2 * p₁ * q₁)
    rw [mul_assoc]
  have hvp2 : vp p v = padicValNat p (2 * p₂ * q₂) := by
    change padicValNat p (2 * (p₂ * q₂)) = padicValNat p (2 * p₂ * q₂)
    rw [mul_assoc]
  have hvp3 : vp p (u + v) = padicValNat p (2 * p₃ * q₃) := by
    rw [huv_eq]
    change padicValNat p (2 * (p₃ * q₃)) = padicValNat p (2 * p₃ * q₃)
    rw [mul_assoc]
  have hv_ne12 : vp p u ≠ vp p v := by
    intro heq; rw [hvp1, hvp2] at heq
    obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp
      hp hp1 hp1_pos hpq1 hc1 hp2_pos hpq2 hc2 heq
    exact hne12 rfl
  have hv_ne13 : vp p u ≠ vp p (u + v) := by
    intro heq; rw [hvp1, hvp3] at heq
    obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp
      hp hp1 hp1_pos hpq1 hc1 hp3_pos hpq3 hc3 heq
    exact hne13 rfl
  have hv_ne23 : vp p v ≠ vp p (u + v) := by
    intro heq; rw [hvp2, hvp3] at heq
    obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp
      hp hp1 hp2_pos hpq2 hc2 hp3_pos hpq3 hc3 heq
    exact hne23 rfl
  have hmin := vp_add_eq_min_of_ne hp hu0 hv0 huv0 hv_ne12
  rcases min_choice (vp p u) (vp p v) with hm | hm <;> rw [hm] at hmin
  · exact hv_ne13 hmin.symm
  · exact hv_ne23 hmin.symm

private theorem sub_sq_pos_of_lt {x y : ℕ} (hxy : x < y) : 0 < (y : ℤ) ^ 2 - (x : ℤ) ^ 2 := by
  have hlt : (x : ℤ) < y := Int.ofNat_lt.mpr hxy
  have hx0 : (0 : ℤ) ≤ x := Int.ofNat_nonneg x
  nlinarith

private theorem sum_sq_pos_of_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    0 < (x : ℤ) ^ 2 + (y : ℤ) ^ 2 :=
  add_pos (pow_pos (Int.ofNat_pos.mpr hx) 2) (pow_pos (Int.ofNat_pos.mpr hy) 2)

private theorem add_sq_mul_pos {x y u v : ℕ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    0 < ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * u * v :=
  mul_pos (mul_pos (sum_sq_pos_of_pos hx hy) (Int.ofNat_pos.mpr hu)) (Int.ofNat_pos.mpr hv)

private theorem ordered_coprime_legs_of_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hsq : a ^ 2 + b ^ 2 = (p : ℤ) ^ 2) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x ^ 2 + y ^ 2 = p ^ 2 ∧ Nat.Coprime x y ∧
      ((a = (x : ℤ) ∧ b = (y : ℤ)) ∨ (a = (y : ℤ) ∧ b = (x : ℤ))) := by
  set x0 : ℕ := a.toNat
  set y0 : ℕ := b.toNat
  have hx0z : (x0 : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hy0z : (y0 : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hx0_pos : 0 < x0 := by exact_mod_cast (hx0z.symm ▸ ha)
  have hy0_pos : 0 < y0 := by exact_mod_cast (hy0z.symm ▸ hb)
  have hsq0 : x0 ^ 2 + y0 ^ 2 = p ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast; rw [hx0z, hy0z]; exact hsq
  have hne : x0 ≠ y0 := by
    intro heq; rw [heq] at hsq0
    have h2 : 2 ∣ p ^ 2 := ⟨y0 ^ 2, by linarith⟩
    have hp2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2
    have heq2 : p = 2 := ((hp.eq_one_or_self_of_dvd 2 hp2).resolve_left (by decide)).symm
    omega
  have cop_of : ∀ {u v : ℕ}, 0 < u → u < v → u ^ 2 + v ^ 2 = p ^ 2 → Nat.Coprime u v := by
    intro u v hu huv huv_sq
    refine Nat.coprime_of_dvd fun r hr hru hrv => ?_
    have hr_p2 : r ∣ p ^ 2 := by
      rw [← huv_sq]
      exact dvd_add (dvd_trans hru ⟨u, sq u⟩) (dvd_trans hrv ⟨v, sq v⟩)
    have hrp : r = p := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr_p2)).resolve_left hr.ne_one
    subst hrp
    have hlt : r < v := lt_of_le_of_lt (Nat.le_of_dvd hu hru) huv
    have hv2 : r ^ 2 < v ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x0, y0, hx0_pos, hlt, hsq0, cop_of hx0_pos hlt hsq0, Or.inl ⟨hx0z.symm, hy0z.symm⟩⟩
  · have hsq0' : y0 ^ 2 + x0 ^ 2 = p ^ 2 := by linarith
    exact ⟨y0, x0, hy0_pos, hgt, hsq0', cop_of hy0_pos hgt hsq0', Or.inr ⟨hx0z.symm, hy0z.symm⟩⟩

private theorem two_U_ne_A3 {p₁ q₁ s t : ℕ}
    (hp1 : 0 < p₁) (hq1 : 0 < q₁) (_hs : 0 < s) (hst : Nat.Coprime s t) :
    2 * ((p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2)) ≠
      (p₁ : ℤ) * q₁ * ((s : ℤ) ^ 2 + (t : ℤ) ^ 2) := by
  intro heq
  have hpq_ne0 : (p₁ : ℤ) * q₁ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hp1.ne') (Nat.cast_ne_zero.mpr hq1.ne')
  have h1 : (p₁ : ℤ) * q₁ * (2 * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2)) =
      (p₁ : ℤ) * q₁ * ((s : ℤ) ^ 2 + (t : ℤ) ^ 2) := by linarith
  have h2 : 2 * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) = (s : ℤ) ^ 2 + (t : ℤ) ^ 2 :=
    mul_left_cancel₀ hpq_ne0 h1
  have ht2z : (t : ℤ) ^ 2 = 3 * (s : ℤ) ^ 2 := by linarith
  have ht2 : t ^ 2 = 3 * s ^ 2 := by exact_mod_cast ht2z
  have hp3 : Nat.Prime 3 := by decide
  have h3t : 3 ∣ t := hp3.dvd_of_dvd_pow ⟨s ^ 2, ht2⟩
  obtain ⟨k, rfl⟩ := h3t
  have hs2 : s ^ 2 = 3 * k ^ 2 := by nlinarith
  have h3s : 3 ∣ s := hp3.dvd_of_dvd_pow ⟨k ^ 2, hs2⟩
  have h3g : 3 ∣ Nat.gcd s (3 * k) := Nat.dvd_gcd h3s ⟨k, rfl⟩
  rw [hst.gcd_eq_one] at h3g
  exact absurd (Nat.eq_one_of_dvd_one h3g) (by decide)

private theorem two_U_ne_A4 {p q p₁ q₁ s t : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp1 : p % 4 = 1)
    (hp1_pos : 0 < p₁) (hpq1 : p₁ < q₁) (hc1 : p₁ ^ 2 + q₁ ^ 2 = p ^ 2)
    (hs_pos : 0 < s) (hst_lt : s < t) (hc2 : s ^ 2 + t ^ 2 = q ^ 2) (hst_cop : Nat.Coprime s t) :
    2 * ((p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2)) ≠
      (s : ℤ) * t * ((p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2) := by
  intro heq
  have hs2_le : s ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hst_lt.le 2
  have heq_nat : (2 * p₁ * q₁) * (t ^ 2 - s ^ 2) = (s * t) * (p₁ ^ 2 + q₁ ^ 2) := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_sub hs2_le]; push_cast; linarith
  have hcop_p_2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd => by
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hp_ge2 : 2 ≤ p := hp.two_le
    omega
  have hcop_p_p1 : Nat.Coprime p p₁ := hp.coprime_iff_not_dvd.mpr fun hd => by
    have hlt : p < q₁ := lt_of_le_of_lt (Nat.le_of_dvd hp1_pos hd) hpq1
    have hq2 : p ^ 2 < q₁ ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  have hcop_p_q1 : Nat.Coprime p q₁ := hp.coprime_iff_not_dvd.mpr fun hd => by
    have hq2 : p ^ 2 ≤ q₁ ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd (lt_trans hp1_pos hpq1) hd) 2
    have hp1_sq : 1 ≤ p₁ ^ 2 := Nat.pow_le_pow_left hp1_pos 2
    omega
  have hcop1 : Nat.Coprime (p₁ ^ 2 + q₁ ^ 2) (2 * p₁ * q₁) := by
    rw [hc1, mul_assoc]
    exact (hcop_p_2.mul_right (hcop_p_p1.mul_right hcop_p_q1)).pow_left 2
  have hcop2 : Nat.Coprime (t ^ 2 - s ^ 2) (s * t) := by
    refine Nat.coprime_of_dvd fun r hr hrd hrs => ?_
    have hadd_sq : t ^ 2 - s ^ 2 + s ^ 2 = t ^ 2 := Nat.sub_add_cancel hs2_le
    rcases hr.dvd_mul.mp hrs with hrs' | hrt'
    · have hrs2 : r ∣ s ^ 2 := dvd_trans hrs' ⟨s, sq s⟩
      have hrt : r ∣ t := hr.dvd_of_dvd_pow (hadd_sq ▸ dvd_add hrd hrs2)
      have hg : r ∣ Nat.gcd s t := Nat.dvd_gcd hrs' hrt
      rw [hst_cop.gcd_eq_one] at hg
      exact hr.ne_one (Nat.eq_one_of_dvd_one hg)
    · have hrt2 : r ∣ t ^ 2 := dvd_trans hrt' ⟨t, sq t⟩
      have hrs'' : r ∣ s := hr.dvd_of_dvd_pow ((Nat.dvd_add_right hrd).mp (hadd_sq.symm ▸ hrt2))
      have hg : r ∣ Nat.gcd s t := Nat.dvd_gcd hrs'' hrt'
      rw [hst_cop.gcd_eq_one] at hg
      exact hr.ne_one (Nat.eq_one_of_dvd_one hg)
  have hdvd1 : p₁ ^ 2 + q₁ ^ 2 ∣ t ^ 2 - s ^ 2 :=
    hcop1.dvd_of_dvd_mul_left ⟨s * t, by linarith⟩
  have hdvd2 : t ^ 2 - s ^ 2 ∣ p₁ ^ 2 + q₁ ^ 2 :=
    hcop2.dvd_of_dvd_mul_left ⟨2 * p₁ * q₁, by linarith⟩
  have hdiff_eq : t ^ 2 - s ^ 2 = p ^ 2 := (Nat.dvd_antisymm hdvd2 hdvd1).trans hc1
  have hdiff_z : (t : ℤ) ^ 2 - (s : ℤ) ^ 2 = (p : ℤ) ^ 2 := by
    have h := congrArg (Nat.cast (R := ℤ)) hdiff_eq
    rw [Nat.cast_sub hs2_le] at h; push_cast at h; exact h
  have hsum_z : (t : ℤ) ^ 2 + (s : ℤ) ^ 2 = (q : ℤ) ^ 2 := by
    have h := congrArg (Nat.cast (R := ℤ)) hc2; push_cast at h; linarith
  have hfermat : (t : ℤ) ^ 4 - (s : ℤ) ^ 4 = ((p : ℤ) * q) ^ 2 := by
    calc (t : ℤ) ^ 4 - (s : ℤ) ^ 4
        = ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((t : ℤ) ^ 2 + (s : ℤ) ^ 2) := by ring
      _ = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by rw [hdiff_z, hsum_z]
      _ = ((p : ℤ) * q) ^ 2 := by ring
  exact not_fermat_diff_42 (t : ℤ) (s : ℤ) ((p : ℤ) * q)
    (Nat.cast_ne_zero.mpr (lt_trans hs_pos hst_lt).ne')
    (Nat.cast_ne_zero.mpr hs_pos.ne')
    (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero))
    hfermat

private theorem cross_ratio_ne {p q p₁ q₁ s t : ℕ}
    (hpq : p ≠ q) (hp1_pos : 0 < p₁) (_hs_pos : 0 < s)
    (hc1 : p₁ ^ 2 + q₁ ^ 2 = p ^ 2) (hc2 : s ^ 2 + t ^ 2 = q ^ 2)
    (hcop1 : Nat.Coprime p₁ q₁) (hcop2 : Nat.Coprime s t) :
    (q₁ : ℤ) * s ≠ (p₁ : ℤ) * t := by
  intro heqZ
  have heq : q₁ * s = p₁ * t := by exact_mod_cast heqZ
  have hp1_dvd_s : p₁ ∣ s := hcop1.dvd_of_dvd_mul_left ⟨t, by linarith⟩
  have hs_dvd_p1 : s ∣ p₁ := hcop2.dvd_of_dvd_mul_left ⟨q₁, by linarith⟩
  have hp1_eq_s : p₁ = s := Nat.dvd_antisymm hp1_dvd_s hs_dvd_p1
  subst hp1_eq_s
  have hq1_eq_t : q₁ = t := Nat.eq_of_mul_eq_mul_right hp1_pos (by linarith)
  subst hq1_eq_t
  have hpq2 : p ^ 2 = q ^ 2 := hc1.symm.trans hc2
  rcases lt_trichotomy p q with hlt | heq_pq | hgt
  · exact absurd hpq2 (Nat.pow_lt_pow_left hlt (by decide)).ne
  · exact hpq heq_pq
  · exact absurd hpq2 (Nat.pow_lt_pow_left hgt (by decide)).ne'

private theorem mem_ordered_four_of_mem_twoPrimeAreas {a₁ b₁ p a₂ b₂ q : ℤ} {p₁ q₁ s t : ℕ}
    (hp1_pos : 0 < p₁) (hpq1 : p₁ < q₁) (hs_pos : 0 < s) (hst : s < t)
    (h1 : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h2 : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    (ho1 : (a₁ = (p₁ : ℤ) ∧ b₁ = (q₁ : ℤ)) ∨ (a₁ = (q₁ : ℤ) ∧ b₁ = (p₁ : ℤ)))
    (ho2 : (a₂ = (s : ℤ) ∧ b₂ = (t : ℤ)) ∨ (a₂ = (t : ℤ) ∧ b₂ = (s : ℤ)))
    {d : ℤ} (hd : d ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q) :
    d = (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) +
          (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) ∨
      d = |(p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) -
          (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2)| ∨
      d = (p₁ : ℤ) * q₁ * ((s : ℤ) ^ 2 + (t : ℤ) ^ 2) ∨
      d = (s : ℤ) * t * ((p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2) := by
  have hq1_pos : 0 < q₁ := lt_trans hp1_pos hpq1
  have ht_pos : 0 < t := lt_trans hs_pos hst
  have hU_pos : 0 < (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
    mul_pos (mul_pos (Int.ofNat_pos.mpr hp1_pos) (Int.ofNat_pos.mpr hq1_pos)) (sub_sq_pos_of_lt hst)
  have hV_pos : 0 < (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) :=
    mul_pos (mul_pos (Int.ofNat_pos.mpr hs_pos) (Int.ofNat_pos.mpr ht_pos)) (sub_sq_pos_of_lt hpq1)
  have hUV_pos : 0 < (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) +
      (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) := add_pos hU_pos hV_pos
  simp only [twoPrimeAreas, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · right; right; right
    rw [area_P₁_Q₁, ← h1]
    rcases ho1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_of_pos (add_sq_mul_pos hp1_pos hq1_pos hs_pos ht_pos)]; ring
    · rw [abs_of_pos (add_sq_mul_pos hp1_pos hq1_pos ht_pos hs_pos)]; ring
    · rw [abs_of_pos (add_sq_mul_pos hq1_pos hp1_pos hs_pos ht_pos)]; ring
    · rw [abs_of_pos (add_sq_mul_pos hq1_pos hp1_pos ht_pos hs_pos)]; ring
  · right; right; left
    rw [area_P₂_Q₂, ← h2]
    rcases ho1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_of_pos (add_sq_mul_pos hs_pos ht_pos hp1_pos hq1_pos)]; ring
    · rw [abs_of_pos (add_sq_mul_pos ht_pos hs_pos hp1_pos hq1_pos)]; ring
    · rw [abs_of_pos (add_sq_mul_pos hs_pos ht_pos hq1_pos hp1_pos)]; ring
    · rw [abs_of_pos (add_sq_mul_pos ht_pos hs_pos hq1_pos hp1_pos)]; ring
  · rw [area_P₃_Q₃]
    rcases ho1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have he : (s : ℤ) * t * ((p₁ : ℤ) ^ 2 - (q₁ : ℤ) ^ 2) +
          (p₁ : ℤ) * q₁ * ((s : ℤ) ^ 2 - (t : ℤ) ^ 2) =
          -((p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) +
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2)) := by ring
      rw [he, abs_neg, abs_of_pos hUV_pos]
    · right; left
      have he : (t : ℤ) * s * ((p₁ : ℤ) ^ 2 - (q₁ : ℤ) ^ 2) +
          (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
          (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) -
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) := by ring
      rw [he]
    · right; left
      have he : (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) +
          (q₁ : ℤ) * p₁ * ((s : ℤ) ^ 2 - (t : ℤ) ^ 2) =
          -((p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) -
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2)) := by ring
      rw [he, abs_neg]
    · left
      have he : (t : ℤ) * s * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) +
          (q₁ : ℤ) * p₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
          (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) +
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) := by ring
      rw [he, abs_of_pos hUV_pos]
  · rw [area_P₄_Q₄]
    rcases ho1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ho2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; left
      have he : (s : ℤ) * t * ((p₁ : ℤ) ^ 2 - (q₁ : ℤ) ^ 2) -
          (p₁ : ℤ) * q₁ * ((s : ℤ) ^ 2 - (t : ℤ) ^ 2) =
          (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) -
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) := by ring
      rw [he]
    · left
      have he : (t : ℤ) * s * ((p₁ : ℤ) ^ 2 - (q₁ : ℤ) ^ 2) -
          (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
          -((p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) +
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2)) := by ring
      rw [he, abs_neg, abs_of_pos hUV_pos]
    · left
      have he : (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) -
          (q₁ : ℤ) * p₁ * ((s : ℤ) ^ 2 - (t : ℤ) ^ 2) =
          (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) +
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) := by ring
      rw [he, abs_of_pos hUV_pos]
    · right; left
      have he : (t : ℤ) * s * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) -
          (q₁ : ℤ) * p₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
          -((p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) -
            (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2)) := by ring
      rw [he, abs_neg]

private theorem no_sum_in_four {A₁ A₂ A₃ A₄ X Y Z : ℤ}
    (hX : 0 < X) (hY : 0 < Y) (hne : X ≠ Y) (hsum : Z = X + Y)
    (mX : X = A₁ ∨ X = A₂ ∨ X = A₃ ∨ X = A₄)
    (mY : Y = A₁ ∨ Y = A₂ ∨ Y = A₃ ∨ Y = A₄)
    (mZ : Z = A₁ ∨ Z = A₂ ∨ Z = A₃ ∨ Z = A₄)
    (n12_3 : A₁ + A₂ ≠ A₃) (n12_4 : A₁ + A₂ ≠ A₄)
    (n13_2 : A₁ + A₃ ≠ A₂) (n13_4 : A₁ + A₃ ≠ A₄)
    (n14_2 : A₁ + A₄ ≠ A₂) (n14_3 : A₁ + A₄ ≠ A₃)
    (n23_1 : A₂ + A₃ ≠ A₁) (n23_4 : A₂ + A₃ ≠ A₄)
    (n24_1 : A₂ + A₄ ≠ A₁) (n24_3 : A₂ + A₄ ≠ A₃)
    (n34_1 : A₃ + A₄ ≠ A₁) (n34_2 : A₃ + A₄ ≠ A₂) : False := by
  rcases mX with rfl | rfl | rfl | rfl <;>
  rcases mY with rfl | rfl | rfl | rfl <;>
  rcases mZ with rfl | rfl | rfl | rfl <;> omega

private theorem twelve_sum_obstructions {p q p₁ q₁ s t : ℕ} {U V A₁ A₂ A₃ A₄ : ℤ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp1 : p % 4 = 1) (hq1 : q % 4 = 1)
    (hp1_pos : 0 < p₁) (hpq1 : p₁ < q₁) (hc1 : p₁ ^ 2 + q₁ ^ 2 = p ^ 2) (hcop1 : Nat.Coprime p₁ q₁)
    (hs_pos : 0 < s) (hst : s < t) (hc2 : s ^ 2 + t ^ 2 = q ^ 2) (hcop2 : Nat.Coprime s t)
    (hU : U = (p₁ : ℤ) * q₁ * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2))
    (hV : V = (s : ℤ) * t * ((q₁ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2))
    (hA1 : A₁ = U + V) (hA2 : A₂ = |U - V|)
    (hA3 : A₃ = (p₁ : ℤ) * q₁ * ((s : ℤ) ^ 2 + (t : ℤ) ^ 2))
    (hA4 : A₄ = (s : ℤ) * t * ((p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2)) :
    (A₁ + A₂ ≠ A₃ ∧ A₁ + A₂ ≠ A₄) ∧
    (A₁ + A₃ ≠ A₂ ∧ A₁ + A₃ ≠ A₄) ∧
    (A₁ + A₄ ≠ A₂ ∧ A₁ + A₄ ≠ A₃) ∧
    (A₂ + A₃ ≠ A₁ ∧ A₂ + A₃ ≠ A₄) ∧
    (A₂ + A₄ ≠ A₁ ∧ A₂ + A₄ ≠ A₃) ∧
    (A₃ + A₄ ≠ A₁ ∧ A₃ + A₄ ≠ A₂) := by
  have hq1_pos : 0 < q₁ := lt_trans hp1_pos hpq1
  have ht_pos : 0 < t := lt_trans hs_pos hst
  have hp1z : (0 : ℤ) < p₁ := Int.ofNat_pos.mpr hp1_pos
  have hq1z : (p₁ : ℤ) < q₁ := Int.ofNat_lt.mpr hpq1
  have hsz : (0 : ℤ) < s := Int.ofNat_pos.mpr hs_pos
  have htz : (s : ℤ) < t := Int.ofNat_lt.mpr hst
  have hU_pos : 0 < U := hU ▸ mul_pos (mul_pos hp1z (lt_trans hp1z hq1z)) (sub_sq_pos_of_lt hst)
  have hV_pos : 0 < V := hV ▸ mul_pos (mul_pos hsz (lt_trans hsz htz)) (sub_sq_pos_of_lt hpq1)
  have hA3_pos : 0 < A₃ :=
    hA3 ▸ mul_pos (mul_pos hp1z (lt_trans hp1z hq1z)) (sum_sq_pos_of_pos hs_pos ht_pos)
  have hA4_pos : 0 < A₄ :=
    hA4 ▸ mul_pos (mul_pos hsz (lt_trans hsz htz)) (sum_sq_pos_of_pos hp1_pos hq1_pos)
  have hA2_lt_A1 : A₂ < A₁ := by
    rw [hA1, hA2]
    rcases le_or_gt V U with hle | hgt
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hqt_gt : (p₁ : ℤ) * s < (q₁ : ℤ) * t := mul_lt_mul'' hq1z htz hp1z.le hsz.le
  have h34_gt : A₁ < A₃ + A₄ := by
    have id34 : A₃ + A₄ - A₁ = 2 * (p₁ : ℤ) * s * ((q₁ : ℤ) * s + (p₁ : ℤ) * t) := by
      rw [hA1, hA3, hA4, hU, hV]; ring
    have hpos : 0 < 2 * (p₁ : ℤ) * s * ((q₁ : ℤ) * s + (p₁ : ℤ) * t) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hp1z) hsz)
        (add_pos (mul_pos (lt_trans hp1z hq1z) hsz) (mul_pos hp1z (lt_trans hsz htz)))
    linarith
  have h13_gt : A₄ < A₁ + A₃ := by
    have id13 : A₁ + A₃ - A₄ = 2 * (p₁ : ℤ) * t * ((q₁ : ℤ) * t - (p₁ : ℤ) * s) := by
      rw [hA1, hA3, hA4, hU, hV]; ring
    have hpos : 0 < 2 * (p₁ : ℤ) * t * ((q₁ : ℤ) * t - (p₁ : ℤ) * s) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hp1z) (lt_trans hsz htz)) (by linarith)
    linarith
  have h14_gt : A₃ < A₁ + A₄ := by
    have id14 : A₁ + A₄ - A₃ = 2 * (q₁ : ℤ) * s * ((q₁ : ℤ) * t - (p₁ : ℤ) * s) := by
      rw [hA1, hA3, hA4, hU, hV]; ring
    have hpos : 0 < 2 * (q₁ : ℤ) * s * ((q₁ : ℤ) * t - (p₁ : ℤ) * s) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (lt_trans hp1z hq1z)) hsz) (by linarith)
    linarith
  have h2U_A3 : 2 * U ≠ A₃ := hU ▸ hA3 ▸ two_U_ne_A3 hp1_pos hq1_pos hs_pos hcop2
  have h2U_A4 : 2 * U ≠ A₄ :=
    hU ▸ hA4 ▸ two_U_ne_A4 hp hq hp1 hp1_pos hpq1 hc1 hs_pos hst hc2 hcop2
  have h2V_A4 : 2 * V ≠ A₄ := hV ▸ hA4 ▸ two_U_ne_A3 hs_pos ht_pos hp1_pos hcop1
  have h2V_A3 : 2 * V ≠ A₃ :=
    hV ▸ hA3 ▸ two_U_ne_A4 hq hp hq1 hs_pos hst hc2 hp1_pos hpq1 hc1 hcop1
  have hcross_ne := cross_ratio_ne hpq hp1_pos hs_pos hc1 hc2 hcop1 hcop2
  have hps_ne0 : 2 * (p₁ : ℤ) * s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp1z.ne') hsz.ne'
  have hqt_ne0 : 2 * (q₁ : ℤ) * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (lt_trans hp1z hq1z).ne') (lt_trans hsz htz).ne'
  have n12_3 : A₁ + A₂ ≠ A₃ := by
    rw [hA1, hA2]; rcases le_or_gt V U with hle | hgt
    · rw [abs_of_nonneg (by linarith)]; intro h; exact h2U_A3 (by linarith)
    · rw [abs_of_neg (by linarith)]; intro h; exact h2V_A3 (by linarith)
  have n12_4 : A₁ + A₂ ≠ A₄ := by
    rw [hA1, hA2]; rcases le_or_gt V U with hle | hgt
    · rw [abs_of_nonneg (by linarith)]; intro h; exact h2U_A4 (by linarith)
    · rw [abs_of_neg (by linarith)]; intro h; exact h2V_A4 (by linarith)
  have n23_1 : A₂ + A₃ ≠ A₁ := by
    rw [hA1, hA2]; rcases le_or_gt V U with hle | hgt
    · rw [abs_of_nonneg (by linarith)]; intro h; exact h2V_A3 (by linarith)
    · rw [abs_of_neg (by linarith)]; intro h; exact h2U_A3 (by linarith)
  have n24_1 : A₂ + A₄ ≠ A₁ := by
    rw [hA1, hA2]; rcases le_or_gt V U with hle | hgt
    · rw [abs_of_nonneg (by linarith)]; intro h; exact h2V_A4 (by linarith)
    · rw [abs_of_neg (by linarith)]; intro h; exact h2U_A4 (by linarith)
  have n23_4 : A₂ + A₃ ≠ A₄ := by
    rw [hA2]; rcases le_or_gt V U with hle | hgt
    · rw [abs_of_nonneg (by linarith)]; intro h
      have hid : 2 * (q₁ : ℤ) * t * ((p₁ : ℤ) * t - (q₁ : ℤ) * s) = 0 := by
        have : U - V + A₃ - A₄ = 2 * (q₁ : ℤ) * t * ((p₁ : ℤ) * t - (q₁ : ℤ) * s) := by
          rw [hU, hV, hA3, hA4]; ring
        linarith
      exact hcross_ne (by linarith [(mul_eq_zero.mp hid).resolve_left hqt_ne0])
    · rw [abs_of_neg (by linarith)]; intro h
      have hid : 2 * (p₁ : ℤ) * s * ((q₁ : ℤ) * s - (p₁ : ℤ) * t) = 0 := by
        have : -(U - V) + A₃ - A₄ = 2 * (p₁ : ℤ) * s * ((q₁ : ℤ) * s - (p₁ : ℤ) * t) := by
          rw [hU, hV, hA3, hA4]; ring
        linarith
      exact hcross_ne (by linarith [(mul_eq_zero.mp hid).resolve_left hps_ne0])
  have n24_3 : A₂ + A₄ ≠ A₃ := by
    rw [hA2]; rcases le_or_gt V U with hle | hgt
    · rw [abs_of_nonneg (by linarith)]; intro h
      have hid : 2 * (p₁ : ℤ) * s * ((p₁ : ℤ) * t - (q₁ : ℤ) * s) = 0 := by
        have : U - V + A₄ - A₃ = 2 * (p₁ : ℤ) * s * ((p₁ : ℤ) * t - (q₁ : ℤ) * s) := by
          rw [hU, hV, hA3, hA4]; ring
        linarith
      exact hcross_ne (by linarith [(mul_eq_zero.mp hid).resolve_left hps_ne0])
    · rw [abs_of_neg (by linarith)]; intro h
      have hid : 2 * (q₁ : ℤ) * t * ((q₁ : ℤ) * s - (p₁ : ℤ) * t) = 0 := by
        have : -(U - V) + A₄ - A₃ = 2 * (q₁ : ℤ) * t * ((q₁ : ℤ) * s - (p₁ : ℤ) * t) := by
          rw [hU, hV, hA3, hA4]; ring
        linarith
      exact hcross_ne (by linarith [(mul_eq_zero.mp hid).resolve_left hqt_ne0])
  exact ⟨⟨n12_3, n12_4⟩,
         ⟨(lt_trans hA2_lt_A1 (lt_add_of_pos_right A₁ hA3_pos)).ne', h13_gt.ne'⟩,
         ⟨(lt_trans hA2_lt_A1 (lt_add_of_pos_right A₁ hA4_pos)).ne', h14_gt.ne'⟩,
         ⟨n23_1, n23_4⟩, ⟨n24_1, n24_3⟩,
         ⟨h34_gt.ne', (lt_trans hA2_lt_A1 h34_gt).ne'⟩⟩

/-- No three ordered positive Pythagorean pairs on `p * q` (`p ≠ q` primes `≡ 1 (mod 4)`) with
`r₁ * w₁ ≠ r₂ * w₂` satisfy `r₃ * w₃ = r₁ * w₁ + r₂ * w₂`. -/
theorem no_three_pythagorean_sum_distinct_split_semiprime {p q r₁ w₁ r₂ w₂ r₃ w₃ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1)
    (ht1 : 0 < r₁ ∧ r₁ < w₁ ∧ r₁ ^ 2 + w₁ ^ 2 = (p * q) ^ 2)
    (ht2 : 0 < r₂ ∧ r₂ < w₂ ∧ r₂ ^ 2 + w₂ ^ 2 = (p * q) ^ 2)
    (ht3 : 0 < r₃ ∧ r₃ < w₃ ∧ r₃ ^ 2 + w₃ ^ 2 = (p * q) ^ 2)
    (hne12 : r₁ * w₁ ≠ r₂ * w₂) (hsum : r₃ * w₃ = r₁ * w₁ + r₂ * w₂) : False := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, hsq₁, hsq₂, hareas⟩ :=
    semiprime_pythagorean_areas_mem_twoPrimeAreas hp hq hpq hp1 hq1
  obtain ⟨p₁, q₁, hp1_pos, hpq1, hc1, hcop1, ho1⟩ :=
    ordered_coprime_legs_of_prime_sq hp hp1 ha₁ hb₁ hsq₁
  obtain ⟨s, t, hs_pos, hst, hc2, hcop2, ho2⟩ :=
    ordered_coprime_legs_of_prime_sq hq hq1 ha₂ hb₂ hsq₂
  rcases ht1 with ⟨hr1, hrw1, hsq_rw1⟩
  rcases ht2 with ⟨hr2, hrw2, hsq_rw2⟩
  rcases ht3 with ⟨hr3, hrw3, hsq_rw3⟩
  have m1 := mem_ordered_four_of_mem_twoPrimeAreas hp1_pos hpq1 hs_pos hst hsq₁ hsq₂ ho1 ho2
    (hareas r₁ w₁ hr1 hrw1 hsq_rw1)
  have m2 := mem_ordered_four_of_mem_twoPrimeAreas hp1_pos hpq1 hs_pos hst hsq₁ hsq₂ ho1 ho2
    (hareas r₂ w₂ hr2 hrw2 hsq_rw2)
  have m3 := mem_ordered_four_of_mem_twoPrimeAreas hp1_pos hpq1 hs_pos hst hsq₁ hsq₂ ho1 ho2
    (hareas r₃ w₃ hr3 hrw3 hsq_rw3)
  obtain ⟨⟨n12_3, n12_4⟩, ⟨n13_2, n13_4⟩, ⟨n14_2, n14_3⟩,
          ⟨n23_1, n23_4⟩, ⟨n24_1, n24_3⟩, ⟨n34_1, n34_2⟩⟩ :=
    twelve_sum_obstructions hp hq hpq hp1 hq1 hp1_pos hpq1 hc1 hcop1 hs_pos hst hc2 hcop2
      rfl rfl rfl rfl rfl rfl
  have hX : (0 : ℤ) < ((r₁ * w₁ : ℕ) : ℤ) :=
    Int.ofNat_pos.mpr (Nat.mul_pos hr1 (lt_trans hr1 hrw1))
  have hY : (0 : ℤ) < ((r₂ * w₂ : ℕ) : ℤ) :=
    Int.ofNat_pos.mpr (Nat.mul_pos hr2 (lt_trans hr2 hrw2))
  have hneZ : ((r₁ * w₁ : ℕ) : ℤ) ≠ ((r₂ * w₂ : ℕ) : ℤ) := fun h =>
    hne12 (Nat.cast_injective h)
  exact no_sum_in_four hX hY hneZ (by rw [← Nat.cast_add, hsum]) m1 m2 m3
    n12_3 n12_4 n13_2 n13_4 n14_2 n14_3 n23_1 n23_4 n24_1 n24_3 n34_1 n34_2

/-! ## Part II: Inert/Even Scaling Descent on `IsHourglassSevenSquares` -/

private theorem pos_of_mul_pos_left {a b : ℤ} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  by_contra hle
  have hb : b ≤ 0 := not_lt.mp hle
  have hnp : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hb
  linarith

private theorem inert_dvd_antipodal_pair {r c' : ℕ} (hr : Nat.Prime r)
    (hr_inert : r = 2 ∨ r % 4 = 3) {x_val z_val : ℤ}
    (hsum : x_val + z_val = 2 * ((r * c' : ℕ) : ℤ) ^ 2)
    (hx : IsPosSquare x_val) (hz : IsPosSquare z_val) :
    (∃ x' : ℤ, 0 < x' ^ 2 ∧ x_val = (r : ℤ) ^ 2 * x' ^ 2) ∧
    (∃ z' : ℤ, 0 < z' ^ 2 ∧ z_val = (r : ℤ) ^ 2 * z' ^ 2) := by
  rcases hx with ⟨hx_pos, rx, rfl⟩
  rcases hz with ⟨hz_pos, rz, rfl⟩
  have hdvd_c : (r : ℤ) ∣ ((r * c' : ℕ) : ℤ) := ⟨c', by push_cast; ring⟩
  have hlegs : (r : ℤ) ∣ rx ∧ (r : ℤ) ∣ rz := by
    rcases hr_inert with rfl | hr3
    · exact even_center_dvd_legs rx _ rz hsum hdvd_c
    · exact prime_three_mod_four_dvd_three_ap_legs hr hr3 rx _ rz hsum hdvd_c
  rcases hlegs with ⟨⟨x', rfl⟩, ⟨z', rfl⟩⟩
  have hr2_pos : (0 : ℤ) < (r : ℤ) ^ 2 := pow_pos (Int.ofNat_pos.mpr hr.pos) 2
  have hex : ((r : ℤ) * x') ^ 2 = (r : ℤ) ^ 2 * x' ^ 2 := by ring
  have hez : ((r : ℤ) * z') ^ 2 = (r : ℤ) ^ 2 * z' ^ 2 := by ring
  exact ⟨⟨x', pos_of_mul_pos_left hr2_pos (hex ▸ hx_pos), hex⟩,
         ⟨z', pos_of_mul_pos_left hr2_pos (hez ▸ hz_pos), hez⟩⟩

/-- **Inert/Even Scaling Descent for Boyer's Magic Hourglass.**
If `r = 2` or `r % 4 = 3` is a prime dividing `c` (`c = r * c'`), then any hourglass `7-of-9`
magic square with `AllDistinct` and center `c²` descends via division by `r²` to an hourglass
`7-of-9` magic square with `AllDistinct` and center `c'²`. -/
theorem hourglass_inert_prime_descent {S : Square3x3} {M : ℤ}
    (hM : IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S)
    {r c' : ℕ} (hr : Nat.Prime r) (hr_inert : r = 2 ∨ r % 4 = 3) (hc' : 0 < c')
    (hcen : S.a11 = ((r * c' : ℕ) : ℤ) ^ 2) :
    ∃ S' : Square3x3,
      IsMagicSum S' (3 * (c' : ℤ) ^ 2) ∧ AllDistinct S' ∧
      IsHourglassSevenSquares S' ∧ S'.a11 = (c' : ℤ) ^ 2 := by
  have hM3 : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  rcases hM with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  rcases hhg with ⟨hq00, hq01, hq02, _, hq20, hq21, hq22⟩
  obtain ⟨⟨x00, hx00_pos, he00⟩, ⟨x22, hx22_pos, he22⟩⟩ :=
    inert_dvd_antipodal_pair hr hr_inert (by linarith) hq00 hq22
  obtain ⟨⟨x02, hx02_pos, he02⟩, ⟨x20, hx20_pos, he20⟩⟩ :=
    inert_dvd_antipodal_pair hr hr_inert (by linarith) hq02 hq20
  obtain ⟨⟨x21, hx21_pos, he21⟩, ⟨x01, hx01_pos, he01⟩⟩ :=
    inert_dvd_antipodal_pair hr hr_inert (by linarith) hq21 hq01
  have he11 : S.a11 = (r : ℤ) ^ 2 * (c' : ℤ) ^ 2 := by
    rw [hcen]; push_cast; ring
  let y10 : ℤ := 3 * (c' : ℤ) ^ 2 - x00 ^ 2 - x20 ^ 2
  let y12 : ℤ := 3 * (c' : ℤ) ^ 2 - x02 ^ 2 - x22 ^ 2
  have he10 : S.a10 = (r : ℤ) ^ 2 * y10 := by
    dsimp [y10]; linarith
  have he12 : S.a12 = (r : ℤ) ^ 2 * y12 := by
    dsimp [y12]; linarith
  let S' : Square3x3 :=
    { a00 := x00 ^ 2, a01 := x01 ^ 2, a02 := x02 ^ 2,
      a10 := y10,     a11 := (c' : ℤ) ^ 2, a12 := y12,
      a20 := x20 ^ 2, a21 := x21 ^ 2, a22 := x22 ^ 2 }
  have hlist : S.toList = S'.toList.map (fun e => (r : ℤ) ^ 2 * e) := by
    unfold Square3x3.toList
    dsimp [S']
    rw [he00, he01, he02, he10, he11, he12, he20, he21, he22]
  have hd' : AllDistinct S' := by
    unfold AllDistinct at hd ⊢
    rw [hlist] at hd
    exact List.Nodup.of_map _ hd
  have hr2_ne0 : (r : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr.ne_zero)
  have hmagic' : IsMagicSum S' (3 * (c' : ℤ) ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply mul_left_cancel₀ hr2_ne0 <;> dsimp [S'] <;> linarith
  have hc'_sq_pos : (0 : ℤ) < (c' : ℤ) ^ 2 := pow_pos (Int.ofNat_pos.mpr hc') 2
  refine ⟨S', hmagic', hd',
    ⟨⟨hx00_pos, x00, rfl⟩, ⟨hx01_pos, x01, rfl⟩, ⟨hx02_pos, x02, rfl⟩,
     ⟨hc'_sq_pos, c', rfl⟩, ⟨hx20_pos, x20, rfl⟩, ⟨hx21_pos, x21, rfl⟩,
     ⟨hx22_pos, x22, rfl⟩⟩, rfl⟩

/-- **Split-Only Divisor Reduction for Boyer's Magic Hourglass.**
Every hourglass `7-of-9` magic square with `AllDistinct` and center `c²` (`0 < c`) descends to a
divisor `c₀ ∣ c` (`0 < c₀`) all of whose prime factors satisfy `p % 4 = 1`. -/
theorem exists_split_only_hourglass_divisor :
    ∀ c : ℕ, 0 < c → ∀ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) → AllDistinct S → IsHourglassSevenSquares S →
      S.a11 = (c : ℤ) ^ 2 →
      ∃ S₀ : Square3x3, ∃ c₀ : ℕ,
        0 < c₀ ∧ c₀ ∣ c ∧ (∀ p : ℕ, Nat.Prime p → p ∣ c₀ → p % 4 = 1) ∧
        (∃ M₀ : ℤ, IsMagicSum S₀ M₀) ∧ AllDistinct S₀ ∧
        IsHourglassSevenSquares S₀ ∧ S₀.a11 = (c₀ : ℤ) ^ 2 := by
  intro c
  induction' c using Nat.strong_induction_on with c ih
  intro hc S hM hd hhg hcen
  by_cases hex : ∃ r : ℕ, Nat.Prime r ∧ r ∣ c ∧ r % 4 ≠ 1
  · obtain ⟨r, hr, ⟨c', rfl⟩, hr4⟩ := hex
    have hc' : 0 < c' := by
      rcases eq_or_ne c' 0 with rfl | hne
      · simp at hc
      · exact Nat.pos_of_ne_zero hne
    have hlt : c' < r * c' := lt_mul_of_one_lt_left hc' hr.one_lt
    have hr_inert : r = 2 ∨ r % 4 = 3 := by
      rcases hr.eq_two_or_odd with rfl | hodd
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    rcases hM with ⟨M, hmagic⟩
    obtain ⟨S', hmagic', hd', hhg', hcen'⟩ :=
      hourglass_inert_prime_descent hmagic hd hhg hr hr_inert hc' hcen
    obtain ⟨S₀, c₀, hc₀, hdvd₀, hmod₀, hM₀, hd₀, hhg₀, hcen₀⟩ :=
      ih c' hlt hc' S' ⟨_, hmagic'⟩ hd' hhg' hcen'
    exact ⟨S₀, c₀, hc₀, dvd_trans hdvd₀ ⟨r, mul_comm r c'⟩, hmod₀, hM₀, hd₀, hhg₀, hcen₀⟩
  · push_neg at hex
    exact ⟨S, c, hc, dvd_rfl, hex, hM, hd, hhg, hcen⟩

/-! ## Part III: Unconditional Hourglass Impossibility Families and Lower Bounds -/

/-- No hourglass `7-of-9` magic square with `AllDistinct` has center `1`. -/
theorem no_hourglass_seven_squares_center_one (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ 1 := by
  intro hcen
  obtain ⟨p₁, q₁, _, _, _, _, ⟨hp1, hpq1, hc1⟩, -⟩ :=
    hourglass_gives_three_pythagorean_sum S hM hd hhg 1 (by decide) (by simp [hcen])
  have hq_ge : 2 ≤ q₁ := by omega
  have hq2 : 4 ≤ q₁ ^ 2 := Nat.pow_le_pow_left hq_ge 2
  omega

/-- **Prime-Power Center Impossibility for Boyer's Magic Hourglass.**
For every prime `p` and exponent `k : ℕ`, no hourglass `7-of-9` magic square with `AllDistinct`
has center `((p ^ k : ℕ) : ℤ) ^ 2`. -/
theorem no_hourglass_seven_squares_prime_power_center (p k : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2 := by
  intro hcen
  obtain ⟨S₀, c₀, hc₀, hdvd₀, hmod₀, hM₀, hd₀, hhg₀, hcen₀⟩ :=
    exists_split_only_hourglass_divisor (p ^ k) (pow_pos hp.pos k) S hM hd hhg hcen
  by_cases hc0_1 : c₀ = 1
  · subst hc0_1
    exact no_hourglass_seven_squares_center_one S₀ hM₀ hd₀ hhg₀ (by simp [hcen₀])
  · obtain ⟨r, hr, hrc0⟩ := Nat.exists_prime_and_dvd hc0_1
    have hrp : r = p :=
      (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow (dvd_trans hrc0 hdvd₀))).resolve_left hr.ne_one
    have hp1 : p % 4 = 1 := hrp ▸ hmod₀ r hr hrc0
    obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ht1, ht2, ht3, ⟨hne12, _, _⟩, hsum⟩ :=
      hourglass_gives_three_pythagorean_sum S hM hd hhg (p ^ k) (pow_pos hp.pos k) hcen
    exact no_three_pythagorean_sum_split_prime_power hp hp1 ht1 ht2 ht3 hne12 hsum

/-- Special case `k = 1`: no hourglass `7-of-9` magic square with `AllDistinct` has prime-squared
center `(p : ℤ) ^ 2`. -/
theorem no_hourglass_seven_squares_prime_center (p : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ (p : ℤ) ^ 2 := by
  intro hcen
  exact no_hourglass_seven_squares_prime_power_center p 1 hp S hM hd hhg (by simp [hcen])

/-- **Divisor-Closed Inert-Scaled Prime-Power Impossibility for Boyer's Magic Hourglass.**
If `n : ℕ` has no prime divisor `≡ 1 (mod 4)`, `p` is prime, and `c ∣ n * p ^ k`, no hourglass
`7-of-9` magic square with `AllDistinct` has center `(c : ℤ) ^ 2`. -/
theorem no_hourglass_seven_squares_dvd_inert_mul_prime_pow_center {c n p k : ℕ}
    (hn : ∀ r : ℕ, Nat.Prime r → r ∣ n → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hdvd : c ∣ n * p ^ k)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have ha11 : 0 < S.a11 := hhg.2.2.2.1.1
    norm_num at hcen; linarith
  · obtain ⟨S₀, c₀, hc₀, hdvd_c, hmod₀, hM₀, hd₀, hhg₀, hcen₀⟩ :=
      exists_split_only_hourglass_divisor c hc_pos S hM hd hhg hcen
    have hcop : Nat.Coprime c₀ n :=
      Nat.coprime_of_dvd fun r hr hrc0 hrn => hn r hr hrn (hmod₀ r hr hrc0)
    have hdvd_pk : c₀ ∣ p ^ k := hcop.dvd_of_dvd_mul_left (dvd_trans hdvd_c hdvd)
    obtain ⟨q, j, hq, hc0_eq⟩ := exists_prime_pow_of_subsingleton_prime_dvd c₀ hc₀.ne'
      (fun q₁ q₂ hq₁ hq₂ d₁ d₂ => by
        have e₁ := (hp.eq_one_or_self_of_dvd q₁ (hq₁.dvd_of_dvd_pow (dvd_trans d₁ hdvd_pk))).resolve_left hq₁.ne_one
        have e₂ := (hp.eq_one_or_self_of_dvd q₂ (hq₂.dvd_of_dvd_pow (dvd_trans d₂ hdvd_pk))).resolve_left hq₂.ne_one
        exact e₁.trans e₂.symm)
    subst hc0_eq
    exact no_hourglass_seven_squares_prime_power_center q j hq S₀ hM₀ hd₀ hhg₀ hcen₀

/-- **Infinite `2 ^ a * m * p ^ k` Prime-Power Family Impossibility for Boyer's Magic Hourglass.** -/
theorem no_hourglass_seven_squares_two_pow_inert_prime_pow_center (a m p k : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) (hp : Nat.Prime p)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
  · intro hcen
    have ha11 : 0 < S.a11 := hhg.2.2.2.1.1
    simp at hcen; linarith
  · refine no_hourglass_seven_squares_dvd_inert_mul_prime_pow_center
      (n := 2 ^ a * m) ?_ hp dvd_rfl S hM hd hhg
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hr2 | hrm
    · have hr_eq_2 : r = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
      subst hr_eq_2; decide
    · have hr3 := hm r hr hrm; omega

private theorem dvd_mul_primes_cases {d p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : d ∣ p * q) : d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd d p) (Nat.gcd_dvd_right d p) with hg1 | hgp
  · have hcop : Nat.Coprime d p := hg1
    rcases hq.eq_one_or_self_of_dvd d (hcop.dvd_of_dvd_mul_left hd) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨d', rfl⟩ : p ∣ d := hgp ▸ Nat.gcd_dvd_left d p
    rcases hq.eq_one_or_self_of_dvd d' ((mul_dvd_mul_iff_left hp.ne_zero).mp hd) with rfl | rfl
    · exact Or.inr (Or.inl (mul_one p))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- **Semiprime Center Impossibility for Boyer's Magic Hourglass.**
For **any** two primes `p, q : ℕ` (equal or distinct, split, inert, or `2`), no hourglass `7-of-9`
magic square with `AllDistinct` has center `((p * q : ℕ) : ℤ) ^ 2`. -/
theorem no_hourglass_seven_squares_semiprime_center (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 := by
  intro hcen
  by_cases hpq : p = q
  · subst hpq
    have hsq : p * p = p ^ 2 := (sq p).symm
    rw [hsq] at hcen
    exact no_hourglass_seven_squares_prime_power_center p 2 hp S hM hd hhg hcen
  · obtain ⟨S₀, c₀, _hc₀, hdvd₀, hmod₀, hM₀, hd₀, hhg₀, hcen₀⟩ :=
      exists_split_only_hourglass_divisor (p * q) (mul_pos hp.pos hq.pos) S hM hd hhg hcen
    rcases dvd_mul_primes_cases hp hq hdvd₀ with hc0 | hc0 | hc0 | hc0
    · rw [hc0] at hcen₀
      exact no_hourglass_seven_squares_center_one S₀ hM₀ hd₀ hhg₀ (by simp [hcen₀])
    · rw [hc0] at hcen₀
      exact no_hourglass_seven_squares_prime_center p hp S₀ hM₀ hd₀ hhg₀ hcen₀
    · rw [hc0] at hcen₀
      exact no_hourglass_seven_squares_prime_center q hq S₀ hM₀ hd₀ hhg₀ hcen₀
    · rw [hc0] at hcen₀ hmod₀
      have hp1 : p % 4 = 1 := hmod₀ p hp (dvd_mul_right p q)
      have hq1 : q % 4 = 1 := hmod₀ q hq (dvd_mul_left q p)
      obtain ⟨r₁, w₁, r₂, w₂, r₃, w₃, ht1, ht2, ht3, ⟨hne12, _, _⟩, hsum⟩ :=
        hourglass_gives_three_pythagorean_sum S₀ hM₀ hd₀ hhg₀ (p * q) (mul_pos hp.pos hq.pos) hcen₀
      exact no_three_pythagorean_sum_distinct_split_semiprime
        hp hq hpq hp1 hq1 ht1 ht2 ht3 hne12 hsum

/-- **Divisor-Closed Inert-Scaled Semiprime Impossibility for Boyer's Magic Hourglass.**
If `n : ℕ` has no prime divisor `≡ 1 (mod 4)` and `p, q` are primes, then for every `c ∣ n * (p * q)`,
no hourglass `7-of-9` magic square with `AllDistinct` has center `(c : ℤ) ^ 2`. -/
theorem no_hourglass_seven_squares_dvd_inert_mul_semiprime_center {c n p q : ℕ}
    (hn : ∀ r : ℕ, Nat.Prime r → r ∣ n → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hdvd : c ∣ n * (p * q))
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have ha11 : 0 < S.a11 := hhg.2.2.2.1.1
    norm_num at hcen; linarith
  · obtain ⟨S₀, c₀, _hc₀, hdvd_c, hmod₀, hM₀, hd₀, hhg₀, hcen₀⟩ :=
      exists_split_only_hourglass_divisor c hc_pos S hM hd hhg hcen
    have hcop : Nat.Coprime c₀ n :=
      Nat.coprime_of_dvd fun r hr hrc0 hrn => hn r hr hrn (hmod₀ r hr hrc0)
    have hdvd_pq : c₀ ∣ p * q := hcop.dvd_of_dvd_mul_left (dvd_trans hdvd_c hdvd)
    rcases dvd_mul_primes_cases hp hq hdvd_pq with hc0 | hc0 | hc0 | hc0 <;> rw [hc0] at hcen₀
    · exact no_hourglass_seven_squares_center_one S₀ hM₀ hd₀ hhg₀ (by simp [hcen₀])
    · exact no_hourglass_seven_squares_prime_center p hp S₀ hM₀ hd₀ hhg₀ hcen₀
    · exact no_hourglass_seven_squares_prime_center q hq S₀ hM₀ hd₀ hhg₀ hcen₀
    · exact no_hourglass_seven_squares_semiprime_center p q hp hq S₀ hM₀ hd₀ hhg₀ hcen₀

/-- **Infinite `2 ^ a * m * p * q` Semiprime Family Impossibility for Boyer's Magic Hourglass.** -/
theorem no_hourglass_seven_squares_two_pow_inert_semiprime_center (a m p q : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
  · intro hcen
    have ha11 : 0 < S.a11 := hhg.2.2.2.1.1
    simp at hcen; linarith
  · refine no_hourglass_seven_squares_dvd_inert_mul_semiprime_center
      (n := 2 ^ a * m) ?_ hp hq (by rw [mul_assoc]) S hM hd hhg
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hr2 | hrm
    · have hr_eq_2 : r = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
      subst hr_eq_2; decide
    · have hr3 := hm r hr hrm; omega

/-- **Unconditional `325 ≤ c` Lower Bound on Boyer's Magic Hourglass Center Root.**
Every hourglass `7-of-9` magic square with `AllDistinct` and center `c²` satisfies `325 ≤ c`
(`Ω_{1 mod 4}(c) ≥ 3`, with minimal surviving root `5² × 13 = 325`). -/
theorem hourglass_center_root_ge_325 (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 325 ≤ c := by
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · have ha11 : 0 < S.a11 := hhg.2.2.2.1.1
      norm_num at hcen; linarith
    · exact hpos
  obtain ⟨S₀, c₀, hc₀, hdvd_c, hmod₀, hM₀, hd₀, hhg₀, hcen₀⟩ :=
    exists_split_only_hourglass_divisor c hc_pos S hM hd hhg hcen
  have hnot_pp : ∀ p k : ℕ, Nat.Prime p → c₀ ≠ p ^ k := fun p k hp heq =>
    no_hourglass_seven_squares_prime_power_center p k hp S₀ hM₀ hd₀ hhg₀ (heq ▸ hcen₀)
  obtain ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hne⟩ :=
    exists_two_distinct_prime_divisors_of_not_prime_pow hc₀.ne' hnot_pp
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  obtain ⟨r, hr_eq⟩ : p₁ * p₂ ∣ c₀ := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hr_ne0 : r ≠ 0 := by
    intro hr0; rw [hr0, mul_zero] at hr_eq; exact hc₀.ne' hr_eq
  have hr_ne1 : r ≠ 1 := by
    intro hr1; rw [hr1, mul_one] at hr_eq
    exact no_hourglass_seven_squares_semiprime_center p₁ p₂ hp₁ hp₂ S₀ hM₀ hd₀ hhg₀ (hr_eq ▸ hcen₀)
  obtain ⟨p₃, hp₃, hd₃⟩ := Nat.exists_prime_and_dvd hr_ne1
  have hp₃_c0 : p₃ ∣ c₀ := hr_eq ▸ dvd_mul_of_dvd_right hd₃ (p₁ * p₂)
  have h5_p3 : 5 ≤ p₃ := five_le_of_prime_one_mod_four hp₃ (hmod₀ p₃ hp₃ hp₃_c0)
  have h5_r : 5 ≤ r := le_trans h5_p3 (Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne0) hd₃)
  have h65_p12 : 65 ≤ p₁ * p₂ := mul_ge_65_of_distinct_primes_one_mod_four
    hp₁ hp₂ (hmod₀ p₁ hp₁ hd₁) (hmod₀ p₂ hp₂ hd₂) hne
  have h325_c0 : 325 ≤ c₀ := by
    calc 325 = 65 * 5 := by norm_num
      _ ≤ (p₁ * p₂) * r := Nat.mul_le_mul h65_p12 h5_r
      _ = c₀ := hr_eq.symm
  exact le_trans h325_c0 (Nat.le_of_dvd hc_pos hdvd_c)

/-- **Unconditional Center Entry Lower Bound (`105625 ≤ S.a11`) for Boyer's Magic Hourglass.** -/
theorem hourglass_center_entry_ge_105625 (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S) :
    105625 ≤ S.a11 := by
  obtain ⟨_, r, hr_sq⟩ := hhg.2.2.2.1
  have hcen : S.a11 = (r.natAbs : ℤ) ^ 2 := by rw [hr_sq, Int.natAbs_sq]
  have h325 : 325 ≤ r.natAbs := hourglass_center_root_ge_325 S hM hd hhg r.natAbs hcen
  have hsq : 325 ^ 2 ≤ r.natAbs ^ 2 := Nat.pow_le_pow_left h325 2
  have hsqZ : (325 : ℤ) ^ 2 ≤ (r.natAbs : ℤ) ^ 2 := by exact_mod_cast hsq
  linarith

/-- **Unconditional Magic Sum Lower Bound (`316875 ≤ M`) for Boyer's Magic Hourglass.** -/
theorem hourglass_magic_sum_ge_316875 (S : Square3x3) (M : ℤ)
    (hM : IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S) :
    316875 ≤ M := by
  have hM3 : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  have ha11 := hourglass_center_entry_ge_105625 S ⟨M, hM⟩ hd hhg
  linarith

end MagicSquared.Literature.HourglassSemiprimeImpossibility
