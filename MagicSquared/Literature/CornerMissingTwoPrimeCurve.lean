import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.Ultrametric
import MagicSquared.Gaussian.TwoPrimeAreaIdentities
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SemiprimeCenterImpossibility
import MagicSquared.Descent.FermatDiffFourth
import MagicSquared.Elliptic.OneAndTwoNotCongruent
import MagicSquared.Literature.MorgensternBremnerParam
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Opposite-Corner-Missing 7-of-9 Magic Squares: Prime-Power Impossibility & Two-Prime Curves

This file analyzes Boyer's open opposite-corner-missing `7-of-9` magic square configuration
(`IsCornerMissingSevenSquares`, Buell 1999 & Boyer's Multimagie):

1. **Inert/Even Scaling Descent & Prime-Power Impossibility**: Any prime `r = 2` or `r % 4 = 3`
   dividing `c` (`S.a11 = c²`) divides all 9 entries by `r²` (`cornerMissing_scale_down_inert`).
   Combined with `Ultrametric.vp_add_eq_min_of_ne` on `2 * y₁ = y₂ ± y₃`, this unconditionally
   excludes all prime-power centers `(p ^ k)²` and all `(2 ^ a * m * p ^ k)²` centers, forcing every
   center root `c` to have at least two distinct prime divisors `≡ 1 (mod 4)` (`65 ≤ c`).
2. **Rank-0 Infinite Descent on `s² + t² = q² ∧ s² + 9 * t² = p²` (`no_pos_sq_add_and_nine_sq_add`)**:
   Elementary 3-descent + 4-variable `(α, β, γ, δ)` mod-8 Fermat descent proves unconditionally
   that `s² + t² = q² ∧ s² + 9 * t² = p²` has no positive integer solutions (Cremona `24a1`).
3. **Complete 36-Branch Semiprime Classification (`semiprime_cornerMissing_reduces_to_quartic_curve`)**:
   Across all 36 candidate equations `y₂ ± y₃ = 2 * y₁` on `twoPrimeAreas`, 31/36 are
   unconditionally impossible (21 sign-definite, 1 Fermat `a⁴ - b⁴ = c²`, and 9 Cremona-`24a1`
   `s² + 9t² = z²` branches — eliminating every 3-subset containing both scaled-factor triangles!),
   while the remaining 5 branches collapse onto the single genus-3 quartic-Pythagorean curve
   `s² + t² = r² ∧ s⁴ - 3 * s² * t² + 4 * t⁴ = z²` (`r ∈ {p, q}`).
-/

namespace MagicSquared.Literature.CornerMissingTwoPrimeCurve

open MagicSquared.Ultrametric
open MagicSquared.Gaussian.TwoPrimeAreaIdentities
open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SemiprimeCenterImpossibility
open MagicSquared.Descent.FermatDiffFourth
open MagicSquared.Elliptic.OneAndTwoNotCongruent
open MagicSquared.Literature.MorgensternBremnerParam

/-! ## 1. Inert/Even Scaling Descent and Prime-Power Impossibility -/

private theorem inert_three_ap_eq {p : ℕ} (hp : Nat.Prime p) (hi : p = 2 ∨ p % 4 = 3)
    (k : ℕ) : ∀ x z : ℕ, x ^ 2 + z ^ 2 = 2 * (p ^ k) ^ 2 → x = z := by
  induction k with
  | zero =>
    intro x z h
    have hx : x ≤ 1 := by by_contra!; nlinarith
    have hz : z ≤ 1 := by by_contra!; nlinarith
    omega
  | succ k ih =>
    intro x z h
    have hZ : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (((p ^ (k + 1) : ℕ) : ℤ)) ^ 2 := by exact_mod_cast h
    have hdvdC : (p : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.succ_ne_zero k))
    have hlegs : (p : ℤ) ∣ (x : ℤ) ∧ (p : ℤ) ∣ (z : ℤ) := by
      rcases hi with rfl | hp3
      · exact even_center_dvd_legs (x : ℤ) _ (z : ℤ) hZ (by simpa using hdvdC)
      · exact prime_three_mod_four_dvd_three_ap_legs hp hp3 (x : ℤ) _ (z : ℤ) hZ hdvdC
    obtain ⟨x', rfl⟩ : p ∣ x := Int.natCast_dvd_natCast.mp hlegs.1
    obtain ⟨z', rfl⟩ : p ∣ z := Int.natCast_dvd_natCast.mp hlegs.2
    have hsub : x' ^ 2 + z' ^ 2 = 2 * (p ^ k) ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        (by calc p ^ 2 * (x' ^ 2 + z' ^ 2) = (p * x') ^ 2 + (p * z') ^ 2 := by ring
          _ = 2 * (p ^ (k + 1)) ^ 2 := h
          _ = p ^ 2 * (2 * (p ^ k) ^ 2) := by rw [pow_succ']; ring)
    rw [ih x' z' hsub]

private theorem inert_dvd_pair_of_ap {r c : ℕ} (hr : Nat.Prime r) (hi : r = 2 ∨ r % 4 = 3)
    (hrc : r ∣ c) {x z : ℤ} (hx : IsPosSquare x) (hz : IsPosSquare z)
    (hap : x + z = 2 * (c : ℤ) ^ 2) : (r : ℤ) ^ 2 ∣ x ∧ (r : ℤ) ^ 2 ∣ z := by
  rcases hx with ⟨_, rx, rfl⟩; rcases hz with ⟨_, rz, rfl⟩
  have hdvdC : (r : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hrc
  have hlegs : (r : ℤ) ∣ rx ∧ (r : ℤ) ∣ rz := by
    rcases hi with rfl | hr3
    · exact even_center_dvd_legs rx c rz hap (by simpa using hdvdC)
    · exact prime_three_mod_four_dvd_three_ap_legs hr hr3 rx c rz hap hdvdC
  rcases hlegs with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  exact ⟨⟨u ^ 2, by ring⟩, ⟨v ^ 2, by ring⟩⟩

/-- Scaling descent for `IsCornerMissingSevenSquares`: any prime `r = 2` or `r % 4 = 3` dividing `c`
divides every entry of `S` by `r²`, producing a scaled witness at `(c / r)²`. -/
theorem cornerMissing_scale_down_inert {S : Square3x3} {M : ℤ} {c r : ℕ}
    (hM : IsMagicSum S M) (hd : AllDistinct S) (hcm : IsCornerMissingSevenSquares S)
    (hcen : S.a11 = (c : ℤ) ^ 2) (hr : Nat.Prime r) (hi : r = 2 ∨ r % 4 = 3) (hrc : r ∣ c) :
    ∃ S' : Square3x3, (∃ M' : ℤ, IsMagicSum S' M') ∧ AllDistinct S' ∧
      IsCornerMissingSevenSquares S' ∧ S'.a11 = ((c / r : ℕ) : ℤ) ^ 2 := by
  have hMc : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  rcases hM with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  rcases hcm with ⟨hq01, hq02, hq10, _, hq12, hq20, hq21⟩
  obtain ⟨⟨q02, e02⟩, ⟨q20, e20⟩⟩ := inert_dvd_pair_of_ap hr hi hrc hq02 hq20 (by linarith)
  obtain ⟨⟨q21, e21⟩, ⟨q01, e01⟩⟩ := inert_dvd_pair_of_ap hr hi hrc hq21 hq01 (by linarith)
  obtain ⟨⟨q12, e12⟩, ⟨q10, e10⟩⟩ := inert_dvd_pair_of_ap hr hi hrc hq12 hq10 (by linarith)
  obtain ⟨c', hc'⟩ := hrc
  have hc_div : c / r = c' := Nat.mul_div_right c' hr.pos
  have e11 : S.a11 = (r : ℤ) ^ 2 * (c' : ℤ) ^ 2 := by rw [hcen, hc']; push_cast; ring
  have e00 : S.a00 = (r : ℤ) ^ 2 * (3 * (c' : ℤ) ^ 2 - q01 - q02) := by linarith
  have e22 : S.a22 = (r : ℤ) ^ 2 * (3 * (c' : ℤ) ^ 2 - q20 - q21) := by linarith
  let S' : Square3x3 :=
    ⟨3 * (c' : ℤ) ^ 2 - q01 - q02, q01, q02, q10, (c' : ℤ) ^ 2, q12, q20, q21,
     3 * (c' : ℤ) ^ 2 - q20 - q21⟩
  have hr2_pos : (0 : ℤ) < (r : ℤ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hr.pos)
  have hlist : S.toList = S'.toList.map (fun x => (r : ℤ) ^ 2 * x) := by
    simp only [Square3x3.toList, S', List.map_cons, List.map_nil,
      e00, e01, e02, e10, e11, e12, e20, e21, e22]
  have hpsq : ∀ {x q : ℤ}, IsPosSquare x → x = (r : ℤ) ^ 2 * q → IsPosSquare q := by
    rintro x q ⟨hx, s, rfl⟩ heq
    have hq_pos : 0 < q := pos_of_mul_pos_right (heq ▸ hx) (le_of_lt hr2_pos)
    obtain ⟨t, rfl⟩ : (r : ℤ) ∣ s := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨q, heq⟩
    exact ⟨hq_pos, t, mul_left_cancel₀ (ne_of_gt hr2_pos)
      (by calc (r : ℤ) ^ 2 * q = ((r : ℤ) * t) ^ 2 := heq.symm
        _ = (r : ℤ) ^ 2 * t ^ 2 := by ring)⟩
  have hc'_pos : 0 < c' := by
    rcases eq_or_ne c' 0 with rfl | hne
    · simp at hc'; subst hc'; norm_num at e11; linarith [hq01.1, hq21.1]
    · exact Nat.pos_of_ne_zero hne
  refine ⟨S', ⟨3 * (c' : ℤ) ^ 2, ?_⟩, ?_, ?_, by dsimp [S']; rw [hc_div]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [S'] <;>
      apply mul_left_cancel₀ (ne_of_gt hr2_pos) <;> linarith
  · unfold AllDistinct at hd ⊢
    rw [hlist] at hd
    exact hd.of_map _
  · exact ⟨hpsq hq01 e01, hpsq hq02 e02, hpsq hq10 e10,
      ⟨sq_pos_of_pos (Nat.cast_pos.mpr hc'_pos), c', rfl⟩,
      hpsq hq12 e12, hpsq hq20 e20, hpsq hq21 e21⟩

/-- **Unconditional Prime-Power Center Impossibility for Opposite-Corner-Missing `7-of-9` Squares.** -/
theorem no_cornerMissing_seven_squares_prime_power_center (p k : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hcm : IsCornerMissingSevenSquares S) :
    S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2 := by
  intro hcen
  have hc_pos : 0 < p ^ k := pow_pos hp.pos k
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩,
      ⟨ne12, ne13, ne23⟩, hrel⟩ :=
    cornerMissing_gives_three_pythagorean_relation S hM hd hcm (p ^ k) hc_pos hcen
  have hmod : (p = 2 ∨ p % 4 = 3) ∨ p % 4 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inl (Or.inl rfl)
    · omega
  rcases hmod with hinert | hp1
  · obtain ⟨_, hlt, h3ap, _, _⟩ := three_ap_squares_of_pythagorean_legs p₁ q₁ (p ^ k) h1p h1q h1c
    exact absurd (inert_three_ap_eq hp hinert k (q₁ - p₁) (q₁ + p₁) h3ap) hlt.ne
  · set d₁ : ℤ := ((2 * p₁ * q₁ : ℕ) : ℤ)
    set d₂ : ℤ := ((2 * p₂ * q₂ : ℕ) : ℤ)
    set d₃ : ℤ := ((2 * p₃ * q₃ : ℕ) : ℤ)
    have hd1 : d₁ ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hd2 : d₂ ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hd3 : d₃ ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have vp_ne : ∀ {A₁ B₁ A₂ B₂ : ℕ}, 0 < A₁ → A₁ < B₁ → A₁ ^ 2 + B₁ ^ 2 = (p ^ k) ^ 2 →
        0 < A₂ → A₂ < B₂ → A₂ ^ 2 + B₂ ^ 2 = (p ^ k) ^ 2 → A₁ * B₁ ≠ A₂ * B₂ →
        vp p ((2 * A₁ * B₁ : ℕ) : ℤ) ≠ vp p ((2 * A₂ * B₂ : ℕ) : ℤ) := by
      intro A₁ B₁ A₂ B₂ a1 b1 c1 a2 b2 c2 hne hvpeq
      obtain ⟨rfl, rfl⟩ := prime_mod_four_eq_one_pythagorean_unique_of_vp hp hp1 a1 b1 c1 a2 b2 c2 hvpeq
      exact hne rfl
    have v12 := vp_ne h1p h1q h1c h2p h2q h2c ne12
    have v13 := vp_ne h1p h1q h1c h3p h3q h3c ne13
    have v23 := vp_ne h2p h2q h2c h3p h3q h3c ne23
    haveI := Fact.mk hp
    have hvp2d1 : vp p (2 * d₁) = vp p d₁ := by
      calc vp p (2 * d₁) = vp p 2 + vp p d₁ := padicValInt.mul (by norm_num) hd1
        _ = vp p d₁ := by rw [vp_two_eq_zero hp (by omega), zero_add]
    rcases hrel with hap | hdiff
    · have hz : d₂ + d₃ = 2 * d₁ := by
        have h : 2 * p₂ * q₂ + 2 * p₃ * q₃ = 2 * (2 * p₁ * q₁) := by linarith
        exact_mod_cast h
      have hmin := vp_add_eq_min_of_ne hp hd2 hd3 (hz ▸ mul_ne_zero (by norm_num) hd1) v23
      rw [hz, hvp2d1] at hmin
      rcases min_choice (vp p d₂) (vp p d₃) with hm | hm <;> omega
    · have hz : d₂ = d₃ + 2 * d₁ := by
        have h : 2 * p₂ * q₂ = 2 * p₃ * q₃ + 2 * (2 * p₁ * q₁) := by linarith
        exact_mod_cast h
      have hmin := vp_add_eq_min_of_ne hp hd3 (mul_ne_zero (by norm_num) hd1)
        (hz ▸ hd2) (by rw [hvp2d1]; exact v13.symm)
      rw [← hz, hvp2d1] at hmin
      rcases min_choice (vp p d₃) (vp p d₁) with hm | hm <;> omega

/-- **Divisor-closed inert-scaled prime-power impossibility** for `IsCornerMissingSevenSquares`. -/
theorem no_cornerMissing_seven_squares_dvd_inert_mul_prime_pow_center {c k p e : ℕ}
    (hk : ∀ r : ℕ, Nat.Prime r → r ∣ k → r % 4 ≠ 1) (hp : Nat.Prime p) (hdvd : c ∣ k * p ^ e) :
    ∀ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) → AllDistinct S →
      IsCornerMissingSevenSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  refine Nat.strongRecOn c (fun c ih hdvd S hM hd hcm hcen => ?_) hdvd
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · norm_num at hcen; linarith [hcm.2.2.2.1.1]
  · by_cases hex : ∃ r : ℕ, Nat.Prime r ∧ r ∣ c ∧ (r = 2 ∨ r % 4 = 3)
    · obtain ⟨r, hr, hrc, hi⟩ := hex
      rcases hM with ⟨M, hmagic⟩
      obtain ⟨S', hM', hd', hcm', hcen'⟩ := cornerMissing_scale_down_inert hmagic hd hcm hcen hr hi hrc
      have hlt : c / r < c := Nat.div_lt_self hc_pos hr.one_lt
      have hdvd' : c / r ∣ k * p ^ e := dvd_trans ⟨r, (Nat.div_mul_cancel hrc).symm⟩ hdvd
      exact ih (c / r) hlt hdvd' S' hM' hd' hcm' hcen'
    · push_neg at hex
      have hcop : Nat.Coprime c k := Nat.coprime_of_dvd fun r hr hrc hrk => by
        have hnr := hex r hr hrc
        have hk4 := hk r hr hrk
        rcases hr.eq_two_or_odd with rfl | hodd
        · exact hnr.1 rfl
        · omega
      have hcp : c ∣ p ^ e := hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hcp
      exact no_cornerMissing_seven_squares_prime_power_center p j hp S hM hd hcm hcen

/-- **Infinite `2 ^ a * m * p ^ k` family impossibility** for `IsCornerMissingSevenSquares`. -/
theorem no_cornerMissing_seven_squares_two_pow_inert_prime_pow_center (a m p k : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) (hp : Nat.Prime p)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hcm : IsCornerMissingSevenSquares S) :
    S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · intro hcen; simp at hcen; linarith [hcm.2.2.2.1.1]
  · refine no_cornerMissing_seven_squares_dvd_inert_mul_prime_pow_center (k := 2 ^ a * m) ?_ hp
      (by rw [mul_assoc]) S hM hd hcm
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hr2 | hrm
    · have : r = 2 := (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2)).resolve_left hr.ne_one
      subst this; decide
    · have := hm r hr hrm; omega

/-! ## 2. Elementary Infinite Descent on `s² + t² = q² ∧ s² + 9 * t² = p²` (Cremona `24a1`) -/

private theorem lt_of_sq_lt_sq {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge; exact absurd h (not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2))

private theorem sq_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 8 <;> (rw [sq, Nat.mul_mod, hr]; decide)

private theorem odd_sq_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h with hr | hr | hr | hr <;> (rw [sq, Nat.mul_mod, hr]; decide)

private theorem solve_four_coprime {α β γ δ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (_hγ : 0 < γ) (hδ : 0 < δ)
    (hc_αδ : Nat.Coprime α δ) (hc_βγ : Nat.Coprime β γ)
    (heq : (α : ℤ) ^ 2 * (9 * (β : ℤ) ^ 2 - (γ : ℤ) ^ 2) =
      (δ : ℤ) ^ 2 * ((γ : ℤ) ^ 2 - (β : ℤ) ^ 2)) :
    δ ^ 2 + α ^ 2 = β ^ 2 ∧ δ ^ 2 + 9 * α ^ 2 = γ ^ 2 := by
  have hαz : (0 : ℤ) < α := Nat.cast_pos.mpr hα
  have hδz : (0 : ℤ) < δ := Nat.cast_pos.mpr hδ
  have hβγ : β < γ := by
    by_contra hge
    have hle : (γ : ℤ) ^ 2 ≤ (β : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    nlinarith [sq_pos_of_pos hαz, sq_pos_of_pos hδz, sq_pos_of_pos (Nat.cast_pos.mpr hβ)]
  have hγ3β : γ < 3 * β := by
    by_contra hge
    have hle : (3 * β) ^ 2 ≤ γ ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    have hlez : 9 * (β : ℤ) ^ 2 ≤ (γ : ℤ) ^ 2 := by
      have : ((3 * β : ℕ) : ℤ) ^ 2 ≤ (γ : ℤ) ^ 2 := by exact_mod_cast hle
      push_cast at this; linarith
    have hltz : (β : ℤ) ^ 2 < (γ : ℤ) ^ 2 := by exact_mod_cast Nat.pow_lt_pow_left hβγ two_ne_zero
    nlinarith [sq_pos_of_pos hαz, sq_pos_of_pos hδz]
  have hle1 : β ^ 2 ≤ γ ^ 2 := Nat.pow_le_pow_left (le_of_lt hβγ) 2
  have hle2 : γ ^ 2 ≤ 9 * β ^ 2 := by
    have := Nat.pow_le_pow_left (le_of_lt hγ3β) 2; nlinarith
  have hnat : α ^ 2 * (9 * β ^ 2 - γ ^ 2) = δ ^ 2 * (γ ^ 2 - β ^ 2) := by
    have hz : ((α ^ 2 * (9 * β ^ 2 - γ ^ 2) : ℕ) : ℤ) = ((δ ^ 2 * (γ ^ 2 - β ^ 2) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle2, Nat.cast_sub hle1]
      push_cast; exact heq
    exact Int.ofNat_inj.mp hz
  obtain ⟨k, hk1⟩ : α ^ 2 ∣ γ ^ 2 - β ^ 2 :=
    (hc_αδ.pow 2 2).dvd_of_dvd_mul_left ⟨9 * β ^ 2 - γ ^ 2, hnat.symm⟩
  have hk2 : 9 * β ^ 2 - γ ^ 2 = δ ^ 2 * k :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hα 2) (by rw [hnat, hk1]; ring)
  have hsum : 8 * β ^ 2 = k * (α ^ 2 + δ ^ 2) := by
    have : (γ ^ 2 - β ^ 2) + (9 * β ^ 2 - γ ^ 2) = α ^ 2 * k + δ ^ 2 * k := by rw [hk1, hk2]
    have hlhs : (γ ^ 2 - β ^ 2) + (9 * β ^ 2 - γ ^ 2) = 8 * β ^ 2 := by omega
    rw [hlhs] at this; linarith
  have hk_pos : 0 < k := by
    rcases eq_or_ne k 0 with rfl | hne
    · simp at hsum; omega
    · exact Nat.pos_of_ne_zero hne
  have hcop_kb2 : Nat.Coprime k (β ^ 2) := by
    refine Nat.Coprime.coprime_dvd_left ⟨α ^ 2, by rw [hk1, mul_comm]⟩ ?_
    refine Nat.coprime_of_dvd fun r hr h1 h2 => hr.not_dvd_one ?_
    have hr_g2 : r ∣ γ ^ 2 := by have := dvd_add h1 h2; rwa [Nat.sub_add_cancel hle1] at this
    exact (hc_βγ.pow 2 2).gcd_eq_one ▸ Nat.dvd_gcd h2 hr_g2
  have hk8 : k ∣ 8 := hcop_kb2.dvd_of_dvd_mul_right ⟨α ^ 2 + δ ^ 2, hsum.symm⟩
  have hk_le : k ≤ 8 := Nat.le_of_dvd (by decide) hk8
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
    have hd := Nat.mod_eq_zero_of_dvd hk8; omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exfalso
    have ha8 := sq_mod_eight α; have hd8 := sq_mod_eight δ
    have ha2 : α % 2 = 0 := by rcases Nat.mod_two_eq_zero_or_one α with h | h; exact h; have := odd_sq_mod_eight h; omega
    have hd2 : δ % 2 = 0 := by rcases Nat.mod_two_eq_zero_or_one δ with h | h; exact h; have := odd_sq_mod_eight h; omega
    have : 2 ∣ 1 := hc_αδ.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha2) (Nat.dvd_of_mod_eq_zero hd2)
    omega
  · exfalso
    have ha8 := sq_mod_eight α; have hd8 := sq_mod_eight δ
    have ha2 : α % 2 = 0 := by rcases Nat.mod_two_eq_zero_or_one α with h | h; exact h; have := odd_sq_mod_eight h; omega
    have hd2 : δ % 2 = 0 := by rcases Nat.mod_two_eq_zero_or_one δ with h | h; exact h; have := odd_sq_mod_eight h; omega
    have : 2 ∣ 1 := hc_αδ.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha2) (Nat.dvd_of_mod_eq_zero hd2)
    omega
  · exfalso
    have had : α ^ 2 + δ ^ 2 = 2 * β ^ 2 := by omega
    have hα_odd : α % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one α with ha0 | ha1
      · exfalso
        have hd0 : δ % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one δ with hd0 | hd1; exact hd0
          have : (α ^ 2 + δ ^ 2) % 2 = 1 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod α, Nat.mul_mod δ, ha0, hd1]
          omega
        have : 2 ∣ 1 := hc_αδ.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hd0)
        omega
      · exact ha1
    have hδ_odd : δ % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one δ with hd0 | hd1
      · have : (α ^ 2 + δ ^ 2) % 2 = 1 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod α, Nat.mul_mod δ, hα_odd, hd0]
        omega
      · exact hd1
    have hα8 := odd_sq_mod_eight hα_odd
    have hδ8 := odd_sq_mod_eight hδ_odd
    have hβ_odd : β % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one β with hb0 | hb1
      · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hb0
        have : (α ^ 2 + δ ^ 2) % 8 = 2 * (2 * m) ^ 2 % 8 := congrArg (· % 8) had
        have hm : 2 * (2 * m) ^ 2 = 8 * m ^ 2 := by ring
        rw [hm] at this; omega
      · exact hb1
    have hβ8 := odd_sq_mod_eight hβ_odd
    have hγ8 := sq_mod_eight γ
    have hγ_eq : γ ^ 2 = β ^ 2 + 4 * α ^ 2 := by
      have : α ^ 2 * 4 = 4 * α ^ 2 := by ring
      omega
    omega
  · have h8 : α ^ 2 * 8 = 8 * α ^ 2 := by ring
    exact ⟨by omega, by omega⟩

private theorem mul_eq_mul_four {m n r s : ℕ} (hm : 0 < m) (_hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (heq : m * n = r * s) (hcop_mn : Nat.Coprime m n) (_hcop_rs : Nat.Coprime r s) :
    ∃ α β γ δ : ℕ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      Nat.Coprime α δ ∧ Nat.Coprime β γ ∧
      m = α * β ∧ n = γ * δ ∧ r = α * γ ∧ s = β * δ := by
  obtain ⟨α, β, γ, hα, hcop_βγ, hm_eq, hr_eq⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left r hm)
  have hβ : 0 < β := by rcases eq_or_ne β 0 with rfl | h; simp at hm_eq; omega; exact Nat.pos_of_ne_zero h
  have hγ : 0 < γ := by rcases eq_or_ne γ 0 with rfl | h; simp at hr_eq; omega; exact Nat.pos_of_ne_zero h
  have hβn : β * n = γ * s := Nat.eq_of_mul_eq_mul_left hα
    (by calc α * (β * n) = m * n := by rw [hm_eq]; ring
      _ = r * s := heq
      _ = α * (γ * s) := by rw [hr_eq]; ring)
  obtain ⟨δ, hs_eq⟩ : β ∣ s := hcop_βγ.dvd_of_dvd_mul_left ⟨n, hβn.symm⟩
  have hδ : 0 < δ := by rcases eq_or_ne δ 0 with rfl | h; simp at hs_eq; omega; exact Nat.pos_of_ne_zero h
  have hn_eq : n = γ * δ := Nat.eq_of_mul_eq_mul_left hβ (by rw [hβn, hs_eq]; ring)
  have hcop_αδ : Nat.Coprime α δ :=
    Nat.Coprime.coprime_dvd_left ⟨β, by rw [hm_eq, mul_comm]⟩
      (Nat.Coprime.coprime_dvd_right ⟨γ, hn_eq⟩ hcop_mn)
  exact ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hcop_αδ, hcop_βγ, hm_eq, hn_eq, hr_eq, hs_eq⟩

private theorem odd_leg_pyth {s w r : ℕ} (hs : 0 < s) (hw : 0 < w)
    (hs1 : s % 2 = 1) (hw0 : w % 2 = 0) (hcop : Nat.Coprime s w) (hsq : s ^ 2 + w ^ 2 = r ^ 2) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ Nat.Coprime a b ∧
      a * b = w / 2 ∧ a ^ 2 - b ^ 2 = s ∧ a ^ 2 + b ^ 2 = r := by
  have hr1 : r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have : (s ^ 2 + w ^ 2) % 2 = 1 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod s, Nat.mul_mod w, hs1, hw0]
      have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hr0]
      omega
    · exact hr1
  have hsr : s < r := lt_of_sq_lt_sq (by nlinarith)
  set u := (r + s) / 2; set v := (r - s) / 2
  have hu : 2 * u = r + s := by omega
  have hv : 2 * v = r - s := by omega
  obtain ⟨w₀, hw_eq⟩ := Nat.dvd_of_mod_eq_zero hw0
  have hw_div : w / 2 = w₀ := by rw [hw_eq, Nat.mul_div_right _ (by decide)]
  have huv_prod : u * v = w₀ ^ 2 := by
    have : 4 * (u * v) = 4 * w₀ ^ 2 := by
      calc 4 * (u * v) = (2 * u) * (2 * v) := by ring
        _ = (r + s) * (r - s) := by rw [hu, hv]
        _ = r ^ 2 - s ^ 2 := (Nat.sq_sub_sq r s).symm
        _ = w ^ 2 := by omega
        _ = 4 * w₀ ^ 2 := by rw [hw_eq]; ring
    omega
  have hcop_uv : Nat.Coprime u v := Nat.coprime_of_dvd fun d hd hdu hdv => hd.not_dvd_one <| by
    have hdr : d ∣ r := by have := dvd_add hdu hdv; have e : u + v = r := by omega; rwa [e] at this
    have hds : d ∣ s := by
      have : d ∣ u - v := Nat.dvd_sub' hdu hdv
      have e : u - v = s := by omega; rwa [e] at this
    have hdw : d ∣ w := (Nat.pow_dvd_pow_iff two_ne_zero).mp <| by
      have : d ^ 2 ∣ r ^ 2 - s ^ 2 := Nat.dvd_sub' (pow_dvd_pow_of_dvd hdr 2) (pow_dvd_pow_of_dvd hds 2)
      have e : r ^ 2 - s ^ 2 = w ^ 2 := by omega; rwa [e] at this
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hds hdw
  obtain ⟨a, b, rfl, rfl⟩ := nat_sq_of_coprime hcop_uv huv_prod
  have hb : 0 < b := by by_contra!; simp [Nat.le_zero.mp this] at hv; omega
  have hba : b < a := lt_of_sq_lt_sq (by omega)
  have hcop_ab : Nat.Coprime a b := (Nat.coprime_pow_left_iff (by decide) a b).mp
    ((Nat.coprime_pow_right_iff (by decide) _ _).mp hcop_uv)
  have hab : a * b = w₀ := by
    have : (a * b) ^ 2 = w₀ ^ 2 := by calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ = w₀ ^ 2 := huv_prod
    rcases lt_trichotomy (a * b) w₀ with h | h | h
    · exact absurd this (Nat.pow_lt_pow_left h two_ne_zero).ne
    · exact h
    · exact absurd this (Nat.pow_lt_pow_left h two_ne_zero).ne'
  exact ⟨a, b, hb, hba, hcop_ab, hw_div ▸ hab, by omega, by omega⟩

private theorem even_leg_pyth {s w r : ℕ} (hs : 0 < s) (hw : 0 < w)
    (hs0 : s % 2 = 0) (hw1 : w % 2 = 1) (hcop : Nat.Coprime s w) (hsq : s ^ 2 + w ^ 2 = r ^ 2) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ Nat.Coprime a b ∧
      a * b = w ∧ a ^ 2 - b ^ 2 = 2 * s ∧ a ^ 2 + b ^ 2 = 2 * r := by
  have hr1 : r % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have : (s ^ 2 + w ^ 2) % 2 = 1 := by rw [Nat.add_mod, sq, sq, Nat.mul_mod s, Nat.mul_mod w, hs0, hw1]
      have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hr0]
      omega
    · exact hr1
  have hsr : s < r := lt_of_sq_lt_sq (by nlinarith)
  set u := r + s; set v := r - s
  have huv_prod : u * v = w ^ 2 := by rw [← Nat.sq_sub_sq r s]; omega
  have hcop_uv : Nat.Coprime u v := Nat.coprime_of_dvd fun d hd hdu hdv => hd.not_dvd_one <| by
    have hd_ne2 : d ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hdu; omega
    have hcop_d2 : Nat.Coprime d 2 := (hd.coprime_iff_not_dvd).mpr fun h2d =>
      hd_ne2 ((Nat.prime_two.eq_one_or_self_of_dvd d h2d).resolve_left hd.ne_one).symm
    have hdr : d ∣ r := hcop_d2.dvd_of_dvd_mul_left (by have := dvd_add hdu hdv; have e : u + v = 2 * r := by omega; rwa [e] at this)
    have hds : d ∣ s := hcop_d2.dvd_of_dvd_mul_left (by have := Nat.dvd_sub' hdu hdv; have e : u - v = 2 * s := by omega; rwa [e] at this)
    have hdw : d ∣ w := (Nat.pow_dvd_pow_iff two_ne_zero).mp <| by
      have : d ^ 2 ∣ r ^ 2 - s ^ 2 := Nat.dvd_sub' (pow_dvd_pow_of_dvd hdr 2) (pow_dvd_pow_of_dvd hds 2)
      have e : r ^ 2 - s ^ 2 = w ^ 2 := by omega; rwa [e] at this
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hds hdw
  obtain ⟨a, b, rfl, rfl⟩ := nat_sq_of_coprime hcop_uv huv_prod
  have hb : 0 < b := by by_contra!; simp [Nat.le_zero.mp this] at huv_prod; omega
  have hba : b < a := lt_of_sq_lt_sq (by omega)
  have hcop_ab : Nat.Coprime a b := (Nat.coprime_pow_left_iff (by decide) a b).mp
    ((Nat.coprime_pow_right_iff (by decide) _ _).mp hcop_uv)
  have hab : a * b = w := by
    have : (a * b) ^ 2 = w ^ 2 := by calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ = w ^ 2 := huv_prod
    rcases lt_trichotomy (a * b) w with h | h | h
    · exact absurd this (Nat.pow_lt_pow_left h two_ne_zero).ne
    · exact h
    · exact absurd this (Nat.pow_lt_pow_left h two_ne_zero).ne'
  exact ⟨a, b, hb, hba, hcop_ab, hab, by omega, by omega⟩

/-- **Rank-0 Infinite-Descent Theorem (Cremona `24a1`)**: The coupled Pythagorean system
`s² + t² = q² ∧ s² + 9 * t² = p²` has no positive integer solutions `(s, t, q, p)`. -/
theorem no_pos_sq_add_and_nine_sq_add :
    ∀ p s t q : ℕ, 0 < s → 0 < t → s ^ 2 + t ^ 2 = q ^ 2 → s ^ 2 + 9 * t ^ 2 ≠ p ^ 2 := by
  intro p
  refine Nat.strongRecOn p (fun p ih s t q hs ht hq hp => ?_)
  have hqp : q < p := lt_of_sq_lt_sq (by nlinarith)
  have hp_ge4 : 4 ≤ p := by
    have : 10 ≤ p ^ 2 := by nlinarith
    by_contra!; interval_cases p <;> omega
  by_cases hg1 : Nat.gcd s t = 1
  · have hcop : Nat.Coprime s t := hg1
    by_cases h3s : 3 ∣ s
    · obtain ⟨s₁, rfl⟩ := h3s
      have hs₁ : 0 < s₁ := by omega
      obtain ⟨p₁, rfl⟩ : 3 ∣ p := (Nat.pow_dvd_pow_iff two_ne_zero).mp
        ⟨s₁ ^ 2 + t ^ 2, by calc p ^ 2 = (3 * s₁) ^ 2 + 9 * t ^ 2 := hp.symm
          _ = 3 ^ 2 * (s₁ ^ 2 + t ^ 2) := by ring⟩
      have hp₁_sq : t ^ 2 + s₁ ^ 2 = p₁ ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
        (by calc 9 * (t ^ 2 + s₁ ^ 2) = (3 * s₁) ^ 2 + 9 * t ^ 2 := by ring
          _ = (3 * p₁) ^ 2 := hp
          _ = 9 * p₁ ^ 2 := by ring)
      exact ih q hqp t s₁ p₁ ht hs₁ hp₁_sq (by calc t ^ 2 + 9 * s₁ ^ 2 = (3 * s₁) ^ 2 + t ^ 2 := by ring
        _ = q ^ 2 := hq)
    · have hcop3 : Nat.Coprime s (3 * t) :=
        (((Nat.prime_three.coprime_iff_not_dvd).mpr h3s).symm).mul_right hcop
      have hp3t : s ^ 2 + (3 * t) ^ 2 = p ^ 2 := by calc s ^ 2 + (3 * t) ^ 2 = s ^ 2 + 9 * t ^ 2 := by ring
        _ = p ^ 2 := hp
      have hpar : (s % 2 = 1 ∧ t % 2 = 0) ∨ (s % 2 = 0 ∧ t % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1 <;>
        rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
        · exfalso
          have : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hs0) (Nat.dvd_of_mod_eq_zero ht0)
          omega
        · exact Or.inr ⟨hs0, ht1⟩
        · exact Or.inl ⟨hs1, ht0⟩
        · exfalso
          have hs8 := odd_sq_mod_eight hs1; have ht8 := odd_sq_mod_eight ht1; have hq8 := sq_mod_eight q
          omega
      have hex_abcd : ∃ a b c d : ℕ, 0 < b ∧ b < a ∧ Nat.Coprime a b ∧
          0 < d ∧ d < c ∧ Nat.Coprime c d ∧ a < p ∧ c < p ∧
          c * d = 3 * (a * b) ∧ (c : ℤ) ^ 2 - (d : ℤ) ^ 2 = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
        rcases hpar with ⟨hs1, ht0⟩ | ⟨hs0, ht1⟩
        · obtain ⟨a, b, hb, hba, hcab, hab, hdiff1, hsum1⟩ := odd_leg_pyth hs ht hs1 ht0 hcop hq
          have h3t0 : (3 * t) % 2 = 0 := by omega
          obtain ⟨c, d, hd, hdc, hccd, hcd, hdiff2, hsum2⟩ := odd_leg_pyth hs (by omega) hs1 h3t0 hcop3 hp3t
          obtain ⟨t₀, rfl⟩ := Nat.dvd_of_mod_eq_zero ht0
          have ht_div : (2 * t₀) / 2 = t₀ := Nat.mul_div_right t₀ (by decide)
          have h3t_div : (3 * (2 * t₀)) / 2 = 3 * t₀ := by
            have : 3 * (2 * t₀) = 2 * (3 * t₀) := by ring
            rw [this, Nat.mul_div_right _ (by decide)]
          have hap : a < p := lt_of_sq_lt_sq (by nlinarith)
          have hcp : c < p := lt_of_sq_lt_sq (by nlinarith)
          refine ⟨a, b, c, d, hb, hba, hcab, hd, hdc, hccd, hap, hcp, by omega, ?_⟩
          have hle_ab : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (le_of_lt hba) 2
          have hle_cd : d ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (le_of_lt hdc) 2
          have hz : ((c ^ 2 - d ^ 2 : ℕ) : ℤ) = ((a ^ 2 - b ^ 2 : ℕ) : ℤ) :=
            congrArg Nat.cast (hdiff2.trans hdiff1.symm)
          rw [Nat.cast_sub hle_cd, Nat.cast_sub hle_ab] at hz; push_cast at hz; exact hz
        · obtain ⟨a, b, hb, hba, hcab, hab, hdiff1, hsum1⟩ := even_leg_pyth hs ht hs0 ht1 hcop hq
          have h3t1 : (3 * t) % 2 = 1 := by omega
          obtain ⟨c, d, hd, hdc, hccd, hcd, hdiff2, hsum2⟩ := even_leg_pyth hs (by omega) hs0 h3t1 hcop3 hp3t
          have hap : a < p := lt_of_sq_lt_sq (by nlinarith)
          have hcp : c < p := lt_of_sq_lt_sq (by nlinarith)
          refine ⟨a, b, c, d, hb, hba, hcab, hd, hdc, hccd, hap, hcp, by rw [hcd, hab], ?_⟩
          have hle_ab : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (le_of_lt hba) 2
          have hle_cd : d ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (le_of_lt hdc) 2
          have hz : ((c ^ 2 - d ^ 2 : ℕ) : ℤ) = ((a ^ 2 - b ^ 2 : ℕ) : ℤ) :=
            congrArg Nat.cast (hdiff2.trans hdiff1.symm)
          rw [Nat.cast_sub hle_cd, Nat.cast_sub hle_ab] at hz; push_cast at hz; exact hz
      obtain ⟨a, b, c, d, hb, hba, hcab, hd, hdc, hccd, hap, hcp, hcd_eq, hdiff_z⟩ := hex_abcd
      have h3cd : 3 ∣ c ∨ 3 ∣ d := Nat.prime_three.dvd_mul.mp ⟨a * b, hcd_eq⟩
      rcases h3cd with ⟨c₀, rfl⟩ | ⟨d₀, rfl⟩
      · have hc₀ : 0 < c₀ := by omega
        have hmul : c₀ * d = a * b := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
          (by calc 3 * (c₀ * d) = 3 * c₀ * d := by ring
            _ = 3 * (a * b) := hcd_eq)
        have hcop_c₀d : Nat.Coprime c₀ d := Nat.Coprime.coprime_dvd_left ⟨3, mul_comm _ _⟩ hccd
        obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hc_αδ, hc_βγ, rfl, rfl, rfl, rfl⟩ :=
          mul_eq_mul_four hc₀ hd (lt_trans hb hba) hb hmul hcop_c₀d hcab
        have hrel : (α : ℤ) ^ 2 * (9 * (β : ℤ) ^ 2 - (γ : ℤ) ^ 2) =
            (δ : ℤ) ^ 2 * ((γ : ℤ) ^ 2 - (β : ℤ) ^ 2) := by
          push_cast at hdiff_z
          linarith [show (3 * (α : ℤ) * β) ^ 2 - (γ * δ) ^ 2 - ((α * γ) ^ 2 - (β * δ) ^ 2) =
            (α : ℤ) ^ 2 * (9 * β ^ 2 - γ ^ 2) - δ ^ 2 * (γ ^ 2 - β ^ 2) by ring]
        obtain ⟨h1, h2⟩ := solve_four_coprime hα hβ hγ hδ hc_αδ hc_βγ hrel
        exact ih γ (lt_of_le_of_lt (Nat.le_mul_of_pos_left γ hα) hap) δ α β hδ hα h1 h2
      · have hd₀ : 0 < d₀ := by omega
        have hmul : c * d₀ = a * b := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
          (by calc 3 * (c * d₀) = c * (3 * d₀) := by ring
            _ = 3 * (a * b) := hcd_eq)
        have hcop_cd₀ : Nat.Coprime c d₀ := Nat.Coprime.coprime_dvd_right ⟨3, rfl⟩ hccd
        obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hc_αδ, hc_βγ, rfl, rfl, rfl, rfl⟩ :=
          mul_eq_mul_four (lt_trans hd hdc) hd₀ (lt_trans hb hba) hb hmul hcop_cd₀ hcab
        have hrel : (δ : ℤ) ^ 2 * (9 * (γ : ℤ) ^ 2 - (β : ℤ) ^ 2) =
            (α : ℤ) ^ 2 * ((β : ℤ) ^ 2 - (γ : ℤ) ^ 2) := by
          push_cast at hdiff_z
          linarith [show ((α : ℤ) * β) ^ 2 - (3 * (γ * δ)) ^ 2 - ((α * γ) ^ 2 - (β * δ) ^ 2) =
            (α : ℤ) ^ 2 * (β ^ 2 - γ ^ 2) - δ ^ 2 * (9 * γ ^ 2 - β ^ 2) by ring]
        obtain ⟨h1, h2⟩ := solve_four_coprime hδ hγ hβ hα hc_αδ.symm hc_βγ.symm hrel
        exact ih β (lt_of_le_of_lt (Nat.le_mul_of_pos_left β hα) hcp) α δ γ hα hδ h1 h2
  · obtain ⟨g, s', t', hg, _, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left t hs)
    have hg_gt1 : 1 < g := by omega
    have hs' : 0 < s' := by rcases eq_or_ne s' 0 with rfl | h; simp at hs; exact Nat.pos_of_ne_zero h
    have ht' : 0 < t' := by rcases eq_or_ne t' 0 with rfl | h; simp at ht; exact Nat.pos_of_ne_zero h
    obtain ⟨q', rfl⟩ : g ∣ q := (Nat.pow_dvd_pow_iff two_ne_zero).mp
      ⟨s' ^ 2 + t' ^ 2, by rw [← hq]; ring⟩
    obtain ⟨p', rfl⟩ : g ∣ p := (Nat.pow_dvd_pow_iff two_ne_zero).mp
      ⟨s' ^ 2 + 9 * t' ^ 2, by rw [← hp]; ring⟩
    have hp'_pos : 0 < p' := by rcases eq_or_ne p' 0 with rfl | h; simp at hp_ge4; exact Nat.pos_of_ne_zero h
    have hq' : s' ^ 2 + t' ^ 2 = q' ^ 2 := Nat.eq_of_mul_eq_mul_right (pow_pos hg 2)
      (by calc (s' ^ 2 + t' ^ 2) * g ^ 2 = (s' * g) ^ 2 + (t' * g) ^ 2 := by ring
        _ = (g * q') ^ 2 := hq
        _ = q' ^ 2 * g ^ 2 := by ring)
    have hp' : s' ^ 2 + 9 * t' ^ 2 = p' ^ 2 := Nat.eq_of_mul_eq_mul_right (pow_pos hg 2)
      (by calc (s' ^ 2 + 9 * t' ^ 2) * g ^ 2 = (s' * g) ^ 2 + 9 * (t' * g) ^ 2 := by ring
        _ = (g * p') ^ 2 := hp
        _ = p' ^ 2 * g ^ 2 := by ring)
    exact ih p' (lt_mul_of_one_lt_left hp'_pos hg_gt1) s' t' q' hs' ht' hq' hp'

/-! ## 3. Complete 36-Branch Semiprime Classification onto the Quartic Curve -/

/-- Coupled quartic-Pythagorean Diophantine witness on a split prime `r`: `s² + t² = r²` and
`s⁴ - 3 * s² * t² + 4 * t⁴ = z²` in positive coprime integers `s ≠ t`. -/
def QuarticPythagoreanWitness (r : ℕ) : Prop :=
  ∃ s t z : ℕ, 0 < s ∧ 0 < t ∧ s ≠ t ∧ Nat.Coprime s t ∧
    s ^ 2 + t ^ 2 = r ^ 2 ∧
    (s : ℤ) ^ 4 - 3 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 + 4 * (t : ℤ) ^ 4 = (z : ℤ) ^ 2

private theorem int_pos_sq_of_mul_sq {M K N : ℤ} (hK : K ≠ 0) (hN : 0 < N)
    (heq : M ^ 2 = K ^ 2 * N) : ∃ z : ℕ, 0 < z ∧ N = (z : ℤ) ^ 2 := by
  obtain ⟨z, rfl⟩ : K ∣ M := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨N, heq⟩
  have hz2 : N = z ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hK)
    (by calc K ^ 2 * N = (K * z) ^ 2 := heq.symm
      _ = K ^ 2 * z ^ 2 := by ring)
  have hz_ne : z ≠ 0 := by rintro rfl; norm_num at hz2; linarith
  exact ⟨z.natAbs, Int.natAbs_pos.mpr hz_ne, by push_cast; rw [sq_abs]; exact hz2⟩

private theorem coprime_legs_of_prime_hyp {p : ℕ} (hp : Nat.Prime p) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsq : a ^ 2 + b ^ 2 = p ^ 2) : Nat.Coprime a b := by
  refine Nat.coprime_of_dvd fun r hr hra hrb => hr.not_dvd_one ?_
  have hrp2 : r ^ 2 ∣ p ^ 2 := hsq ▸ dvd_add (pow_dvd_pow_of_dvd hra 2) (pow_dvd_pow_of_dvd hrb 2)
  have hrp : r ∣ p := (Nat.pow_dvd_pow_iff two_ne_zero).mp hrp2
  have r_eq : r = p := (hp.eq_one_or_self_of_dvd r hrp).resolve_left hr.ne_one
  subst r_eq
  exact absurd (Nat.le_of_dvd ha hra) (not_le.mpr (lt_of_sq_lt_sq (by nlinarith)))

private theorem elim_nine_sq_int {s t r : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hsq : s ^ 2 + t ^ 2 = r ^ 2) {M K : ℤ} (hK : K ≠ 0)
    (heq : M ^ 2 = K ^ 2 * ((s : ℤ) ^ 2 + 9 * (t : ℤ) ^ 2)) : False := by
  have hN : 0 < (s : ℤ) ^ 2 + 9 * (t : ℤ) ^ 2 := by positivity
  obtain ⟨z, _, hz⟩ := int_pos_sq_of_mul_sq hK hN heq
  exact no_pos_sq_add_and_nine_sq_add z s t r hs ht hsq (by exact_mod_cast hz)

private theorem extract_quartic_int {p q r s t : ℕ} (hr : r = p ∨ r = q)
    (hprime : Nat.Prime r) (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t)
    (hsq : s ^ 2 + t ^ 2 = r ^ 2) {M K : ℤ} (hK : K ≠ 0)
    (heq : M ^ 2 = K ^ 2 * ((s : ℤ) ^ 4 - 3 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 + 4 * (t : ℤ) ^ 4)) :
    ∃ r₀ : ℕ, (r₀ = p ∨ r₀ = q) ∧ QuarticPythagoreanWitness r₀ := by
  have hN : 0 < (s : ℤ) ^ 4 - 3 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 + 4 * (t : ℤ) ^ 4 := by
    have : (s : ℤ) ^ 4 - 3 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 + 4 * (t : ℤ) ^ 4 =
        ((s : ℤ) ^ 2 - 2 * (t : ℤ) ^ 2) ^ 2 + (s : ℤ) ^ 2 * (t : ℤ) ^ 2 := by ring
    rw [this]; positivity
  obtain ⟨z, hz_pos, hz⟩ := int_pos_sq_of_mul_sq hK hN heq
  exact ⟨r, hr, s, t, z, hs, ht, hne, coprime_legs_of_prime_hyp hprime hs ht hsq, hsq, hz⟩

private theorem dispatch_four_areas {R : Prop} {X₁ X₂ X₃ X₄ y₁ y₂ y₃ : ℤ}
    (b01 : 0 < X₁) (b02 : 0 < X₂) (b03 : 0 < X₃) (b04 : 0 < X₄)
    (b_43 : X₄ < X₃) (b_21 : X₂ < X₁) (b_sum1 : X₃ + X₄ < 2 * X₁)
    (b_diff2 : X₃ - X₄ < 2 * X₂) (b_ap1 : X₂ + X₄ < 2 * X₁)
    (b_d2a : X₁ - X₄ < 2 * X₂) (b_d2b : X₃ - X₁ < 2 * X₂)
    (b_d3 : X₁ - X₂ < 2 * X₃) (b_d4 : X₁ - X₂ < X₄)
    (c1 : X₂ + X₃ = 2 * X₁ → False) (c2 : X₁ + X₃ = 2 * X₂ → False)
    (c3 : X₁ + X₄ = 2 * X₂ → False) (c4 : X₃ + X₄ = 2 * X₂ → False)
    (c5 : X₁ + X₂ = 2 * X₃ → False) (c6 : X₁ + X₄ = 2 * X₃ → False)
    (c7 : X₁ - X₄ = 2 * X₃ → R) (c8 : X₂ + X₄ = 2 * X₃ → R)
    (c9 : X₂ - X₄ = 2 * X₃ → False) (c10 : X₁ + X₂ = 2 * X₄ → False)
    (c11 : X₁ - X₃ = 2 * X₄ → R) (c12 : X₂ + X₃ = 2 * X₄ → R)
    (c13 : X₂ - X₃ = 2 * X₄ → False) (c14 : X₃ - X₁ = 2 * X₄ → False)
    (c15 : X₃ - X₂ = 2 * X₄ → R)
    (hne12 : y₁ ≠ y₂) (hne13 : y₁ ≠ y₃) (hne23 : y₂ ≠ y₃)
    (hm1 : y₁ = X₁ ∨ y₁ = X₂ ∨ y₁ = X₃ ∨ y₁ = X₄)
    (hm2 : y₂ = X₁ ∨ y₂ = X₂ ∨ y₂ = X₃ ∨ y₂ = X₄)
    (hm3 : y₃ = X₁ ∨ y₃ = X₂ ∨ y₃ = X₃ ∨ y₃ = X₄)
    (hrel : y₂ + y₃ = 2 * y₁ ∨ y₂ - y₃ = 2 * y₁) : R := by
  rcases hm1 with rfl | rfl | rfl | rfl <;>
  (rcases hm2 with rfl | rfl | rfl | rfl <;> first | exact (hne12 rfl).elim | idtac) <;>
  (rcases hm3 with rfl | rfl | rfl | rfl <;>
    first | exact (hne13 rfl).elim | exact (hne23 rfl).elim | idtac)
  · rcases hrel with h | h; exact (c1 h).elim; exfalso; linarith
  · rcases hrel with h | h <;> exfalso <;> linarith
  · rcases hrel with h | h; exact (c1 (by linarith)).elim; exfalso; linarith
  · rcases hrel with h | h <;> exfalso <;> linarith
  · rcases hrel with h | h <;> exfalso <;> linarith
  · rcases hrel with h | h <;> exfalso <;> linarith
  · rcases hrel with h | h; exact (c2 h).elim; exfalso; linarith
  · rcases hrel with h | h; exact (c3 h).elim; exfalso; linarith
  · rcases hrel with h | h; exact (c2 (by linarith)).elim; exfalso; linarith
  · rcases hrel with h | h; exact (c4 h).elim; exfalso; linarith
  · rcases hrel with h | h; exact (c3 (by linarith)).elim; exfalso; linarith
  · rcases hrel with h | h; exact (c4 (by linarith)).elim; exfalso; linarith
  · rcases hrel with h | h; exact (c5 h).elim; exfalso; linarith
  · rcases hrel with h | h; exact (c6 h).elim; exact c7 h
  · rcases hrel with h | h; exact (c5 (by linarith)).elim; exfalso; linarith
  · rcases hrel with h | h; exact c8 h; exact (c9 h).elim
  · rcases hrel with h | h; exact (c6 (by linarith)).elim; exfalso; linarith
  · rcases hrel with h | h; exact c8 (by linarith); exfalso; linarith
  · rcases hrel with h | h; exact (c10 h).elim; exfalso; linarith
  · rcases hrel with h | h; exfalso; linarith; exact c11 h
  · rcases hrel with h | h; exact (c10 (by linarith)).elim; exfalso; linarith
  · rcases hrel with h | h; exact c12 h; exact (c13 h).elim
  · rcases hrel with h | h; exfalso; linarith; exact (c14 h).elim
  · rcases hrel with h | h; exact c12 (by linarith); exact c15 h

private theorem ordered_twoPrime_three_areas_classify {p q a₁ b₁ a₂ b₂ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hb₁ : 0 < b₁) (hab₁ : b₁ < a₁) (hb₂ : 0 < b₂) (hab₂ : b₂ < a₂)
    (hcross : a₂ * b₁ ≤ a₁ * b₂)
    (hsq₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (hsq₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    {y₁ y₂ y₃ : ℤ} (hne12 : y₁ ≠ y₂) (hne13 : y₁ ≠ y₃) (hne23 : y₂ ≠ y₃)
    (hm1 : y₁ ∈ twoPrimeAreas (a₁ : ℤ) b₁ p a₂ b₂ q)
    (hm2 : y₂ ∈ twoPrimeAreas (a₁ : ℤ) b₁ p a₂ b₂ q)
    (hm3 : y₃ ∈ twoPrimeAreas (a₁ : ℤ) b₁ p a₂ b₂ q)
    (hrel : y₂ + y₃ = 2 * y₁ ∨ y₂ - y₃ = 2 * y₁) :
    ∃ r : ℕ, (r = p ∨ r = q) ∧ QuarticPythagoreanWitness r := by
  have ha₁ : 0 < a₁ := lt_trans hb₁ hab₁
  have ha₂ : 0 < a₂ := lt_trans hb₂ hab₂
  have hc1 := coprime_legs_of_prime_hyp hp ha₁ hb₁ hsq₁
  have hc2 := coprime_legs_of_prime_hyp hq ha₂ hb₂ hsq₂
  have hcross_lt : a₂ * b₁ < a₁ * b₂ := lt_of_le_of_ne hcross fun heq => hpq <| by
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      (hc1.dvd_of_dvd_mul_right ⟨b₂, heq.symm⟩) (hc2.dvd_of_dvd_mul_right ⟨b₁, heq⟩)
    subst ha_eq
    have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha₁ heq.symm
    subst hb_eq
    have hpq2 : p ^ 2 = q ^ 2 := hsq₁.symm.trans hsq₂
    rcases lt_trichotomy p q with h | h | h
    · exact absurd hpq2 (Nat.pow_lt_pow_left h two_ne_zero).ne
    · exact h
    · exact absurd hpq2 (Nat.pow_lt_pow_left h two_ne_zero).ne'
  set A₁ : ℤ := a₁; set B₁ : ℤ := b₁; set P : ℤ := p
  set A₂ : ℤ := a₂; set B₂ : ℤ := b₂; set Q : ℤ := q
  have hB₁ : 0 < B₁ := Nat.cast_pos.mpr hb₁
  have hAB₁ : B₁ < A₁ := Nat.cast_lt.mpr hab₁
  have hB₂ : 0 < B₂ := Nat.cast_pos.mpr hb₂
  have hAB₂ : B₂ < A₂ := Nat.cast_lt.mpr hab₂
  have hA₁ : 0 < A₁ := lt_trans hB₁ hAB₁
  have hA₂ : 0 < A₂ := lt_trans hB₂ hAB₂
  have hP : 0 < P := Nat.cast_pos.mpr hp.pos
  have hQ : 0 < Q := Nat.cast_pos.mpr hq.pos
  have hZ₁ : A₁ ^ 2 + B₁ ^ 2 = P ^ 2 := by exact_mod_cast hsq₁
  have hZ₂ : A₂ ^ 2 + B₂ ^ 2 = Q ^ 2 := by exact_mod_cast hsq₂
  have hcrZ : A₂ * B₁ < A₁ * B₂ := by exact_mod_cast hcross_lt
  set X₁ : ℤ := P₁ P A₂ * Q₁ P B₂
  set X₂ : ℤ := P₂ Q A₁ * Q₂ Q B₁
  set X₃ : ℤ := P₃ A₁ B₁ A₂ B₂ * Q₃ A₁ B₁ A₂ B₂
  set X₄ : ℤ := P₄ A₁ B₁ A₂ B₂ * Q₄ A₁ B₁ A₂ B₂
  have eX₁ : X₁ = (A₁ ^ 2 + B₁ ^ 2) * A₂ * B₂ := by dsimp [X₁, P₁, Q₁]; rw [← hZ₁]; ring
  have eX₂ : X₂ = (A₂ ^ 2 + B₂ ^ 2) * A₁ * B₁ := by dsimp [X₂, P₂, Q₂]; rw [← hZ₂]; ring
  have eX₃ : X₃ = A₂ * B₂ * (A₁ ^ 2 - B₁ ^ 2) + A₁ * B₁ * (A₂ ^ 2 - B₂ ^ 2) := area_P₃_Q₃ A₁ B₁ A₂ B₂
  have eX₄ : X₄ = A₂ * B₂ * (A₁ ^ 2 - B₁ ^ 2) - A₁ * B₁ * (A₂ ^ 2 - B₂ ^ 2) := area_P₄_Q₄ A₁ B₁ A₂ B₂
  have b04 : 0 < X₄ := by
    have : X₄ = (A₁ * A₂ + B₁ * B₂) * (A₁ * B₂ - A₂ * B₁) := by rw [eX₄]; ring
    rw [this]; exact mul_pos (by positivity) (by linarith)
  have b_43 : X₄ < X₃ := by
    have : X₃ - X₄ = 2 * A₁ * B₁ * ((A₂ - B₂) * (A₂ + B₂)) := by rw [eX₃, eX₄]; ring
    linarith [mul_pos (show 0 < 2 * A₁ * B₁ by positivity) (mul_pos (by linarith) (by positivity))]
  have b03 : 0 < X₃ := lt_trans b04 b_43
  have b01 : 0 < X₁ := by rw [eX₁]; positivity
  have b02 : 0 < X₂ := by rw [eX₂]; positivity
  have b_21 : X₂ < X₁ := by
    have : X₁ - X₂ = (A₁ * A₂ - B₁ * B₂) * (A₁ * B₂ - A₂ * B₁) := by rw [eX₁, eX₂]; ring
    have h1 : B₁ * B₂ < A₁ * A₂ := mul_lt_mul'' hAB₁ hAB₂ (by positivity) (by positivity)
    linarith [mul_pos (by linarith : 0 < A₁ * A₂ - B₁ * B₂) (by linarith : 0 < A₁ * B₂ - A₂ * B₁)]
  have b_sum1 : X₃ + X₄ < 2 * X₁ := by
    have : 2 * X₁ - (X₃ + X₄) = 4 * A₂ * B₁ ^ 2 * B₂ := by rw [eX₁, eX₃, eX₄]; ring
    linarith [show 0 < 4 * A₂ * B₁ ^ 2 * B₂ by positivity]
  have b_diff2 : X₃ - X₄ < 2 * X₂ := by
    have : 2 * X₂ - (X₃ - X₄) = 4 * A₁ * B₁ * B₂ ^ 2 := by rw [eX₂, eX₃, eX₄]; ring
    linarith [show 0 < 4 * A₁ * B₁ * B₂ ^ 2 by positivity]
  have b_ap1 : X₂ + X₄ < 2 * X₁ := by
    have : 2 * X₁ - (X₂ + X₄) = B₂ * (A₂ * (A₁ - B₁) ^ 2 + 2 * A₁ * B₁ * (A₂ - B₂) + 2 * A₂ * B₁ ^ 2) := by
      rw [eX₁, eX₂, eX₄]; ring
    have hp0 : 0 < A₂ * (A₁ - B₁) ^ 2 + 2 * A₁ * B₁ * (A₂ - B₂) + 2 * A₂ * B₁ ^ 2 :=
      add_pos (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) (by positivity)
    linarith [mul_pos hB₂ hp0]
  have b_d2a : X₁ - X₄ < 2 * X₂ := by
    have : 2 * X₂ - (X₁ - X₄) = B₁ * (2 * A₁ * B₂ ^ 2 + A₁ * (A₂ - B₂) ^ 2 + 2 * A₂ * B₂ * (A₁ - B₁)) := by
      rw [eX₁, eX₂, eX₄]; ring
    have hp0 : 0 < 2 * A₁ * B₂ ^ 2 + A₁ * (A₂ - B₂) ^ 2 + 2 * A₂ * B₂ * (A₁ - B₁) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
        (mul_nonneg (by positivity) (by linarith))
    linarith [mul_pos hB₁ hp0]
  have b_d2b : X₃ - X₁ < 2 * X₂ := by
    have : 2 * X₂ - (X₃ - X₁) = B₁ * (A₁ * A₂ ^ 2 + 3 * A₁ * B₂ ^ 2 + 2 * A₂ * B₁ * B₂) := by
      rw [eX₁, eX₂, eX₃]; ring
    linarith [show 0 < B₁ * (A₁ * A₂ ^ 2 + 3 * A₁ * B₂ ^ 2 + 2 * A₂ * B₁ * B₂) by positivity]
  have b_d3 : X₁ - X₂ < 2 * X₃ := by
    have : 2 * X₃ - (X₁ - X₂) = (A₁ * A₂ - B₁ * B₂) * (A₁ * B₂ + 3 * A₂ * B₁) := by
      rw [eX₁, eX₂, eX₃]; ring
    have h1 : B₁ * B₂ < A₁ * A₂ := mul_lt_mul'' hAB₁ hAB₂ (by positivity) (by positivity)
    linarith [mul_pos (by linarith : 0 < A₁ * A₂ - B₁ * B₂) (by positivity : 0 < A₁ * B₂ + 3 * A₂ * B₁)]
  have b_d4 : X₁ - X₂ < X₄ := by
    have : X₄ - (X₁ - X₂) = 2 * B₁ * B₂ * (A₁ * B₂ - A₂ * B₁) := by rw [eX₁, eX₂, eX₄]; ring
    linarith [mul_pos (by positivity : 0 < 2 * B₁ * B₂) (by linarith : 0 < A₁ * B₂ - A₂ * B₁)]
  have c1 : X₂ + X₃ = 2 * X₁ → False := fun h => elim_nine_sq_int ha₁ hb₁ hsq₁
    (K := A₂ * B₂ * P) (M := 2 * A₁ * A₂ * B₁ * Q) (by positivity) <| by
    have hid : (2 * A₁ * A₂ * B₁) ^ 2 * (A₂ ^ 2 + B₂ ^ 2) -
        (A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) * (A₁ ^ 2 + 9 * B₁ ^ 2) =
        (A₁ ^ 2 * A₂ * B₂ + 2 * A₁ * A₂ ^ 2 * B₁ + 3 * A₂ * B₁ ^ 2 * B₂) *
          (X₂ + X₃ - 2 * X₁) := by rw [eX₁, eX₂, eX₃]; ring
    rw [hZ₂, hZ₁, show X₂ + X₃ - 2 * X₁ = 0 by linarith, mul_zero] at hid
    linarith [show (2 * A₁ * A₂ * B₁ * Q) ^ 2 = (2 * A₁ * A₂ * B₁) ^ 2 * Q ^ 2 by ring,
      show (A₂ * B₂ * P) ^ 2 = (A₂ * B₂) ^ 2 * P ^ 2 by ring]
  have c2 : X₁ + X₃ = 2 * X₂ → False := fun h => elim_nine_sq_int ha₂ hb₂ hsq₂
    (K := A₁ * B₁ * Q) (M := 2 * A₁ * A₂ * B₂ * P) (by positivity) <| by
    have hid : (2 * A₁ * A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) -
        (A₁ * B₁) ^ 2 * (A₂ ^ 2 + B₂ ^ 2) * (A₂ ^ 2 + 9 * B₂ ^ 2) =
        (2 * A₁ ^ 2 * A₂ * B₂ + A₁ * A₂ ^ 2 * B₁ + 3 * A₁ * B₁ * B₂ ^ 2) *
          (X₁ + X₃ - 2 * X₂) := by rw [eX₁, eX₂, eX₃]; ring
    rw [hZ₁, hZ₂, show X₁ + X₃ - 2 * X₂ = 0 by linarith, mul_zero] at hid
    linarith [show (2 * A₁ * A₂ * B₂ * P) ^ 2 = (2 * A₁ * A₂ * B₂) ^ 2 * P ^ 2 by ring,
      show (A₁ * B₁ * Q) ^ 2 = (A₁ * B₁) ^ 2 * Q ^ 2 by ring]
  have c3 : X₁ + X₄ = 2 * X₂ → False := fun h => elim_nine_sq_int hb₂ ha₂
    (by rw [add_comm]; exact hsq₂) (K := A₁ * B₁ * Q) (M := 2 * A₁ * A₂ * B₂ * P) (by positivity) <| by
    have hid : (2 * A₁ * A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) -
        (A₁ * B₁) ^ 2 * (A₂ ^ 2 + B₂ ^ 2) * (B₂ ^ 2 + 9 * A₂ ^ 2) =
        (2 * A₁ ^ 2 * A₂ * B₂ + 3 * A₁ * A₂ ^ 2 * B₁ + A₁ * B₁ * B₂ ^ 2) *
          (X₁ + X₄ - 2 * X₂) := by rw [eX₁, eX₂, eX₄]; ring
    rw [hZ₁, hZ₂, show X₁ + X₄ - 2 * X₂ = 0 by linarith, mul_zero] at hid
    linarith [show (2 * A₁ * A₂ * B₂ * P) ^ 2 = (2 * A₁ * A₂ * B₂) ^ 2 * P ^ 2 by ring,
      show (A₁ * B₁ * Q) ^ 2 = (A₁ * B₁) ^ 2 * Q ^ 2 by ring]
  have c4 : X₃ + X₄ = 2 * X₂ → False := fun h => by
    have hz : A₂ * B₂ * (A₁ ^ 2 - B₁ ^ 2) = A₁ * B₁ * Q ^ 2 := by
      rw [eX₃, eX₄, eX₂, hZ₂] at h; linarith
    have hle1 : b₁ ^ 2 ≤ a₁ ^ 2 := Nat.pow_le_pow_left (le_of_lt hab₁) 2
    have hnat : a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) = a₁ * b₁ * q ^ 2 := Int.ofNat_inj.mp <| by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle1]; push_cast; exact hz
    have hnq_a2 : ¬ (q ∣ a₂) := fun hd => absurd (Nat.le_of_dvd ha₂ hd) (not_le.mpr (lt_of_sq_lt_sq (by nlinarith)))
    have hnq_b2 : ¬ (q ∣ b₂) := fun hd => absurd (Nat.le_of_dvd hb₂ hd) (not_le.mpr (lt_of_sq_lt_sq (by nlinarith)))
    have hcop_q2 : Nat.Coprime (q ^ 2) (a₂ * b₂) :=
      (((hq.coprime_iff_not_dvd).mpr hnq_a2).mul_right ((hq.coprime_iff_not_dvd).mpr hnq_b2)).pow_left 2
    have hq2_dvd : q ^ 2 ∣ a₁ ^ 2 - b₁ ^ 2 := hcop_q2.dvd_of_dvd_mul_left ⟨a₁ * b₁, by rw [mul_comm, hnat]; ring⟩
    have hcop_ab1 : Nat.Coprime (a₁ ^ 2 - b₁ ^ 2) (a₁ * b₁) := Nat.coprime_of_dvd fun r hr h1 h2 =>
      hr.not_dvd_one <| by
        rcases hr.dvd_mul.mp h2 with hra | hrb
        · have hrb2 : r ∣ b₁ ^ 2 := by
            have := Nat.dvd_sub' (dvd_trans hra (dvd_pow_self a₁ two_ne_zero)) h1
            have e : a₁ ^ 2 - (a₁ ^ 2 - b₁ ^ 2) = b₁ ^ 2 := by omega
            rwa [e] at this
          exact hc1.gcd_eq_one ▸ Nat.dvd_gcd hra (hr.dvd_of_dvd_pow hrb2)
        · have hra2 : r ∣ a₁ ^ 2 := by
            have := dvd_add h1 (dvd_trans hrb (dvd_pow_self b₁ two_ne_zero))
            rwa [Nat.sub_add_cancel hle1] at this
          exact hc1.gcd_eq_one ▸ Nat.dvd_gcd (hr.dvd_of_dvd_pow hra2) hrb
    have hdvd_q2 : a₁ ^ 2 - b₁ ^ 2 ∣ q ^ 2 := hcop_ab1.dvd_of_dvd_mul_left ⟨a₂ * b₂, hnat⟩
    have heq_diff : a₁ ^ 2 - b₁ ^ 2 = q ^ 2 := Nat.dvd_antisymm hdvd_q2 hq2_dvd
    have hz_diff : A₁ ^ 2 - B₁ ^ 2 = Q ^ 2 := by
      have := congrArg (Nat.cast (R := ℤ)) heq_diff; rw [Nat.cast_sub hle1] at this; push_cast at this; exact this
    exact not_fermat_diff_42 A₁ B₁ (P * Q) (ne_of_gt hA₁) (ne_of_gt hB₁) (ne_of_gt (mul_pos hP hQ))
      (by calc A₁ ^ 4 - B₁ ^ 4 = (A₁ ^ 2 + B₁ ^ 2) * (A₁ ^ 2 - B₁ ^ 2) := by ring
        _ = P ^ 2 * Q ^ 2 := by rw [hZ₁, hz_diff]
        _ = (P * Q) ^ 2 := by ring)
  have c5 : X₁ + X₂ = 2 * X₃ → False := fun h => elim_nine_sq_int ha₂ hb₂ hsq₂
    (K := B₁ * (A₁ * B₂ + A₂ * B₁)) (M := A₂ * P * (A₁ * B₂ + A₂ * B₁)) (by positivity) <| by
    have hid : (A₂ * (A₁ * B₂ + A₂ * B₁)) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) -
        (B₁ * (A₁ * B₂ + A₂ * B₁)) ^ 2 * (A₂ ^ 2 + 9 * B₂ ^ 2) =
        (-A₁ ^ 2 * A₂ * B₂ - A₁ * A₂ ^ 2 * B₁ - 3 * A₁ * B₁ * B₂ ^ 2 - 3 * A₂ * B₁ ^ 2 * B₂) *
          (X₁ + X₂ - 2 * X₃) := by rw [eX₁, eX₂, eX₃]; ring
    rw [hZ₁, show X₁ + X₂ - 2 * X₃ = 0 by linarith, mul_zero] at hid
    linarith [show (A₂ * P * (A₁ * B₂ + A₂ * B₁)) ^ 2 = (A₂ * (A₁ * B₂ + A₂ * B₁)) ^ 2 * P ^ 2 by ring]
  have c6 : X₁ + X₄ = 2 * X₃ → False := fun h => elim_nine_sq_int hb₁ ha₁
    (by rw [add_comm]; exact hsq₁) (K := 2 * A₂ * B₁ * B₂) (M := 3 * A₁ * B₁ * Q ^ 2) (by positivity) <| by
    have hid : (3 * A₁ * B₁) ^ 2 * (A₂ ^ 2 + B₂ ^ 2) ^ 2 -
        (2 * A₂ * B₁ * B₂) ^ 2 * (B₁ ^ 2 + 9 * A₁ ^ 2) =
        (-3 * A₁ * A₂ ^ 2 * B₁ + 3 * A₁ * B₁ * B₂ ^ 2 - 2 * A₂ * B₁ ^ 2 * B₂) *
          (X₁ + X₄ - 2 * X₃) := by rw [eX₁, eX₃, eX₄]; ring
    rw [hZ₂, show X₁ + X₄ - 2 * X₃ = 0 by linarith, mul_zero] at hid
    linarith [show (3 * A₁ * B₁ * Q ^ 2) ^ 2 = (3 * A₁ * B₁) ^ 2 * (Q ^ 2) ^ 2 by ring]
  have c7 : X₁ - X₄ = 2 * X₃ → ∃ r : ℕ, (r = p ∨ r = q) ∧ QuarticPythagoreanWitness r :=
    fun h => extract_quartic_int (Or.inl rfl) hp ha₁ hb₁ hab₁.ne' hsq₁
      (K := 2 * A₂ * B₂) (M := A₁ * B₁ * Q ^ 2) (by positivity) <| by
      have hid : (A₁ * B₁) ^ 2 * (A₂ ^ 2 + B₂ ^ 2) ^ 2 -
          (2 * A₂ * B₂) ^ 2 * (A₁ ^ 4 - 3 * A₁ ^ 2 * B₁ ^ 2 + 4 * B₁ ^ 4) =
          (2 * A₁ ^ 2 * A₂ * B₂ - A₁ * A₂ ^ 2 * B₁ + A₁ * B₁ * B₂ ^ 2 - 4 * A₂ * B₁ ^ 2 * B₂) *
            (X₁ - X₄ - 2 * X₃) := by rw [eX₁, eX₃, eX₄]; ring
      rw [hZ₂, show X₁ - X₄ - 2 * X₃ = 0 by linarith, mul_zero] at hid
      linarith [show (A₁ * B₁ * Q ^ 2) ^ 2 = (A₁ * B₁) ^ 2 * (Q ^ 2) ^ 2 by ring]
  have c8 : X₂ + X₄ = 2 * X₃ → ∃ r : ℕ, (r = p ∨ r = q) ∧ QuarticPythagoreanWitness r :=
    fun h => extract_quartic_int (Or.inr rfl) hq ha₂ hb₂ hab₂.ne' hsq₂
      (K := 2 * A₁ * B₁) (M := A₂ * B₂ * P ^ 2) (by positivity) <| by
      have hid : (A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) ^ 2 -
          (2 * A₁ * B₁) ^ 2 * (A₂ ^ 4 - 3 * A₂ ^ 2 * B₂ ^ 2 + 4 * B₂ ^ 4) =
          (-A₁ ^ 2 * A₂ * B₂ + 2 * A₁ * A₂ ^ 2 * B₁ - 4 * A₁ * B₁ * B₂ ^ 2 + A₂ * B₁ ^ 2 * B₂) *
            (X₂ + X₄ - 2 * X₃) := by rw [eX₂, eX₃, eX₄]; ring
      rw [hZ₁, show X₂ + X₄ - 2 * X₃ = 0 by linarith, mul_zero] at hid
      linarith [show (A₂ * B₂ * P ^ 2) ^ 2 = (A₂ * B₂) ^ 2 * (P ^ 2) ^ 2 by ring]
  have c9 : X₂ - X₄ = 2 * X₃ → False := fun h => elim_nine_sq_int hb₂ ha₂
    (by rw [add_comm]; exact hsq₂) (K := 2 * A₁ * B₁ * B₂) (M := 3 * A₂ * B₂ * P ^ 2) (by positivity) <| by
    have hid : (3 * A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) ^ 2 -
        (2 * A₁ * B₁ * B₂) ^ 2 * (B₂ ^ 2 + 9 * A₂ ^ 2) =
        (-3 * A₁ ^ 2 * A₂ * B₂ - 2 * A₁ * B₁ * B₂ ^ 2 + 3 * A₂ * B₁ ^ 2 * B₂) *
          (X₂ - X₄ - 2 * X₃) := by rw [eX₂, eX₃, eX₄]; ring
    rw [hZ₁, show X₂ - X₄ - 2 * X₃ = 0 by linarith, mul_zero] at hid
    linarith [show (3 * A₂ * B₂ * P ^ 2) ^ 2 = (3 * A₂ * B₂) ^ 2 * (P ^ 2) ^ 2 by ring]
  have c10 : X₁ + X₂ = 2 * X₄ → False := fun h => elim_nine_sq_int hb₂ ha₂
    (by rw [add_comm]; exact hsq₂) (K := B₁ * (A₁ * A₂ + B₁ * B₂))
    (M := B₂ * P * (A₁ * A₂ + B₁ * B₂)) (by positivity) <| by
    have hid : (B₂ * (A₁ * A₂ + B₁ * B₂)) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) -
        (B₁ * (A₁ * A₂ + B₁ * B₂)) ^ 2 * (B₂ ^ 2 + 9 * A₂ ^ 2) =
        (-A₁ ^ 2 * A₂ * B₂ - 3 * A₁ * A₂ ^ 2 * B₁ - A₁ * B₁ * B₂ ^ 2 - 3 * A₂ * B₁ ^ 2 * B₂) *
          (X₁ + X₂ - 2 * X₄) := by rw [eX₁, eX₂, eX₄]; ring
    rw [hZ₁, show X₁ + X₂ - 2 * X₄ = 0 by linarith, mul_zero] at hid
    linarith [show (B₂ * P * (A₁ * A₂ + B₁ * B₂)) ^ 2 = (B₂ * (A₁ * A₂ + B₁ * B₂)) ^ 2 * P ^ 2 by ring]
  have c11 : X₁ - X₃ = 2 * X₄ → ∃ r : ℕ, (r = p ∨ r = q) ∧ QuarticPythagoreanWitness r :=
    fun h => extract_quartic_int (Or.inl rfl) hp ha₁ hb₁ hab₁.ne' hsq₁
      (K := 2 * A₂ * B₂) (M := A₁ * B₁ * Q ^ 2) (by positivity) <| by
      have hid : (A₁ * B₁) ^ 2 * (A₂ ^ 2 + B₂ ^ 2) ^ 2 -
          (2 * A₂ * B₂) ^ 2 * (A₁ ^ 4 - 3 * A₁ ^ 2 * B₁ ^ 2 + 4 * B₁ ^ 4) =
          (2 * A₁ ^ 2 * A₂ * B₂ + A₁ * A₂ ^ 2 * B₁ - A₁ * B₁ * B₂ ^ 2 - 4 * A₂ * B₁ ^ 2 * B₂) *
            (X₁ - X₃ - 2 * X₄) := by rw [eX₁, eX₃, eX₄]; ring
      rw [hZ₂, show X₁ - X₃ - 2 * X₄ = 0 by linarith, mul_zero] at hid
      linarith [show (A₁ * B₁ * Q ^ 2) ^ 2 = (A₁ * B₁) ^ 2 * (Q ^ 2) ^ 2 by ring]
  have c12 : X₂ + X₃ = 2 * X₄ → ∃ r : ℕ, (r = p ∨ r = q) ∧ QuarticPythagoreanWitness r :=
    fun h => extract_quartic_int (Or.inr rfl) hq hb₂ ha₂ hab₂.ne
      (by rw [add_comm]; exact hsq₂) (K := 2 * A₁ * B₁) (M := A₂ * B₂ * P ^ 2) (by positivity) <| by
      have hid : (A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) ^ 2 -
          (2 * A₁ * B₁) ^ 2 * (B₂ ^ 4 - 3 * B₂ ^ 2 * A₂ ^ 2 + 4 * A₂ ^ 4) =
          (-A₁ ^ 2 * A₂ * B₂ - 4 * A₁ * A₂ ^ 2 * B₁ + 2 * A₁ * B₁ * B₂ ^ 2 + A₂ * B₁ ^ 2 * B₂) *
            (X₂ + X₃ - 2 * X₄) := by rw [eX₂, eX₃, eX₄]; ring
      rw [hZ₁, show X₂ + X₃ - 2 * X₄ = 0 by linarith, mul_zero] at hid
      linarith [show (A₂ * B₂ * P ^ 2) ^ 2 = (A₂ * B₂) ^ 2 * (P ^ 2) ^ 2 by ring]
  have c13 : X₂ - X₃ = 2 * X₄ → False := fun h => elim_nine_sq_int ha₂ hb₂ hsq₂
    (K := 2 * A₁ * A₂ * B₁) (M := 3 * A₂ * B₂ * P ^ 2) (by positivity) <| by
    have hid : (3 * A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) ^ 2 -
        (2 * A₁ * A₂ * B₁) ^ 2 * (A₂ ^ 2 + 9 * B₂ ^ 2) =
        (-3 * A₁ ^ 2 * A₂ * B₂ - 2 * A₁ * A₂ ^ 2 * B₁ + 3 * A₂ * B₁ ^ 2 * B₂) *
          (X₂ - X₃ - 2 * X₄) := by rw [eX₂, eX₃, eX₄]; ring
    rw [hZ₁, show X₂ - X₃ - 2 * X₄ = 0 by linarith, mul_zero] at hid
    linarith [show (3 * A₂ * B₂ * P ^ 2) ^ 2 = (3 * A₂ * B₂) ^ 2 * (P ^ 2) ^ 2 by ring]
  have c14 : X₃ - X₁ = 2 * X₄ → False := fun h => elim_nine_sq_int ha₁ hb₁ hsq₁
    (K := 2 * A₁ * A₂ * B₂) (M := 3 * A₁ * B₁ * Q ^ 2) (by positivity) <| by
    have hid : (3 * A₁ * B₁) ^ 2 * (A₂ ^ 2 + B₂ ^ 2) ^ 2 -
        (2 * A₁ * A₂ * B₂) ^ 2 * (A₁ ^ 2 + 9 * B₁ ^ 2) =
        (2 * A₁ ^ 2 * A₂ * B₂ + 3 * A₁ * A₂ ^ 2 * B₁ - 3 * A₁ * B₁ * B₂ ^ 2) *
          (X₃ - X₁ - 2 * X₄) := by rw [eX₁, eX₃, eX₄]; ring
    rw [hZ₂, show X₃ - X₁ - 2 * X₄ = 0 by linarith, mul_zero] at hid
    linarith [show (3 * A₁ * B₁ * Q ^ 2) ^ 2 = (3 * A₁ * B₁) ^ 2 * (Q ^ 2) ^ 2 by ring]
  have c15 : X₃ - X₂ = 2 * X₄ → ∃ r : ℕ, (r = p ∨ r = q) ∧ QuarticPythagoreanWitness r :=
    fun h => extract_quartic_int (Or.inr rfl) hq ha₂ hb₂ hab₂.ne' hsq₂
      (K := 2 * A₁ * B₁) (M := A₂ * B₂ * P ^ 2) (by positivity) <| by
      have hid : (A₂ * B₂) ^ 2 * (A₁ ^ 2 + B₁ ^ 2) ^ 2 -
          (2 * A₁ * B₁) ^ 2 * (A₂ ^ 4 - 3 * A₂ ^ 2 * B₂ ^ 2 + 4 * B₂ ^ 4) =
          (-A₁ ^ 2 * A₂ * B₂ - 2 * A₁ * A₂ ^ 2 * B₁ + 4 * A₁ * B₁ * B₂ ^ 2 + A₂ * B₁ ^ 2 * B₂) *
            (X₃ - X₂ - 2 * X₄) := by rw [eX₂, eX₃, eX₄]; ring
      rw [hZ₁, show X₃ - X₂ - 2 * X₄ = 0 by linarith, mul_zero] at hid
      linarith [show (A₂ * B₂ * P ^ 2) ^ 2 = (A₂ * B₂) ^ 2 * (P ^ 2) ^ 2 by ring]
  have htpa : twoPrimeAreas A₁ B₁ P A₂ B₂ Q = [X₁, X₂, X₃, X₄] := by
    simp only [twoPrimeAreas]
    rw [show P₁ P A₂ * Q₁ P B₂ = X₁ from rfl, show P₂ Q A₁ * Q₂ Q B₁ = X₂ from rfl,
        show P₃ A₁ B₁ A₂ B₂ * Q₃ A₁ B₁ A₂ B₂ = X₃ from rfl,
        show P₄ A₁ B₁ A₂ B₂ * Q₄ A₁ B₁ A₂ B₂ = X₄ from rfl,
        abs_of_pos b01, abs_of_pos b02, abs_of_pos b03, abs_of_pos b04]
  rw [htpa] at hm1 hm2 hm3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2 hm3
  exact dispatch_four_areas b01 b02 b03 b04 b_43 b_21 b_sum1 b_diff2 b_ap1 b_d2a b_d2b b_d3 b_d4
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 hne12 hne13 hne23 hm1 hm2 hm3 hrel

private theorem abs_neg_int (x : ℤ) : |-x| = |x| := abs_neg x

private theorem mem_twoPrimeAreas_swap_left (a₁ b₁ p a₂ b₂ q x : ℤ) :
    x ∈ twoPrimeAreas b₁ a₁ p a₂ b₂ q ↔ x ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q := by
  have h2 : P₂ q b₁ * Q₂ q a₁ = P₂ q a₁ * Q₂ q b₁ := by simp [P₂, Q₂]; ring
  have h3 : P₃ b₁ a₁ a₂ b₂ * Q₃ b₁ a₁ a₂ b₂ = -(P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) := by
    simp [P₃, Q₃, P₄, Q₄]; ring
  have h4 : P₄ b₁ a₁ a₂ b₂ * Q₄ b₁ a₁ a₂ b₂ = -(P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂) := by
    simp [P₃, Q₃, P₄, Q₄]; ring
  simp only [twoPrimeAreas, h2, h3, h4, abs_neg_int, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem mem_twoPrimeAreas_swap_right (a₁ b₁ p a₂ b₂ q x : ℤ) :
    x ∈ twoPrimeAreas a₁ b₁ p b₂ a₂ q ↔ x ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q := by
  have h1 : P₁ p b₂ * Q₁ p a₂ = P₁ p a₂ * Q₁ p b₂ := by simp [P₁, Q₁]; ring
  have h3 : P₃ a₁ b₁ b₂ a₂ * Q₃ a₁ b₁ b₂ a₂ = P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂ := by
    simp [P₃, Q₃, P₄, Q₄]; ring
  have h4 : P₄ a₁ b₁ b₂ a₂ * Q₄ a₁ b₁ b₂ a₂ = P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ := by
    simp [P₃, Q₃, P₄, Q₄]; ring
  simp only [twoPrimeAreas, h1, h3, h4, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem mem_twoPrimeAreas_swap_primes (a₁ b₁ p a₂ b₂ q x : ℤ) :
    x ∈ twoPrimeAreas a₂ b₂ q a₁ b₁ p ↔ x ∈ twoPrimeAreas a₁ b₁ p a₂ b₂ q := by
  have h3 : P₃ a₂ b₂ a₁ b₁ * Q₃ a₂ b₂ a₁ b₁ = P₃ a₁ b₁ a₂ b₂ * Q₃ a₁ b₁ a₂ b₂ := by
    simp [P₃, Q₃]; ring
  have h4 : P₄ a₂ b₂ a₁ b₁ * Q₄ a₂ b₂ a₁ b₁ = -(P₄ a₁ b₁ a₂ b₂ * Q₄ a₁ b₁ a₂ b₂) := by
    simp [P₄, Q₄]; ring
  simp only [twoPrimeAreas, h3, h4, abs_neg_int, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem order_pos_pair {p : ℕ} (hp : Nat.Prime p) {x y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hsq : x ^ 2 + y ^ 2 = (p : ℤ) ^ 2) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ a ^ 2 + b ^ 2 = p ^ 2 ∧
      ((a : ℤ) = x ∧ (b : ℤ) = y ∨ (a : ℤ) = y ∧ (b : ℤ) = x) := by
  have hne : x ≠ y := fun heq => by
    rw [heq] at hsq
    exact int_sq_ne_two_mul_sq (a := p) (ne_of_gt hy) (by linarith)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨y.toNat, x.toNat, by omega, by omega, ?_, Or.inr ⟨Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)⟩⟩
    have hz : ((y.toNat ^ 2 + x.toNat ^ 2 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; linarith
    exact Int.ofNat_inj.mp hz
  · refine ⟨x.toNat, y.toNat, by omega, by omega, ?_, Or.inl ⟨Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)⟩⟩
    have hz : ((x.toNat ^ 2 + y.toNat ^ 2 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; linarith
    exact Int.ofNat_inj.mp hz

/-- **Complete Semiprime Opposite-Corner-Missing Reduction Theorem**:
If an opposite-corner-missing `7-of-9` magic square (`IsMagicSum`, `AllDistinct`,
`IsCornerMissingSevenSquares`) has center `((p * q : ℕ) : ℤ) ^ 2` for primes `p, q : ℕ`, then
`p ≠ q`, `p % 4 = 1`, `q % 4 = 1`, and at least one of `r ∈ {p, q}` admits a coupled
`QuarticPythagoreanWitness` (`s² + t² = r² ∧ s⁴ - 3 * s² * t² + 4 * t⁴ = z²`). -/
theorem semiprime_cornerMissing_reduces_to_quartic_curve {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hcm : IsCornerMissingSevenSquares S)
    (hcen : S.a11 = ((p * q : ℕ) : ℤ) ^ 2) :
    p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧
      ∃ r : ℕ, (r = p ∨ r = q) ∧ QuarticPythagoreanWitness r := by
  have hp1 : p % 4 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact (no_cornerMissing_seven_squares_dvd_inert_mul_prime_pow_center (k := 2)
        (fun r hr hrd => by have := (Nat.prime_two.eq_one_or_self_of_dvd r hrd).resolve_left hr.ne_one; subst this; decide)
        hq (by rw [pow_one]) S hM hd hcm hcen).elim
    · by_contra hne
      exact no_cornerMissing_seven_squares_dvd_inert_mul_prime_pow_center (k := p)
        (fun r hr hrd => by have := (hp.eq_one_or_self_of_dvd r hrd).resolve_left hr.ne_one; subst this; omega)
        hq (by rw [pow_one]) S hM hd hcm hcen
  have hq1 : q % 4 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · exact (no_cornerMissing_seven_squares_dvd_inert_mul_prime_pow_center (k := 2)
        (fun r hr hrd => by have := (Nat.prime_two.eq_one_or_self_of_dvd r hrd).resolve_left hr.ne_one; subst this; decide)
        hp (by rw [pow_one, mul_comm]) S hM hd hcm hcen).elim
    · by_contra hne
      exact no_cornerMissing_seven_squares_dvd_inert_mul_prime_pow_center (k := q)
        (fun r hr hrd => by have := (hq.eq_one_or_self_of_dvd r hrd).resolve_left hr.ne_one; subst this; omega)
        hp (by rw [pow_one, mul_comm]) S hM hd hcm hcen
  have hpq : p ≠ q := fun heq => by
    subst heq
    exact no_cornerMissing_seven_squares_prime_power_center p 2 hp S hM hd hcm
      (by rw [sq]; exact hcen)
  refine ⟨hpq, hp1, hq1, ?_⟩
  obtain ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hsqx₁, hsqx₂, hareas⟩ :=
    semiprime_pythagorean_areas_mem_twoPrimeAreas hp hq hpq hp1 hq1
  obtain ⟨a₁, b₁, hb₁, hab₁, hsq₁, hor₁⟩ := order_pos_pair hp hx₁ hy₁ hsqx₁
  obtain ⟨a₂, b₂, hb₂, hab₂, hsq₂, hor₂⟩ := order_pos_pair hq hx₂ hy₂ hsqx₂
  have hmem_ord : ∀ z : ℤ, z ∈ twoPrimeAreas x₁ y₁ p x₂ y₂ q →
      z ∈ twoPrimeAreas (a₁ : ℤ) b₁ p a₂ b₂ q := by
    intro z hz
    rcases hor₁ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hor₂ with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
      rw [← e1, ← e2, ← e3, ← e4] at hz
    · exact hz
    · exact (mem_twoPrimeAreas_swap_right _ _ _ _ _ _ z).mp hz
    · exact (mem_twoPrimeAreas_swap_left _ _ _ _ _ _ z).mp hz
    · exact (mem_twoPrimeAreas_swap_left _ _ _ _ _ _ z).mp
        ((mem_twoPrimeAreas_swap_right _ _ _ _ _ _ z).mp hz)
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩,
      ⟨ne12, ne13, ne23⟩, hrel⟩ :=
    cornerMissing_gives_three_pythagorean_relation S hM hd hcm (p * q) (mul_pos hp.pos hq.pos) hcen
  set v₁ : ℤ := ((p₁ * q₁ : ℕ) : ℤ)
  set v₂ : ℤ := ((p₂ * q₂ : ℕ) : ℤ)
  set v₃ : ℤ := ((p₃ * q₃ : ℕ) : ℤ)
  have zne12 : v₁ ≠ v₂ := fun h => ne12 (Int.ofNat_inj.mp h)
  have zne13 : v₁ ≠ v₃ := fun h => ne13 (Int.ofNat_inj.mp h)
  have zne23 : v₂ ≠ v₃ := fun h => ne23 (Int.ofNat_inj.mp h)
  have m1 := hmem_ord v₁ (hareas p₁ q₁ h1p h1q h1c)
  have m2 := hmem_ord v₂ (hareas p₂ q₂ h2p h2q h2c)
  have m3 := hmem_ord v₃ (hareas p₃ q₃ h3p h3q h3c)
  have zrel : v₂ + v₃ = 2 * v₁ ∨ v₂ - v₃ = 2 * v₁ := by
    rcases hrel with h | h
    · left; exact_mod_cast h
    · right; have hz : (v₂ : ℤ) = v₃ + 2 * v₁ := by exact_mod_cast h
      linarith
  rcases le_total (a₂ * b₁) (a₁ * b₂) with hcr | hcr
  · exact ordered_twoPrime_three_areas_classify hp hq hpq hb₁ hab₁ hb₂ hab₂ hcr hsq₁ hsq₂
      zne12 zne13 zne23 m1 m2 m3 zrel
  · obtain ⟨r, hr, hw⟩ := ordered_twoPrime_three_areas_classify hq hp hpq.symm hb₂ hab₂ hb₁ hab₁ hcr
      hsq₂ hsq₁ zne12 zne13 zne23
      ((mem_twoPrimeAreas_swap_primes _ _ _ _ _ _ v₁).mpr m1)
      ((mem_twoPrimeAreas_swap_primes _ _ _ _ _ _ v₂).mpr m2)
      ((mem_twoPrimeAreas_swap_primes _ _ _ _ _ _ v₃).mpr m3) zrel
    exact ⟨r, hr.symm, hw⟩

end MagicSquared.Literature.CornerMissingTwoPrimeCurve
