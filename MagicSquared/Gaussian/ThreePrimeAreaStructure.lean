import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Ultrametric
import MagicSquared.Descent.CoprimeStepGCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Three-Prime Center Structure (`ω(c) = 3`: `c = p * q * r`) and Area Syzygies

Let `p, q, r` be pairwise distinct split primes (`p % 4 = 1`, `q % 4 = 1`, `r % 4 = 1`) and
`c = p * q * r`. This module proves:

1. **Valuation Disjointness & Complete Primitivity** (`three_prime_at_most_one_step_dvd`,
   `three_prime_exists_completely_primitive_triangle`,
   `three_prime_four_magic_triangles_exists_primitive`):
   On any primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
   `IsMagicSquareOfSquares R.toSquare`) with `R.r11 = p * q * r` and
   `R.toSquare = lucasSquare C u v`, `CoprimeStepGCD` and `Ultrametric` force at most `1` of the
   `4` steps `[u, v, u + v, u - v]` to be divisible by `p`, at most `1` by `q`, and at most `1`
   by `r`. By pigeonhole (`4 - 1 - 1 - 1 ≥ 1`), at least one step is coprime to `p * q * r`, so
   **at least one of the 4 magic Pythagorean triangles is completely primitive (`gcd(A, B) = 1`)**.
2. **Four Completely Primitive Three-Prime Brahmagupta–Fibonacci Compositions & Area Syzygies**
   (`four_three_prime_sq_sums`, `four_three_prime_coprime`, `three_prime_pairwise_area_syzygies`,
   `three_prime_walsh_hadamard_syzygies`, `three_prime_quadratic_area_syzygies`):
   From `a₁² + b₁² = p²`, `a₂² + b₂² = q²`, `a₃² + b₃² = r²`, the four trilinear compositions
   `(Pₖ, Qₖ)` (`k = 1..4`) satisfy `Pₖ² + Qₖ² = (p * q * r)²`, `gcd(|Pₖ|, |Qₖ|) = 1`, and exact
   pairwise, Walsh–Hadamard, cubic, and `p⁴, q⁴, r⁴` quadratic area syzygies.
-/

namespace MagicSquared.Gaussian.ThreePrimeAreaStructure

open MagicSquared.Ultrametric
open MagicSquared.Descent.CoprimeStepGCD

/-! ## Part 1: Step Divisibility Bounds and Complete Primitivity on `c = p * q * r` -/

private theorem ne_two_of_mod_four_eq_one {ℓ : ℕ} (h4 : ℓ % 4 = 1) : ℓ ≠ 2 := by omega

private theorem vp_eq_zero_iff_not_dvd {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {d : ℤ} (hd : d ≠ 0) :
    vp ℓ d = 0 ↔ ¬ ((ℓ : ℤ) ∣ d) := by
  have h1 : (ℓ : ℤ) ∣ d ↔ 1 ≤ vp ℓ d := by simpa using pow_dvd_iff_le_vp hℓ hd 1
  rw [h1]
  omega

/-- On a primitive `R` with `R.toSquare = lucasSquare C u v`, any odd prime `ℓ ∣ R.r11` has
`min (vp ℓ u) (vp ℓ v) = 0`, at least `3` of the `4` step valuations equal to `0`, and at most `1`
of `[u, v, u + v, u - v]` divisible by `ℓ`. -/
theorem odd_prime_at_most_one_step_dvd {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓ2 : ℓ ≠ 2)
    (R : RootSquare3x3) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) (hℓc : ℓ ∣ R.r11) :
    min (vp ℓ u) (vp ℓ v) = 0 ∧
      [vp ℓ u, vp ℓ v, vp ℓ (u + v), vp ℓ (u - v)].count 0 ≥ 3 ∧
      [u, v, u + v, u - v].countP (fun d => decide ((ℓ : ℤ) ∣ d)) ≤ 1 := by
  have hdist : AllDistinct (lucasSquare C u v) := hluc ▸ hmag.2.1
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v hdist
  have hnot_both := not_prime_dvd_r11_and_steps hℓ R hprim hluc hℓc
  have hm0 : min (vp ℓ u) (vp ℓ v) = 0 := by
    by_cases hdu : (ℓ : ℤ) ∣ u
    · have hndv : ¬ ((ℓ : ℤ) ∣ v) := fun hdv => hnot_both ⟨hdu, hdv⟩
      have hv0 : vp ℓ v = 0 := (vp_eq_zero_iff_not_dvd hℓ hv).mpr hndv
      omega
    · have hu0 : vp ℓ u = 0 := (vp_eq_zero_iff_not_dvd hℓ hu).mpr hdu
      omega
  have hcnt : [vp ℓ u, vp ℓ v, vp ℓ (u + v), vp ℓ (u - v)].count 0 ≥ 3 := by
    have h3 := (odd_prime_valuation_three_min hℓ hℓ2 hu hv hadd hsub).1
    rwa [hm0] at h3
  have eq_b : ∀ {d : ℤ}, d ≠ 0 → decide ((ℓ : ℤ) ∣ d) = decide (vp ℓ d ≠ 0) := by
    intro d hd
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have := vp_eq_zero_iff_not_dvd hℓ hd
    tauto
  have hcnt' := hcnt
  simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcnt'
  refine ⟨hm0, hcnt, ?_⟩
  simp only [List.countP_cons, List.countP_nil, eq_b hu, eq_b hv, eq_b hadd, eq_b hsub,
    decide_eq_true_eq]
  split_ifs at hcnt' ⊢ <;> omega

private theorem bool_three_pigeonhole (a b c : Bool) :
    (if (!a && !b && !c) = true then 1 else 0) +
      (if a = true then 1 else 0) + (if b = true then 1 else 0) +
      (if c = true then 1 else 0) ≥ 1 := by
  cases a <;> cases b <;> cases c <;> decide

/-- **Three-Prime Step Divisibility & Pigeonhole Theorem (`c = p * q * r`)**:
On any primitive `R` (`R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`) with
`R.r11 = p * q * r` (`p, q, r` primes `≡ 1 mod 4`) and `R.toSquare = lucasSquare C u v`:
at most `1` step is divisible by `p`, at most `1` by `q`, and at most `1` by `r`; hence at least
`1` step in `[u, v, u + v, u - v]` is simultaneously indivisible by `p`, `q`, and `r` (coprime
to `p * q * r`). -/
theorem three_prime_at_most_one_step_dvd {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (_hpq : p ≠ q) (_hpr : p ≠ r) (_hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1)
    (R : RootSquare3x3) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) (hr11 : R.r11 = p * q * r) :
    [u, v, u + v, u - v].countP (fun d => decide ((p : ℤ) ∣ d)) ≤ 1 ∧
      [u, v, u + v, u - v].countP (fun d => decide ((q : ℤ) ∣ d)) ≤ 1 ∧
      [u, v, u + v, u - v].countP (fun d => decide ((r : ℤ) ∣ d)) ≤ 1 ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun d => decide (Nat.Coprime (p * q * r) d)) ≥ 1 := by
  have hpc : p ∣ R.r11 := hr11 ▸ dvd_mul_of_dvd_left (dvd_mul_right p q) r
  have hqc : q ∣ R.r11 := hr11 ▸ dvd_mul_of_dvd_left (dvd_mul_left q p) r
  have hrc : r ∣ R.r11 := hr11 ▸ dvd_mul_left r (p * q)
  obtain ⟨_, _, hp1⟩ := odd_prime_at_most_one_step_dvd hp (ne_two_of_mod_four_eq_one hp4)
    R hprim hmag hluc hpc
  obtain ⟨_, _, hq1⟩ := odd_prime_at_most_one_step_dvd hq (ne_two_of_mod_four_eq_one hq4)
    R hprim hmag hluc hqc
  obtain ⟨_, _, hr1⟩ := odd_prime_at_most_one_step_dvd hr (ne_two_of_mod_four_eq_one hr4)
    R hprim hmag hluc hrc
  refine ⟨hp1, hq1, hr1, ?_⟩
  have hcop_eq : ∀ d : ℤ, decide (Nat.Coprime (p * q * r) d.natAbs) =
      (!decide ((p : ℤ) ∣ d) && !decide ((q : ℤ) ∣ d) && !decide ((r : ℤ) ∣ d)) := by
    intro d
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd,
      hr.coprime_iff_not_dvd, Int.ofNat_dvd_left]
  have hp1' := hp1; have hq1' := hq1; have hr1' := hr1
  simp only [List.countP_cons, List.countP_nil] at hp1' hq1' hr1'
  simp only [List.countP_cons, List.countP_nil, hcop_eq]
  have i1 := bool_three_pigeonhole (decide ((p : ℤ) ∣ u)) (decide ((q : ℤ) ∣ u)) (decide ((r : ℤ) ∣ u))
  have i2 := bool_three_pigeonhole (decide ((p : ℤ) ∣ v)) (decide ((q : ℤ) ∣ v)) (decide ((r : ℤ) ∣ v))
  have i3 := bool_three_pigeonhole (decide ((p : ℤ) ∣ u + v)) (decide ((q : ℤ) ∣ u + v))
    (decide ((r : ℤ) ∣ u + v))
  have i4 := bool_three_pigeonhole (decide ((p : ℤ) ∣ u - v)) (decide ((q : ℤ) ∣ u - v))
    (decide ((r : ℤ) ∣ u - v))
  omega

/-- For odd primes `p, q, r` and any Pythagorean pair `A² + B² = (p * q * r)²` with step
`2 * A * B = |d|`, the triangle is completely primitive (`Nat.gcd A B = 1`) iff `d` is divisible
by none of `p`, `q`, `r` (equivalently `Nat.Coprime (p * q * r) d.natAbs`). -/
theorem three_prime_triangle_gcd_eq_one_iff {p q r A B : ℕ} {d : ℤ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hpy : A ^ 2 + B ^ 2 = (p * q * r) ^ 2) (hd : 2 * (A : ℤ) * (B : ℤ) = |d|) :
    Nat.gcd A B = 1 ↔ (¬ ((p : ℤ) ∣ d) ∧ ¬ ((q : ℤ) ∣ d) ∧ ¬ ((r : ℤ) ∣ d)) := by
  have odd_dvd_gcd : ∀ {ℓ : ℕ}, Nat.Prime ℓ → ℓ ≠ 2 → ℓ ∣ p * q * r → (ℓ : ℤ) ∣ d →
      ℓ ∣ Nat.gcd A B := by
    intro ℓ hℓ hℓ2 hℓc hℓd
    have hnot2 : ¬ (ℓ ∣ 2) := fun h2 =>
      (Nat.prime_two.eq_one_or_self_of_dvd ℓ h2).elim hℓ.ne_one hℓ2
    have hℓ_abs : (ℓ : ℤ) ∣ |d| := by
      rcases abs_choice d with h | h <;> rw [h]
      · exact hℓd
      · exact dvd_neg.mpr hℓd
    rw [← hd] at hℓ_abs
    have hnat : ℓ ∣ 2 * (A * B) := Int.ofNat_dvd.mp (by convert hℓ_abs using 1; push_cast; ring)
    have hℓAB : ℓ ∣ A * B := (hℓ.dvd_mul.mp hnat).resolve_left hnot2
    have hsum : ℓ ^ 2 ∣ A ^ 2 + B ^ 2 := hpy ▸ pow_dvd_pow_of_dvd hℓc 2
    rw [Nat.dvd_gcd_iff]
    rcases hℓ.dvd_mul.mp hℓAB with hA | hB
    · have hB2 : ℓ ^ 2 ∣ B ^ 2 := (Nat.dvd_add_right (pow_dvd_pow_of_dvd hA 2)).mp hsum
      exact ⟨hA, hℓ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self ℓ (by decide : 2 ≠ 0)) hB2)⟩
    · have hA2 : ℓ ^ 2 ∣ A ^ 2 := (Nat.dvd_add_left (pow_dvd_pow_of_dvd hB 2)).mp hsum
      exact ⟨hℓ.dvd_of_dvd_pow (dvd_trans (dvd_pow_self ℓ (by decide : 2 ≠ 0)) hA2), hB⟩
  constructor
  · intro hg1
    refine ⟨fun hpd => ?_, fun hqd => ?_, fun hrd => ?_⟩
    · exact hp.not_dvd_one (hg1 ▸ odd_dvd_gcd hp hp2 (dvd_mul_of_dvd_left (dvd_mul_right p q) r) hpd)
    · exact hq.not_dvd_one (hg1 ▸ odd_dvd_gcd hq hq2 (dvd_mul_of_dvd_left (dvd_mul_left q p) r) hqd)
    · exact hr.not_dvd_one (hg1 ▸ odd_dvd_gcd hr hr2 (dvd_mul_left r (p * q)) hrd)
  · rintro ⟨hnp, hnq, hnr⟩
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro ℓ hℓ hℓg
    obtain ⟨hℓA, hℓB⟩ := Nat.dvd_gcd_iff.mp hℓg
    have hℓ_c2 : ℓ ∣ (p * q * r) ^ 2 :=
      hpy ▸ dvd_add (dvd_pow hℓA (by decide)) (dvd_pow hℓB (by decide))
    have hℓ_c : ℓ ∣ p * q * r := hℓ.dvd_of_dvd_pow hℓ_c2
    have hℓ_abs : (ℓ : ℤ) ∣ |d| := by
      rw [← hd]
      obtain ⟨k, rfl⟩ := hℓA
      exact ⟨2 * (k : ℤ) * (B : ℤ), by push_cast; ring⟩
    have hℓ_d : (ℓ : ℤ) ∣ d := by
      rcases abs_choice d with h | h
      · rwa [h] at hℓ_abs
      · exact dvd_neg.mp (h ▸ hℓ_abs)
    rcases hℓ.dvd_mul.mp hℓ_c with hpq_dvd | hr_dvd
    · rcases hℓ.dvd_mul.mp hpq_dvd with hp_dvd | hq_dvd
      · exact hnp ((hp.eq_one_or_self_of_dvd ℓ hp_dvd).resolve_left hℓ.ne_one ▸ hℓ_d)
      · exact hnq ((hq.eq_one_or_self_of_dvd ℓ hq_dvd).resolve_left hℓ.ne_one ▸ hℓ_d)
    · exact hnr ((hr.eq_one_or_self_of_dvd ℓ hr_dvd).resolve_left hℓ.ne_one ▸ hℓ_d)

private theorem exists_pythagorean_of_lucas_step {c : ℕ} (hc : 0 < c) {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v))
    {d : ℤ} (hd : d ∈ [u, v, u + v, u - v]) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = c ^ 2 ∧ 2 * (A : ℤ) * (B : ℤ) = |d| := by
  set S := lucasSquare ((c : ℤ) ^ 2) u v
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct _ u v hmag.2.1
  have hpos := hmag.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair c hc ((c : ℤ) ^ 2 - d)
      ((c : ℤ) ^ 2 + d) (by ring) (hpos S.a00 (by simp [S, Square3x3.toList, lucasSquare]))
      (hpos S.a22 (by simp [S, Square3x3.toList, lucasSquare])) (by omega)
    exact ⟨A, B, hA, hAB, hpy, by rwa [show (c : ℤ) ^ 2 - d - (c : ℤ) ^ 2 = -d by ring, abs_neg] at hs⟩
  · obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair c hc ((c : ℤ) ^ 2 - d)
      ((c : ℤ) ^ 2 + d) (by ring) (hpos S.a02 (by simp [S, Square3x3.toList, lucasSquare]))
      (hpos S.a20 (by simp [S, Square3x3.toList, lucasSquare])) (by omega)
    exact ⟨A, B, hA, hAB, hpy, by rwa [show (c : ℤ) ^ 2 - d - (c : ℤ) ^ 2 = -d by ring, abs_neg] at hs⟩
  · obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair c hc ((c : ℤ) ^ 2 - u - v)
      ((c : ℤ) ^ 2 + u + v) (by ring) (hpos S.a21 (by simp [S, Square3x3.toList, lucasSquare]))
      (hpos S.a01 (by simp [S, Square3x3.toList, lucasSquare])) (by omega)
    exact ⟨A, B, hA, hAB, hpy,
      by rwa [show (c : ℤ) ^ 2 - u - v - (c : ℤ) ^ 2 = -(u + v) by ring, abs_neg] at hs⟩
  · obtain ⟨A, B, hA, hAB, hpy, hs⟩ := pythagorean_of_pair c hc ((c : ℤ) ^ 2 - u + v)
      ((c : ℤ) ^ 2 + u - v) (by ring) (hpos S.a12 (by simp [S, Square3x3.toList, lucasSquare]))
      (hpos S.a10 (by simp [S, Square3x3.toList, lucasSquare])) (by omega)
    exact ⟨A, B, hA, hAB, hpy,
      by rwa [show (c : ℤ) ^ 2 - u + v - (c : ℤ) ^ 2 = -(u - v) by ring, abs_neg] at hs⟩

/-- **Existence of a Completely Primitive Magic Triangle on `c = p * q * r`**:
On any primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
`IsMagicSquareOfSquares R.toSquare`) with `R.r11 = p * q * r` (`p, q, r` pairwise distinct primes
`≡ 1 mod 4`) and `R.toSquare = lucasSquare C u v`, at least one of the 4 steps `d ∈ [u, v, u+v, u-v]`
yields a completely primitive Pythagorean triangle `0 < A < B`, `A² + B² = (p * q * r)²`,
`2 * A * B = |d|`, `Nat.gcd A B = 1`. -/
theorem three_prime_exists_completely_primitive_triangle {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1)
    (R : RootSquare3x3) (_hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) (hr11 : R.r11 = p * q * r) :
    ∃ d ∈ [u, v, u + v, u - v], ∃ A B : ℕ,
      0 < A ∧ A < B ∧ A ^ 2 + B ^ 2 = (p * q * r) ^ 2 ∧
      2 * (A : ℤ) * (B : ℤ) = |d| ∧ Nat.gcd A B = 1 := by
  obtain ⟨_, _, _, hcop_cnt⟩ :=
    three_prime_at_most_one_step_dvd hp hq hr hpq hpr hqr hp4 hq4 hr4 R hprim hmag hluc hr11
  have hC : C = ((p * q * r : ℕ) : ℤ) ^ 2 := by
    rw [center_eq_r11_sq_of_lucas R hluc, hr11]
  have hmag' : IsMagicSquareOfSquares (lucasSquare (((p * q * r : ℕ) : ℤ) ^ 2) u v) :=
    hC ▸ hluc ▸ hmag
  have hc_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hex_nat : ∃ s ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      Nat.Coprime (p * q * r) s := by
    by_contra hall
    push_neg at hall
    have h0 : [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun s => decide (Nat.Coprime (p * q * r) s)) = 0 :=
      List.countP_eq_zero.mpr (fun s hs => by simp [hall s hs])
    omega
  have hstep : ∃ d ∈ [u, v, u + v, u - v], Nat.Coprime (p * q * r) d.natAbs := by
    obtain ⟨s, hs, hcs⟩ := hex_nat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨u, by simp, hcs⟩
    · exact ⟨v, by simp, hcs⟩
    · exact ⟨u + v, by simp, hcs⟩
    · exact ⟨u - v, by simp, hcs⟩
  obtain ⟨d, hd, hcd⟩ := hstep
  obtain ⟨A, B, hA, hAB, hpy, habs⟩ := exists_pythagorean_of_lucas_step hc_pos hmag' hd
  have hnd : ¬ ((p : ℤ) ∣ d) ∧ ¬ ((q : ℤ) ∣ d) ∧ ¬ ((r : ℤ) ∣ d) := by
    simp only [Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd,
      hr.coprime_iff_not_dvd, ← Int.ofNat_dvd_left] at hcd
    exact ⟨hcd.1.1, hcd.1.2, hcd.2⟩
  have hg1 : Nat.gcd A B = 1 :=
    (three_prime_triangle_gcd_eq_one_iff hp hq hr (ne_two_of_mod_four_eq_one hp4)
      (ne_two_of_mod_four_eq_one hq4) (ne_two_of_mod_four_eq_one hr4) hpy habs).mpr hnd
  exact ⟨d, hd, A, B, hA, hAB, hpy, habs, hg1⟩

/-- **Four-Triangle Formulation on `c = p * q * r`**:
For any primitive `R` (`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`) with
`R.r11 = p * q * r`, the 4 Lucas-step Pythagorean triangles `(A₁, B₁), (A₂, B₂), (A₃, B₃), (A₄, B₄)`
corresponding to `u, v, u + v, u - v` have at least one completely primitive member (`gcd = 1`). -/
theorem three_prime_four_magic_triangles_exists_primitive {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hr11 : R.r11 = p * q * r) :
    ∃ u v : ℤ, ∃ A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ,
      R.toSquare = lucasSquare (((p * q * r : ℕ) : ℤ) ^ 2) u v ∧
      (0 < A₁ ∧ A₁ < B₁ ∧ A₁ ^ 2 + B₁ ^ 2 = (p * q * r) ^ 2 ∧ 2 * (A₁ : ℤ) * B₁ = |u|) ∧
      (0 < A₂ ∧ A₂ < B₂ ∧ A₂ ^ 2 + B₂ ^ 2 = (p * q * r) ^ 2 ∧ 2 * (A₂ : ℤ) * B₂ = |v|) ∧
      (0 < A₃ ∧ A₃ < B₃ ∧ A₃ ^ 2 + B₃ ^ 2 = (p * q * r) ^ 2 ∧ 2 * (A₃ : ℤ) * B₃ = |u + v|) ∧
      (0 < A₄ ∧ A₄ < B₄ ∧ A₄ ^ 2 + B₄ ^ 2 = (p * q * r) ^ 2 ∧ 2 * (A₄ : ℤ) * B₄ = |u - v|) ∧
      (Nat.gcd A₁ B₁ = 1 ∨ Nat.gcd A₂ B₂ = 1 ∨ Nat.gcd A₃ B₃ = 1 ∨ Nat.gcd A₄ B₄ = 1) := by
  obtain ⟨M, hM⟩ := hmag.1
  set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hluc0 : R.toSquare = lucasSquare R.toSquare.a11 u v := ((isMagic_iff_lucas _ M).mp hM).2
  have ha11 : R.toSquare.a11 = ((p * q * r : ℕ) : ℤ) ^ 2 := by
    change (R.r11 : ℤ) ^ 2 = _; rw [hr11]
  have hluc : R.toSquare = lucasSquare (((p * q * r : ℕ) : ℤ) ^ 2) u v := ha11 ▸ hluc0
  have hmag' : IsMagicSquareOfSquares (lucasSquare (((p * q * r : ℕ) : ℤ) ^ 2) u v) := hluc ▸ hmag
  have hc_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  obtain ⟨A₁, B₁, h1A, h1B, h1py, h1s⟩ := exists_pythagorean_of_lucas_step hc_pos hmag' (d := u) (by simp)
  obtain ⟨A₂, B₂, h2A, h2B, h2py, h2s⟩ := exists_pythagorean_of_lucas_step hc_pos hmag' (d := v) (by simp)
  obtain ⟨A₃, B₃, h3A, h3B, h3py, h3s⟩ := exists_pythagorean_of_lucas_step hc_pos hmag' (d := u + v) (by simp)
  obtain ⟨A₄, B₄, h4A, h4B, h4py, h4s⟩ := exists_pythagorean_of_lucas_step hc_pos hmag' (d := u - v) (by simp)
  obtain ⟨d, hd, A, B, hA, hAB, hpy, hs, hg1⟩ :=
    three_prime_exists_completely_primitive_triangle hp hq hr hpq hpr hqr hp4 hq4 hr4
      R hpos hprim hmag hluc hr11
  have eq_legs : ∀ {X Y : ℕ}, 0 < X → X < Y → X ^ 2 + Y ^ 2 = (p * q * r) ^ 2 →
      2 * (X : ℤ) * Y = |d| → A = X ∧ B = Y := by
    intro X Y hX hXY hXYpy hXYs
    have hprod : 2 * A * B = 2 * X * Y := by
      have : (2 * (A : ℤ) * B) = 2 * (X : ℤ) * Y := hs.trans hXYs.symm
      exact_mod_cast this
    exact pythagorean_legs_unique_of_prod hpy hXYpy hA hAB hX hXY hprod
  refine ⟨u, v, A₁, B₁, A₂, B₂, A₃, B₃, A₄, B₄, hluc,
    ⟨h1A, h1B, h1py, h1s⟩, ⟨h2A, h2B, h2py, h2s⟩, ⟨h3A, h3B, h3py, h3s⟩, ⟨h4A, h4B, h4py, h4s⟩, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := eq_legs h1A h1B h1py h1s; exact Or.inl hg1
  · obtain ⟨rfl, rfl⟩ := eq_legs h2A h2B h2py h2s; exact Or.inr (Or.inl hg1)
  · obtain ⟨rfl, rfl⟩ := eq_legs h3A h3B h3py h3s; exact Or.inr (Or.inr (Or.inl hg1))
  · obtain ⟨rfl, rfl⟩ := eq_legs h4A h4B h4py h4s; exact Or.inr (Or.inr (Or.inr hg1))

/-! ## Part 2: Four Completely Primitive Three-Prime Brahmagupta–Fibonacci Compositions -/

/-- First three-prime composition (`z₁ * z₂ * z₃`). -/
@[simp] def P₁ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  a₁ * a₂ * a₃ - a₁ * b₂ * b₃ - b₁ * a₂ * b₃ - b₁ * b₂ * a₃

@[simp] def Q₁ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ - b₁ * b₂ * b₃

/-- Second three-prime composition (`conj z₁ * z₂ * z₃`, i.e. `b₁ ↦ -b₁`). -/
@[simp] def P₂ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  a₁ * a₂ * a₃ - a₁ * b₂ * b₃ + b₁ * a₂ * b₃ + b₁ * b₂ * a₃

@[simp] def Q₂ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  a₁ * a₂ * b₃ + a₁ * b₂ * a₃ - b₁ * a₂ * a₃ + b₁ * b₂ * b₃

/-- Third three-prime composition (`z₁ * conj z₂ * z₃`, i.e. `b₂ ↦ -b₂`). -/
@[simp] def P₃ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  a₁ * a₂ * a₃ + a₁ * b₂ * b₃ - b₁ * a₂ * b₃ + b₁ * b₂ * a₃

@[simp] def Q₃ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  a₁ * a₂ * b₃ - a₁ * b₂ * a₃ + b₁ * a₂ * a₃ + b₁ * b₂ * b₃

/-- Fourth three-prime composition (`z₁ * z₂ * conj z₃`, i.e. `b₃ ↦ -b₃`). -/
@[simp] def P₄ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  a₁ * a₂ * a₃ + a₁ * b₂ * b₃ + b₁ * a₂ * b₃ - b₁ * b₂ * a₃

@[simp] def Q₄ (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : ℤ :=
  -a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ + b₁ * b₂ * b₃

/-- Explicit iterated Brahmagupta–Fibonacci factorizations of `(P₁, Q₁)..(P₄, Q₄)` via the
two-prime intermediate legs `(a₁ * a₂ ∓ b₁ * b₂, a₁ * b₂ ± b₁ * a₂)` composed with `(a₃, b₃)`. -/
theorem iterated_bf_decompositions (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) :
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * a₂ - b₁ * b₂) * a₃ - (a₁ * b₂ + b₁ * a₂) * b₃ ∧
      Q₁ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * a₂ - b₁ * b₂) * b₃ + (a₁ * b₂ + b₁ * a₂) * a₃) ∧
    (P₂ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * a₂ + b₁ * b₂) * a₃ - (a₁ * b₂ - b₁ * a₂) * b₃ ∧
      Q₂ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * a₂ + b₁ * b₂) * b₃ + (a₁ * b₂ - b₁ * a₂) * a₃) ∧
    (P₃ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * a₂ + b₁ * b₂) * a₃ + (a₁ * b₂ - b₁ * a₂) * b₃ ∧
      Q₃ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * a₂ + b₁ * b₂) * b₃ - (a₁ * b₂ - b₁ * a₂) * a₃) ∧
    (P₄ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * a₂ - b₁ * b₂) * a₃ + (a₁ * b₂ + b₁ * a₂) * b₃ ∧
      Q₄ a₁ b₁ a₂ b₂ a₃ b₃ = (a₁ * b₂ + b₁ * a₂) * a₃ - (a₁ * a₂ - b₁ * b₂) * b₃) := by
  simp only [P₁, Q₁, P₂, Q₂, P₃, Q₃, P₄, Q₄]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- **Three-Prime Brahmagupta–Fibonacci Norm Identity (`k = 1..4`)**:
Whenever `a₁² + b₁² = p²`, `a₂² + b₂² = q²`, and `a₃² + b₃² = r²`, all four compositions satisfy
`Pₖ² + Qₖ² = (p * q * r)²`. -/
theorem four_three_prime_sq_sums {a₁ b₁ p a₂ b₂ q a₃ b₃ r : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) (h₃ : a₃ ^ 2 + b₃ ^ 2 = r ^ 2) :
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 + (Q₁ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 = (p * q * r) ^ 2 ∧
    (P₂ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 + (Q₂ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 = (p * q * r) ^ 2 ∧
    (P₃ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 + (Q₃ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 = (p * q * r) ^ 2 ∧
    (P₄ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 + (Q₄ a₁ b₁ a₂ b₂ a₃ b₃) ^ 2 = (p * q * r) ^ 2 := by
  have key : ∀ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
      x₁ ^ 2 + y₁ ^ 2 = p ^ 2 → x₂ ^ 2 + y₂ ^ 2 = q ^ 2 → x₃ ^ 2 + y₃ ^ 2 = r ^ 2 →
      (P₁ x₁ y₁ x₂ y₂ x₃ y₃) ^ 2 + (Q₁ x₁ y₁ x₂ y₂ x₃ y₃) ^ 2 = (p * q * r) ^ 2 := by
    intro x₁ y₁ x₂ y₂ x₃ y₃ g₁ g₂ g₃
    calc (P₁ x₁ y₁ x₂ y₂ x₃ y₃) ^ 2 + (Q₁ x₁ y₁ x₂ y₂ x₃ y₃) ^ 2
        = (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) * (x₃ ^ 2 + y₃ ^ 2) := by simp [P₁, Q₁]; ring
      _ = p ^ 2 * q ^ 2 * r ^ 2 := by rw [g₁, g₂, g₃]
      _ = (p * q * r) ^ 2 := by ring
  have h₁' : a₁ ^ 2 + (-b₁) ^ 2 = p ^ 2 := by linear_combination h₁
  have h₂' : a₂ ^ 2 + (-b₂) ^ 2 = q ^ 2 := by linear_combination h₂
  have h₃' : a₃ ^ 2 + (-b₃) ^ 2 = r ^ 2 := by linear_combination h₃
  have e₂ : P₂ a₁ b₁ a₂ b₂ a₃ b₃ = P₁ a₁ (-b₁) a₂ b₂ a₃ b₃ ∧
      Q₂ a₁ b₁ a₂ b₂ a₃ b₃ = Q₁ a₁ (-b₁) a₂ b₂ a₃ b₃ := by
    simp only [P₁, Q₁, P₂, Q₂]; exact ⟨by ring, by ring⟩
  have e₃ : P₃ a₁ b₁ a₂ b₂ a₃ b₃ = P₁ a₁ b₁ a₂ (-b₂) a₃ b₃ ∧
      Q₃ a₁ b₁ a₂ b₂ a₃ b₃ = Q₁ a₁ b₁ a₂ (-b₂) a₃ b₃ := by
    simp only [P₁, Q₁, P₃, Q₃]; exact ⟨by ring, by ring⟩
  have e₄ : P₄ a₁ b₁ a₂ b₂ a₃ b₃ = P₁ a₁ b₁ a₂ b₂ a₃ (-b₃) ∧
      Q₄ a₁ b₁ a₂ b₂ a₃ b₃ = Q₁ a₁ b₁ a₂ b₂ a₃ (-b₃) := by
    simp only [P₁, Q₁, P₄, Q₄]; exact ⟨by ring, by ring⟩
  refine ⟨key a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃, ?_, ?_, ?_⟩
  · rw [e₂.1, e₂.2]; exact key a₁ (-b₁) a₂ b₂ a₃ b₃ h₁' h₂ h₃
  · rw [e₃.1, e₃.2]; exact key a₁ b₁ a₂ (-b₂) a₃ b₃ h₁ h₂' h₃
  · rw [e₄.1, e₄.2]; exact key a₁ b₁ a₂ b₂ a₃ (-b₃) h₁ h₂ h₃'

private theorem bf_sub_coprime {a b c d : ℤ} {m n : ℕ} (hmn : Nat.Coprime m n)
    (hab : a ^ 2 + b ^ 2 = (m : ℤ) ^ 2) (hcd : c ^ 2 + d ^ 2 = (n : ℤ) ^ 2)
    (hcop1 : Nat.gcd a.natAbs b.natAbs = 1) (hcop2 : Nat.gcd c.natAbs d.natAbs = 1) :
    Nat.gcd (a * c - b * d).natAbs (a * d + b * c).natAbs = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro ℓ hℓ hdvd
  obtain ⟨hxN, hyN⟩ := Nat.dvd_gcd_iff.mp hdvd
  have hx : (ℓ : ℤ) ∣ a * c - b * d := Int.ofNat_dvd_left.mpr hxN
  have hy : (ℓ : ℤ) ∣ a * d + b * c := Int.ofNat_dvd_left.mpr hyN
  have hnormZ : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = ((m * n : ℕ) : ℤ) ^ 2 := by
    calc (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
      _ = (m : ℤ) ^ 2 * (n : ℤ) ^ 2 := by rw [hab, hcd]
      _ = ((m * n : ℕ) : ℤ) ^ 2 := by push_cast; ring
  have hℓ_sqZ : (ℓ : ℤ) ∣ ((m * n : ℕ) : ℤ) ^ 2 :=
    hnormZ ▸ dvd_add (dvd_pow hx (by decide)) (dvd_pow hy (by decide))
  have hℓ_mn : ℓ ∣ m * n := hℓ.dvd_of_dvd_pow (Int.ofNat_dvd.mp (by simpa [Nat.cast_pow] using hℓ_sqZ))
  have dvd_cancel : ∀ {z : ℤ} {k : ℕ}, ¬ (ℓ ∣ k) → (ℓ : ℤ) ∣ z * (k : ℤ) ^ 2 → ℓ ∣ z.natAbs := by
    intro z k hnk hzk
    have hnat : ℓ ∣ z.natAbs * k ^ 2 := by
      have : (ℓ : ℤ) ∣ z * ((k ^ 2 : ℕ) : ℤ) := by simpa [Nat.cast_pow] using hzk
      rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_ofNat] at this
      exact this
    exact ((hℓ.coprime_iff_not_dvd.mpr hnk).pow_right 2).dvd_of_dvd_mul_right hnat
  rcases hℓ.dvd_mul.mp hℓ_mn with hℓm | hℓn
  · have hnn : ¬ (ℓ ∣ n) := fun hℓn => hℓ.not_dvd_one (hmn ▸ Nat.dvd_gcd hℓm hℓn)
    have ha : (ℓ : ℤ) ∣ a * (n : ℤ) ^ 2 := by
      rw [← hcd, show a * (c ^ 2 + d ^ 2) = (a * c - b * d) * c + (a * d + b * c) * d by ring]
      exact dvd_add (dvd_mul_of_dvd_left hx c) (dvd_mul_of_dvd_left hy d)
    have hb : (ℓ : ℤ) ∣ b * (n : ℤ) ^ 2 := by
      rw [← hcd, show b * (c ^ 2 + d ^ 2) = (a * d + b * c) * c - (a * c - b * d) * d by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hy c) (dvd_mul_of_dvd_left hx d)
    exact hℓ.not_dvd_one (hcop1 ▸ Nat.dvd_gcd (dvd_cancel hnn ha) (dvd_cancel hnn hb))
  · have hnm : ¬ (ℓ ∣ m) := fun hℓm => hℓ.not_dvd_one (hmn ▸ Nat.dvd_gcd hℓm hℓn)
    have hc : (ℓ : ℤ) ∣ c * (m : ℤ) ^ 2 := by
      rw [← hab, show c * (a ^ 2 + b ^ 2) = (a * c - b * d) * a + (a * d + b * c) * b by ring]
      exact dvd_add (dvd_mul_of_dvd_left hx a) (dvd_mul_of_dvd_left hy b)
    have hd : (ℓ : ℤ) ∣ d * (m : ℤ) ^ 2 := by
      rw [← hab, show d * (a ^ 2 + b ^ 2) = (a * d + b * c) * a - (a * c - b * d) * b by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hy a) (dvd_mul_of_dvd_left hx b)
    exact hℓ.not_dvd_one (hcop2 ▸ Nat.dvd_gcd (dvd_cancel hnm hc) (dvd_cancel hnm hd))

/-- **Complete Primitivity of All Four Three-Prime Compositions**:
For pairwise coprime `p, q, r : ℕ` (in particular pairwise distinct primes) and primitive factor
pairs `aᵢ² + bᵢ² = pᵢ²` (`gcd(|aᵢ|, |bᵢ|) = 1`), all four compositions `(Pₖ, Qₖ)` are completely
primitive: `Nat.gcd |Pₖ| |Qₖ| = 1` for `k = 1, 2, 3, 4`. -/
theorem four_three_prime_coprime {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} {p q r : ℕ}
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p : ℤ) ^ 2)
    (h₂ : a₂ ^ 2 + b₂ ^ 2 = (q : ℤ) ^ 2)
    (h₃ : a₃ ^ 2 + b₃ ^ 2 = (r : ℤ) ^ 2)
    (hc₁ : Nat.gcd a₁.natAbs b₁.natAbs = 1)
    (hc₂ : Nat.gcd a₂.natAbs b₂.natAbs = 1)
    (hc₃ : Nat.gcd a₃.natAbs b₃.natAbs = 1) :
    Nat.gcd (P₁ a₁ b₁ a₂ b₂ a₃ b₃).natAbs (Q₁ a₁ b₁ a₂ b₂ a₃ b₃).natAbs = 1 ∧
    Nat.gcd (P₂ a₁ b₁ a₂ b₂ a₃ b₃).natAbs (Q₂ a₁ b₁ a₂ b₂ a₃ b₃).natAbs = 1 ∧
    Nat.gcd (P₃ a₁ b₁ a₂ b₂ a₃ b₃).natAbs (Q₃ a₁ b₁ a₂ b₂ a₃ b₃).natAbs = 1 ∧
    Nat.gcd (P₄ a₁ b₁ a₂ b₂ a₃ b₃).natAbs (Q₄ a₁ b₁ a₂ b₂ a₃ b₃).natAbs = 1 := by
  have hpqr : Nat.Coprime (p * q) r := Nat.coprime_mul_iff_left.mpr ⟨hpr, hqr⟩
  have key : ∀ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
      x₁ ^ 2 + y₁ ^ 2 = (p : ℤ) ^ 2 → x₂ ^ 2 + y₂ ^ 2 = (q : ℤ) ^ 2 →
      x₃ ^ 2 + y₃ ^ 2 = (r : ℤ) ^ 2 →
      Nat.gcd x₁.natAbs y₁.natAbs = 1 → Nat.gcd x₂.natAbs y₂.natAbs = 1 →
      Nat.gcd x₃.natAbs y₃.natAbs = 1 →
      Nat.gcd (P₁ x₁ y₁ x₂ y₂ x₃ y₃).natAbs (Q₁ x₁ y₁ x₂ y₂ x₃ y₃).natAbs = 1 := by
    intro x₁ y₁ x₂ y₂ x₃ y₃ g₁ g₂ g₃ k₁ k₂ k₃
    have g₁₂ : (x₁ * x₂ - y₁ * y₂) ^ 2 + (x₁ * y₂ + y₁ * x₂) ^ 2 = ((p * q : ℕ) : ℤ) ^ 2 := by
      calc (x₁ * x₂ - y₁ * y₂) ^ 2 + (x₁ * y₂ + y₁ * x₂) ^ 2
          = (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by ring
        _ = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 := by rw [g₁, g₂]
        _ = ((p * q : ℕ) : ℤ) ^ 2 := by push_cast; ring
    have k₁₂ := bf_sub_coprime hpq g₁ g₂ k₁ k₂
    have k₁₂₃ := bf_sub_coprime hpqr g₁₂ g₃ k₁₂ k₃
    have eP : P₁ x₁ y₁ x₂ y₂ x₃ y₃ = (x₁ * x₂ - y₁ * y₂) * x₃ - (x₁ * y₂ + y₁ * x₂) * y₃ := by
      simp [P₁]; ring
    have eQ : Q₁ x₁ y₁ x₂ y₂ x₃ y₃ = (x₁ * x₂ - y₁ * y₂) * y₃ + (x₁ * y₂ + y₁ * x₂) * x₃ := by
      simp [Q₁]; ring
    rwa [eP, eQ]
  have h₁' : a₁ ^ 2 + (-b₁) ^ 2 = (p : ℤ) ^ 2 := by linear_combination h₁
  have h₂' : a₂ ^ 2 + (-b₂) ^ 2 = (q : ℤ) ^ 2 := by linear_combination h₂
  have h₃' : a₃ ^ 2 + (-b₃) ^ 2 = (r : ℤ) ^ 2 := by linear_combination h₃
  have e₂ : P₂ a₁ b₁ a₂ b₂ a₃ b₃ = P₁ a₁ (-b₁) a₂ b₂ a₃ b₃ ∧
      Q₂ a₁ b₁ a₂ b₂ a₃ b₃ = Q₁ a₁ (-b₁) a₂ b₂ a₃ b₃ := by
    simp only [P₁, Q₁, P₂, Q₂]; exact ⟨by ring, by ring⟩
  have e₃ : P₃ a₁ b₁ a₂ b₂ a₃ b₃ = P₁ a₁ b₁ a₂ (-b₂) a₃ b₃ ∧
      Q₃ a₁ b₁ a₂ b₂ a₃ b₃ = Q₁ a₁ b₁ a₂ (-b₂) a₃ b₃ := by
    simp only [P₁, Q₁, P₃, Q₃]; exact ⟨by ring, by ring⟩
  have e₄ : P₄ a₁ b₁ a₂ b₂ a₃ b₃ = P₁ a₁ b₁ a₂ b₂ a₃ (-b₃) ∧
      Q₄ a₁ b₁ a₂ b₂ a₃ b₃ = Q₁ a₁ b₁ a₂ b₂ a₃ (-b₃) := by
    simp only [P₁, Q₁, P₄, Q₄]; exact ⟨by ring, by ring⟩
  refine ⟨key a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ hc₁ hc₂ hc₃, ?_, ?_, ?_⟩
  · rw [e₂.1, e₂.2]; exact key a₁ (-b₁) a₂ b₂ a₃ b₃ h₁' h₂ h₃ (by simpa using hc₁) hc₂ hc₃
  · rw [e₃.1, e₃.2]; exact key a₁ b₁ a₂ (-b₂) a₃ b₃ h₁ h₂' h₃ hc₁ (by simpa using hc₂) hc₃
  · rw [e₄.1, e₄.2]; exact key a₁ b₁ a₂ b₂ a₃ (-b₃) h₁ h₂ h₃' hc₁ hc₂ (by simpa using hc₃)

/-! ## Explicit Area Expansions and Sum / Difference / Quadratic Syzygies -/

/-- Explicit trilinear expansions of the four signed half-areas `Pₖ * Qₖ`. -/
theorem four_three_prime_area_expansions (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) :
    P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ =
      a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) * (a₃ ^ 2 - b₃ ^ 2) +
        (a₁ ^ 2 - b₁ ^ 2) * a₂ * b₂ * (a₃ ^ 2 - b₃ ^ 2) +
        (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) * a₃ * b₃ -
        4 * a₁ * b₁ * a₂ * b₂ * a₃ * b₃ ∧
    P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ =
      -(a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) * (a₃ ^ 2 - b₃ ^ 2)) +
        (a₁ ^ 2 - b₁ ^ 2) * a₂ * b₂ * (a₃ ^ 2 - b₃ ^ 2) +
        (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) * a₃ * b₃ +
        4 * a₁ * b₁ * a₂ * b₂ * a₃ * b₃ ∧
    P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ =
      a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) * (a₃ ^ 2 - b₃ ^ 2) -
        (a₁ ^ 2 - b₁ ^ 2) * a₂ * b₂ * (a₃ ^ 2 - b₃ ^ 2) +
        (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) * a₃ * b₃ +
        4 * a₁ * b₁ * a₂ * b₂ * a₃ * b₃ ∧
    P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ =
      a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) * (a₃ ^ 2 - b₃ ^ 2) +
        (a₁ ^ 2 - b₁ ^ 2) * a₂ * b₂ * (a₃ ^ 2 - b₃ ^ 2) -
        (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) * a₃ * b₃ +
        4 * a₁ * b₁ * a₂ * b₂ * a₃ * b₃ := by
  simp only [P₁, Q₁, P₂, Q₂, P₃, Q₃, P₄, Q₄]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Pairwise Sum and Difference Area Syzygies**:
Factored sum and difference identities pairing `(P₁ * Q₁, P₄ * Q₄)` and `(P₂ * Q₂, P₃ * Q₃)`
along the third factor `(a₃, b₃)` (with symmetric counterparts along `(a₁, b₁)` and `(a₂, b₂)`). -/
theorem three_prime_pairwise_area_syzygies (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) :
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ =
      2 * (a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) + (a₁ ^ 2 - b₁ ^ 2) * a₂ * b₂) * (a₃ ^ 2 - b₃ ^ 2)) ∧
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ =
      2 * ((a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) - 4 * a₁ * b₁ * a₂ * b₂) * a₃ * b₃) ∧
    (P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ =
      2 * (a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) - (a₁ ^ 2 - b₁ ^ 2) * a₂ * b₂) * (a₃ ^ 2 - b₃ ^ 2)) ∧
    (P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ =
      2 * ((a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) + 4 * a₁ * b₁ * a₂ * b₂) * a₃ * b₃) := by
  simp only [P₁, Q₁, P₂, Q₂, P₃, Q₃, P₄, Q₄]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Walsh–Hadamard Four-Area Sum/Difference Syzygies**:
Exact linear combinations isolating each pure monomial product of `aᵢ * bᵢ` and `aᵢ² - bᵢ²`. -/
theorem three_prime_walsh_hadamard_syzygies (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) :
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ =
      4 * a₁ * b₁ * (a₂ ^ 2 - b₂ ^ 2) * (a₃ ^ 2 - b₃ ^ 2)) ∧
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ =
      4 * (a₁ ^ 2 - b₁ ^ 2) * a₂ * b₂ * (a₃ ^ 2 - b₃ ^ 2)) ∧
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ =
      4 * (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) * a₃ * b₃) ∧
    (P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ =
      16 * a₁ * b₁ * a₂ * b₂ * a₃ * b₃) := by
  simp only [P₁, Q₁, P₂, Q₂, P₃, Q₃, P₄, Q₄]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Cubic Walsh–Hadamard Area Syzygy**:
Product relation linking all four Walsh–Hadamard linear combinations of `Pₖ * Qₖ`. -/
theorem three_prime_cubic_area_syzygy (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) :
    (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃) *
      (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃) *
      (P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ +
        P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ -
        P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃) =
      4 *
        (P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃ +
          P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃ +
          P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃ -
          P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃) *
        ((a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2) * (a₃ ^ 2 - b₃ ^ 2)) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := three_prime_walsh_hadamard_syzygies a₁ b₁ a₂ b₂ a₃ b₃
  rw [h1, h2, h3, h4]
  ring

/-- **Three-Prime Quadratic Cross-Area Syzygies**:
Pairing the four completely primitive areas in any of the three `2 + 2` partitions isolates
`p⁴`, `q⁴`, and `r⁴` directly. -/
theorem three_prime_quadratic_area_syzygies {a₁ b₁ p a₂ b₂ q a₃ b₃ r : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2) (h₃ : a₃ ^ 2 + b₃ ^ 2 = r ^ 2) :
    ((P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃) *
        (P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃) +
      (P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃) *
        (P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃) =
      4 * p ^ 4 * a₂ * b₂ * a₃ * b₃ * (a₂ ^ 2 - b₂ ^ 2) * (a₃ ^ 2 - b₃ ^ 2)) ∧
    ((P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃) *
        (P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃) +
      (P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃) *
        (P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃) =
      4 * q ^ 4 * a₁ * b₁ * a₃ * b₃ * (a₁ ^ 2 - b₁ ^ 2) * (a₃ ^ 2 - b₃ ^ 2)) ∧
    ((P₁ a₁ b₁ a₂ b₂ a₃ b₃ * Q₁ a₁ b₁ a₂ b₂ a₃ b₃) *
        (P₄ a₁ b₁ a₂ b₂ a₃ b₃ * Q₄ a₁ b₁ a₂ b₂ a₃ b₃) +
      (P₂ a₁ b₁ a₂ b₂ a₃ b₃ * Q₂ a₁ b₁ a₂ b₂ a₃ b₃) *
        (P₃ a₁ b₁ a₂ b₂ a₃ b₃ * Q₃ a₁ b₁ a₂ b₂ a₃ b₃) =
      4 * r ^ 4 * a₁ * b₁ * a₂ * b₂ * (a₁ ^ 2 - b₁ ^ 2) * (a₂ ^ 2 - b₂ ^ 2)) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := four_three_prime_area_expansions a₁ b₁ a₂ b₂ a₃ b₃
  rw [e₁, e₂, e₃, e₄]
  have hp4 : p ^ 4 = (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by rw [h₁]; ring
  have hq4 : q ^ 4 = (a₂ ^ 2 + b₂ ^ 2) ^ 2 := by rw [h₂]; ring
  have hr4 : r ^ 4 = (a₃ ^ 2 + b₃ ^ 2) ^ 2 := by rw [h₃]; ring
  rw [hp4, hq4, hr4]
  refine ⟨by ring, by ring, by ring⟩

end MagicSquared.Gaussian.ThreePrimeAreaStructure
