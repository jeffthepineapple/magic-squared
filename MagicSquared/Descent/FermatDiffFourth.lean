import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fermat's Difference of Fourth Powers Cannot Be a Nonzero Square

We prove by Fermat's method of infinite descent that there are no nonzero integers
`a`, `b`, `c` satisfying `a ^ 4 - b ^ 4 = c ^ 2` (and the corresponding `ℕ` theorem
`not_fermat_diff_42_nat`).

This is the key Diophantine prerequisite for ruling out square steps in `3 × 3` magic
squares of squares (`NoSquareStep`, `MagicSquareOfFourthPowersImpossible`, etc.).
-/

namespace MagicSquared.Descent.FermatDiffFourth

/-- Shorthand for three nonzero integers `a`, `b`, `c` satisfying `a ^ 4 - b ^ 4 = c ^ 2`. -/
private def DiffFermat42 (a b c : ℤ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 4 - b ^ 4 = c ^ 2

/-- A solution to `a ^ 4 - b ^ 4 = c ^ 2` is minimal if it minimizes `Int.natAbs a`. -/
private def Minimal (a b c : ℤ) : Prop :=
  DiffFermat42 a b c ∧ ∀ a1 b1 c1 : ℤ, DiffFermat42 a1 b1 c1 → Int.natAbs a ≤ Int.natAbs a1

private theorem exists_minimal {a b c : ℤ} (h : DiffFermat42 a b c) :
    ∃ a0 b0 c0 : ℤ, Minimal a0 b0 c0 := by
  classical
  let S : Set ℕ := { n | ∃ s : ℤ × ℤ × ℤ, DiffFermat42 s.1 s.2.1 s.2.2 ∧ n = Int.natAbs s.1 }
  have hS : S.Nonempty := ⟨Int.natAbs a, ⟨(a, b, c), h, rfl⟩⟩
  obtain ⟨⟨a0, b0, c0⟩, hs0, hm⟩ := Nat.find_spec hS
  refine ⟨a0, b0, c0, hs0, ?_⟩
  intro a1 b1 c1 h1
  rw [← hm]
  exact Nat.find_min' hS ⟨(a1, b1, c1), h1, rfl⟩

private theorem neg_a_of_minimal {a b c : ℤ} (h : Minimal a b c) : Minimal (-a) b c := by
  refine ⟨⟨neg_ne_zero.mpr h.1.1, h.1.2.1, h.1.2.2.1, ?_⟩, ?_⟩
  · linear_combination h.1.2.2.2
  · rw [Int.natAbs_neg]
    exact h.2

private theorem exists_pos_minimal {a b c : ℤ} (h : DiffFermat42 a b c) :
    ∃ a0 b0 c0 : ℤ, Minimal a0 b0 c0 ∧ 0 < a0 := by
  obtain ⟨a0, b0, c0, hm⟩ := exists_minimal h
  rcases lt_trichotomy 0 a0 with ha | rfl | ha
  · exact ⟨a0, b0, c0, hm, ha⟩
  · exact absurd rfl hm.1.1
  · exact ⟨-a0, b0, c0, neg_a_of_minimal hm, neg_pos.mpr ha⟩

private theorem scale_down {a b c k : ℤ} (hk : k ≠ 0)
    (h : DiffFermat42 (k * a) (k * b) (k ^ 2 * c)) : DiffFermat42 a b c := by
  refine ⟨right_ne_zero_of_mul h.1, right_ne_zero_of_mul h.2.1, right_ne_zero_of_mul h.2.2.1, ?_⟩
  apply (mul_right_inj' (pow_ne_zero 4 hk)).mp
  linear_combination h.2.2.2

private theorem coprime_of_minimal {a b c : ℤ} (h : Minimal a b c) : IsCoprime a b := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hab
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
  obtain ⟨a1, rfl⟩ := Int.natCast_dvd.mpr hpa
  obtain ⟨b1, rfl⟩ := Int.natCast_dvd.mpr hpb
  have hpc : (p : ℤ) ^ 2 ∣ c := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2.2]
    refine ⟨a1 ^ 4 - b1 ^ 4, ?_⟩
    ring
  obtain ⟨c1, rfl⟩ := hpc
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hf : DiffFermat42 a1 b1 c1 := scale_down hp0 h.1
  have hle : Int.natAbs ((p : ℤ) * a1) ≤ Int.natAbs a1 := h.2 a1 b1 c1 hf
  have hlt : Int.natAbs a1 < Int.natAbs ((p : ℤ) * a1) := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hf.1) hp.one_lt
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt hle)

private theorem pos_sq_of_gcd_eq_one {x y z : ℤ} (hx : 0 < x) (hgcd : Int.gcd x y = 1)
    (heq : x * y = z ^ 2) : ∃ u : ℤ, u ≠ 0 ∧ x = u ^ 2 := by
  obtain ⟨u, hu | hu⟩ := Int.sq_of_gcd_eq_one hgcd heq
  · refine ⟨u, ?_, hu⟩
    rintro rfl
    linarith
  · exfalso
    have hnonneg : 0 ≤ u ^ 2 := sq_nonneg u
    linarith

private theorem pos_of_two_mul_pos {r s x : ℤ} (hx : 0 < x) (hr : 0 < r)
    (heq : x = 2 * r * s) : 0 < s := by
  by_contra hs
  have hs' : s ≤ 0 := not_lt.mp hs
  have hle : 2 * r * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hs'
  linarith

private theorem natAbs_lt_of_fourth_sum {a j k : ℤ} (hk0 : k ≠ 0)
    (ha : a = j ^ 4 + k ^ 4) : Int.natAbs j < Int.natAbs a := by
  have hj2 : (Int.natAbs j : ℤ) ≤ j ^ 2 := Int.natAbs_le_self_sq j
  have hj4 : j ^ 2 ≤ j ^ 4 := by
    have hsq : j ^ 2 ≤ (j ^ 2) ^ 2 := Int.le_self_sq (j ^ 2)
    have hpow : (j ^ 2) ^ 2 = j ^ 4 := by ring
    linarith
  have hk4 : 0 < k ^ 4 := by
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
    have hpow : k ^ 4 = (k ^ 2) ^ 2 := by ring
    rw [hpow]
    exact sq_pos_of_pos hk2
  have hj2_nonneg : 0 ≤ j ^ 2 := sq_nonneg j
  have ha_pos : 0 < a := by linarith
  have ha_abs : (Int.natAbs a : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha_pos)
  have hlt_int : (Int.natAbs j : ℤ) < (Int.natAbs a : ℤ) := by linarith
  exact Int.ofNat_lt.mp hlt_int

private theorem natAbs_lt_of_sq_sum {a m n : ℤ} (ha_pos : 0 < a) (hm_nonneg : 0 ≤ m)
    (hn0 : n ≠ 0) (ha2 : a ^ 2 = m ^ 2 + n ^ 2) : Int.natAbs m < Int.natAbs a := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn0
  have hm_lt_a : m < a := by
    by_contra hle
    have hle' : a ≤ m := not_lt.mp hle
    have hprod : 0 ≤ (m - a) * (m + a) := mul_nonneg (by linarith) (by linarith)
    have hdiff : (m - a) * (m + a) = m ^ 2 - a ^ 2 := by ring
    linarith
  have hm_abs : (Int.natAbs m : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
  have ha_abs : (Int.natAbs a : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha_pos)
  have hlt_int : (Int.natAbs m : ℤ) < (Int.natAbs a : ℤ) := by linarith
  exact Int.ofNat_lt.mp hlt_int

private theorem exists_even_odd_pos {a b m n : ℤ} (hb0 : b ≠ 0)
    (ht2 : b ^ 2 = 2 * m * n) (ht3 : a ^ 2 = m ^ 2 + n ^ 2)
    (ht4 : Int.gcd m n = 1) (ht5 : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0)
    (ht6 : 0 ≤ m) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x % 2 = 0 ∧ y % 2 = 1 ∧
      Int.gcd y x = 1 ∧ b ^ 2 = 2 * x * y ∧ a ^ 2 = x ^ 2 + y ^ 2 := by
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
  have hm_pos : 0 < m := by
    rcases eq_or_lt_of_le ht6 with rfl | hm_pos
    · linarith
    · exact hm_pos
  have hn_pos : 0 < n := pos_of_two_mul_pos hb2_pos hm_pos ht2
  rcases ht5 with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
  · refine ⟨m, n, hm_pos, hn_pos, hm2, hn2, ?_, ht2, ht3⟩
    rw [Int.gcd_comm]
    exact ht4
  · refine ⟨n, m, hn_pos, hm_pos, hn2, hm2, ht4, ?_, ?_⟩
    · linear_combination ht2
    · linear_combination ht3

private theorem not_minimal {a b c : ℤ} (h : Minimal a b c) (ha_pos : 0 < a) : False := by
  have ht : PythagoreanTriple (b ^ 2) c (a ^ 2) := by
    delta PythagoreanTriple
    linear_combination -h.1.2.2.2
  have hgcd : Int.gcd (b ^ 2) c = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have hba : IsCoprime (b ^ 2) (a ^ 4) := (coprime_of_minimal h).symm.pow
    have hba' : IsCoprime (b ^ 2) (c * c + b ^ 2 * b ^ 2) := by
      rwa [show c * c + b ^ 2 * b ^ 2 = a ^ 4 by linear_combination -h.1.2.2.2]
    exact hba'.of_add_mul_right_right.of_mul_right_left
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  rcases ht.even_odd_of_coprime hgcd with ⟨hb2_even, hc_odd⟩ | ⟨hb2_odd, _⟩
  · -- Case 1: b is even, c is odd
    have hgcd' : Int.gcd c (b ^ 2) = 1 := by
      rw [Int.gcd_comm]
      exact hgcd
    obtain ⟨m, n, _, ht2, ht3, ht4, ht5, ht6⟩ :=
      ht.symm.coprime_classification' hgcd' hc_odd ha2_pos
    obtain ⟨x, y, hx_pos, hy_pos, _, hy2, hyx, hb2, ha2⟩ :=
      exists_even_odd_pos h.1.2.1 ht2 ht3 ht4 ht5 ht6
    have htt : PythagoreanTriple y x a := by
      delta PythagoreanTriple
      linear_combination -ha2
    obtain ⟨r, s, htt1, htt2, htt3, htt4, _, htt6⟩ :=
      htt.coprime_classification' hyx hy2 ha_pos
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le htt6 with rfl | hr_pos
      · exfalso
        rw [mul_zero, zero_mul] at htt2
        exact ne_of_gt hx_pos htt2
      · exact hr_pos
    have hs_pos : 0 < s := pos_of_two_mul_pos hx_pos hr_pos htt2
    have hb_even : 2 ∣ b := by
      apply @Int.Prime.dvd_pow' _ 2 _ Nat.prime_two
      rw [hb2, mul_assoc]
      exact dvd_mul_right 2 (x * y)
    obtain ⟨b', hb'⟩ := hb_even
    have hb'2 : y * (r * s) = b' ^ 2 := by
      apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
      calc 4 * (y * (r * s)) = 2 * (2 * r * s) * y := by ring
        _ = 2 * x * y := by rw [← htt2]
        _ = b ^ 2 := hb2.symm
        _ = (2 * b') ^ 2 := by rw [hb']
        _ = 4 * b' ^ 2 := by ring
    have hyrs : Int.gcd y (r * s) = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      have hcop : IsCoprime y (2 * (r * s)) := by
        rw [← mul_assoc, ← htt2]
        exact Int.isCoprime_iff_gcd_eq_one.mpr hyx
      exact hcop.of_mul_right_right
    obtain ⟨v, hv0, hyv⟩ := pos_sq_of_gcd_eq_one hy_pos hyrs hb'2
    have hrs_y : (r * s) * y = b' ^ 2 := by rw [mul_comm]; exact hb'2
    have hrs_gcd : Int.gcd (r * s) y = 1 := by rw [Int.gcd_comm]; exact hyrs
    obtain ⟨d, _, hrs_sq⟩ := pos_sq_of_gcd_eq_one (mul_pos hr_pos hs_pos) hrs_gcd hrs_y
    obtain ⟨j, hj0, hrj⟩ := pos_sq_of_gcd_eq_one hr_pos htt4 hrs_sq
    have hsr : s * r = d ^ 2 := by rw [mul_comm]; exact hrs_sq
    have hsr_gcd : Int.gcd s r = 1 := by rw [Int.gcd_comm]; exact htt4
    obtain ⟨k, hk0, hsk⟩ := pos_sq_of_gcd_eq_one hs_pos hsr_gcd hsr
    have hdiff : DiffFermat42 j k v := by
      refine ⟨hj0, hk0, hv0, ?_⟩
      calc j ^ 4 - k ^ 4 = (j ^ 2) ^ 2 - (k ^ 2) ^ 2 := by ring
        _ = r ^ 2 - s ^ 2 := by rw [← hrj, ← hsk]
        _ = y := htt1.symm
        _ = v ^ 2 := hyv
    have ha_eq : a = j ^ 4 + k ^ 4 := by
      calc a = r ^ 2 + s ^ 2 := htt3
        _ = (j ^ 2) ^ 2 + (k ^ 2) ^ 2 := by rw [hrj, hsk]
        _ = j ^ 4 + k ^ 4 := by ring
    have hj_lt : Int.natAbs j < Int.natAbs a := natAbs_lt_of_fourth_sum hk0 ha_eq
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hj_lt (h.2 j k v hdiff))
  · -- Case 2: b is odd, c is even
    obtain ⟨m, n, ht1, ht2, ht3, _, _, ht6⟩ :=
      ht.coprime_classification' hgcd hb2_odd ha2_pos
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hc0 : c = 0 := by linear_combination ht2
      exact h.1.2.2.1 hc0
    have hn0 : n ≠ 0 := by
      rintro rfl
      have hc0 : c = 0 := by linear_combination ht2
      exact h.1.2.2.1 hc0
    have hdiff : DiffFermat42 m n (a * b) := by
      refine ⟨hm0, hn0, mul_ne_zero h.1.1 h.1.2.1, ?_⟩
      calc m ^ 4 - n ^ 4 = (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) := by ring
        _ = a ^ 2 * b ^ 2 := by rw [← ht3, ← ht1]
        _ = (a * b) ^ 2 := by ring
    have hm_lt : Int.natAbs m < Int.natAbs a := natAbs_lt_of_sq_sum ha_pos ht6 hn0 ht3
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hm_lt (h.2 m n (a * b) hdiff))

/-- Fermat's theorem on the difference of two fourth powers: for nonzero integers
`a`, `b`, `c`, `a ^ 4 - b ^ 4 ≠ c ^ 2`. -/
theorem not_fermat_diff_42 (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro heq
  obtain ⟨a0, b0, c0, hm, ha0⟩ := exists_pos_minimal ⟨ha, hb, hc, heq⟩
  exact not_minimal hm ha0

/-- Implicit-binder convenience alias for `not_fermat_diff_42`. -/
theorem not_fermat_diff_42' {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 :=
  not_fermat_diff_42 a b c ha hb hc

/-- Equivalent additive form over `ℤ`: `b ^ 4 + c ^ 2 ≠ a ^ 4` for nonzero `a`, `b`, `c`. -/
theorem not_fourth_eq_fourth_add_sq (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    b ^ 4 + c ^ 2 ≠ a ^ 4 := by
  intro heq
  apply not_fermat_diff_42 a b c ha hb hc
  linarith

/-- Natural-number version of `not_fermat_diff_42`: for nonzero `a`, `b`, `c : ℕ`,
`a ^ 4 - b ^ 4 ≠ c ^ 2`. -/
theorem not_fermat_diff_42_nat (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro heq
  rcases le_or_lt (a ^ 4) (b ^ 4) with hle | hlt
  · have hzero : a ^ 4 - b ^ 4 = 0 := Nat.sub_eq_zero_of_le hle
    rw [hzero] at heq
    exact pow_ne_zero 2 hc heq.symm
  · apply not_fermat_diff_42 (a : ℤ) (b : ℤ) (c : ℤ)
      (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb) (Nat.cast_ne_zero.mpr hc)
    have hsub : ((a ^ 4 - b ^ 4 : ℕ) : ℤ) = (a : ℤ) ^ 4 - (b : ℤ) ^ 4 := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast
      rfl
    rw [← hsub, heq]
    push_cast
    rfl

/-- Implicit-binder convenience alias for `not_fermat_diff_42_nat`. -/
theorem not_fermat_diff_42_nat' {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 :=
  not_fermat_diff_42_nat a b c ha hb hc

/-- Equivalent additive form over `ℕ`: `b ^ 4 + c ^ 2 ≠ a ^ 4` for nonzero `a`, `b`, `c : ℕ`. -/
theorem not_fourth_eq_fourth_add_sq_nat (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    b ^ 4 + c ^ 2 ≠ a ^ 4 := by
  intro heq
  apply not_fourth_eq_fourth_add_sq (a : ℤ) (b : ℤ) (c : ℤ)
    (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb) (Nat.cast_ne_zero.mpr hc)
  exact_mod_cast heq

end MagicSquared.Descent.FermatDiffFourth
