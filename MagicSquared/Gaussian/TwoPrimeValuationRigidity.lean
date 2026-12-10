import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Ultrametric
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two-Prime Valuation Rigidity (`c = p * q`)

Let `p` and `q` be distinct split primes (`Nat.Prime p`, `Nat.Prime q`, `p ≠ q`,
`p % 4 = 1`, `q % 4 = 1`) and consider any `3 × 3` magic square of distinct positive squares
with center `C = ((p * q : ℕ) : ℤ) ^ 2` in Lucas parametrization
`lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v`.

This module establishes structural `p`-adic and `q`-adic valuation rigidity across the four
nonzero Lucas steps `[u, v, u + v, u - v]`:

1. **Dual Ultrametric Three-Minimum Law** (`two_prime_three_min_valuations`):
   Both valuation lists `[vp p u, vp p v, vp p (u + v), vp p (u - v)]` and
   `[vp q u, vp q v, vp q (u + v), vp q (u - v)]` attain their respective minimum
   `min (vp p u) (vp p v)` / `min (vp q u) (vp q v)` at least `3` times.
2. **Pythagorean Leg & Step Divisibility Rigidity** (`odd_prime_dvd_step_iff_dvd_both_legs`,
   `two_prime_step_sq_dvd_of_dvd`, `two_prime_step_not_dvd_both`):
   Each step `d ∈ [u, v, u + v, u - v]` has `|d| = 2 * a * b` for a Pythagorean pair
   `0 < a < b` with `a ^ 2 + b ^ 2 = (p * q) ^ 2`. Consequently:
   - `(p : ℤ) ∣ d ↔ p ∣ a ∧ p ∣ b` (so a triangle has legs coprime to `p` iff `¬ ((p : ℤ) ∣ d)`),
   - `(p : ℤ) ∣ d → (p : ℤ) ^ 2 ∣ d` (`vp p d ≠ 1`, and similarly `vp q d ≠ 1`),
   - No single step is divisible by both `p` and `q` (`vp p d = 0 ∨ vp q d = 0`).
3. **Zero-Minimum & Three-Coprime-Steps Rigidity** (`two_prime_coprime_three_steps_p`,
   `two_prime_coprime_three_steps_q`, `two_prime_valuation_rigidity`):
   Whenever at least one of the 4 steps is not divisible by `p` (resp. `q`) — equivalently,
   whenever at least one Pythagorean triangle is coprime to `p` (resp. `q`) — the minimum
   valuation is `0` and at least `3` of the `4` steps are coprime to `p` (resp. `q`).
   When this holds for both `p` and `q`, at least `2` of the `4` steps are coprime to `p * q`
   (`two_prime_joint_coprime_two_steps`).
-/

namespace MagicSquared.Gaussian.TwoPrimeValuationRigidity

open MagicSquared.Ultrametric

/-! ## Valuation, Divisibility, and Coprimality Equivalences -/

/-- Any natural number `r ≡ 1 (mod 4)` is distinct from `2`. -/
theorem ne_two_of_mod_four_eq_one {r : ℕ} (hr4 : r % 4 = 1) : r ≠ 2 := by
  omega

/-- For prime `r` and nonzero `d : ℤ`, `(r : ℤ) ∣ d` iff `1 ≤ vp r d`. -/
theorem dvd_iff_one_le_vp {r : ℕ} (hr : Nat.Prime r) {d : ℤ} (hd : d ≠ 0) :
    (r : ℤ) ∣ d ↔ 1 ≤ vp r d := by
  simpa using pow_dvd_iff_le_vp hr hd 1

/-- For prime `r` and nonzero `d : ℤ`, `(r : ℤ) ^ 2 ∣ d` iff `2 ≤ vp r d`. -/
theorem sq_dvd_iff_two_le_vp {r : ℕ} (hr : Nat.Prime r) {d : ℤ} (hd : d ≠ 0) :
    (r : ℤ) ^ 2 ∣ d ↔ 2 ≤ vp r d :=
  pow_dvd_iff_le_vp hr hd 2

/-- For prime `r` and nonzero `d : ℤ`, `vp r d = 0` iff `¬ ((r : ℤ) ∣ d)`. -/
theorem vp_eq_zero_iff_not_dvd {r : ℕ} (hr : Nat.Prime r) {d : ℤ} (hd : d ≠ 0) :
    vp r d = 0 ↔ ¬ ((r : ℤ) ∣ d) := by
  rw [dvd_iff_one_le_vp hr hd]
  omega

/-- For prime `r` and any `d : ℤ`, `Nat.Coprime r d.natAbs` iff `¬ ((r : ℤ) ∣ d)`. -/
theorem coprime_natAbs_iff_not_dvd {r : ℕ} (hr : Nat.Prime r) (d : ℤ) :
    Nat.Coprime r d.natAbs ↔ ¬ ((r : ℤ) ∣ d) := by
  rw [hr.coprime_iff_not_dvd, Int.ofNat_dvd_left]

/-- For prime `r` and nonzero `d : ℤ`, `vp r d = 0` iff `Nat.Coprime r d.natAbs`. -/
theorem vp_eq_zero_iff_coprime_natAbs {r : ℕ} (hr : Nat.Prime r) {d : ℤ} (hd : d ≠ 0) :
    vp r d = 0 ↔ Nat.Coprime r d.natAbs := by
  rw [vp_eq_zero_iff_not_dvd hr hd, coprime_natAbs_iff_not_dvd hr]

private theorem lucas_steps_ne_zero {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 :=
  (lucas_four_steps_distinct C u v h.2.1).2

/-! ## General Odd-Prime Step Valuation & Coprimality Rigidity -/

/-- On any `IsMagicSquareOfSquares (lucasSquare C u v)` and odd prime `r`, the minimum
`min (vp r u) (vp r v)` appears at least `3` times in `[vp r u, vp r v, vp r (u + v), vp r (u - v)]`
and bounds all four valuations from below. -/
theorem odd_prime_lucas_three_min {r : ℕ} (hr : Nat.Prime r) (hr2 : r ≠ 2) {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ([vp r u, vp r v, vp r (u + v), vp r (u - v)].count (min (vp r u) (vp r v)) ≥ 3) ∧
      (∀ x ∈ [vp r u, vp r v, vp r (u + v), vp r (u - v)],
        min (vp r u) (vp r v) ≤ x) := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  exact odd_prime_valuation_three_min hr hr2 hu hv hadd hsub

/-- Characterization of `min (vp r u) (vp r v) = 0` for an odd prime `r`: the minimum valuation is
`0` iff at least one of the four steps `[u, v, u + v, u - v]` is not divisible by `(r : ℤ)`. -/
theorem min_vp_eq_zero_iff_exists_not_dvd {r : ℕ} (hr : Nat.Prime r) (hr2 : r ≠ 2) {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    min (vp r u) (vp r v) = 0 ↔ ∃ d ∈ [u, v, u + v, u - v], ¬ ((r : ℤ) ∣ d) := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hall := (odd_prime_lucas_three_min hr hr2 h).2
  constructor
  · intro hm0
    have hor : vp r u = 0 ∨ vp r v = 0 := by omega
    rcases hor with hu0 | hv0
    · exact ⟨u, by simp, (vp_eq_zero_iff_not_dvd hr hu).mp hu0⟩
    · exact ⟨v, by simp, (vp_eq_zero_iff_not_dvd hr hv).mp hv0⟩
  · rintro ⟨d, hd_mem, hnd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl
    · have h0 : vp r d = 0 := (vp_eq_zero_iff_not_dvd hr hu).mpr hnd
      have hle := hall (vp r d) (by simp)
      omega
    · have h0 : vp r d = 0 := (vp_eq_zero_iff_not_dvd hr hv).mpr hnd
      have hle := hall (vp r d) (by simp)
      omega
    · have h0 : vp r (u + v) = 0 := (vp_eq_zero_iff_not_dvd hr hadd).mpr hnd
      have hle := hall (vp r (u + v)) (by simp)
      omega
    · have h0 : vp r (u - v) = 0 := (vp_eq_zero_iff_not_dvd hr hsub).mpr hnd
      have hle := hall (vp r (u - v)) (by simp)
      omega

/-- Whenever at least one of `[u, v, u + v, u - v]` is not divisible by an odd prime `r`,
`min (vp r u) (vp r v) = 0`, at least `3` of the `4` valuations equal `0`, and at least `3` of
the `4` step magnitudes are coprime to `r`. -/
theorem odd_prime_coprime_three_steps {r : ℕ} (hr : Nat.Prime r) (hr2 : r ≠ 2) {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v))
    (hnd : ∃ d ∈ [u, v, u + v, u - v], ¬ ((r : ℤ) ∣ d)) :
    min (vp r u) (vp r v) = 0 ∧
      [vp r u, vp r v, vp r (u + v), vp r (u - v)].count 0 ≥ 3 ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun d => decide (Nat.Coprime r d)) ≥ 3 ∧
      ([u, v, u + v, u - v].filter (fun d => decide (¬ ((r : ℤ) ∣ d)))).length ≥ 3 := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hm0 : min (vp r u) (vp r v) = 0 :=
    (min_vp_eq_zero_iff_exists_not_dvd hr hr2 h).mpr hnd
  have hcnt : [vp r u, vp r v, vp r (u + v), vp r (u - v)].count 0 ≥ 3 := by
    have hc := (odd_prime_lucas_three_min hr hr2 h).1
    rwa [hm0] at hc
  have e_u : decide (Nat.Coprime r u.natAbs) = decide (vp r u = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_coprime_natAbs hr hu).symm])
  have e_v : decide (Nat.Coprime r v.natAbs) = decide (vp r v = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_coprime_natAbs hr hv).symm])
  have e_add : decide (Nat.Coprime r (u + v).natAbs) = decide (vp r (u + v) = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_coprime_natAbs hr hadd).symm])
  have e_sub : decide (Nat.Coprime r (u - v).natAbs) = decide (vp r (u - v) = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_coprime_natAbs hr hsub).symm])
  have f_u : decide (¬ ((r : ℤ) ∣ u)) = decide (vp r u = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_not_dvd hr hu).symm])
  have f_v : decide (¬ ((r : ℤ) ∣ v)) = decide (vp r v = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_not_dvd hr hv).symm])
  have f_add : decide (¬ ((r : ℤ) ∣ (u + v))) = decide (vp r (u + v) = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_not_dvd hr hadd).symm])
  have f_sub : decide (¬ ((r : ℤ) ∣ (u - v))) = decide (vp r (u - v) = 0) :=
    Bool.eq_iff_iff.mpr (by simp [(vp_eq_zero_iff_not_dvd hr hsub).symm])
  have hcnt' := hcnt
  simp only [List.count_cons, List.count_nil, beq_iff_eq] at hcnt'
  refine ⟨hm0, hcnt, ?_, ?_⟩
  · simp only [List.countP_cons, List.countP_nil, e_u, e_v, e_add, e_sub, decide_eq_true_eq]
    split_ifs at hcnt' ⊢ <;> omega
  · simp only [List.filter_cons, List.filter_nil, f_u, f_v, f_add, f_sub, decide_eq_true_eq]
    split_ifs at hcnt' ⊢ <;> simp_all

/-! ## Pythagorean Representation & Leg-Divisibility Rigidity on `c = p * q` -/

/-- Every step `d ∈ [u, v, u + v, u - v]` of `lucasSquare ((c : ℤ) ^ 2) u v` (`0 < c`) arises from
an ordered positive Pythagorean pair `0 < a < b` with `a ^ 2 + b ^ 2 = c ^ 2` and
`2 * (a : ℤ) * (b : ℤ) = |d|`. -/
theorem exists_pythagorean_pair_of_lucas_step {c : ℕ} (hc : 0 < c) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v))
    {d : ℤ} (hd : d ∈ [u, v, u + v, u - v]) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
      2 * (a : ℤ) * (b : ℤ) = |d| := by
  set S := lucasSquare ((c : ℤ) ^ 2) u v
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hpos : ∀ x ∈ S.toList, IsPosSquare x := h.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · obtain ⟨a, b, ha, hab, hpy, hs⟩ :=
      pythagorean_of_pair c hc ((c : ℤ) ^ 2 - d) ((c : ℤ) ^ 2 + d) (by ring)
        (hpos S.a00 (by simp [S, Square3x3.toList, lucasSquare]))
        (hpos S.a22 (by simp [S, Square3x3.toList, lucasSquare]))
        (by omega)
    refine ⟨a, b, ha, hab, hpy, ?_⟩
    have heq : |(c : ℤ) ^ 2 - d - (c : ℤ) ^ 2| = |d| := by
      have : (c : ℤ) ^ 2 - d - (c : ℤ) ^ 2 = -d := by ring
      rw [this, abs_neg]
    rwa [heq] at hs
  · obtain ⟨a, b, ha, hab, hpy, hs⟩ :=
      pythagorean_of_pair c hc ((c : ℤ) ^ 2 - d) ((c : ℤ) ^ 2 + d) (by ring)
        (hpos S.a02 (by simp [S, Square3x3.toList, lucasSquare]))
        (hpos S.a20 (by simp [S, Square3x3.toList, lucasSquare]))
        (by omega)
    refine ⟨a, b, ha, hab, hpy, ?_⟩
    have heq : |(c : ℤ) ^ 2 - d - (c : ℤ) ^ 2| = |d| := by
      have : (c : ℤ) ^ 2 - d - (c : ℤ) ^ 2 = -d := by ring
      rw [this, abs_neg]
    rwa [heq] at hs
  · obtain ⟨a, b, ha, hab, hpy, hs⟩ :=
      pythagorean_of_pair c hc ((c : ℤ) ^ 2 - u - v) ((c : ℤ) ^ 2 + u + v) (by ring)
        (hpos S.a21 (by simp [S, Square3x3.toList, lucasSquare]))
        (hpos S.a01 (by simp [S, Square3x3.toList, lucasSquare]))
        (by omega)
    refine ⟨a, b, ha, hab, hpy, ?_⟩
    have heq : |(c : ℤ) ^ 2 - u - v - (c : ℤ) ^ 2| = |u + v| := by
      have : (c : ℤ) ^ 2 - u - v - (c : ℤ) ^ 2 = -(u + v) := by ring
      rw [this, abs_neg]
    rwa [heq] at hs
  · obtain ⟨a, b, ha, hab, hpy, hs⟩ :=
      pythagorean_of_pair c hc ((c : ℤ) ^ 2 - u + v) ((c : ℤ) ^ 2 + u - v) (by ring)
        (hpos S.a12 (by simp [S, Square3x3.toList, lucasSquare]))
        (hpos S.a10 (by simp [S, Square3x3.toList, lucasSquare]))
        (by omega)
    refine ⟨a, b, ha, hab, hpy, ?_⟩
    have heq : |(c : ℤ) ^ 2 - u + v - (c : ℤ) ^ 2| = |u - v| := by
      have : (c : ℤ) ^ 2 - u + v - (c : ℤ) ^ 2 = -(u - v) := by ring
      rw [this, abs_neg]
    rwa [heq] at hs

/-- For any odd prime `r ∣ c` and Pythagorean pair `a ^ 2 + b ^ 2 = c ^ 2` with step
`2 * (a : ℤ) * (b : ℤ) = |d|`, `r` divides `d` iff `r` divides **both** legs `a` and `b`. -/
theorem odd_prime_dvd_step_iff_dvd_both_legs {r c a b : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrc : r ∣ c)
    (hpy : a ^ 2 + b ^ 2 = c ^ 2) {d : ℤ} (hd : 2 * (a : ℤ) * (b : ℤ) = |d|) :
    (r : ℤ) ∣ d ↔ r ∣ a ∧ r ∣ b := by
  have hr_not_two : ¬ (r ∣ 2) := by
    intro h2
    rcases (Nat.prime_two.eq_one_or_self_of_dvd r h2) with rfl | rfl
    · exact hr.ne_one rfl
    · exact hr2 rfl
  have hr2_sum : r ^ 2 ∣ a ^ 2 + b ^ 2 := by
    rw [hpy]
    exact pow_dvd_pow_of_dvd hrc 2
  constructor
  · intro hrd
    have hrd_abs : (r : ℤ) ∣ |d| := by
      rcases abs_choice d with h | h <;> rw [h]
      · exact hrd
      · exact dvd_neg.mpr hrd
    rw [← hd] at hrd_abs
    have hnat : r ∣ 2 * (a * b) := by
      have hcast : ((r : ℤ) ∣ ((2 * (a * b) : ℕ) : ℤ)) := by
        convert hrd_abs using 1
        push_cast
        ring
      exact Int.ofNat_dvd.mp hcast
    have hrab : r ∣ a * b := (hr.dvd_mul.mp hnat).resolve_left hr_not_two
    rcases hr.dvd_mul.mp hrab with hra | hrb
    · have hra2 : r ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd hra 2
      have hrb2 : r ^ 2 ∣ b ^ 2 := (Nat.dvd_add_right hra2).mp hr2_sum
      have hrb : r ∣ b := hr.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hrb2)
      exact ⟨hra, hrb⟩
    · have hrb2 : r ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hrb 2
      have hra2 : r ^ 2 ∣ a ^ 2 := (Nat.dvd_add_left hrb2).mp hr2_sum
      have hra : r ∣ a := hr.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hra2)
      exact ⟨hra, hrb⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    have hsq_abs : (r : ℤ) ^ 2 ∣ |d| := by
      rw [← hd]
      refine ⟨2 * (ka : ℤ) * (kb : ℤ), ?_⟩
      push_cast
      ring
    have hr_abs : (r : ℤ) ∣ |d| :=
      dvd_trans (dvd_pow_self (r : ℤ) (by decide : 2 ≠ 0)) hsq_abs
    rcases abs_choice d with h | h
    · rwa [h] at hr_abs
    · rw [h] at hr_abs
      exact dvd_neg.mp hr_abs

/-- Equivalence between triangle leg coprimality and step non-divisibility: for an odd prime
`r ∣ c` and `a ^ 2 + b ^ 2 = c ^ 2` with `2 * a * b = |d|`, the Pythagorean pair is coprime to `r`
(`Nat.Coprime r (Nat.gcd a b)`, or `Nat.Coprime r a`, or `Nat.Coprime r b`) iff `¬ ((r : ℤ) ∣ d)`. -/
theorem triangle_coprime_iff_step_not_dvd {r c a b : ℕ}
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrc : r ∣ c)
    (hpy : a ^ 2 + b ^ 2 = c ^ 2) {d : ℤ} (hd : 2 * (a : ℤ) * (b : ℤ) = |d|) :
    Nat.Coprime r (Nat.gcd a b) ↔ ¬ ((r : ℤ) ∣ d) := by
  rw [hr.coprime_iff_not_dvd, Nat.dvd_gcd_iff, odd_prime_dvd_step_iff_dvd_both_legs hr hr2 hrc hpy hd]

/-- **Valuation Jump (`vp ≠ 1`)**: if an odd prime `r ∣ c` divides a step `d` of
`lucasSquare ((c : ℤ) ^ 2) u v`, then `(r : ℤ) ^ 2 ∣ d` and `2 ≤ vp r d`. -/
theorem odd_prime_sq_dvd_step_of_dvd {r c : ℕ} (hc : 0 < c)
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrc : r ∣ c) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v))
    {d : ℤ} (hd : d ∈ [u, v, u + v, u - v]) (hrd : (r : ℤ) ∣ d) :
    (r : ℤ) ^ 2 ∣ d ∧ 2 ≤ vp r d := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hd_ne : d ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨a, b, _, _, hpy, habs⟩ := exists_pythagorean_pair_of_lucas_step hc h hd
  obtain ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩ :=
    (odd_prime_dvd_step_iff_dvd_both_legs hr hr2 hrc hpy habs).mp hrd
  have hsq_abs : (r : ℤ) ^ 2 ∣ |d| := by
    rw [← habs]
    refine ⟨2 * (ka : ℤ) * (kb : ℤ), ?_⟩
    push_cast
    ring
  have hsq : (r : ℤ) ^ 2 ∣ d := by
    rcases abs_choice d with hch | hch
    · rwa [hch] at hsq_abs
    · rw [hch] at hsq_abs
      exact dvd_neg.mp hsq_abs
  exact ⟨hsq, (sq_dvd_iff_two_le_vp hr hd_ne).mp hsq⟩

/-- **Prime Mutual Exclusion on `c = p * q`**: for distinct odd primes `p ≠ q`, no step
`d ∈ [u, v, u + v, u - v]` of `lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v` can be divisible by
both `p` and `q` (so `vp p d = 0 ∨ vp q d = 0` for every step `d`). -/
theorem two_prime_step_not_dvd_both {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v))
    {d : ℤ} (hd : d ∈ [u, v, u + v, u - v]) :
    ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d) ∧ (vp p d = 0 ∨ vp q d = 0) := by
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hp2 : p ≠ 2 := ne_two_of_mod_four_eq_one hp4
  have hq2 : q ≠ 2 := ne_two_of_mod_four_eq_one hq4
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hd_ne : d ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  have hnot_both : ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d) := by
    rintro ⟨hpd, hqd⟩
    obtain ⟨a, b, ha, hab, hpy, habs⟩ := exists_pythagorean_pair_of_lucas_step hpq_pos h hd
    have hpa : p ∣ a :=
      ((odd_prime_dvd_step_iff_dvd_both_legs hp hp2 (dvd_mul_right p q) hpy habs).mp hpd).1
    have hqa : q ∣ a :=
      ((odd_prime_dvd_step_iff_dvd_both_legs hq hq2 (dvd_mul_left q p) hpy habs).mp hqd).1
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpqa : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd hpa hqa
    have hle : p * q ≤ a := Nat.le_of_dvd ha hpqa
    have hsq_le : (p * q) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hle 2
    have hb_pos : 0 < b := lt_trans ha hab
    have hb2_pos : 0 < b ^ 2 := Nat.pow_pos hb_pos
    omega
  refine ⟨hnot_both, ?_⟩
  by_cases hpd : (p : ℤ) ∣ d
  · right
    exact (vp_eq_zero_iff_not_dvd hq hd_ne).mpr (fun hqd => hnot_both ⟨hpd, hqd⟩)
  · left
    exact (vp_eq_zero_iff_not_dvd hp hd_ne).mpr hpd

/-! ## Headline Two-Prime Valuation Rigidity Theorems (`c = p * q`) -/

/-- **Dual Ultrametric Three-Minimum Law on `c = p * q`**:
For primes `p, q` with `p ≠ q`, `p % 4 = 1`, `q % 4 = 1` and any
`IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v)`, both
`[vp p u, vp p v, vp p (u + v), vp p (u - v)]` and `[vp q u, vp q v, vp q (u + v), vp q (u - v)]`
satisfy the ultrametric three-minimum law. -/
theorem two_prime_three_min_valuations {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (_hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v)) :
    (([vp p u, vp p v, vp p (u + v), vp p (u - v)].count (min (vp p u) (vp p v)) ≥ 3) ∧
      (∀ x ∈ [vp p u, vp p v, vp p (u + v), vp p (u - v)], min (vp p u) (vp p v) ≤ x)) ∧
    (([vp q u, vp q v, vp q (u + v), vp q (u - v)].count (min (vp q u) (vp q v)) ≥ 3) ∧
      (∀ x ∈ [vp q u, vp q v, vp q (u + v), vp q (u - v)], min (vp q u) (vp q v) ≤ x)) :=
  ⟨odd_prime_lucas_three_min hp (ne_two_of_mod_four_eq_one hp4) h,
   odd_prime_lucas_three_min hq (ne_two_of_mod_four_eq_one hq4) h⟩

/-- **`p`-adic Zero-Minimum & Three-Coprime-Steps Law on `c = p * q`**:
Whenever at least one of `[u, v, u + v, u - v]` is not divisible by `p`, the minimum `p`-adic
valuation `min (vp p u) (vp p v)` equals `0`, `0` appears at least `3` times in
`[vp p u, vp p v, vp p (u + v), vp p (u - v)]`, and at least `3` of the `4` steps are coprime
to `p`. -/
theorem two_prime_coprime_three_steps_p {p q : ℕ}
    (hp : Nat.Prime p) (_hq : Nat.Prime q) (_hpq : p ≠ q)
    (hp4 : p % 4 = 1) (_hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v))
    (hnd : ∃ d ∈ [u, v, u + v, u - v], ¬ ((p : ℤ) ∣ d)) :
    min (vp p u) (vp p v) = 0 ∧
      [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun d => decide (Nat.Coprime p d)) ≥ 3 := by
  obtain ⟨hm0, hcnt, hcop, _⟩ :=
    odd_prime_coprime_three_steps hp (ne_two_of_mod_four_eq_one hp4) h hnd
  exact ⟨hm0, hcnt, hcop⟩

/-- **`q`-adic Zero-Minimum & Three-Coprime-Steps Law on `c = p * q`**:
Whenever at least one of `[u, v, u + v, u - v]` is not divisible by `q`, the minimum `q`-adic
valuation `min (vp q u) (vp q v)` equals `0`, `0` appears at least `3` times in
`[vp q u, vp q v, vp q (u + v), vp q (u - v)]`, and at least `3` of the `4` steps are coprime
to `q`. -/
theorem two_prime_coprime_three_steps_q {p q : ℕ}
    (_hp : Nat.Prime p) (hq : Nat.Prime q) (_hpq : p ≠ q)
    (_hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v))
    (hnd : ∃ d ∈ [u, v, u + v, u - v], ¬ ((q : ℤ) ∣ d)) :
    min (vp q u) (vp q v) = 0 ∧
      [vp q u, vp q v, vp q (u + v), vp q (u - v)].count 0 ≥ 3 ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun d => decide (Nat.Coprime q d)) ≥ 3 := by
  obtain ⟨hm0, hcnt, hcop, _⟩ :=
    odd_prime_coprime_three_steps hq (ne_two_of_mod_four_eq_one hq4) h hnd
  exact ⟨hm0, hcnt, hcop⟩

/-- Pythagorean-triangle formulation at `p`: if at least one of the 4 step triangles `(a, b)`
(`a ^ 2 + b ^ 2 = (p * q) ^ 2`, `2 * a * b = |d|`) is coprime to `p` (`Nat.Coprime p (Nat.gcd a b)`),
then `min (vp p u) (vp p v) = 0` and at least `3` of the `4` steps are coprime to `p`. -/
theorem two_prime_min_eq_zero_of_triangle_coprime_p {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v))
    {a b : ℕ} {d : ℤ} (hd : d ∈ [u, v, u + v, u - v])
    (hpy : a ^ 2 + b ^ 2 = (p * q) ^ 2) (hstep : 2 * (a : ℤ) * (b : ℤ) = |d|)
    (hcop : Nat.Coprime p (Nat.gcd a b)) :
    min (vp p u) (vp p v) = 0 ∧
      [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun s => decide (Nat.Coprime p s)) ≥ 3 := by
  have hp2 : p ≠ 2 := ne_two_of_mod_four_eq_one hp4
  have hnd_d : ¬ ((p : ℤ) ∣ d) :=
    (triangle_coprime_iff_step_not_dvd hp hp2 (dvd_mul_right p q) hpy hstep).mp hcop
  exact two_prime_coprime_three_steps_p hp hq hpq hp4 hq4 h ⟨d, hd, hnd_d⟩

/-- Pythagorean-triangle formulation at `q`: if at least one of the 4 step triangles `(a, b)`
(`a ^ 2 + b ^ 2 = (p * q) ^ 2`, `2 * a * b = |d|`) is coprime to `q` (`Nat.Coprime q (Nat.gcd a b)`),
then `min (vp q u) (vp q v) = 0` and at least `3` of the `4` steps are coprime to `q`. -/
theorem two_prime_min_eq_zero_of_triangle_coprime_q {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v))
    {a b : ℕ} {d : ℤ} (hd : d ∈ [u, v, u + v, u - v])
    (hpy : a ^ 2 + b ^ 2 = (p * q) ^ 2) (hstep : 2 * (a : ℤ) * (b : ℤ) = |d|)
    (hcop : Nat.Coprime q (Nat.gcd a b)) :
    min (vp q u) (vp q v) = 0 ∧
      [vp q u, vp q v, vp q (u + v), vp q (u - v)].count 0 ≥ 3 ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun s => decide (Nat.Coprime q s)) ≥ 3 := by
  have hq2 : q ≠ 2 := ne_two_of_mod_four_eq_one hq4
  have hnd_d : ¬ ((q : ℤ) ∣ d) :=
    (triangle_coprime_iff_step_not_dvd hq hq2 (dvd_mul_left q p) hpy hstep).mp hcop
  exact two_prime_coprime_three_steps_q hp hq hpq hp4 hq4 h ⟨d, hd, hnd_d⟩

/-- **Unconditional Disjunction on `c = p * q`**:
Even without any coprimality assumption, at least one of `min (vp p u) (vp p v) = 0` or
`min (vp q u) (vp q v) = 0` holds unconditionally on `lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v`. -/
theorem two_prime_unconditional_min_zero_or {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v)) :
    min (vp p u) (vp p v) = 0 ∨ min (vp q u) (vp q v) = 0 := by
  rcases (two_prime_step_not_dvd_both hp hq hpq hp4 hq4 h (d := u) (by simp)).2 with hpu | hqu
  · left
    have hle : min (vp p u) (vp p v) ≤ vp p u := min_le_left _ _
    omega
  · right
    have hle : min (vp q u) (vp q v) ≤ vp q u := min_le_left _ _
    omega

private theorem bool_and_ind_ineq (a b : Bool) :
    (if a = true then 1 else 0) + (if b = true then 1 else 0) ≤
      (if (a && b) = true then 1 else 0) + 1 := by
  cases a <;> cases b <;> decide

/-- **Joint `(p, q)` Pigeonhole Law**:
Whenever at least one of the `4` steps is not divisible by `p` and at least one is not divisible
by `q`, at least `2` of the `4` step magnitudes are simultaneously coprime to `p * q`. -/
theorem two_prime_joint_coprime_two_steps {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v))
    (hnd_p : ∃ d ∈ [u, v, u + v, u - v], ¬ ((p : ℤ) ∣ d))
    (hnd_q : ∃ d ∈ [u, v, u + v, u - v], ¬ ((q : ℤ) ∣ d)) :
    min (vp p u) (vp p v) = 0 ∧
      min (vp q u) (vp q v) = 0 ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
        (fun d => decide (Nat.Coprime (p * q) d)) ≥ 2 := by
  obtain ⟨hm_p, _, hcop_p⟩ := two_prime_coprime_three_steps_p hp hq hpq hp4 hq4 h hnd_p
  obtain ⟨hm_q, _, hcop_q⟩ := two_prime_coprime_three_steps_q hp hq hpq hp4 hq4 h hnd_q
  refine ⟨hm_p, hm_q, ?_⟩
  have hmul_cop : ∀ d : ℕ, decide (Nat.Coprime (p * q) d) =
      (decide (Nat.Coprime p d) && decide (Nat.Coprime q d)) := by
    intro d
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    exact Nat.coprime_mul_iff_left
  simp only [List.countP_cons, List.countP_nil, hmul_cop] at hcop_p hcop_q ⊢
  have i1 := bool_and_ind_ineq (decide (p.Coprime u.natAbs)) (decide (q.Coprime u.natAbs))
  have i2 := bool_and_ind_ineq (decide (p.Coprime v.natAbs)) (decide (q.Coprime v.natAbs))
  have i3 := bool_and_ind_ineq (decide (p.Coprime (u + v).natAbs))
    (decide (q.Coprime (u + v).natAbs))
  have i4 := bool_and_ind_ineq (decide (p.Coprime (u - v).natAbs))
    (decide (q.Coprime (u - v).natAbs))
  omega

/-- **Master Two-Prime Valuation Rigidity Theorem (`c = p * q`)**:
In any `IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v)` with distinct primes
`p, q ≡ 1 (mod 4)`:
1. `[vp p u, vp p v, vp p (u + v), vp p (u - v)]` satisfies the ultrametric three-minimum law;
2. `[vp q u, vp q v, vp q (u + v), vp q (u - v)]` satisfies the ultrametric three-minimum law;
3. If at least one step is not divisible by `p`, then `min (vp p u) (vp p v) = 0` and at least `3`
   of the `4` steps are coprime to `p`;
4. If at least one step is not divisible by `q`, then `min (vp q u) (vp q v) = 0` and at least `3`
   of the `4` steps are coprime to `q`;
5. Every step `d ∈ [u, v, u + v, u - v]` satisfies `vp p d ≠ 1`, `vp q d ≠ 1`, and
   `vp p d = 0 ∨ vp q d = 0`. -/
theorem two_prime_valuation_rigidity {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v)) :
    (([vp p u, vp p v, vp p (u + v), vp p (u - v)].count (min (vp p u) (vp p v)) ≥ 3) ∧
      (∀ x ∈ [vp p u, vp p v, vp p (u + v), vp p (u - v)], min (vp p u) (vp p v) ≤ x)) ∧
    (([vp q u, vp q v, vp q (u + v), vp q (u - v)].count (min (vp q u) (vp q v)) ≥ 3) ∧
      (∀ x ∈ [vp q u, vp q v, vp q (u + v), vp q (u - v)], min (vp q u) (vp q v) ≤ x)) ∧
    ((∃ d ∈ [u, v, u + v, u - v], ¬ ((p : ℤ) ∣ d)) →
      min (vp p u) (vp p v) = 0 ∧
        [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 ∧
        [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
          (fun d => decide (Nat.Coprime p d)) ≥ 3) ∧
    ((∃ d ∈ [u, v, u + v, u - v], ¬ ((q : ℤ) ∣ d)) →
      min (vp q u) (vp q v) = 0 ∧
        [vp q u, vp q v, vp q (u + v), vp q (u - v)].count 0 ≥ 3 ∧
        [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
          (fun d => decide (Nat.Coprime q d)) ≥ 3) ∧
    (∀ d ∈ [u, v, u + v, u - v],
      vp p d ≠ 1 ∧ vp q d ≠ 1 ∧ (vp p d = 0 ∨ vp q d = 0)) := by
  obtain ⟨h3p, h3q⟩ := two_prime_three_min_valuations hp hq hpq hp4 hq4 h
  refine ⟨h3p, h3q,
    two_prime_coprime_three_steps_p hp hq hpq hp4 hq4 h,
    two_prime_coprime_three_steps_q hp hq hpq hp4 hq4 h, ?_⟩
  intro d hd
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hp2 : p ≠ 2 := ne_two_of_mod_four_eq_one hp4
  have hq2 : q ≠ 2 := ne_two_of_mod_four_eq_one hq4
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hd_ne : d ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  have hp_ne1 : vp p d ≠ 1 := by
    intro hp1
    have hpd : (p : ℤ) ∣ d := (dvd_iff_one_le_vp hp hd_ne).mpr (by omega)
    have hge2 : 2 ≤ vp p d :=
      (odd_prime_sq_dvd_step_of_dvd hpq_pos hp hp2 (dvd_mul_right p q) h hd hpd).2
    omega
  have hq_ne1 : vp q d ≠ 1 := by
    intro hq1
    have hqd : (q : ℤ) ∣ d := (dvd_iff_one_le_vp hq hd_ne).mpr (by omega)
    have hge2 : 2 ≤ vp q d :=
      (odd_prime_sq_dvd_step_of_dvd hpq_pos hq hq2 (dvd_mul_left q p) h hd hqd).2
    omega
  exact ⟨hp_ne1, hq_ne1, (two_prime_step_not_dvd_both hp hq hpq hp4 hq4 h hd).2⟩

/-- `Square3x3` wrapper for `two_prime_valuation_rigidity` given `S : Square3x3` with
`IsMagicSquareOfSquares S` and `S = lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v`. -/
theorem two_prime_valuation_rigidity_of_magic (S : Square3x3) {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {u v : ℤ}
    (hS : IsMagicSquareOfSquares S)
    (hluc : S = lucasSquare (((p * q : ℕ) : ℤ) ^ 2) u v) :
    (([vp p u, vp p v, vp p (u + v), vp p (u - v)].count (min (vp p u) (vp p v)) ≥ 3) ∧
      (∀ x ∈ [vp p u, vp p v, vp p (u + v), vp p (u - v)], min (vp p u) (vp p v) ≤ x)) ∧
    (([vp q u, vp q v, vp q (u + v), vp q (u - v)].count (min (vp q u) (vp q v)) ≥ 3) ∧
      (∀ x ∈ [vp q u, vp q v, vp q (u + v), vp q (u - v)], min (vp q u) (vp q v) ≤ x)) ∧
    ((∃ d ∈ [u, v, u + v, u - v], ¬ ((p : ℤ) ∣ d)) →
      min (vp p u) (vp p v) = 0 ∧
        [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 ∧
        [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
          (fun d => decide (Nat.Coprime p d)) ≥ 3) ∧
    ((∃ d ∈ [u, v, u + v, u - v], ¬ ((q : ℤ) ∣ d)) →
      min (vp q u) (vp q v) = 0 ∧
        [vp q u, vp q v, vp q (u + v), vp q (u - v)].count 0 ≥ 3 ∧
        [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
          (fun d => decide (Nat.Coprime q d)) ≥ 3) := by
  rw [hluc] at hS
  obtain ⟨h1, h2, h3, h4, _⟩ := two_prime_valuation_rigidity hp hq hpq hp4 hq4 hS
  exact ⟨h1, h2, h3, h4⟩

end MagicSquared.Gaussian.TwoPrimeValuationRigidity
