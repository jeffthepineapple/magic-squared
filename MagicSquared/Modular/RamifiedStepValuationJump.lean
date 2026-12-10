import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Ultrametric
import MagicSquared.Modular.FiveAdicValuations
import MagicSquared.Modular.MasterStepDivisor
import MagicSquared.Modular.ExtendedMasterDivisor61
import MagicSquared.Gaussian.PrimitiveValuationZeroTheorem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Infinite-Family Ramified Step-Valuation Jump Laws & Upgraded `5⁴` Center-Step Divisor

This module establishes universal `p`-adic valuation parity and ramification-jump laws holding for
**every prime `p` and every exponent `k ≥ 1`** on `3 × 3` magic squares of squares, together with
sharp `13`/`17`/`221` ramification multipliers and the exact `5⁴ = 625` center-root step divisor:

1. **Universal Parity-Below-`2 * vp p c` Law (`vp_even_of_lt_two_mul_vp_center`)**:
   Whenever `c ^ 2 - d = r ^ 2` (`c, d, r ≠ 0`) and `vp p d < 2 * vp p c` for *any* prime `p`,
   ultrametric strict-minimum forces `vp p d = 2 * vp p r`, so `Even (vp p d)` — odd step
   valuations `1, 3, …, 2 * vp p c - 1` are **universally impossible** across all primes `p`.
2. **Universal Ramified Power-Jump Law (`ramified_higher_power_jump`, `ramified_prime_sq_jump`)**:
   For every prime `p` and `k ≥ 1`, `(p : ℤ) ^ k ∣ c` and `(p : ℤ) ^ (2 * k - 1) ∣ d` imply
   `(p : ℤ) ^ (2 * k) ∣ d` (in particular `p ∣ c ∧ p ∣ d → p ^ 2 ∣ d` for every step `d`).
3. **Primitive Ramified Step Profile & `17² = 289` / `gcd(221, c)` Multipliers**:
   - On any primitive `RootSquare3x3` and prime `p ∣ R.r11`, either `¬ (p : ℤ) ∣ P`, or exact three
     steps are coprime to `p` and the unique `p`-divisible step `d` satisfies `2 ≤ vp p d` (`p ^ 2 ∣ P`).
   - New `17`-adic ramification law: `17 ∣ c → (289 : ℤ) ∣ u * v * (u + v) * (u - v)`, combining with
     `13 ∣ c → 169 ∣ P` into `(masterStepProdDivisor.natAbs * Nat.gcd 221 c) ∣ P.natAbs`.
4. **`5`-adic `125` Jump (`5 ∣ c ∧ ¬ 25 ∣ c → 125 ∣ P`) & `3.8666 × 10³¹ ∣ c * P` (`4195 ≤ c`)**:
   Proves `(125 : ℤ) ∣ P` whenever `5 ∣ c ∧ ¬ 25 ∣ c`, yielding `(625 : ℤ) ∣ (c : ℤ) * P` and
   `extendedCenterSqStepDivisor = 38,666,138,636,691,624,532,032,599,040,000 ∣ (c : ℤ) * P`
   (upgrading the single-inequality zero-case-split SOS lower bound to `4195 ≤ c`, `17,598,025 ≤ S.a11`).
-/

namespace MagicSquared.Modular.RamifiedStepValuationJump

open MagicSquared.Ultrametric
open MagicSquared.Modular.MasterStepDivisor
open MagicSquared.Modular.ExtendedMasterDivisor61
open MagicSquared.Gaussian.PrimitiveValuationZeroTheorem

private theorem mul_dvd_of_bezout {m k n x y : ℤ} (hbez : x * m + y * k = 1)
    (hm : m ∣ n) (hk : k ∣ n) : (m * k) ∣ n := by
  rcases hm with ⟨a, ha⟩; rcases hk with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  calc n = (x * m + y * k) * n := by rw [hbez]; ring
    _ = x * m * n + y * k * n := by ring
    _ = x * m * (k * b) + y * k * (m * a) :=
      congrArg₂ (· + ·) (congrArg (x * m * ·) hb) (congrArg (y * k * ·) ha)
    _ = m * k * (x * b + y * a) := by ring

private theorem vp_sq {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    vp p (a ^ 2) = 2 * vp p a := by
  haveI := Fact.mk hp
  rw [vp_eq_padicValInt, vp_eq_padicValInt, sq, padicValInt.mul ha ha]
  omega

/-! ## Part 1: Universal Infinite-Family Parity & Ramified Jump Laws -/

/-- **Universal Parity-Below-`2 * vp p c` Law**: for *every* prime `p` and nonzero integers `c, d, r`
with `c ^ 2 - d = r ^ 2`, if `vp p d < 2 * vp p c` then `vp p d = 2 * vp p r` and `Even (vp p d)`. -/
theorem vp_even_of_lt_two_mul_vp_center {p : ℕ} (hp : p.Prime) {c d r : ℤ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0)
    (heq : c ^ 2 - d = r ^ 2) (hlt : vp p d < 2 * vp p c) :
    vp p d = 2 * vp p r ∧ Even (vp p d) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
  have hsum_eq : c ^ 2 + (-d) = r ^ 2 := by linarith
  have hsum_ne : c ^ 2 + (-d) ≠ 0 := by rw [hsum_eq]; exact pow_ne_zero 2 hr
  have hvc2 : vp p (c ^ 2) = 2 * vp p c := vp_sq hp hc
  have hvnd : vp p (-d) = vp p d := vp_neg p d
  have hvr2 : vp p (r ^ 2) = 2 * vp p r := vp_sq hp hr
  have hne : vp p (c ^ 2) ≠ vp p (-d) := by omega
  have hmin := vp_add_eq_min_of_ne hp hc2 hnd hsum_ne hne
  rw [hsum_eq, hvr2, hvc2, hvnd] at hmin
  have hval : vp p d = 2 * vp p r := by omega
  exact ⟨hval, ⟨vp p r, by omega⟩⟩

/-- No odd `p`-adic valuation `< 2 * vp p c` can ever occur on `d` when `c ^ 2 - d = r ^ 2`. -/
theorem no_odd_step_valuation_lt_two_vp_center {p : ℕ} (hp : p.Prime) {c d r : ℤ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) (heq : c ^ 2 - d = r ^ 2)
    (k : ℕ) (hk : k < vp p c) : vp p d ≠ 2 * k + 1 := by
  intro hodd
  have hlt : vp p d < 2 * vp p c := by omega
  rcases (vp_even_of_lt_two_mul_vp_center hp hc hd hr heq hlt).2 with ⟨m, hm⟩
  omega

/-- **Universal Ramified Higher-Power Jump**: for *every* prime `p` and `k ≥ 1`, if `(p : ℤ) ^ k ∣ c`
and `(p : ℤ) ^ (2 * k - 1) ∣ d` where `c ^ 2 - d = r ^ 2` (`c, d, r ≠ 0`), then `(p : ℤ) ^ (2 * k) ∣ d`. -/
theorem ramified_higher_power_jump {p : ℕ} (hp : p.Prime) {c d r : ℤ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) (heq : c ^ 2 - d = r ^ 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hdc : (p : ℤ) ^ k ∣ c) (hdd : (p : ℤ) ^ (2 * k - 1) ∣ d) :
    (p : ℤ) ^ (2 * k) ∣ d := by
  have hvc : k ≤ vp p c := (pow_dvd_iff_le_vp hp hc k).mp hdc
  have hvd : 2 * k - 1 ≤ vp p d := (pow_dvd_iff_le_vp hp hd (2 * k - 1)).mp hdd
  rw [pow_dvd_iff_le_vp hp hd (2 * k)]
  by_contra hlt2k
  have heq_odd : vp p d = 2 * (k - 1) + 1 := by omega
  exact no_odd_step_valuation_lt_two_vp_center hp hc hd hr heq (k - 1) (by omega) heq_odd

/-- **Universal Ramified Square-Jump (`p ∣ c ∧ p ∣ d → p ^ 2 ∣ d`)** across all primes `p`. -/
theorem ramified_prime_sq_jump {p : ℕ} (hp : p.Prime) {c d r : ℤ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) (heq : c ^ 2 - d = r ^ 2)
    (hdc : (p : ℤ) ∣ c) (hdd : (p : ℤ) ∣ d) : (p : ℤ) ^ 2 ∣ d :=
  ramified_higher_power_jump hp hc hd hr heq (le_refl 1) (by simpa using hdc) (by simpa using hdd)

/-- Every nonzero step `d ∈ [u, v, u + v, u - v]` of `lucasSquare ((c : ℤ) ^ 2) u v` satisfies the
universal parity-below-`2 * vp p c` and ramified higher-power jump laws for *every* prime `p`. -/
theorem lucas_all_four_steps_ramified_parity_and_jump {c : ℕ} (hc_pos : 0 < c) {u v : ℤ}
    (hpos : AllPositiveSquares (lucasSquare ((c : ℤ) ^ 2) u v))
    {p : ℕ} (hp : Nat.Prime p) {d : ℤ} (hd_mem : d ∈ [u, v, u + v, u - v]) (hd0 : d ≠ 0) :
    (vp p d < 2 * vp p (c : ℤ) → Even (vp p d)) ∧
    (p ∣ c → (p : ℤ) ∣ d → (p : ℤ) ^ 2 ∣ d) ∧
    (∀ k : ℕ, 1 ≤ k → p ^ k ∣ c → (p : ℤ) ^ (2 * k - 1) ∣ d → (p : ℤ) ^ (2 * k) ∣ d) := by
  have hcZ : (c : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hc_pos)
  have hsq_diff : IsPosSquare ((c : ℤ) ^ 2 - d) := by
    have hent := (allPositiveSquares_iff_entry (lucasSquare ((c : ℤ) ^ 2) u v)).mp hpos
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl
    · simpa [Square3x3.entry, lucasSquare] using hent 0 0
    · simpa [Square3x3.entry, lucasSquare] using hent 0 2
    · have h21 := hent 2 1
      dsimp [Square3x3.entry, lucasSquare] at h21
      rwa [show (c : ℤ) ^ 2 - (u + v) = (c : ℤ) ^ 2 - u - v by ring]
    · have h12 := hent 1 2
      dsimp [Square3x3.entry, lucasSquare] at h12
      rwa [show (c : ℤ) ^ 2 - (u - v) = (c : ℤ) ^ 2 - u + v by ring]
  rcases hsq_diff with ⟨hpos_sq, r, hr_eq⟩
  have hr0 : r ≠ 0 := fun h0 => by rw [h0] at hr_eq; norm_num at hr_eq; linarith
  refine ⟨fun hlt => (vp_even_of_lt_two_mul_vp_center hp hcZ hd0 hr0 hr_eq hlt).2,
    fun hpc hpd => ramified_prime_sq_jump hp hcZ hd0 hr0 hr_eq
      (Int.natCast_dvd_natCast.mpr hpc) hpd,
    fun k hk1 hpck hpdk => ramified_higher_power_jump hp hcZ hd0 hr0 hr_eq hk1
      (by simpa using Int.natCast_dvd_natCast.mpr hpck) hpdk⟩

/-! ## Part 2: Primitive Ramified Step Profile & `17² = 289` / `gcd(221, c)` Multipliers -/

/-- **Primitive Ramified Step Profile**: for *any* primitive `R : RootSquare3x3` (`c = R.r11`) and
*any* prime `p ∣ R.r11`, either `(p : ℤ)` divides none of `u, v, u + v, u - v`, or exact `3` steps
have valuation `0` while the unique `p`-divisible step `d` satisfies `2 ≤ vp p d` (`(p : ℤ) ^ 2 ∣ P`). -/
theorem primitive_ramified_step_profile (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {u v : ℤ} (hluc : R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v)
    {p : ℕ} (hp : Nat.Prime p) (hpc : p ∣ R.r11) :
    (∀ d ∈ [u, v, u + v, u - v], vp p d = 0 ∧ ¬ ((p : ℤ) ∣ d)) ∨
    ([vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 = 3 ∧
      ∃ d ∈ [u, v, u + v, u - v], 2 ≤ vp p d ∧ (p : ℤ) ^ 2 ∣ d ∧
        (p : ℤ) ^ 2 ∣ u * v * (u + v) * (u - v)) := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc ▸ hmag
  obtain ⟨_, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct ((R.r11 : ℤ) ^ 2) u v hmagL.2.1
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hthree := primitive_three_steps_vp_eq_zero R hpos hprim hmag hluc hp hpc
  have nz_mem : ∀ {d : ℤ}, d ∈ [u, v, u + v, u - v] → d ≠ 0 := by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  by_cases hall : ∀ d ∈ [u, v, u + v, u - v], ¬ ((p : ℤ) ∣ d)
  · left
    intro d hd
    have hnd := hall d hd
    have hv0_d : vp p d = 0 := by
      have h1 := (pow_dvd_iff_le_vp hp (nz_mem hd) 1).not.mp (by simpa using hnd)
      omega
    exact ⟨hv0_d, hnd⟩
  · right
    push_neg at hall
    rcases hall with ⟨d, hd_mem, hpd⟩
    have hd0 := nz_mem hd_mem
    have hp2d : (p : ℤ) ^ 2 ∣ d :=
      (lucas_all_four_steps_ramified_parity_and_jump hc_pos hmagL.2.2 hp hd_mem hd0).2.1 hpc hpd
    have hvp2 : 2 ≤ vp p d := (pow_dvd_iff_le_vp hp hd0 2).mp hp2d
    have hcnt3 : [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 = 3 := by
      have hge3 := hthree.2.1
      have hne0 : vp p d ≠ 0 := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hge3 ⊢
      rcases hd_mem with rfl | rfl | rfl | rfl <;> split_ifs at hge3 ⊢ <;> omega
    have hp2P : (p : ℤ) ^ 2 ∣ u * v * (u + v) * (u - v) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with hd | hd | hd | hd <;> rw [hd] at hp2d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2d v) (u + v)) (u - v)
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2d u) (u + v)) (u - v)
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2d (u * v)) (u - v)
      · exact dvd_mul_of_dvd_right hp2d (u * v * (u + v))
    exact ⟨hcnt3, d, hd_mem, hvp2, hp2d, hp2P⟩

/-- **New 17-adic Ramification Theorem**: whenever `17 ∣ c`, `(289 : ℤ) = 17 ^ 2` divides one of the
four steps and hence divides `u * v * (u + v) * (u - v)`. -/
theorem seventeen_dvd_center_forces_289_dvd_step_prod {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) (hc17 : 17 ∣ c) :
    (289 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hc_pos : 0 < c := by
    have hposC := (hmag.2.2 ((c : ℤ) ^ 2) (by simp [Square3x3.toList, lucasSquare])).1
    by_contra hle; have hc0 : c = 0 := by omega
    rw [hc0] at hposC; norm_num at hposC
  obtain ⟨_, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hmag.2.1
  have hp17 : Nat.Prime 17 := by decide
  rcases Mod17.lucas_mod17_dvd_step ((c : ℤ) ^ 2) u v hmag.2.2 with hu | hv | hsub | hadd
  · have h2 := (lucas_all_four_steps_ramified_parity_and_jump hc_pos hmag.2.2 hp17 (by simp) hu0).2.1 hc17 hu
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simpa using h2) v) (u + v)) (u - v)
  · have h2 := (lucas_all_four_steps_ramified_parity_and_jump hc_pos hmag.2.2 hp17 (by simp) hv0).2.1 hc17 hv
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using h2) u) (u + v)) (u - v)
  · have h2 := (lucas_all_four_steps_ramified_parity_and_jump hc_pos hmag.2.2 hp17 (by simp) hsub0).2.1 hc17 hsub
    exact dvd_mul_of_dvd_right (by simpa using h2) (u * v * (u + v))
  · have h2 := (lucas_all_four_steps_ramified_parity_and_jump hc_pos hmag.2.2 hp17 (by simp) hadd0).2.1 hc17 hadd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using h2) (u * v)) (u - v)

/-- Same `13² = 169` ramification jump for `13 ∣ c` on any `lucasSquare ((c : ℤ) ^ 2) u v`. -/
theorem thirteen_dvd_center_forces_169_dvd_step_prod {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) (hc13 : 13 ∣ c) :
    (169 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hc_pos : 0 < c := by
    have hposC := (hmag.2.2 ((c : ℤ) ^ 2) (by simp [Square3x3.toList, lucasSquare])).1
    by_contra hle; have hc0 : c = 0 := by omega
    rw [hc0] at hposC; norm_num at hposC
  obtain ⟨_, hu0, hv0, _, _⟩ := lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hmag.2.1
  have hp13 : Nat.Prime 13 := by decide
  have h13uv : (13 : ℤ) ∣ u * v :=
    dvd_trans ⟨11, rfl⟩ (ElevenThirteenAdic.lucas_143_dvd_uv_and_step_prod hmag).1
  have h13_or : (13 : ℤ) ∣ u ∨ (13 : ℤ) ∣ v := by
    have hz : (((u * v : ℤ) : ZMod 13)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr h13uv
    haveI : Fact (Nat.Prime 13) := ⟨hp13⟩
    rcases mul_eq_zero.mp (by push_cast at hz; exact hz) with hu | hv
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd u 13).mp hu)
    · exact Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd v 13).mp hv)
  rcases h13_or with hu | hv
  · have h2 := (lucas_all_four_steps_ramified_parity_and_jump hc_pos hmag.2.2 hp13 (by simp) hu0).2.1 hc13 hu
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simpa using h2) v) (u + v)) (u - v)
  · have h2 := (lucas_all_four_steps_ramified_parity_and_jump hc_pos hmag.2.2 hp13 (by simp) hv0).2.1 hc13 hv
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using h2) u) (u + v)) (u - v)

/-- **Combined `gcd(221, c)` Ramification Multiplier on `masterStepProdDivisor`**:
Whenever `13` or `17` divides `c`, `u * v * (u + v) * (u - v)` gains an *extra* factor of `13`, `17`,
or `221 = 13 * 17` on top of `masterStepProdDivisor`! -/
theorem master_step_divisor_mul_gcd_221 {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    (masterStepProdDivisor * (Nat.gcd 221 c : ℤ)) ∣ u * v * (u + v) * (u - v) := by
  set P := u * v * (u + v) * (u - v)
  have hm : masterStepProdDivisor ∣ P :=
    master_step_prod_divisor_of_magic (lucasSquare ((c : ℤ) ^ 2) u v) ((c : ℤ) ^ 2) u v hmag rfl
  have cop_dvd : ∀ {g a b : ℕ}, Nat.Prime b → ¬ b ∣ g → g ∣ a * b → g ∣ a := fun hp hnb hgab =>
    ((hp.coprime_iff_not_dvd.mpr hnb).symm).dvd_of_dvd_mul_right hgab
  have lift_g : ∀ {m : ℕ}, Nat.gcd 221 c ∣ m → (masterStepProdDivisor * (m : ℤ)) ∣ P →
      (masterStepProdDivisor * (Nat.gcd 221 c : ℤ)) ∣ P := fun ⟨q, hq⟩ hmP =>
    dvd_trans ⟨(q : ℤ), by push_cast [hq]; ring⟩ hmP
  have hg221 : Nat.gcd 221 c ∣ 221 := Nat.gcd_dvd_left 221 c
  by_cases hc13 : 13 ∣ c <;> by_cases hc17 : 17 ∣ c
  · have hno221 : (49205000222829158400 : ℤ) ∣ P := dvd_trans ⟨221, rfl⟩ hm
    have h169 := thirteen_dvd_center_forces_169_dvd_step_prod hmag hc13
    have h289 := seventeen_dvd_center_forces_289_dvd_step_prod hmag hc17
    have h48841 : (48841 : ℤ) ∣ P := by
      simpa using mul_dvd_of_bezout (x := 118) (y := -69) rfl h169 h289
    refine lift_g hg221 ?_
    simpa [masterStepProdDivisor] using
      mul_dvd_of_bezout (x := 127) (y := -127946500446332039) rfl hno221 h48841
  · have hg13 : Nat.gcd 221 c ∣ 13 :=
      cop_dvd (by decide : Nat.Prime 17) (fun h => hc17 (dvd_trans h (Nat.gcd_dvd_right 221 c)))
        (by simpa using hg221)
    have hno13 : (836485003788095692800 : ℤ) ∣ P := dvd_trans ⟨13, rfl⟩ hm
    have h169 := thirteen_dvd_center_forces_169_dvd_step_prod hmag hc13
    refine lift_g hg13 ?_
    simpa [masterStepProdDivisor] using
      mul_dvd_of_bezout (x := -82) (y := 405868463376472466329) rfl hno13 h169
  · have hg17 : Nat.gcd 221 c ∣ 17 :=
      cop_dvd (by decide : Nat.Prime 13) (fun h => hc13 (dvd_trans h (Nat.gcd_dvd_right 221 c)))
        (by simpa [Nat.mul_comm] using hg221)
    have hno17 : (639665002896779059200 : ℤ) ∣ P := dvd_trans ⟨17, rfl⟩ hm
    have h289 := seventeen_dvd_center_forces_289_dvd_step_prod hmag hc17
    refine lift_g hg17 ?_
    simpa [masterStepProdDivisor] using
      mul_dvd_of_bezout (x := 32) (y := -70827958798259272991) rfl hno17 h289
  · have hg13 : Nat.gcd 221 c ∣ 1 * 13 :=
      cop_dvd (by decide : Nat.Prime 17) (fun h => hc17 (dvd_trans h (Nat.gcd_dvd_right 221 c)))
        (by simpa using hg221)
    have hg1 : Nat.gcd 221 c ∣ 1 :=
      cop_dvd (by decide : Nat.Prime 13) (fun h => hc13 (dvd_trans h (Nat.gcd_dvd_right 221 c))) hg13
    exact lift_g hg1 (by simpa using hm)

/-! ## Part 3: `5`-adic `125` Jump (`5 ∣ c ∧ ¬ 25 ∣ c → 125 ∣ P`) & `3.8666 × 10³¹ ∣ c * P` -/

private theorem zmod5_sq_eq_zero : ∀ r : ZMod 5, r ^ 2 = 0 → r = 0 := by decide

private theorem zmod5_step_zero_of_unit_sq_pm :
    ∀ a b : ZMod 5, a ≠ 0 →
      (∃ r : ZMod 5, a ^ 2 + b = r ^ 2) → (∃ s : ZMod 5, a ^ 2 - b = s ^ 2) → b = 0 := by decide

private theorem five_dvd_of_dvd_sq {r : ℤ} (h : (5 : ℤ) ∣ r ^ 2) : (5 : ℤ) ∣ r := by
  have hz : ((r ^ 2 : ℤ) : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd r 5).mp (zmod5_sq_eq_zero (r : ZMod 5) (by simpa using hz))

private theorem step_125_of_unit_center_div5 {c' : ℕ} (hnc5 : ¬ 5 ∣ c') {s : ℤ}
    (hs25 : (25 : ℤ) ∣ s)
    (hp : IsSquareInt (((5 * c' : ℕ) : ℤ) ^ 2 + s))
    (hm : IsSquareInt (((5 * c' : ℕ) : ℤ) ^ 2 - s)) : (125 : ℤ) ∣ s := by
  rcases hs25 with ⟨s', rfl⟩
  rcases hp with ⟨rp, hrp⟩
  rcases hm with ⟨rm, hrm⟩
  have hp5 : (5 : ℤ) ∣ rp := five_dvd_of_dvd_sq ⟨5 * ((c' : ℤ) ^ 2 + s'), by push_cast at hrp; linarith⟩
  have hm5 : (5 : ℤ) ∣ rm := five_dvd_of_dvd_sq ⟨5 * ((c' : ℤ) ^ 2 - s'), by push_cast at hrm; linarith⟩
  rcases hp5 with ⟨qp, rfl⟩; rcases hm5 with ⟨qm, rfl⟩
  have eq_p : (c' : ℤ) ^ 2 + s' = qp ^ 2 := by push_cast at hrp; linarith
  have eq_m : (c' : ℤ) ^ 2 - s' = qm ^ 2 := by push_cast at hrm; linarith
  have hc'_nz : ((c' : ℤ) : ZMod 5) ≠ 0 := fun hz =>
    hnc5 (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (c' : ℤ) 5).mp hz))
  have hs'_z : (s' : ZMod 5) = 0 := zmod5_step_zero_of_unit_sq_pm ((c' : ℤ) : ZMod 5) (s' : ZMod 5) hc'_nz
    ⟨(qp : ZMod 5), by have := congrArg (fun x : ℤ => (x : ZMod 5)) eq_p; push_cast at this; exact this⟩
    ⟨(qm : ZMod 5), by have := congrArg (fun x : ℤ => (x : ZMod 5)) eq_m; push_cast at this; exact this⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd s' 5).mp hs'_z with ⟨k, rfl⟩
  exact ⟨k, by ring⟩

/-- **Exact `5`-adic `125` Jump**: whenever `5 ∣ c` and `¬ 25 ∣ c`, `125 = 5 ^ 3` divides
`u * v * (u + v) * (u - v)`. -/
theorem five_dvd_not_twentyfive_dvd_forces_125_dvd_step_prod {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v))
    (hc5 : 5 ∣ c) (hnc25 : ¬ 25 ∣ c) :
    (125 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  set P := u * v * (u + v) * (u - v)
  obtain ⟨_, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hmag.2.1
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) hadd0) hsub0
  rcases hc5 with ⟨c', rfl⟩
  have hnc'5 : ¬ 5 ∣ c' := fun ⟨k, hk⟩ => hnc25 ⟨k, by rw [hk]; ring⟩
  have hent := (allPositiveSquares_iff_entry (lucasSquare (((5 * c' : ℕ) : ℤ) ^ 2) u v)).mp hmag.2.2
  rcases FiveAdicValuations.five_adic_mod25_dichotomy hmag with
    ⟨_, hsum4⟩ | ⟨_, _, _, _, ⟨_, hv2⟩ | ⟨hu2, _⟩⟩
  · have hvp4 : 4 ≤ vp 5 P := by rwa [FiveAdicValuations.vp_five_step_prod hu0 hv0 hadd0 hsub0]
    have h625 : (625 : ℤ) ∣ P := by simpa using (pow_dvd_iff_le_vp (by decide : Nat.Prime 5) hP0 4).mpr hvp4
    exact dvd_trans ⟨5, rfl⟩ h625
  · have hv25 : (25 : ℤ) ∣ v := (FiveAdicValuations.twentyfive_dvd_iff_two_le_vp hv0).mpr hv2
    have hv125 : (125 : ℤ) ∣ v := step_125_of_unit_center_div5 hnc'5 hv25
      (by simpa [Square3x3.entry, lucasSquare] using (hent 2 0).2)
      (by simpa [Square3x3.entry, lucasSquare] using (hent 0 2).2)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv125 u) (u + v)) (u - v)
  · have hu25 : (25 : ℤ) ∣ u := (FiveAdicValuations.twentyfive_dvd_iff_two_le_vp hu0).mpr hu2
    have hu125 : (125 : ℤ) ∣ u := step_125_of_unit_center_div5 hnc'5 hu25
      (by simpa [Square3x3.entry, lucasSquare] using (hent 2 2).2)
      (by simpa [Square3x3.entry, lucasSquare] using (hent 0 0).2)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu125 v) (u + v)) (u - v)

/-- Unconditional `5⁴ = 625` center-root × step-product divisibility across all three `5`-adic
strata (`¬ 5 ∣ c`, `5 ∣ c ∧ ¬ 25 ∣ c`, and `25 ∣ c`). -/
theorem six_hundred_twenty_five_dvd_center_root_step_prod {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    (625 : ℤ) ∣ (c : ℤ) * (u * v * (u + v) * (u - v)) := by
  set P := u * v * (u + v) * (u - v)
  obtain ⟨_, hu0, hv0, hadd0, hsub0⟩ := lucas_four_steps_distinct ((c : ℤ) ^ 2) u v hmag.2.1
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) hadd0) hsub0
  by_cases hc5 : 5 ∣ c
  · by_cases hc25 : 25 ∣ c
    · have h25c : (25 : ℤ) ∣ (c : ℤ) := by exact_mod_cast hc25
      have h25P : (25 : ℤ) ∣ P := dvd_trans ⟨434972201969809760256, rfl⟩
        (master_step_prod_divisor_of_magic (lucasSquare ((c : ℤ) ^ 2) u v) ((c : ℤ) ^ 2) u v hmag rfl)
      simpa using mul_dvd_mul h25c h25P
    · have h5c : (5 : ℤ) ∣ (c : ℤ) := by exact_mod_cast hc5
      have h125P := five_dvd_not_twentyfive_dvd_forces_125_dvd_step_prod hmag hc5 hc25
      simpa using mul_dvd_mul h5c h125P
  · have hnC5 : ¬ (5 : ℤ) ∣ (c : ℤ) ^ 2 := fun h =>
      hc5 (Int.natCast_dvd_natCast.mp (five_dvd_of_dvd_sq h))
    have hsum4 := (FiveAdicValuations.five_adic_steps_of_not_five_dvd_center hmag hnC5).2
    have hvp4 : 4 ≤ vp 5 P := by rwa [FiveAdicValuations.vp_five_step_prod hu0 hv0 hadd0 hsub0]
    have h625P : (625 : ℤ) ∣ P := by simpa using (pow_dvd_iff_le_vp (by decide : Nat.Prime 5) hP0 4).mpr hvp4
    exact dvd_mul_of_dvd_right h625P (c : ℤ)

/-- **Upgraded Universal Center-Root × Step-Product Divisor (`3.8666 × 10³¹ ∣ c * P`)**:
Upgrades `ExtendedMasterDivisor61.extended_center_root_step_divisor` by `5×` (`5³ → 5⁴`)! -/
theorem upgraded_center_root_step_divisor {c : ℕ} {u v : ℤ}
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    extendedCenterSqStepDivisor ∣ (c : ℤ) * u * v * (u + v) * (u - v) := by
  set P := u * v * (u + v) * (u - v)
  have hm := master_step_prod_divisor_of_magic (lucasSquare ((c : ℤ) ^ 2) u v) ((c : ℤ) ^ 2) u v hmag rfl
  have hno5 : (434972201969809760256 : ℤ) ∣ (c : ℤ) * P :=
    dvd_mul_of_dvd_right (dvd_trans ⟨25, rfl⟩ hm) (c : ℤ)
  have h625 : (625 : ℤ) ∣ (c : ℤ) * P := six_hundred_twenty_five_dvd_center_root_step_prod hmag
  have hsp : splitFivePrimesProd ∣ (c : ℤ) * P :=
    (split_five_primes_dvd_center_step_prod ((c : ℤ) ^ 2) u v hmag.2.2).2 (c : ℤ) rfl
  have d1 : (271857626231131100160000 : ℤ) ∣ (c : ℤ) * P := by
    simpa using mul_dvd_of_bezout (x := 271) (y := -188603946774109512047) rfl hno5 h625
  rw [show (c : ℤ) * u * v * (u + v) * (u - v) = (c : ℤ) * P by ring]
  simpa [extendedCenterSqStepDivisor] using
    mul_dvd_of_bezout (x := -50606736) (y := 96729861188272068950729) rfl d1 hsp

private theorem pow18_le_pow18 {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 18 ≤ b ^ 18 := by
  have sq_le : ∀ {x y : ℤ}, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2 := fun {x y} hx hxy => by
    linarith [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring,
      mul_nonneg (show 0 ≤ y - x by linarith) (show 0 ≤ y + x by linarith)]
  have h2 := sq_le ha hab
  have h4 := sq_le (sq_nonneg a) h2
  have h8 := sq_le (sq_nonneg (a ^ 2)) h4
  have h16 := sq_le (sq_nonneg ((a ^ 2) ^ 2)) h8
  have t1 := mul_le_mul_of_nonneg_right h16 (sq_nonneg a)
  have t2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (((b ^ 2) ^ 2) ^ 2))
  linarith [show (((a ^ 2) ^ 2) ^ 2) ^ 2 * a ^ 2 = a ^ 18 by ring,
    show (((b ^ 2) ^ 2) ^ 2) ^ 2 * b ^ 2 = b ^ 18 by ring]

/-- **Upgraded Single-Inequality Zero-Case-Split SOS Bound (`4194 < c`, `4195 ≤ c`)**:
Follows directly from `38,666,138,636,691,624,532,032,599,040,000 ∣ (c : ℤ) * P` and `108 * P² < C⁸`. -/
theorem upgraded_pure_algebraic_center_root_gt_4194 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) : 4194 < c := by
  obtain ⟨C, u, v, hv, hvu, _, hmag, ha11⟩ := exists_normalized_lucas_of_magic S hS
  have hC_eq : C = (c : ℤ) ^ 2 := by
    have h1 : (lucasSquare C u v).a11 = C := rfl
    linarith
  have hC_pos : 0 < C := (hmag.2.2 C (by simp [Square3x3.toList, lucasSquare])).1
  have hc_pos : 0 < (c : ℤ) := by
    by_contra hle; have hc0 : c = 0 := by omega
    rw [hc0] at hC_eq; norm_num at hC_eq; omega
  have hmag_c : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v) := hC_eq ▸ hmag
  have h18 := center_root_step_divisor_pow_eighteen_bound C u v (c : ℤ)
    extendedCenterSqStepDivisor hmag hv hvu hc_pos hC_eq
    (by norm_num [extendedCenterSqStepDivisor])
    (upgraded_center_root_step_divisor hmag_c)
  by_contra hle
  have hp := pow18_le_pow18 (le_of_lt hc_pos) (show (c : ℤ) ≤ 4194 by omega)
  have hnum : (4194 : ℤ) ^ 18 < 108 * extendedCenterSqStepDivisor ^ 2 := by
    norm_num [extendedCenterSqStepDivisor]
  linarith

theorem upgraded_pure_algebraic_center_entry_ge_17598025 (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) : 17598025 ≤ S.a11 := by
  rcases (hS.2.2 S.a11 (by simp [Square3x3.toList])).2 with ⟨r, hr⟩
  have heq : S.a11 = (r.natAbs : ℤ) ^ 2 := by
    rcases Int.natAbs_eq r with h | h
    · conv_lhs => rw [hr, h]
    · conv_lhs => rw [hr, h]
      ring
  have hc_ge : (4195 : ℤ) ≤ (r.natAbs : ℤ) := by
    exact_mod_cast (upgraded_pure_algebraic_center_root_gt_4194 S hS r.natAbs heq)
  rw [heq]
  linarith [show (r.natAbs : ℤ) ^ 2 - 4195 ^ 2 = ((r.natAbs : ℤ) - 4195) * ((r.natAbs : ℤ) + 4195) by ring,
    mul_nonneg (show 0 ≤ (r.natAbs : ℤ) - 4195 by linarith) (show 0 ≤ (r.natAbs : ℤ) + 4195 by linarith)]

theorem upgraded_pure_algebraic_magic_sum_ge_52794075 (S : Square3x3) (M : ℤ)
    (hS : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) : 52794075 ≤ M := by
  linarith [magic_sum_eq_three_center S M hM, upgraded_pure_algebraic_center_entry_ge_17598025 S hS]

end MagicSquared.Modular.RamifiedStepValuationJump
