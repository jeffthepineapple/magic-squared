import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod11
import MagicSquared.Modular.Mod13
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Modular.PrimeThreeModEight
import MagicSquared.Modular.Ultrametric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Consolidated 11-adic and 13-adic Structure of Magic Squares of Squares

Combining local survivor classifications (`Mod11`, `Mod13`), quadratic-nonresidue root exclusions
(`PrimeMod4`, `PrimeThreeModEight`), and odd-prime ultrametric step valuations (`Ultrametric`):

* **11-adic exclusions on primitive squares**: since `11 ≡ 3 (mod 4)` and `11 ≡ 3 (mod 8)`, any
  primitive root square `R` satisfies `¬ (11 ∣ R.r11)`, no root of `R` is divisible by `11`, and
  every entry `x ∈ R.toSquare.toList` satisfies `¬ ((11 : ℤ) ∣ x)` and `vp 11 x = 0`.
* **11-adic and 13-adic ultrametric step patterns**: for `p ∈ {11, 13}`, `(p : ℤ) ∣ u ∨ (p : ℤ) ∣ v`
  forces `[vp p u, vp p v, vp p (u + v), vp p (u - v)]` either to have minimum `≥ 1` (all four
  steps divisible by `p`, sum `≥ 4`, and `p ^ 4` dividing the step product) or to contain `0`
  exactly `3` times with `vp p (u + v) = vp p (u - v) = 0` and the coprime step pinned modulo `p`
  (`±3 * C` mod `11`, and `±2 * C` mod `13` when `13 ∤ C`).
* **13-adic primitive center dichotomy**: when `13 ∣ R.r11` on a primitive square `R`, primitivity
  forbids `13` from dividing both `u` and `v`, forcing `min (vp 13 u) (vp 13 v) = 0` and `2 ≤ vp 13`
  (`169` divisibility) on the unique `13`-divisible parameter (`169 ∣ u * v`).
-/

namespace MagicSquared.Modular.ElevenThirteenAdic

open RootSquare3x3 MagicSquared.Ultrametric MagicSquared.Modular.Mod11

private theorem prime_eleven : Nat.Prime 11 := by decide
private theorem prime_thirteen : Nat.Prime 13 := by decide
private theorem eleven_ne_two : (11 : ℕ) ≠ 2 := by decide
private theorem thirteen_ne_two : (13 : ℕ) ≠ 2 := by decide

/-- For prime `p` and nonzero `a : ℤ`, `(p : ℤ) ∣ a` iff `1 ≤ vp p a`. -/
theorem prime_dvd_iff_one_le_vp {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    (p : ℤ) ∣ a ↔ 1 ≤ vp p a := by simpa using pow_dvd_iff_le_vp hp ha 1

/-- For prime `p` and nonzero `a : ℤ`, `(p : ℤ) ^ 2 ∣ a` iff `2 ≤ vp p a`. -/
theorem prime_sq_dvd_iff_two_le_vp {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    (p : ℤ) ^ 2 ∣ a ↔ 2 ≤ vp p a := pow_dvd_iff_le_vp hp ha 2

/-- For prime `p` and nonzero `a : ℤ`, `vp p a = 0` iff `¬ ((p : ℤ) ∣ a)`. -/
theorem vp_eq_zero_iff_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    vp p a = 0 ↔ ¬ ((p : ℤ) ∣ a) := by rw [prime_dvd_iff_one_le_vp hp ha]; omega

/-- Multiplicativity of `vp p` on nonzero integers for prime `p`. -/
theorem vp_mul_of_prime {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp p (a * b) = vp p a + vp p b := by
  haveI : Fact p.Prime := ⟨hp⟩; exact padicValInt.mul ha hb

/-- Additivity of `vp p` across the four nonzero Lucas steps for prime `p`. -/
theorem vp_step_prod_of_prime {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0) :
    vp p (u * v * (u + v) * (u - v)) = vp p u + vp p v + vp p (u + v) + vp p (u - v) := by
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  rw [vp_mul_of_prime hp (mul_ne_zero huv hadd) hsub, vp_mul_of_prime hp huv hadd,
    vp_mul_of_prime hp hu hv]

private theorem lucas_steps_ne_zero {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := (lucas_four_steps_distinct C u v h.2.1).2

private theorem lucas_allSquaresInt {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := fun x hx => (h.2.2 x hx).2

private theorem nat_prime_dvd_of_int_dvd_sq {p r : ℕ} (hp : Nat.Prime p)
    (h : (p : ℤ) ∣ (r : ℤ) ^ 2) : p ∣ r :=
  hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using h))

private theorem odd_prime_uv_dvd_dichotomy {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u v : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0)
    (hdvd : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v) :
    (1 ≤ min (vp p u) (vp p v) ∧ 4 ≤ vp p u + vp p v + vp p (u + v) + vp p (u - v) ∧
      (p : ℤ) ^ 4 ∣ u * v * (u + v) * (u - v)) ∨
    (min (vp p u) (vp p v) = 0 ∧ [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 = 3 ∧
      vp p (u + v) = 0 ∧ vp p (u - v) = 0 ∧
      ((1 ≤ vp p u ∧ vp p v = 0) ∨ (vp p u = 0 ∧ 1 ≤ vp p v))) := by
  have huv_pos : 1 ≤ vp p u ∨ 1 ≤ vp p v :=
    hdvd.imp (prime_dvd_iff_one_le_vp hp hu).mp (prime_dvd_iff_one_le_vp hp hv).mp
  by_cases hm : 1 ≤ min (vp p u) (vp p v)
  · left
    have hall := (odd_prime_valuation_three_min hp hp2 hu hv hadd hsub).2
    have h1 := hall (vp p u) (by simp); have h2 := hall (vp p v) (by simp)
    have h3 := hall (vp p (u + v)) (by simp); have h4 := hall (vp p (u - v)) (by simp)
    have hsum : 4 ≤ vp p u + vp p v + vp p (u + v) + vp p (u - v) := by omega
    have hprod_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hadd) hsub
    refine ⟨hm, hsum, ?_⟩
    rwa [pow_dvd_iff_le_vp hp hprod_ne, vp_step_prod_of_prime hp hu hv hadd hsub]
  · right
    have hm0 : min (vp p u) (vp p v) = 0 := by omega
    have hsplit : (1 ≤ vp p u ∧ vp p v = 0) ∨ (vp p u = 0 ∧ 1 ≤ vp p v) := by
      rcases (min_eq_iff.mp hm0).imp And.left And.left with hu0 | hv0 <;>
        rcases huv_pos with hu1 | hv1
      · omega
      · exact Or.inr ⟨hu0, hv1⟩
      · exact Or.inl ⟨hu1, hv0⟩
      · omega
    have hne : vp p u ≠ vp p v := by rcases hsplit with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hadd0 : vp p (u + v) = 0 := by rw [vp_add_eq_min_of_ne hp hu hv hadd hne, hm0]
    have hsub0 : vp p (u - v) = 0 := by
      have e := vp_add_eq_min_of_ne hp hu (neg_ne_zero.mpr hv)
        (by rwa [← sub_eq_add_neg]) (by rwa [vp_neg])
      rwa [vp_neg, ← sub_eq_add_neg, hm0] at e
    have hcnt : [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 = 3 := by
      rw [hadd0, hsub0]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
      rcases hsplit with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
    exact ⟨hm0, hcnt, hadd0, hsub0, hsplit⟩

/-! ### 1. 11-adic Root Exclusions and Step Valuations -/

/-- In a primitive magic square of squares, `11` does not divide the center root `R.r11`. -/
theorem primitive_not_eleven_dvd_center_root (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) : ¬ (11 ∣ R.r11) :=
  fun h11 => by
    have hmod := (primitive_center_primes_one_mod_four R hpos hprim hmagic).1 11 prime_eleven h11
    omega

/-- Disjunctive form: in a primitive magic square of squares, `11` divides none of the 9 roots. -/
theorem primitive_not_eleven_dvd_any_root (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ (11 ∣ R.r00 ∨ 11 ∣ R.r01 ∨ 11 ∣ R.r02 ∨ 11 ∣ R.r10 ∨ 11 ∣ R.r11 ∨ 11 ∣ R.r12 ∨
      11 ∣ R.r20 ∨ 11 ∣ R.r21 ∨ 11 ∣ R.r22) :=
  primitive_no_root_divisible_by_prime_three_mod_eight R hpos hprim hmagic prime_eleven (by norm_num)

/-- Conjunctive form: every root of a primitive magic square of squares is coprime to `11`. -/
theorem primitive_no_root_divisible_by_eleven (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ¬ (11 ∣ R.r00) ∧ ¬ (11 ∣ R.r01) ∧ ¬ (11 ∣ R.r02) ∧ ¬ (11 ∣ R.r10) ∧ ¬ (11 ∣ R.r11) ∧
    ¬ (11 ∣ R.r12) ∧ ¬ (11 ∣ R.r20) ∧ ¬ (11 ∣ R.r21) ∧ ¬ (11 ∣ R.r22) := by
  have h := primitive_not_eleven_dvd_any_root R hpos hprim hmagic; tauto

/-- Every entry `x` of a primitive magic square satisfies `¬ ((11 : ℤ) ∣ x)` and `vp 11 x = 0`. -/
theorem primitive_no_entry_divisible_by_eleven (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ∀ x ∈ R.toSquare.toList, ¬ ((11 : ℤ) ∣ x) ∧ vp 11 x = 0 := by
  have hc11 := primitive_not_eleven_dvd_center_root R hpos hprim hmagic
  have ha11 : ¬ ((11 : ℤ) ∣ R.toSquare.a11) := fun hd =>
    hc11 (nat_prime_dvd_of_int_dvd_sq prime_eleven hd)
  rcases magic_square_eleven_dichotomy R.toSquare hmagic with hall | hnone
  · exact absurd (hall R.toSquare.a11 (by simp [Square3x3.toList])) ha11
  · exact fun x hx => ⟨hnone x hx,
      (vp_eq_zero_iff_not_dvd prime_eleven (hmagic.2.2 x hx).1.ne').mpr (hnone x hx)⟩

/-- 11-adic ultrametric minimum multiplicity (`≥ 3`) and positivity of `vp 11 u + vp 11 v`. -/
theorem eleven_adic_steps_three_min_and_pos {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ([vp 11 u, vp 11 v, vp 11 (u + v), vp 11 (u - v)].count (min (vp 11 u) (vp 11 v)) ≥ 3) ∧
      (∀ x ∈ [vp 11 u, vp 11 v, vp 11 (u + v), vp 11 (u - v)], min (vp 11 u) (vp 11 v) ≤ x) ∧
      (1 ≤ vp 11 u ∨ 1 ≤ vp 11 v) ∧ 1 ≤ vp 11 u + vp 11 v := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  obtain ⟨hcnt, hmin⟩ := odd_prime_valuation_three_min prime_eleven eleven_ne_two hu hv hadd hsub
  have hor : 1 ≤ vp 11 u ∨ 1 ≤ vp 11 v :=
    (dvd_u_or_dvd_v_of_allSquaresInt C u v (lucas_allSquaresInt h)).imp
      (prime_dvd_iff_one_le_vp prime_eleven hu).mp (prime_dvd_iff_one_le_vp prime_eleven hv).mp
  exact ⟨hcnt, hmin, hor, by omega⟩

/-- Exact 11-adic step valuation dichotomy combining ultrametric valuations with `Mod11` (`±3 * C`). -/
theorem eleven_adic_mod11_dichotomy {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (1 ≤ min (vp 11 u) (vp 11 v) ∧ 4 ≤ vp 11 u + vp 11 v + vp 11 (u + v) + vp 11 (u - v) ∧
      (14641 : ℤ) ∣ u * v * (u + v) * (u - v)) ∨
    (min (vp 11 u) (vp 11 v) = 0 ∧ [vp 11 u, vp 11 v, vp 11 (u + v), vp 11 (u - v)].count 0 = 3 ∧
      vp 11 (u + v) = 0 ∧ vp 11 (u - v) = 0 ∧
      ((1 ≤ vp 11 u ∧ vp 11 v = 0 ∧ ((11 : ℤ) ∣ v - 3 * C ∨ (11 : ℤ) ∣ v + 3 * C)) ∨
       (vp 11 u = 0 ∧ 1 ≤ vp 11 v ∧ ((11 : ℤ) ∣ u - 3 * C ∨ (11 : ℤ) ∣ u + 3 * C)))) := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  have hsq := lucas_allSquaresInt h
  rcases odd_prime_uv_dvd_dichotomy prime_eleven eleven_ne_two hu hv hadd hsub
      (dvd_u_or_dvd_v_of_allSquaresInt C u v hsq) with
    ⟨hm, hsum, hdvd4⟩ | ⟨hm0, hcnt, hadd0, hsub0, hsplit⟩
  · exact Or.inl ⟨hm, hsum, by norm_num at hdvd4; exact hdvd4⟩
  · right
    have hmod := ((allLucasSquaresMod11_iff (C : ZMod 11) (u : ZMod 11) (v : ZMod 11)).mp
      (allLucasSquaresMod11_of_allSquaresInt C u v hsq)).2
    refine ⟨hm0, hcnt, hadd0, hsub0, ?_⟩
    rcases hsplit with ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
    · left
      have hv_ne : (v : ZMod 11) ≠ 0 := fun h0 => (vp_eq_zero_iff_not_dvd prime_eleven hv).mp hv0
        ((ZMod.intCast_zmod_eq_zero_iff_dvd v 11).mp h0)
      rcases hmod with ⟨_, hv_c | hv_c | hv_c⟩ | ⟨hv_c, _⟩
      · exact absurd hv_c hv_ne
      · refine ⟨hu1, hv0, Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (v - 3 * C) 11).mp ?_)⟩
        push_cast; rw [hv_c, sub_self]
      · refine ⟨hu1, hv0, Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (v + 3 * C) 11).mp ?_)⟩
        push_cast; rw [hv_c]; ring
      · exact absurd hv_c hv_ne
    · right
      have hu_ne : (u : ZMod 11) ≠ 0 := fun h0 => (vp_eq_zero_iff_not_dvd prime_eleven hu).mp hu0
        ((ZMod.intCast_zmod_eq_zero_iff_dvd u 11).mp h0)
      rcases hmod with ⟨hu_c, _⟩ | ⟨_, hu_c | hu_c⟩
      · exact absurd hu_c hu_ne
      · refine ⟨hu0, hv1, Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd (u - 3 * C) 11).mp ?_)⟩
        push_cast; rw [hu_c, sub_self]
      · refine ⟨hu0, hv1, Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + 3 * C) 11).mp ?_)⟩
        push_cast; rw [hu_c]; ring

/-- Consolidated 11-adic theorem on a primitive magic square `R.toSquare = lucasSquare C u v`. -/
theorem primitive_eleven_adic_lucas (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmagic : IsMagicSquareOfSquares R.toSquare) (hluc : R.toSquare = lucasSquare C u v) :
    ¬ (11 ∣ R.r11) ∧ ¬ ((11 : ℤ) ∣ C) ∧ vp 11 C = 0 ∧
    ([vp 11 u, vp 11 v, vp 11 (u + v), vp 11 (u - v)].count (min (vp 11 u) (vp 11 v)) ≥ 3) ∧
    ((1 ≤ min (vp 11 u) (vp 11 v) ∧ 4 ≤ vp 11 u + vp 11 v + vp 11 (u + v) + vp 11 (u - v) ∧
        (14641 : ℤ) ∣ u * v * (u + v) * (u - v)) ∨
      (min (vp 11 u) (vp 11 v) = 0 ∧ [vp 11 u, vp 11 v, vp 11 (u + v), vp 11 (u - v)].count 0 = 3 ∧
        vp 11 (u + v) = 0 ∧ vp 11 (u - v) = 0 ∧
        ((1 ≤ vp 11 u ∧ vp 11 v = 0 ∧ ((11 : ℤ) ∣ v - 3 * C ∨ (11 : ℤ) ∣ v + 3 * C)) ∨
         (vp 11 u = 0 ∧ 1 ≤ vp 11 v ∧ ((11 : ℤ) ∣ u - 3 * C ∨ (11 : ℤ) ∣ u + 3 * C))))) := by
  have hc11 := primitive_not_eleven_dvd_center_root R hpos hprim hmagic
  have hmagicL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmagic
  have hC_mem : C ∈ R.toSquare.toList := by rw [hluc]; simp [lucasSquare, Square3x3.toList]
  obtain ⟨hC_ndvd, hvpC⟩ := primitive_no_entry_divisible_by_eleven R hpos hprim hmagic C hC_mem
  exact ⟨hc11, hC_ndvd, hvpC, (eleven_adic_steps_three_min_and_pos hmagicL).1,
    eleven_adic_mod11_dichotomy hmagicL⟩

/-! ### 2. 13-adic Step Valuations and Primitive Center Dichotomy -/

/-- 13-adic ultrametric minimum multiplicity (`≥ 3`) and positivity of `vp 13 u + vp 13 v`. -/
theorem thirteen_adic_steps_three_min_and_pos {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ([vp 13 u, vp 13 v, vp 13 (u + v), vp 13 (u - v)].count (min (vp 13 u) (vp 13 v)) ≥ 3) ∧
      (∀ x ∈ [vp 13 u, vp 13 v, vp 13 (u + v), vp 13 (u - v)], min (vp 13 u) (vp 13 v) ≤ x) ∧
      (1 ≤ vp 13 u ∨ 1 ≤ vp 13 v) ∧ 1 ≤ vp 13 u + vp 13 v := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  obtain ⟨hcnt, hmin⟩ := odd_prime_valuation_three_min prime_thirteen thirteen_ne_two hu hv hadd hsub
  have hor : 1 ≤ vp 13 u ∨ 1 ≤ vp 13 v :=
    (lucas_thirteen_dvd_u_or_v C u v h.2.2).imp
      (prime_dvd_iff_one_le_vp prime_thirteen hu).mp (prime_dvd_iff_one_le_vp prime_thirteen hv).mp
  exact ⟨hcnt, hmin, hor, by omega⟩

/-- Exact 13-adic step valuation dichotomy when `¬ ((13 : ℤ) ∣ C)`, combining ultrametric valuations
with the `Mod13` step congruence `±2 * C (mod 13)`. -/
theorem thirteen_adic_mod13_not_dvd_center {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) (hC : ¬ ((13 : ℤ) ∣ C)) :
    (1 ≤ min (vp 13 u) (vp 13 v) ∧ 4 ≤ vp 13 u + vp 13 v + vp 13 (u + v) + vp 13 (u - v) ∧
      (28561 : ℤ) ∣ u * v * (u + v) * (u - v)) ∨
    (min (vp 13 u) (vp 13 v) = 0 ∧ [vp 13 u, vp 13 v, vp 13 (u + v), vp 13 (u - v)].count 0 = 3 ∧
      vp 13 (u + v) = 0 ∧ vp 13 (u - v) = 0 ∧
      ((1 ≤ vp 13 u ∧ vp 13 v = 0 ∧ ((13 : ℤ) ∣ v - 2 * C ∨ (13 : ℤ) ∣ v + 2 * C)) ∨
       (vp 13 u = 0 ∧ 1 ≤ vp 13 v ∧ ((13 : ℤ) ∣ u - 2 * C ∨ (13 : ℤ) ∣ u + 2 * C)))) := by
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero h
  rcases odd_prime_uv_dvd_dichotomy prime_thirteen thirteen_ne_two hu hv hadd hsub
      (lucas_thirteen_dvd_u_or_v C u v h.2.2) with
    ⟨hm, hsum, hdvd4⟩ | ⟨hm0, hcnt, hadd0, hsub0, hsplit⟩
  · exact Or.inl ⟨hm, hsum, by norm_num at hdvd4; exact hdvd4⟩
  · right
    have hm13 := lucas_mod13_of_not_dvd_center C u v h.2.2 hC
    refine ⟨hm0, hcnt, hadd0, hsub0, ?_⟩
    rcases hsplit with ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
    · left
      have hv_ndvd := (vp_eq_zero_iff_not_dvd prime_thirteen hv).mp hv0
      rcases hm13 with ⟨_, hv_d | hv_c | hv_c⟩ | ⟨hv_d, _⟩
      · exact absurd hv_d hv_ndvd
      · exact ⟨hu1, hv0, Or.inl hv_c⟩
      · exact ⟨hu1, hv0, Or.inr hv_c⟩
      · exact absurd hv_d hv_ndvd
    · right
      have hu_ndvd := (vp_eq_zero_iff_not_dvd prime_thirteen hu).mp hu0
      rcases hm13 with ⟨hu_d, _⟩ | ⟨_, hu_d | hu_c | hu_c⟩
      · exact absurd hu_d hu_ndvd
      · exact absurd hu_d hu_ndvd
      · exact ⟨hu0, hv1, Or.inl hu_c⟩
      · exact ⟨hu0, hv1, Or.inr hu_c⟩

/-- When `13 ∣ R.r11` on a primitive magic square `R.toSquare = lucasSquare C u v`, primitivity
prevents `13` from dividing both `u` and `v`, forcing `min (vp 13 u) (vp 13 v) = 0`,
`vp 13 (u + v) = vp 13 (u - v) = 0`, and `2 ≤ vp 13` (`169 ∣ u * v`). -/
theorem primitive_thirteen_adic_of_dvd_center_root (R : RootSquare3x3) (C u v : ℤ)
    (_hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmagic : IsMagicSquareOfSquares R.toSquare) (hluc : R.toSquare = lucasSquare C u v)
    (hc13 : 13 ∣ R.r11) :
    (169 : ℤ) ∣ C ∧ min (vp 13 u) (vp 13 v) = 0 ∧
    [vp 13 u, vp 13 v, vp 13 (u + v), vp 13 (u - v)].count 0 = 3 ∧
    vp 13 (u + v) = 0 ∧ vp 13 (u - v) = 0 ∧
    ((2 ≤ vp 13 u ∧ vp 13 v = 0) ∨ (vp 13 u = 0 ∧ 2 ≤ vp 13 v)) ∧ (169 : ℤ) ∣ u * v := by
  have hmagicL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmagic
  obtain ⟨hu, hv, hadd, hsub⟩ := lucas_steps_ne_zero hmagicL
  have e11 : (R.r11 : ℤ) ^ 2 = C := by simpa [toSquare, lucasSquare] using congrArg Square3x3.a11 hluc
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := by simpa [toSquare, lucasSquare] using congrArg Square3x3.a00 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := by simpa [toSquare, lucasSquare] using congrArg Square3x3.a02 hluc
  have hC169 : (169 : ℤ) ∣ C := by
    rw [← e11, (by norm_num : (169 : ℤ) = (13 : ℤ) ^ 2)]
    exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hc13) 2
  have hC13 : (13 : ℤ) ∣ C := dvd_trans (by norm_num : (13 : ℤ) ∣ 169) hC169
  have hnot_both : ¬ ((13 : ℤ) ∣ u ∧ (13 : ℤ) ∣ v) := by
    rintro ⟨hu13, hv13⟩
    have ed : ∀ r : ℕ, ∀ x : ℤ, (r : ℤ) ^ 2 = x → (13 : ℤ) ∣ x → 13 ∣ r :=
      fun r _ hrx hx => nat_prime_dvd_of_int_dvd_sq prime_thirteen (hrx ▸ hx)
    exact hprim 13 prime_thirteen
      ⟨ed R.r00 _ e00 (dvd_sub hC13 hu13),
       ed R.r01 _ (by simpa [toSquare, lucasSquare] using congrArg Square3x3.a01 hluc) (dvd_add (dvd_add hC13 hu13) hv13),
       ed R.r02 _ e02 (dvd_sub hC13 hv13),
       ed R.r10 _ (by simpa [toSquare, lucasSquare] using congrArg Square3x3.a10 hluc) (dvd_sub (dvd_add hC13 hu13) hv13),
       hc13,
       ed R.r12 _ (by simpa [toSquare, lucasSquare] using congrArg Square3x3.a12 hluc) (dvd_add (dvd_sub hC13 hu13) hv13),
       ed R.r20 _ (by simpa [toSquare, lucasSquare] using congrArg Square3x3.a20 hluc) (dvd_add hC13 hv13),
       ed R.r21 _ (by simpa [toSquare, lucasSquare] using congrArg Square3x3.a21 hluc) (dvd_sub (dvd_sub hC13 hu13) hv13),
       ed R.r22 _ (by simpa [toSquare, lucasSquare] using congrArg Square3x3.a22 hluc) (dvd_add hC13 hu13)⟩
  rcases odd_prime_uv_dvd_dichotomy prime_thirteen thirteen_ne_two hu hv hadd hsub
      (lucas_thirteen_dvd_u_or_v C u v hmagicL.2.2) with
    ⟨hm1, _, _⟩ | ⟨hm0, hcnt, hadd0, hsub0, hsplit⟩
  · exact absurd ⟨(prime_dvd_iff_one_le_vp prime_thirteen hu).mpr (le_trans hm1 (min_le_left _ _)),
      (prime_dvd_iff_one_le_vp prime_thirteen hv).mpr (le_trans hm1 (min_le_right _ _))⟩ hnot_both
  · have hsq_step : ∀ r : ℕ, ∀ w : ℤ, w ≠ 0 → (r : ℤ) ^ 2 = C - w → (13 : ℤ) ∣ w →
        (169 : ℤ) ∣ w ∧ 2 ≤ vp 13 w := by
      intro r w hw hrw hw13
      have hr13 := nat_prime_dvd_of_int_dvd_sq prime_thirteen (hrw ▸ dvd_sub hC13 hw13)
      have hr169 : (169 : ℤ) ∣ C - w := by
        rw [← hrw, (by norm_num : (169 : ℤ) = (13 : ℤ) ^ 2)]
        exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hr13) 2
      have hw169 : (169 : ℤ) ∣ w := by simpa using dvd_sub hC169 hr169
      exact ⟨hw169, (prime_sq_dvd_iff_two_le_vp prime_thirteen hw).mp (by simpa using hw169)⟩
    rcases hsplit with ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
    · obtain ⟨hu169, hu2⟩ := hsq_step R.r00 u hu e00 ((prime_dvd_iff_one_le_vp prime_thirteen hu).mpr hu1)
      exact ⟨hC169, hm0, hcnt, hadd0, hsub0, Or.inl ⟨hu2, hv0⟩, dvd_mul_of_dvd_left hu169 v⟩
    · obtain ⟨hv169, hv2⟩ := hsq_step R.r02 v hv e02 ((prime_dvd_iff_one_le_vp prime_thirteen hv).mpr hv1)
      exact ⟨hC169, hm0, hcnt, hadd0, hsub0, Or.inr ⟨hu0, hv2⟩, dvd_mul_of_dvd_right hv169 u⟩

/-- Consolidated 13-adic classification on any primitive magic square `R.toSquare = lucasSquare C u v`. -/
theorem primitive_thirteen_adic_lucas (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmagic : IsMagicSquareOfSquares R.toSquare) (hluc : R.toSquare = lucasSquare C u v) :
    (13 ∣ R.r11 ∧ (169 : ℤ) ∣ C ∧ min (vp 13 u) (vp 13 v) = 0 ∧
      [vp 13 u, vp 13 v, vp 13 (u + v), vp 13 (u - v)].count 0 = 3 ∧
      vp 13 (u + v) = 0 ∧ vp 13 (u - v) = 0 ∧
      ((2 ≤ vp 13 u ∧ vp 13 v = 0) ∨ (vp 13 u = 0 ∧ 2 ≤ vp 13 v)) ∧ (169 : ℤ) ∣ u * v) ∨
    (¬ (13 ∣ R.r11) ∧ (∀ x ∈ R.toSquare.toList, ¬ ((13 : ℤ) ∣ x) ∧ vp 13 x = 0) ∧
      ((1 ≤ min (vp 13 u) (vp 13 v) ∧ 4 ≤ vp 13 u + vp 13 v + vp 13 (u + v) + vp 13 (u - v) ∧
          (28561 : ℤ) ∣ u * v * (u + v) * (u - v)) ∨
        (min (vp 13 u) (vp 13 v) = 0 ∧ [vp 13 u, vp 13 v, vp 13 (u + v), vp 13 (u - v)].count 0 = 3 ∧
          vp 13 (u + v) = 0 ∧ vp 13 (u - v) = 0 ∧
          ((1 ≤ vp 13 u ∧ vp 13 v = 0 ∧ ((13 : ℤ) ∣ v - 2 * C ∨ (13 : ℤ) ∣ v + 2 * C)) ∨
           (vp 13 u = 0 ∧ 1 ≤ vp 13 v ∧ ((13 : ℤ) ∣ u - 2 * C ∨ (13 : ℤ) ∣ u + 2 * C)))))) := by
  by_cases hc13 : 13 ∣ R.r11
  · exact Or.inl ⟨hc13, primitive_thirteen_adic_of_dvd_center_root R C u v hpos hprim hmagic hluc hc13⟩
  · right
    have hmagicL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmagic
    have e11 : (R.r11 : ℤ) ^ 2 = C := by simpa [toSquare, lucasSquare] using congrArg Square3x3.a11 hluc
    have hC_ndvd : ¬ ((13 : ℤ) ∣ C) := fun hd => hc13 (nat_prime_dvd_of_int_dvd_sq prime_thirteen (e11 ▸ hd))
    have hnone := lucas_not_dvd_entry_of_not_dvd_center C u v hmagicL.2.2 hC_ndvd
    refine ⟨hc13, fun x hx => ?_, thirteen_adic_mod13_not_dvd_center hmagicL hC_ndvd⟩
    have hx' : x ∈ (lucasSquare C u v).toList := hluc ▸ hx
    exact ⟨hnone x hx', (vp_eq_zero_iff_not_dvd prime_thirteen (hmagic.2.2 x hx).1.ne').mpr (hnone x hx')⟩

/-- Joint `(11 * 13 = 143)` divisibility of `u * v` and the four-step product on any magic Lucas square. -/
theorem lucas_143_dvd_uv_and_step_prod {C u v : ℤ}
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (143 : ℤ) ∣ u * v ∧ (143 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨k, hk⟩ := dvd_mul_uv_of_allSquaresInt C u v (lucas_allSquaresInt h)
  obtain ⟨m, hm⟩ := lucas_thirteen_dvd_u_mul_v C u v h.2.2
  have huv143 : (143 : ℤ) ∣ u * v := ⟨6 * m - 5 * k, by linarith⟩
  exact ⟨huv143, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left huv143 (u + v)) (u - v)⟩

/-- Coordinate-free `143`-divisibility of `(S.a22 - S.a11) * (S.a20 - S.a11)` on any magic square of squares. -/
theorem magicSquare_143_dvd_diag_steps (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (143 : ℤ) ∣ (S.a22 - S.a11) * (S.a20 - S.a11) := by
  obtain ⟨M, hM⟩ := h.1
  have hS : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) := ((isMagic_iff_lucas S M).mp hM).2
  exact (lucas_143_dvd_uv_and_step_prod (hS ▸ h)).1

end MagicSquared.Modular.ElevenThirteenAdic
