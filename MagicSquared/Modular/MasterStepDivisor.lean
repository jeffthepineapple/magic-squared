import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.TwoAdicValuations
import MagicSquared.Modular.ThreeAdicValuations
import MagicSquared.Modular.Mod5
import MagicSquared.Modular.Mod25
import MagicSquared.Modular.Mod7
import MagicSquared.Modular.ElevenThirteenAdic
import MagicSquared.Modular.Mod17
import MagicSquared.Modular.Mod19
import MagicSquared.Modular.Mod23
import MagicSquared.Modular.Mod31And47
import MagicSquared.Modular.Mod43And59
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Master Step-Product Divisibility Synthesis

For any `3 × 3` magic square of distinct positive squares written in Lucas form
`lucasSquare C u v`, let `P = u * v * (u + v) * (u - v)` denote the product of its four
arithmetic-progression step sizes and `u * v` the product of its two diagonal step sizes.

In this module we synthesize every local prime-power divisor of `u * v` and `P`, prove the
missing `7 ^ 2 = 49` square-entry lift on `u * v` and fast `ZMod p` local step-product
obstructions at `p ∈ {43, 47, 67}`, and combine all pairwise coprime prime powers via
explicit Bezout witnesses:

1. **Master diagonal-step divisor (`u * v`)**:
   `2 ^ 6 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 19 * 31 = 59,430,571,200 ∣ u * v`.
2. **Master four-step product divisor (`master_step_prod_divisor`)**:
   `2 ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67`
   `= 10,874,305,049,245,244,006,400 ∣ u * v * (u + v) * (u - v)`.
3. **Homogeneous scaling extension (`master_step_prod_divisor_of_magic`)**:
   Since `u * v` scales by `g ^ 4` and `P` scales by `g ^ 8` under `Square3x3.scale (g ^ 2)`,
   both divisibility laws hold unconditionally on every `IsMagicSquareOfSquares S` (primitive
   or non-primitive).
-/

namespace MagicSquared.Modular.MasterStepDivisor

/-! ## Master Divisor Constants and Prime-Power Factorizations -/

/-- Master unconditional integer divisor of `u * v`:
`2 ^ 6 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 19 * 31 = 59,430,571,200`. -/
def masterUVDivisor : ℤ := 59430571200

/-- Master unconditional integer divisor of `u * v * (u + v) * (u - v)`:
`2 ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67`
`= 10,874,305,049,245,244,006,400`. -/
def masterStepProdDivisor : ℤ := 10874305049245244006400

/-- Prime-power factorization of `masterUVDivisor = 59,430,571,200`. -/
theorem masterUVDivisor_factorization :
    (2 : ℤ) ^ 6 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 19 * 31 = masterUVDivisor := rfl

/-- Prime-power factorization of `masterStepProdDivisor = 10,874,305,049,245,244,006,400`. -/
theorem masterStepProdDivisor_factorization :
    (2 : ℤ) ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67 =
      masterStepProdDivisor := rfl

/-- `masterUVDivisor` divides `masterStepProdDivisor` with quotient `182,974,937,472`. -/
theorem masterUVDivisor_dvd_masterStepProdDivisor :
    masterUVDivisor ∣ masterStepProdDivisor :=
  ⟨182974937472, rfl⟩

/-! ## General Bezout Coprime Divisor Combinator -/

private theorem mul_dvd_of_bezout {m k n x y : ℤ} (hbez : x * m + y * k = 1)
    (hm : m ∣ n) (hk : k ∣ n) : (m * k) ∣ n := by
  rcases hm with ⟨a, ha⟩
  rcases hk with ⟨b, hb⟩
  refine ⟨x * b + y * a, ?_⟩
  calc
    n = (x * m + y * k) * n := by rw [hbez]; ring
    _ = x * m * (k * b) + y * k * (m * a) := by
      have h1 : x * m * n = x * m * (k * b) := congrArg (x * m * ·) hb
      have h2 : y * k * n = y * k * (m * a) := congrArg (y * k * ·) ha
      calc
        (x * m + y * k) * n = x * m * n + y * k * n := by ring
        _ = x * m * (k * b) + y * k * (m * a) := congrArg₂ (· + ·) h1 h2
    _ = m * k * (x * b + y * a) := by ring

private theorem allSquaresInt_of_allPositiveSquares {S : Square3x3}
    (h : AllPositiveSquares S) : ∀ x ∈ S.toList, IsSquareInt x :=
  fun x hx => (h x hx).2

/-! ## Square-Entry Lift Modulo `49`: `7 ^ 2 = 49 ∣ u * v` -/

private theorem zmod7_eq_zero_of_sq_eq_zero :
    ∀ r : ZMod 7, r ^ 2 = 0 → r = 0 := by decide

private theorem forty_nine_dvd_of_zmod7_zero_isPosSquare {x : ℤ}
    (hx : IsPosSquare x) (h7 : (x : ZMod 7) = 0) : (49 : ℤ) ∣ x := by
  rcases hx.2 with ⟨r, rfl⟩
  have hr0 : (r : ZMod 7) = 0 := zmod7_eq_zero_of_sq_eq_zero (r : ZMod 7) (by simpa using h7)
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd r 7).mp hr0 with ⟨k, rfl⟩
  exact ⟨k ^ 2, by ring⟩

/-- In any Lucas square of positive squares, `49 = 7 ^ 2` divides `u * v` (because whenever
`u ≡ 0 (mod 7)` and `v ≡ ±C (mod 7)`, both `C ∓ v` and `C ∓ v + u` are squares divisible by `7`,
hence divisible by `49`, forcing `49 ∣ u`). -/
theorem forty_nine_dvd_uv_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) : (49 : ℤ) ∣ u * v := by
  have hmod7 := MagicSquared.Mod7.lucasAllSquaresMod7_of_allPositiveSquares h
  rcases (MagicSquared.Mod7.lucasAllSquaresMod7_iff (C : ZMod 7) (u : ZMod 7) (v : ZMod 7)).mp
      hmod7 with ⟨_, hcases⟩
  have hmem := allPositiveSquares_iff_entry (lucasSquare C u v) |>.mp h
  have h00 : IsPosSquare (C - u) := by simpa [Square3x3.entry, lucasSquare] using hmem 0 0
  have h01 : IsPosSquare (C + u + v) := by simpa [Square3x3.entry, lucasSquare] using hmem 0 1
  have h02 : IsPosSquare (C - v) := by simpa [Square3x3.entry, lucasSquare] using hmem 0 2
  have h10 : IsPosSquare (C + u - v) := by simpa [Square3x3.entry, lucasSquare] using hmem 1 0
  have h12 : IsPosSquare (C - u + v) := by simpa [Square3x3.entry, lucasSquare] using hmem 1 2
  have h20 : IsPosSquare (C + v) := by simpa [Square3x3.entry, lucasSquare] using hmem 2 0
  have h22 : IsPosSquare (C + u) := by simpa [Square3x3.entry, lucasSquare] using hmem 2 2
  rcases hcases with ⟨hu0, hv0 | hvC | hvnC⟩ | ⟨hv0, hu0 | huC | hunC⟩
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu0 with ⟨ku, rfl⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp hv0 with ⟨kv, rfl⟩
    exact ⟨ku * kv, by ring⟩
  · have h49_a : (49 : ℤ) ∣ C - v :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h02 (by push_cast; rw [hvC]; ring)
    have h49_b : (49 : ℤ) ∣ C + u - v :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h10 (by push_cast; rw [hu0, hvC]; ring)
    have h49_u : (49 : ℤ) ∣ u := by
      have hsub := dvd_sub h49_b h49_a
      rwa [show C + u - v - (C - v) = u by ring] at hsub
    exact dvd_mul_of_dvd_left h49_u v
  · have h49_a : (49 : ℤ) ∣ C + v :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h20 (by push_cast; rw [hvnC]; ring)
    have h49_b : (49 : ℤ) ∣ C + u + v :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h01 (by push_cast; rw [hu0, hvnC]; ring)
    have h49_u : (49 : ℤ) ∣ u := by
      have hsub := dvd_sub h49_b h49_a
      rwa [show C + u + v - (C + v) = u by ring] at hsub
    exact dvd_mul_of_dvd_left h49_u v
  · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu0 with ⟨ku, rfl⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp hv0 with ⟨kv, rfl⟩
    exact ⟨ku * kv, by ring⟩
  · have h49_a : (49 : ℤ) ∣ C - u :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h00 (by push_cast; rw [huC]; ring)
    have h49_b : (49 : ℤ) ∣ C - u + v :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h12 (by push_cast; rw [hv0, huC]; ring)
    have h49_v : (49 : ℤ) ∣ v := by
      have hsub := dvd_sub h49_b h49_a
      rwa [show C - u + v - (C - u) = v by ring] at hsub
    exact dvd_mul_of_dvd_right h49_v u
  · have h49_a : (49 : ℤ) ∣ C + u :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h22 (by push_cast; rw [hunC]; ring)
    have h49_b : (49 : ℤ) ∣ C + u + v :=
      forty_nine_dvd_of_zmod7_zero_isPosSquare h01 (by push_cast; rw [hv0, hunC]; ring)
    have h49_v : (49 : ℤ) ∣ v := by
      have hsub := dvd_sub h49_b h49_a
      rwa [show C + u + v - (C + u) = v by ring] at hsub
    exact dvd_mul_of_dvd_right h49_v u

/-- `49 = 7 ^ 2` divides the four-step product `u * v * (u + v) * (u - v)`. -/
theorem forty_nine_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (49 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (forty_nine_dvd_uv_of_allPositiveSquares C u v h) _) _

/-! ## Parametric Bitmask Engine for Local Step-Product Vanishing (`p ∈ {43, 47, 67}`) -/

private def isMaskQR (mask : ℕ) {p : ℕ} (x : ZMod p) : Bool :=
  Nat.testBit mask x.val

private def primeMaskValid (p : ℕ) [NeZero p] (mask : ℕ) (allowed : List (ZMod p)) : Bool :=
  ((List.range p).all fun r => isMaskQR mask ((r : ZMod p) ^ 2)) &&
  ((List.range p).all fun x =>
    !(isMaskQR mask (x : ZMod p) && isMaskQR mask (-(x : ZMod p))) || ((x : ZMod p) == 0)) &&
  ((List.range p).all fun t =>
    !(isMaskQR mask (1 - (t : ZMod p)) && isMaskQR mask (1 + (t : ZMod p))) ||
      ((t : ZMod p) == 0) || allowed.any (· == (t : ZMod p))) &&
  (allowed.all fun u => allowed.all fun v =>
    !(isMaskQR mask (1 + u + v) && isMaskQR mask (1 + u - v) &&
      isMaskQR mask (1 - u + v) && isMaskQR mask (1 - u - v)) ||
      (u + v == 0) || (u - v == 0))

private theorem isMaskQR_of_sq {p : ℕ} [NeZero p] {mask : ℕ}
    (hsq : ((List.range p).all fun r => isMaskQR mask ((r : ZMod p) ^ 2)) = true) (r : ZMod p) :
    isMaskQR mask (r ^ 2) = true := by
  have hmem : r.val ∈ List.range p := List.mem_range.mpr (ZMod.val_lt r)
  have hval := (List.all_eq_true.mp hsq) r.val hmem
  rwa [ZMod.natCast_zmod_val] at hval

private theorem prime_dvd_step_prod_of_mask {p : ℕ} [Fact (Nat.Prime p)]
    (mask : ℕ) (allowed : List (ZMod p))
    (hvalid : primeMaskValid p mask allowed = true)
    (C u v : ℤ) (h : AllPositiveSquares (lucasSquare C u v)) :
    (p : ℤ) ∣ u * v * (u + v) * (u - v) := by
  unfold primeMaskValid at hvalid
  rcases Bool.and_eq_true_iff.mp hvalid with ⟨hvalid123, hcross⟩
  rcases Bool.and_eq_true_iff.mp hvalid123 with ⟨hvalid12, hallow⟩
  rcases Bool.and_eq_true_iff.mp hvalid12 with ⟨hsq, hzero⟩
  have hmem := (allPositiveSquares_iff_entry (lucasSquare C u v)).mp h
  have entry_sq : ∀ i j : Fin 3, ∃ r : ZMod p,
      (((lucasSquare C u v).entry i j : ℤ) : ZMod p) = r ^ 2 := fun i j => by
    rcases (hmem i j).2 with ⟨r, hr⟩
    exact ⟨(r : ZMod p), by rw [hr]; push_cast; rfl⟩
  let c0 : ZMod p := (C : ZMod p)
  let u0 : ZMod p := (u : ZMod p)
  let v0 : ZMod p := (v : ZMod p)
  have h00 : ∃ r : ZMod p, c0 - u0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, u0] using entry_sq 0 0
  have h01 : ∃ r : ZMod p, c0 + u0 + v0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, u0, v0] using entry_sq 0 1
  have h02 : ∃ r : ZMod p, c0 - v0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, v0] using entry_sq 0 2
  have h10 : ∃ r : ZMod p, c0 + u0 - v0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, u0, v0] using entry_sq 1 0
  have h11 : ∃ r : ZMod p, c0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0] using entry_sq 1 1
  have h12 : ∃ r : ZMod p, c0 - u0 + v0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, u0, v0] using entry_sq 1 2
  have h20 : ∃ r : ZMod p, c0 + v0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, v0] using entry_sq 2 0
  have h21 : ∃ r : ZMod p, c0 - u0 - v0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, u0, v0] using entry_sq 2 1
  have h22 : ∃ r : ZMod p, c0 + u0 = r ^ 2 := by simpa [Square3x3.entry, lucasSquare, c0, u0] using entry_sq 2 2
  have hprod0 : u0 * v0 * (u0 + v0) * (u0 - v0) = 0 := by
    by_cases hc0 : c0 = 0
    · rcases h22 with ⟨rp, hrp⟩
      rcases h00 with ⟨rm, hrm⟩
      rw [hc0, zero_add] at hrp
      rw [hc0, zero_sub] at hrm
      have qp : isMaskQR mask u0 = true := hrp ▸ isMaskQR_of_sq hsq rp
      have qm : isMaskQR mask (-u0) = true := hrm ▸ isMaskQR_of_sq hsq rm
      have hz := (List.all_eq_true.mp hzero) u0.val (List.mem_range.mpr (ZMod.val_lt u0))
      rw [ZMod.natCast_zmod_val, qp, qm] at hz
      have hu_zero : u0 = 0 := beq_iff_eq.mp (by simpa using hz)
      rw [hu_zero]; ring
    · rcases h11 with ⟨rc, hrc⟩
      have hrc0 : rc ≠ 0 := fun h0 => hc0 (by rw [hrc, h0]; ring)
      let k : ZMod p := rc⁻¹
      have hk2 : k ^ 2 * c0 = 1 := by
        rw [hrc, ← mul_pow, inv_mul_cancel₀ hrc0, one_pow]
      have hk2_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hrc0)
      let u1 : ZMod p := k ^ 2 * u0
      let v1 : ZMod p := k ^ 2 * v0
      have mk_qr : ∀ {x : ZMod p}, (∃ r : ZMod p, x = r ^ 2) → isMaskQR mask (k ^ 2 * x) = true := by
        rintro x ⟨r, rfl⟩
        rw [← mul_pow]
        exact isMaskQR_of_sq hsq (k * r)
      have q00 : isMaskQR mask (1 - u1) = true := by
        have := mk_qr h00; rwa [mul_sub, hk2] at this
      have q22 : isMaskQR mask (1 + u1) = true := by
        have := mk_qr h22; rwa [mul_add, hk2] at this
      have q02 : isMaskQR mask (1 - v1) = true := by
        have := mk_qr h02; rwa [mul_sub, hk2] at this
      have q20 : isMaskQR mask (1 + v1) = true := by
        have := mk_qr h20; rwa [mul_add, hk2] at this
      have q01 : isMaskQR mask (1 + u1 + v1) = true := by
        have := mk_qr h01; rwa [mul_add, mul_add, hk2] at this
      have q10 : isMaskQR mask (1 + u1 - v1) = true := by
        have := mk_qr h10; rwa [mul_sub, mul_add, hk2] at this
      have q12 : isMaskQR mask (1 - u1 + v1) = true := by
        have := mk_qr h12; rwa [mul_add, mul_sub, hk2] at this
      have q21 : isMaskQR mask (1 - u1 - v1) = true := by
        have := mk_qr h21; rwa [mul_sub, mul_sub, hk2] at this
      have step_mem : ∀ w : ZMod p, isMaskQR mask (1 - w) = true →
          isMaskQR mask (1 + w) = true → w = 0 ∨ w ∈ allowed := fun w qw1 qw2 => by
        have hw := (List.all_eq_true.mp hallow) w.val (List.mem_range.mpr (ZMod.val_lt w))
        rw [ZMod.natCast_zmod_val, qw1, qw2] at hw
        have hw' : ((w == 0) || allowed.any (· == w)) = true := by simpa using hw
        rcases Bool.or_eq_true_iff.mp hw' with hw0 | hwa
        · exact Or.inl (beq_iff_eq.mp hw0)
        · rcases List.any_eq_true.mp hwa with ⟨a, ha_mem, ha_eq⟩
          exact Or.inr ((beq_iff_eq.mp ha_eq) ▸ ha_mem)
      rcases step_mem u1 q00 q22 with hu1 | hu1
      · have hu0_z : u0 = 0 := (mul_eq_zero.mp hu1).resolve_left hk2_ne
        rw [hu0_z]; ring
      · rcases step_mem v1 q02 q20 with hv1 | hv1
        · have hv0_z : v0 = 0 := (mul_eq_zero.mp hv1).resolve_left hk2_ne
          rw [hv0_z]; ring
        · have hcr1 := (List.all_eq_true.mp hcross) u1 hu1
          have hcr2 := (List.all_eq_true.mp hcr1) v1 hv1
          rw [q01, q10, q12, q21] at hcr2
          have hcr3 : ((u1 + v1 == 0) || (u1 - v1 == 0)) = true := by simpa using hcr2
          rcases Bool.or_eq_true_iff.mp hcr3 with hadd_b | hsub_b
          · have hadd1 : u1 + v1 = 0 := beq_iff_eq.mp hadd_b
            have hadd0 : u0 + v0 = 0 :=
              (mul_eq_zero.mp (by linear_combination hadd1 : k ^ 2 * (u0 + v0) = 0)).resolve_left hk2_ne
            rw [hadd0]; ring
          · have hsub1 : u1 - v1 = 0 := beq_iff_eq.mp hsub_b
            have hsub0 : u0 - v0 = 0 :=
              (mul_eq_zero.mp (by linear_combination hsub1 : k ^ 2 * (u0 - v0) = 0)).resolve_left hk2_ne
            rw [hsub0]; ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u * v * (u + v) * (u - v)) p).mp
    (by simpa [u0, v0] using hprod0)

private theorem mask43_valid :
    primeMaskValid 43 3678700564051
      ([3, 8, 9, 13, 20, 23, 30, 34, 35, 40] : List (ZMod 43)) = true := by decide

private theorem prime_47 : Nat.Prime 47 := by decide

private theorem mask47_valid :
    primeMaskValid 47 4626135339999
      ([1, 6, 11, 16, 20, 23, 24, 27, 31, 36, 41, 46] : List (ZMod 47)) = true := by decide

private theorem mask67_valid :
    primeMaskValid 67 61808106872519771731
      ([3, 8, 9, 13, 14, 21, 28, 32, 35, 39, 46, 53, 54, 58, 59, 64] : List (ZMod 67)) = true := by
  decide

/-- `43` divides `u * v * (u + v) * (u - v)` for every Lucas square of positive squares. -/
theorem forty_three_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (43 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  haveI : Fact (Nat.Prime 43) := ⟨MagicSquared.Modular.Mod43And59.prime_forty_three.1⟩
  exact prime_dvd_step_prod_of_mask 3678700564051
    ([3, 8, 9, 13, 20, 23, 30, 34, 35, 40] : List (ZMod 43)) mask43_valid C u v h

/-- `47` divides `u * v * (u + v) * (u - v)` for every Lucas square of positive squares. -/
theorem forty_seven_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (47 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  haveI : Fact (Nat.Prime 47) := ⟨prime_47⟩
  exact prime_dvd_step_prod_of_mask 4626135339999
    ([1, 6, 11, 16, 20, 23, 24, 27, 31, 36, 41, 46] : List (ZMod 47)) mask47_valid C u v h

/-- `67` divides `u * v * (u + v) * (u - v)` for every Lucas square of positive squares. -/
theorem sixty_seven_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (67 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  haveI : Fact (Nat.Prime 67) := ⟨MagicSquared.Modular.Mod43And59.prime_sixty_seven.1⟩
  exact prime_dvd_step_prod_of_mask 61808106872519771731
    ([3, 8, 9, 13, 14, 21, 28, 32, 35, 39, 46, 53, 54, 58, 59, 64] : List (ZMod 67))
    mask67_valid C u v h

/-! ## Short Lifts for `17`, `19`, and `23` -/

/-- `17` divides `u * v * (u + v) * (u - v)` for every Lucas square of positive squares. -/
theorem seventeen_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (17 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have h17 := MagicSquared.Modular.Mod17.lucas_mod17_dvd_prod_steps C u v h
  rwa [show u * v * (u - v) * (u + v) = u * v * (u + v) * (u - v) by ring] at h17

/-- `19` divides `u * v` for every Lucas square of positive squares. -/
theorem nineteen_dvd_uv_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (19 : ℤ) ∣ u * v := by
  rcases MagicSquared.Modular.Mod19.mod19_lucas_dvd_u_or_v C u v h with hu | hv
  · exact dvd_mul_of_dvd_left hu v
  · exact dvd_mul_of_dvd_right hv u

/-- `19` divides `u * v * (u + v) * (u - v)` for every Lucas square of positive squares. -/
theorem nineteen_dvd_step_prod_of_allPositiveSquares (C u v : ℤ)
    (h : AllPositiveSquares (lucasSquare C u v)) :
    (19 : ℤ) ∣ u * v * (u + v) * (u - v) :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (nineteen_dvd_uv_of_allPositiveSquares C u v h) _) _

/-- `23` divides `u * v * (u + v) * (u - v)` for every magic square of squares in Lucas form. -/
theorem twenty_three_dvd_step_prod_of_magic (C u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare C u v)) :
    (23 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  rcases MagicSquared.Modular.Mod23.magicSquare_mod23_step_dvd C u v h with hu | hv | hadd | hsub
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu v) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv u) (u + v)) (u - v)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hadd (u * v)) (u - v)
  · exact dvd_mul_of_dvd_right hsub (u * v * (u + v))

/-! ## Bezout Combination of All Prime-Power Divisors -/

/-- Combining all 8 coprime prime-power components yields `59,430,571,200 ∣ n`. -/
theorem dvd_masterUVDivisor_of_components {n : ℤ}
    (h64 : (64 : ℤ) ∣ n) (h9 : (9 : ℤ) ∣ n) (h25 : (25 : ℤ) ∣ n) (h49 : (49 : ℤ) ∣ n)
    (h143 : (143 : ℤ) ∣ n) (h19 : (19 : ℤ) ∣ n) (h31 : (31 : ℤ) ∣ n) :
    masterUVDivisor ∣ n := by
  have d1 : (576 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 1) (y := -7) (by rfl) h64 h9
  have d2 : (14400 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 1) (y := -23) (by rfl) d1 h25
  have d3 : (705600 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 8) (y := -2351) (by rfl) d2 h49
  have h11 : (11 : ℤ) ∣ n := dvd_trans ⟨13, rfl⟩ h143
  have h13 : (13 : ℤ) ∣ n := dvd_trans ⟨11, rfl⟩ h143
  have d4a : (7761600 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := -2) (y := 128291) (by rfl) d3 h11
  have d4 : (100900800 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := -6) (y := 3582277) (by rfl) d4a h13
  have d5 : (1917115200 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := -7) (y := 37173979) (by rfl) d4 h19
  have d6 : (59430571200 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 5) (y := -309212129) (by rfl) d5 h31
  exact d6

/-- Combining all 13 coprime prime-power components yields `10,874,305,049,245,244,006,400 ∣ n`. -/
theorem dvd_masterStepProdDivisor_of_components {n : ℤ}
    (h8192 : (8192 : ℤ) ∣ n) (h243 : (243 : ℤ) ∣ n) (h25 : (25 : ℤ) ∣ n)
    (h49 : (49 : ℤ) ∣ n) (h143 : (143 : ℤ) ∣ n) (h17 : (17 : ℤ) ∣ n)
    (h19 : (19 : ℤ) ∣ n) (h23 : (23 : ℤ) ∣ n) (h31 : (31 : ℤ) ∣ n)
    (h43 : (43 : ℤ) ∣ n) (h47 : (47 : ℤ) ∣ n) (h67 : (67 : ℤ) ∣ n) :
    masterStepProdDivisor ∣ n := by
  have d1 : (1990656 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 59) (y := -1989) (by rfl) h8192 h243
  have d2 : (49766400 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := -4) (y := 318505) (by rfl) d1 h25
  have d3 : (2438553600 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := -11) (y := 11172049) (by rfl) d2 h49
  have h11 : (11 : ℤ) ∣ n := dvd_trans ⟨13, rfl⟩ h143
  have h13 : (13 : ℤ) ∣ n := dvd_trans ⟨11, rfl⟩ h143
  have d4a : (26824089600 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := -1) (y := 221686691) (by rfl) d3 h11
  have d4 : (348713164800 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 3) (y := -6190174523) (by rfl) d4a h13
  have d5 : (5928123801600 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 8) (y := -164100312847) (by rfl) d4 h17
  have d6 : (112634352230400 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 3) (y := -936019547621) (by rfl) d5 h19
  have d7 : (2590590101299200 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := -6) (y := 29382874494887) (by rfl) d6 h23
  have d8 : (80308293140275200 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 6) (y := -501404535735329) (by rfl) d7 h31
  have d9 : (3453256605031833600 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 2) (y := -3735269448384893) (by rfl) d8 h43
  have d10 : (162303060436496179200 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 21) (y := -1542944440546138417) (by rfl) d9 h47
  have d11 : (10874305049245244006400 : ℤ) ∣ n := by
    simpa using mul_dvd_of_bezout (x := 14) (y := -33914072330014126997) (by rfl) d10 h67
  exact d11

/-! ## Main Master Divisibility Theorems -/

/-- Complete inventory of individual prime-power divisors of `u * v * (u + v) * (u - v)` on
every primitive `3 × 3` magic square of squares `R.toSquare = lucasSquare C u v`. -/
theorem primitive_step_prod_prime_power_divisors (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    let P := u * v * (u + v) * (u - v)
    (8192 : ℤ) ∣ P ∧ (243 : ℤ) ∣ P ∧ (25 : ℤ) ∣ P ∧ (49 : ℤ) ∣ P ∧
    (11 : ℤ) ∣ P ∧ (13 : ℤ) ∣ P ∧ (17 : ℤ) ∣ P ∧ (19 : ℤ) ∣ P ∧
    (23 : ℤ) ∣ P ∧ (31 : ℤ) ∣ P ∧ (43 : ℤ) ∣ P ∧ (47 : ℤ) ∣ P ∧ (67 : ℤ) ∣ P := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hall : AllPositiveSquares (lucasSquare C u v) := hmagL.2.2
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := allSquaresInt_of_allPositiveSquares hall
  have h143 := (MagicSquared.Modular.ElevenThirteenAdic.lucas_143_dvd_uv_and_step_prod hmagL).2
  exact ⟨TwoAdicValuations.eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas
      R hprim hmag C u v hluc.symm,
    (MagicSquared.Modular.ThreeAdicValuations.two_hundred_forty_three_dvd_step_prod
      R C u v hpos hprim hmag hluc).2,
    MagicSquared.Modular.Mod25.lucas_twentyfive_dvd_four_steps_prod hsq,
    forty_nine_dvd_step_prod_of_allPositiveSquares C u v hall,
    dvd_trans ⟨13, rfl⟩ h143,
    dvd_trans ⟨11, rfl⟩ h143,
    seventeen_dvd_step_prod_of_allPositiveSquares C u v hall,
    nineteen_dvd_step_prod_of_allPositiveSquares C u v hall,
    twenty_three_dvd_step_prod_of_magic C u v hmagL,
    MagicSquared.Modular.Mod31And47.thirty_one_dvd_step_prod_of_allPositiveSquares C u v hall,
    forty_three_dvd_step_prod_of_allPositiveSquares C u v hall,
    forty_seven_dvd_step_prod_of_allPositiveSquares C u v hall,
    sixty_seven_dvd_step_prod_of_allPositiveSquares C u v hall⟩

/-- **Master Diagonal-Step Product Divisor (`59,430,571,200 ∣ u * v`)**:
In every primitive `3 × 3` magic square of distinct positive squares `R.toSquare = lucasSquare C u v`,
the diagonal step product `u * v` is divisible by
`2 ^ 6 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 19 * 31 = 59,430,571,200`. -/
theorem master_uv_divisor (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (59430571200 : ℤ) ∣ u * v := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hall : AllPositiveSquares (lucasSquare C u v) := hmagL.2.2
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := allSquaresInt_of_allPositiveSquares hall
  obtain ⟨⟨ku, hku⟩, ⟨kv, hkv⟩, _, _⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  have h64 : (64 : ℤ) ∣ u * v := ⟨9 * ku * kv, by rw [hku, hkv]; ring⟩
  have h9 : (9 : ℤ) ∣ u * v := ⟨64 * ku * kv, by rw [hku, hkv]; ring⟩
  exact dvd_masterUVDivisor_of_components h64 h9
    (MagicSquared.Modular.Mod25.lucas_twentyfive_dvd_uv hsq)
    (forty_nine_dvd_uv_of_allPositiveSquares C u v hall)
    (MagicSquared.Modular.ElevenThirteenAdic.lucas_143_dvd_uv_and_step_prod hmagL).1
    (nineteen_dvd_uv_of_allPositiveSquares C u v hall)
    (MagicSquared.Modular.Mod31And47.thirty_one_dvd_mul_uv_of_allPositiveSquares C u v hall)

/-- **Master Four-Step Product Divisor (`10,874,305,049,245,244,006,400 ∣ u * v * (u + v) * (u - v)`)**:
In every primitive `3 × 3` magic square of distinct positive squares `R`
(`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`) written in Lucas form
`R.toSquare = lucasSquare C u v`, the product of the four step sizes is divisible by
`2 ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67`
`= 10,874,305,049,245,244,006,400`. -/
theorem master_step_prod_divisor (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  have hall : AllPositiveSquares (lucasSquare C u v) := hmagL.2.2
  have hsq : ∀ x ∈ (lucasSquare C u v).toList, IsSquareInt x := allSquaresInt_of_allPositiveSquares hall
  exact dvd_masterStepProdDivisor_of_components
    (TwoAdicValuations.eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas
      R hprim hmag C u v hluc.symm)
    (MagicSquared.Modular.ThreeAdicValuations.two_hundred_forty_three_dvd_step_prod
      R C u v hpos hprim hmag hluc).2
    (MagicSquared.Modular.Mod25.lucas_twentyfive_dvd_four_steps_prod hsq)
    (forty_nine_dvd_step_prod_of_allPositiveSquares C u v hall)
    (MagicSquared.Modular.ElevenThirteenAdic.lucas_143_dvd_uv_and_step_prod hmagL).2
    (seventeen_dvd_step_prod_of_allPositiveSquares C u v hall)
    (nineteen_dvd_step_prod_of_allPositiveSquares C u v hall)
    (twenty_three_dvd_step_prod_of_magic C u v hmagL)
    (MagicSquared.Modular.Mod31And47.thirty_one_dvd_step_prod_of_allPositiveSquares C u v hall)
    (forty_three_dvd_step_prod_of_allPositiveSquares C u v hall)
    (forty_seven_dvd_step_prod_of_allPositiveSquares C u v hall)
    (sixty_seven_dvd_step_prod_of_allPositiveSquares C u v hall)

/-- `ℕ`-divisibility corollary on `natAbs` for primitive magic squares of squares. -/
theorem master_step_prod_divisor_natAbs (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    10874305049245244006400 ∣ (u * v * (u + v) * (u - v)).natAbs := by
  rcases master_step_prod_divisor R C u v hpos hprim hmag hluc with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  rw [hk, Int.natAbs_mul]
  rfl

/-- Unconditional extension of `master_uv_divisor` to arbitrary (not necessarily primitive)
`3 × 3` magic squares of squares via homogeneous `g ^ 4` scaling. -/
theorem master_uv_divisor_of_magic (S : Square3x3) (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares S)
    (hluc : S = lucasSquare C u v) :
    (59430571200 : ℤ) ∣ u * v := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagR, _, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S hmag
  rcases hmagR.1 with ⟨M', hM'⟩
  have hRluc : R.toSquare =
      lucasSquare R.toSquare.a11 (R.toSquare.a22 - R.toSquare.a11)
        (R.toSquare.a20 - R.toSquare.a11) :=
    ((isMagic_iff_lucas R.toSquare M').mp hM').2
  set u' := R.toSquare.a22 - R.toSquare.a11
  set v' := R.toSquare.a20 - R.toSquare.a11
  rcases master_uv_divisor R R.toSquare.a11 u' v' hpos hprim hmagR hRluc with ⟨k, hk⟩
  have hseq : lucasSquare C u v = R.toSquare.scale ((g : ℤ) ^ 2) := hluc.symm.trans hscale
  have e11 : C = (g : ℤ) ^ 2 * R.toSquare.a11 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a11 hseq
  have e22 : C + u = (g : ℤ) ^ 2 * R.toSquare.a22 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a22 hseq
  have e20 : C + v = (g : ℤ) ^ 2 * R.toSquare.a20 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a20 hseq
  have hu_eq : u = (g : ℤ) ^ 2 * u' := by
    dsimp [u']; linear_combination e22 - e11
  have hv_eq : v = (g : ℤ) ^ 2 * v' := by
    dsimp [v']; linear_combination e20 - e11
  refine ⟨(g : ℤ) ^ 4 * k, ?_⟩
  calc
    u * v = ((g : ℤ) ^ 2 * u') * ((g : ℤ) ^ 2 * v') := by rw [hu_eq, hv_eq]
    _ = (g : ℤ) ^ 4 * (u' * v') := by ring
    _ = (g : ℤ) ^ 4 * (59430571200 * k) := by rw [hk]
    _ = 59430571200 * ((g : ℤ) ^ 4 * k) := by ring

/-- Unconditional extension of `master_step_prod_divisor` to EVERY `3 × 3` magic square of
distinct positive squares `S = lucasSquare C u v` via homogeneous `g ^ 8` scaling. -/
theorem master_step_prod_divisor_of_magic (S : Square3x3) (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares S)
    (hluc : S = lucasSquare C u v) :
    (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v) := by
  obtain ⟨_, R, g, _, _, hpos, hprim, hmagR, _, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S hmag
  rcases hmagR.1 with ⟨M', hM'⟩
  have hRluc : R.toSquare =
      lucasSquare R.toSquare.a11 (R.toSquare.a22 - R.toSquare.a11)
        (R.toSquare.a20 - R.toSquare.a11) :=
    ((isMagic_iff_lucas R.toSquare M').mp hM').2
  set u' := R.toSquare.a22 - R.toSquare.a11
  set v' := R.toSquare.a20 - R.toSquare.a11
  rcases master_step_prod_divisor R R.toSquare.a11 u' v' hpos hprim hmagR hRluc with ⟨k, hk⟩
  have hseq : lucasSquare C u v = R.toSquare.scale ((g : ℤ) ^ 2) := hluc.symm.trans hscale
  have e11 : C = (g : ℤ) ^ 2 * R.toSquare.a11 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a11 hseq
  have e22 : C + u = (g : ℤ) ^ 2 * R.toSquare.a22 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a22 hseq
  have e20 : C + v = (g : ℤ) ^ 2 * R.toSquare.a20 := by
    simpa [lucasSquare, Square3x3.scale] using congrArg Square3x3.a20 hseq
  have hu_eq : u = (g : ℤ) ^ 2 * u' := by
    dsimp [u']; linear_combination e22 - e11
  have hv_eq : v = (g : ℤ) ^ 2 * v' := by
    dsimp [v']; linear_combination e20 - e11
  refine ⟨(g : ℤ) ^ 8 * k, ?_⟩
  calc
    u * v * (u + v) * (u - v)
      = ((g : ℤ) ^ 2 * u') * ((g : ℤ) ^ 2 * v') *
          ((g : ℤ) ^ 2 * u' + (g : ℤ) ^ 2 * v') *
          ((g : ℤ) ^ 2 * u' - (g : ℤ) ^ 2 * v') := by rw [hu_eq, hv_eq]
    _ = (g : ℤ) ^ 8 * (u' * v' * (u' + v') * (u' - v')) := by ring
    _ = (g : ℤ) ^ 8 * (10874305049245244006400 * k) := by rw [hk]
    _ = 10874305049245244006400 * ((g : ℤ) ^ 8 * k) := by ring

/-- Coordinate-free master step-product divisibility directly on `Square3x3` entries. -/
theorem master_step_prod_divisor_entries (S : Square3x3) (hmag : IsMagicSquareOfSquares S) :
    (10874305049245244006400 : ℤ) ∣
      (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) := by
  rcases hmag.1 with ⟨M, hM⟩
  have hluc := ((isMagic_iff_lucas S M).mp hM).2
  have ha01 := congrArg Square3x3.a01 hluc
  have ha10 := congrArg Square3x3.a10 hluc
  dsimp [lucasSquare] at ha01 ha10
  have e01 : (S.a22 - S.a11) + (S.a20 - S.a11) = S.a01 - S.a11 := by linear_combination -ha01
  have e10 : (S.a22 - S.a11) - (S.a20 - S.a11) = S.a10 - S.a11 := by linear_combination -ha10
  rw [← e01, ← e10]
  exact master_step_prod_divisor_of_magic S S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hmag hluc

end MagicSquared.Modular.MasterStepDivisor
