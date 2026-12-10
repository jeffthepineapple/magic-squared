import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Complete Characterization of 3-Term Arithmetic Progressions of Positive Squares

This file proves the complete characterization of 3-term arithmetic progressions of positive
squares `x^2 + z^2 = 2 * y^2` with `0 < x < y < z` in both `ℕ` and `ℤ`:
* `x` and `z` have the same parity (`x % 2 = z % 2`, `2 ∣ z - x`, `2 ∣ z + x`),
* `p = (z - x) / 2` and `q = (z + x) / 2` satisfy `0 < p < q` and `p^2 + q^2 = y^2`,
* the common step of the progression is `y^2 - x^2 = z^2 - y^2 = 2 * p * q`,
* `Nat.Coprime x z ↔ Nat.Coprime p q ∧ (p + q) % 2 = 1` (and since `p^2 + q^2 = y^2` rules out
  two odd coprime legs, `Nat.Coprime x z ↔ Nat.Coprime p q`),
* bidirectional `iff` equivalences in `ℕ` and `ℤ` between `0 < x < y < z ∧ x^2 + z^2 = 2 * y^2`
  and Pythagorean leg pairs `0 < p < q` with `p^2 + q^2 = y^2`,
* the polynomial parametrization
  `(m^2 - n^2 - 2*m*n)^2 + (m^2 - n^2 + 2*m*n)^2 = 2 * (m^2 + n^2)^2` with step
  `4 * m * n * (m^2 - n^2)`, and the complete classification of primitive 3-APs of positive
  squares in `ℤ` and `ℕ` via `PythagoreanTriple`.
-/

namespace MagicSquared.Core.ThreeAPSquares

/-! ## Polynomial Parametrization Identities -/

/-- Algebraic 3-AP identity: `(m^2 - n^2 - 2mn)^2 + (m^2 - n^2 + 2mn)^2 = 2 (m^2 + n^2)^2`. -/
theorem three_ap_squares_poly_param (m n : ℤ) :
    (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 + (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 =
      2 * (m ^ 2 + n ^ 2) ^ 2 := by ring

/-- Lower step of the polynomial 3-AP of squares equals `4 m n (m^2 - n^2)`. -/
theorem three_ap_squares_poly_step_low (m n : ℤ) :
    (m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 = 4 * m * n * (m ^ 2 - n ^ 2) := by ring

/-- Upper step of the polynomial 3-AP of squares equals `4 m n (m^2 - n^2)`. -/
theorem three_ap_squares_poly_step_high (m n : ℤ) :
    (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 = 4 * m * n * (m ^ 2 - n ^ 2) := by ring

/-- Combined polynomial parametrization of 3-APs of squares and both equal steps over `ℤ`. -/
theorem three_ap_squares_poly_param_and_step (m n : ℤ) :
    (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 + (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 =
      2 * (m ^ 2 + n ^ 2) ^ 2 ∧
    (m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 = 4 * m * n * (m ^ 2 - n ^ 2) ∧
    (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 = 4 * m * n * (m ^ 2 - n ^ 2) :=
  ⟨by ring, by ring, by ring⟩

/-- Natural-number polynomial parametrization when `0 < n` and `2 m n < m^2 - n^2`. -/
theorem three_ap_squares_poly_param_nat (m n : ℕ) (hn : 0 < n)
    (hmn : 2 * m * n < m ^ 2 - n ^ 2) :
    0 < m ^ 2 - n ^ 2 - 2 * m * n ∧
    m ^ 2 - n ^ 2 - 2 * m * n < m ^ 2 + n ^ 2 ∧
    m ^ 2 + n ^ 2 < m ^ 2 - n ^ 2 + 2 * m * n ∧
    (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 + (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 =
      2 * (m ^ 2 + n ^ 2) ^ 2 ∧
    (m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 = 4 * m * n * (m ^ 2 - n ^ 2) ∧
    (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 = 4 * m * n * (m ^ 2 - n ^ 2) := by
  have hlt_nm : n < m := by
    by_contra hle; push_neg at hle; have := Nat.pow_le_pow_left hle 2; omega
  have hsq_lt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hlt_nm two_ne_zero
  have hm_pos : 0 < m := lt_trans hn hlt_nm
  have hdiff_gt : 2 * n ^ 2 < 2 * m * n := by nlinarith
  have hc_diff : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
    rw [Nat.cast_sub hsq_lt.le]; push_cast; rfl
  have hc_low : ((m ^ 2 - n ^ 2 - 2 * m * n : ℕ) : ℤ) =
      (m : ℤ) ^ 2 - (n : ℤ) ^ 2 - 2 * (m : ℤ) * (n : ℤ) := by
    rw [Nat.cast_sub hmn.le, hc_diff]; push_cast; rfl
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have h3 : (((m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 + (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 : ℕ) : ℤ) =
        ((2 * (m ^ 2 + n ^ 2) ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hc_low, hc_diff]; ring
    exact_mod_cast h3
  · have hsub : (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 ≤ (m ^ 2 + n ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 : (((m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 - n ^ 2 - 2 * m * n) ^ 2 : ℕ) : ℤ) =
        ((4 * m * n * (m ^ 2 - n ^ 2) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsub]; push_cast; rw [hc_low, hc_diff]; ring
    exact_mod_cast h3
  · have hsub : (m ^ 2 + n ^ 2) ^ 2 ≤ (m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 : (((m ^ 2 - n ^ 2 + 2 * m * n) ^ 2 - (m ^ 2 + n ^ 2) ^ 2 : ℕ) : ℤ) =
        ((4 * m * n * (m ^ 2 - n ^ 2) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsub]; push_cast; rw [hc_diff]; ring
    exact_mod_cast h3

/-! ## Parity, Monotonicity, and Coprimality Helpers -/

/-- If `x^2 + z^2 = 2 y^2` in `ℕ`, then `x` and `z` have the same parity. -/
theorem three_ap_same_parity_nat {x y z : ℕ} (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    x % 2 = z % 2 := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd z with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · omega
  · exfalso
    have : (a + a) ^ 2 + (2 * b + 1) ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2 + 2 * b) + 1 := by ring
    omega
  · exfalso
    have : (2 * a + 1) ^ 2 + (b + b) ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2) + 1 := by ring
    omega
  · omega

/-- In `ℕ`, `0 < x < z` and `x^2 + z^2 = 2 y^2` (`0 < y`) automatically force `x < y < z`. -/
theorem three_ap_squares_strict_mono_nat {x y z : ℕ} (_hx : 0 < x) (_hy : 0 < y)
    (hxz : x < z) (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) : x < y ∧ y < z := by
  have hxz2 : x ^ 2 < z ^ 2 := Nat.pow_lt_pow_left hxz two_ne_zero
  refine ⟨?_, ?_⟩ <;> (by_contra hle; push_neg at hle; have := Nat.pow_le_pow_left hle 2; omega)

/-- For any `p ≤ q : ℕ`, `q - p` and `q + p` are coprime iff `p` and `q` are coprime and have
opposite parity. -/
theorem coprime_sub_add_iff_nat {p q : ℕ} (hpq : p ≤ q) :
    Nat.Coprime (q - p) (q + p) ↔ Nat.Coprime p q ∧ (p + q) % 2 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
  have hd : p + d - p = d := by omega
  have hsum : p + d + p = d + 2 * p := by omega
  rw [hd, hsum, Nat.coprime_self_add_right, Nat.coprime_mul_iff_right, Nat.coprime_two_right,
    Nat.odd_iff, Nat.coprime_self_add_right]
  exact ⟨fun ⟨hodd, hcop⟩ => ⟨hcop.symm, by omega⟩,
    fun ⟨hcop, hodd⟩ => ⟨by omega, hcop.symm⟩⟩

/-- Coprime legs of a Pythagorean triple `p^2 + q^2 = y^2` in `ℕ` always have opposite parity. -/
theorem pythagorean_coprime_legs_odd_sum_nat {p q y : ℕ}
    (hpy : p ^ 2 + q ^ 2 = y ^ 2) (hcop : Nat.Coprime p q) :
    (p + q) % 2 = 1 := by
  have hpt : PythagoreanTriple (p : ℤ) (q : ℤ) (y : ℤ) := by
    unfold PythagoreanTriple
    have : ((p ^ 2 + q ^ 2 : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := congrArg Nat.cast hpy
    push_cast at this; linarith
  rcases hpt.even_odd_of_coprime hcop with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩ <;> omega

/-! ## Complete Characterization in `ℕ` -/

/-- Coprimality equivalence for a 3-AP of positive squares `x^2 + z^2 = 2 y^2` in `ℕ`. -/
theorem three_ap_coprime_iff_nat {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    Nat.Coprime x z ↔
      Nat.Coprime ((z - x) / 2) ((z + x) / 2) ∧ ((z - x) / 2 + (z + x) / 2) % 2 = 1 := by
  obtain ⟨_hd1, _hd2, _hp, hpq, _hpy, _hz, _hx'⟩ :=
    pythagorean_legs_of_three_ap_squares x y z hx (lt_trans hxy hyz) (lt_trans hx hxy) h
  have hqp : (z + x) / 2 - (z - x) / 2 = x := by omega
  have hsum : (z + x) / 2 + (z - x) / 2 = z := by omega
  have hcop := coprime_sub_add_iff_nat hpq.le
  rwa [hqp, hsum] at hcop

/-- Since `p^2 + q^2 = y^2` rules out two odd coprime legs, `Nat.Coprime x z` is equivalent
simply to `Nat.Coprime ((z - x) / 2) ((z + x) / 2)`. -/
theorem three_ap_coprime_iff_legs_coprime_nat {x y z : ℕ} (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    Nat.Coprime x z ↔ Nat.Coprime ((z - x) / 2) ((z + x) / 2) := by
  rw [three_ap_coprime_iff_nat hx hxy hyz h]
  obtain ⟨_, _, _, _, hpy, _, _⟩ :=
    pythagorean_legs_of_three_ap_squares x y z hx (lt_trans hxy hyz) (lt_trans hx hxy) h
  exact ⟨And.left, fun hc => ⟨hc, pythagorean_coprime_legs_odd_sum_nat hpy hc⟩⟩

/-- **Complete characterization of 3-APs of positive squares in `ℕ`.**
For `0 < x < y < z` with `x^2 + z^2 = 2 y^2`, `x` and `z` have the same parity, and
`p = (z - x) / 2`, `q = (z + x) / 2` satisfy `0 < p < q`, `p^2 + q^2 = y^2`,
`y^2 - x^2 = 2 p q`, `z^2 - y^2 = 2 p q`, and
`Nat.Coprime x z ↔ Nat.Coprime p q ∧ (p + q) % 2 = 1`. -/
theorem three_ap_squares_nat_characterization (x y z : ℕ) (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    x % 2 = z % 2 ∧
    2 ∣ (z - x) ∧ 2 ∣ (z + x) ∧
    0 < (z - x) / 2 ∧ (z - x) / 2 < (z + x) / 2 ∧
    ((z - x) / 2) ^ 2 + ((z + x) / 2) ^ 2 = y ^ 2 ∧
    y ^ 2 - x ^ 2 = 2 * ((z - x) / 2) * ((z + x) / 2) ∧
    z ^ 2 - y ^ 2 = 2 * ((z - x) / 2) * ((z + x) / 2) ∧
    (Nat.Coprime x z ↔
      Nat.Coprime ((z - x) / 2) ((z + x) / 2) ∧ ((z - x) / 2 + (z + x) / 2) % 2 = 1) := by
  obtain ⟨hd1, hd2, hp, hpq, hpy, hz2, hx2⟩ :=
    pythagorean_legs_of_three_ap_squares x y z hx (lt_trans hxy hyz) (lt_trans hx hxy) h
  exact ⟨three_ap_same_parity_nat h, hd1, hd2, hp, hpq, hpy, hx2, hz2,
    three_ap_coprime_iff_nat hx hxy hyz h⟩

/-- **Bidirectional equivalence in `ℕ`:** `(x^2, y^2, z^2)` is a strictly increasing 3-AP of
positive squares iff `(x, z) = (q - p, q + p)` for a Pythagorean pair `0 < p < q` with
`p^2 + q^2 = y^2`. -/
theorem three_ap_squares_nat_iff (x y z : ℕ) :
    (0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2) ↔
      0 < y ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = y ^ 2 ∧
        x = q - p ∧ z = q + p ∧ y ^ 2 - x ^ 2 = 2 * p * q ∧ z ^ 2 - y ^ 2 = 2 * p * q := by
  constructor
  · rintro ⟨hx, hxy, hyz, h⟩
    obtain ⟨_, _, _, hp, hpq, hpy, hlow, hhigh, _⟩ :=
      three_ap_squares_nat_characterization x y z hx hxy hyz h
    exact ⟨lt_trans hx hxy, (z - x) / 2, (z + x) / 2, hp, hpq, hpy, by omega, by omega,
      hlow, hhigh⟩
  · rintro ⟨hy, p, q, hp, hpq, hpy, rfl, rfl, _, _⟩
    obtain ⟨hx, hxz, hap, _, _⟩ := three_ap_squares_of_pythagorean_legs p q y hp hpq hpy
    obtain ⟨hxy, hyz⟩ := three_ap_squares_strict_mono_nat hx hy hxz hap
    exact ⟨hx, hxy, hyz, hap⟩

/-- **Half-sum / half-difference `iff` in `ℕ`.** -/
theorem three_ap_squares_nat_half_iff (x y z : ℕ) :
    (0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2) ↔
      0 < x ∧ 0 < y ∧ x < z ∧ x % 2 = z % 2 ∧
        ((z - x) / 2) ^ 2 + ((z + x) / 2) ^ 2 = y ^ 2 := by
  constructor
  · rintro ⟨hx, hxy, hyz, h⟩
    obtain ⟨hpar, _, _, _, _, hpy, _, _, _⟩ :=
      three_ap_squares_nat_characterization x y z hx hxy hyz h
    exact ⟨hx, lt_trans hx hxy, lt_trans hxy hyz, hpar, hpy⟩
  · rintro ⟨hx, hy, hxz, hpar, hpy⟩
    obtain ⟨_, _, hap, _, _⟩ :=
      three_ap_squares_of_pythagorean_legs ((z - x) / 2) ((z + x) / 2) y
        (by omega) (by omega) hpy
    have hqp : (z + x) / 2 - (z - x) / 2 = x := by omega
    have hsum : (z + x) / 2 + (z - x) / 2 = z := by omega
    rw [hqp, hsum] at hap
    obtain ⟨hxy, hyz⟩ := three_ap_squares_strict_mono_nat hx hy hxz hap
    exact ⟨hx, hxy, hyz, hap⟩

/-! ## Complete Characterization in `ℤ` -/

/-- If `x^2 + z^2 = 2 y^2` in `ℤ`, then `x` and `z` have the same parity. -/
theorem three_ap_same_parity_int {x y z : ℤ} (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    x % 2 = z % 2 := by
  rcases Int.emod_two_eq_zero_or_one x with hx2 | hx2 <;>
    rcases Int.emod_two_eq_zero_or_one z with hz2 | hz2
  · omega
  · exfalso
    obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, z = 2 * b + 1 := ⟨z / 2, by omega⟩
    have : (2 * a) ^ 2 + (2 * b + 1) ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2 + 2 * b) + 1 := by ring
    omega
  · exfalso
    obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, z = 2 * b := ⟨z / 2, by omega⟩
    have : (2 * a + 1) ^ 2 + (2 * b) ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2) + 1 := by ring
    omega
  · omega

/-- In `ℤ`, `0 < x < z` and `x^2 + z^2 = 2 y^2` (`0 < y`) automatically force `x < y < z`. -/
theorem three_ap_squares_strict_mono_int {x y z : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hxz : x < z) (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) : x < y ∧ y < z := by
  have hxz2 : x ^ 2 < z ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- **Complete characterization of 3-APs of positive squares in `ℤ`.** -/
theorem three_ap_squares_int_characterization (x y z : ℤ) (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (h : x ^ 2 + z ^ 2 = 2 * y ^ 2) :
    x % 2 = z % 2 ∧
    (2 : ℤ) ∣ (z - x) ∧ (2 : ℤ) ∣ (z + x) ∧
    0 < (z - x) / 2 ∧ (z - x) / 2 < (z + x) / 2 ∧
    ((z - x) / 2) ^ 2 + ((z + x) / 2) ^ 2 = y ^ 2 ∧
    y ^ 2 - x ^ 2 = 2 * ((z - x) / 2) * ((z + x) / 2) ∧
    z ^ 2 - y ^ 2 = 2 * ((z - x) / 2) * ((z + x) / 2) ∧
    (Int.gcd x z = 1 ↔
      Int.gcd ((z - x) / 2) ((z + x) / 2) = 1 ∧ ((z - x) / 2 + (z + x) / 2) % 2 = 1) := by
  obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hx.le
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le (lt_trans hx hxy).le
  obtain ⟨Z, rfl⟩ := Int.eq_ofNat_of_zero_le (lt_trans (lt_trans hx hxy) hyz).le
  have hX : 0 < X := by omega
  have hXY : X < Y := by omega
  have hYZ : Y < Z := by omega
  have hN : X ^ 2 + Z ^ 2 = 2 * Y ^ 2 := by
    have : ((X ^ 2 + Z ^ 2 : ℕ) : ℤ) = ((2 * Y ^ 2 : ℕ) : ℤ) := by push_cast; exact h
    exact_mod_cast this
  obtain ⟨_, hd1, hd2, hp, hpq, hpy, hlow, hhigh, hcop⟩ :=
    three_ap_squares_nat_characterization X Y Z hX hXY hYZ hN
  have ep : ((Z : ℤ) - (X : ℤ)) / 2 = (((Z - X) / 2 : ℕ) : ℤ) := by omega
  have eq' : ((Z : ℤ) + (X : ℤ)) / 2 = (((Z + X) / 2 : ℕ) : ℤ) := by omega
  rw [ep, eq']
  refine ⟨by omega, ?_, ?_, by omega, by omega, by exact_mod_cast hpy, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hd1; exact ⟨k, by omega⟩
  · obtain ⟨k, hk⟩ := hd2; exact ⟨k, by omega⟩
  · have hle : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
    have h1 := congrArg (Nat.cast : ℕ → ℤ) hlow
    rw [Nat.cast_sub hle] at h1; push_cast at h1 ⊢; exact h1
  · have hle : Y ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hYZ.le 2
    have h1 := congrArg (Nat.cast : ℕ → ℤ) hhigh
    rw [Nat.cast_sub hle] at h1; push_cast at h1 ⊢; exact h1
  · change Nat.Coprime X Z ↔
      Nat.Coprime ((Z - X) / 2) ((Z + X) / 2) ∧
        ((((Z - X) / 2 : ℕ) : ℤ) + (((Z + X) / 2 : ℕ) : ℤ)) % 2 = 1
    rw [hcop]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩

/-- **Bidirectional equivalence in `ℤ`.** -/
theorem three_ap_squares_int_iff (x y z : ℤ) :
    (0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2) ↔
      0 < y ∧ ∃ p q : ℤ, 0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = y ^ 2 ∧
        x = q - p ∧ z = q + p ∧ y ^ 2 - x ^ 2 = 2 * p * q ∧ z ^ 2 - y ^ 2 = 2 * p * q := by
  constructor
  · rintro ⟨hx, hxy, hyz, h⟩
    obtain ⟨_, _, _, hp, hpq, hpy, hlow, hhigh, _⟩ :=
      three_ap_squares_int_characterization x y z hx hxy hyz h
    exact ⟨lt_trans hx hxy, (z - x) / 2, (z + x) / 2, hp, hpq, hpy, by omega, by omega,
      hlow, hhigh⟩
  · rintro ⟨hy, p, q, hp, hpq, hpy, rfl, rfl, _, _⟩
    have hx : 0 < q - p := by linarith
    have hxz : q - p < q + p := by linarith
    have hap : (q - p) ^ 2 + (q + p) ^ 2 = 2 * y ^ 2 := by rw [← hpy]; ring
    obtain ⟨hxy, hyz⟩ := three_ap_squares_strict_mono_int hx hy hxz hap
    exact ⟨hx, hxy, hyz, hap⟩

/-- **Half-sum / half-difference `iff` in `ℤ`.** -/
theorem three_ap_squares_int_half_iff (x y z : ℤ) :
    (0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2) ↔
      0 < x ∧ 0 < y ∧ x < z ∧ x % 2 = z % 2 ∧
        ((z - x) / 2) ^ 2 + ((z + x) / 2) ^ 2 = y ^ 2 := by
  constructor
  · rintro ⟨hx, hxy, hyz, h⟩
    obtain ⟨hpar, _, _, _, _, hpy, _, _, _⟩ :=
      three_ap_squares_int_characterization x y z hx hxy hyz h
    exact ⟨hx, lt_trans hx hxy, lt_trans hxy hyz, hpar, hpy⟩
  · rintro ⟨hx, hy, hxz, hpar, hpy⟩
    have hqp : (z + x) / 2 - (z - x) / 2 = x := by omega
    have hsum : (z + x) / 2 + (z - x) / 2 = z := by omega
    have hap : x ^ 2 + z ^ 2 = 2 * y ^ 2 := by
      calc x ^ 2 + z ^ 2
        _ = ((z + x) / 2 - (z - x) / 2) ^ 2 + ((z + x) / 2 + (z - x) / 2) ^ 2 := by
            rw [hqp, hsum]
        _ = 2 * (((z - x) / 2) ^ 2 + ((z + x) / 2) ^ 2) := by ring
        _ = 2 * y ^ 2 := by rw [hpy]
    obtain ⟨hxy, hyz⟩ := three_ap_squares_strict_mono_int hx hy hxz hap
    exact ⟨hx, hxy, hyz, hap⟩

/-! ## Complete Classification of Primitive 3-APs of Squares via `PythagoreanTriple` -/

private theorem pos_and_lt_of_pythagorean_params {m n : ℤ} (hm0 : 0 ≤ m)
    (heven_pos : 0 < 2 * m * n) (hodd_pos : 0 < m ^ 2 - n ^ 2) :
    0 < n ∧ n < m := by
  have hm_pos : 0 < m := by
    rcases hm0.eq_or_lt with rfl | hpos
    · norm_num at heven_pos
    · exact hpos
  exact ⟨by nlinarith, by nlinarith⟩

private theorem odd_sq_sub_sq_of_opposite_parity {m n : ℤ}
    (hpar : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) :
    (m ^ 2 - n ^ 2) % 2 = 1 := by
  rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = 2 * l + 1 := ⟨n / 2, by omega⟩
    have : (2 * k) ^ 2 - (2 * l + 1) ^ 2 = 2 * (2 * k ^ 2 - 2 * l ^ 2 - 2 * l - 1) + 1 := by ring
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = 2 * l := ⟨n / 2, by omega⟩
    have : (2 * k + 1) ^ 2 - (2 * l) ^ 2 = 2 * (2 * k ^ 2 + 2 * k - 2 * l ^ 2) + 1 := by ring
    omega

/-- **Complete parametric classification of primitive 3-APs of positive squares in `ℤ`:**
`0 < x < y < z`, `x^2 + z^2 = 2 y^2`, and `Int.gcd x z = 1` hold if and only if there exist
coprime integers `0 < n < m` of opposite parity with
`x = |m^2 - n^2 - 2 m n|`, `y = m^2 + n^2`, and `z = m^2 - n^2 + 2 m n`. -/
theorem primitive_three_ap_squares_iff_param_int (x y z : ℤ) :
    (0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2 ∧ Int.gcd x z = 1) ↔
      ∃ m n : ℤ, 0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧
        (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧
        x = |m ^ 2 - n ^ 2 - 2 * m * n| ∧
        y = m ^ 2 + n ^ 2 ∧
        z = m ^ 2 - n ^ 2 + 2 * m * n := by
  constructor
  · rintro ⟨hx, hxy, hyz, h, hcop⟩
    obtain ⟨_, _, _, hp, hpq, hpy, _, _, hcop_iff⟩ :=
      three_ap_squares_int_characterization x y z hx hxy hyz h
    obtain ⟨hcop_pq, _⟩ := hcop_iff.mp hcop
    set p := (z - x) / 2
    set q := (z + x) / 2
    have hqx : q - p = x := by omega
    have hqz : q + p = z := by omega
    have hy_pos : 0 < y := lt_trans hx hxy
    have hpt : PythagoreanTriple p q y := by unfold PythagoreanTriple; linarith
    rcases hpt.even_odd_of_coprime hcop_pq with ⟨hp2, hq2⟩ | ⟨hp2, hq2⟩
    · have hcop_qp : Int.gcd q p = 1 := by rw [Int.gcd_comm]; exact hcop_pq
      obtain ⟨m, n, hq_eq, hp_eq, hy_eq, hmn_cop, hmn_par, hm0⟩ :=
        PythagoreanTriple.coprime_classification' hpt.symm hcop_qp hq2 hy_pos
      obtain ⟨hn_pos, hnm⟩ := pos_and_lt_of_pythagorean_params hm0 (by linarith) (by linarith)
      refine ⟨m, n, hn_pos, hnm, hmn_cop, hmn_par, ?_, hy_eq, by linarith⟩
      rw [abs_of_pos (by linarith)]; linarith
    · obtain ⟨m, n, hp_eq, hq_eq, hy_eq, hmn_cop, hmn_par, hm0⟩ :=
        PythagoreanTriple.coprime_classification' hpt hcop_pq hp2 hy_pos
      obtain ⟨hn_pos, hnm⟩ := pos_and_lt_of_pythagorean_params hm0 (by linarith) (by linarith)
      refine ⟨m, n, hn_pos, hnm, hmn_cop, hmn_par, ?_, hy_eq, by linarith⟩
      rw [abs_of_neg (by linarith)]; linarith
  · rintro ⟨m, n, hn_pos, hnm, hmn_cop, hmn_par, rfl, rfl, rfl⟩
    have hA_pos : 0 < m ^ 2 - n ^ 2 := by nlinarith
    have hB_pos : 0 < 2 * m * n := by nlinarith
    have hy_pos : 0 < m ^ 2 + n ^ 2 := by nlinarith
    have hpt_cop : PythagoreanTriple (m ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) ∧
        Int.gcd (m ^ 2 - n ^ 2) (2 * m * n) = 1 :=
      PythagoreanTriple.coprime_classification.mpr
        ⟨m, n, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, hmn_cop, hmn_par⟩
    have hA_odd : (m ^ 2 - n ^ 2) % 2 = 1 := odd_sq_sub_sq_of_opposite_parity hmn_par
    have hB_even : (2 * m * n) % 2 = 0 := by
      have : 2 * m * n = 2 * (m * n) := by ring
      omega
    have hAB_ne : m ^ 2 - n ^ 2 ≠ 2 * m * n := by omega
    set A := m ^ 2 - n ^ 2
    set B := 2 * m * n
    have hap : |A - B| ^ 2 + (A + B) ^ 2 = 2 * (m ^ 2 + n ^ 2) ^ 2 := by
      rw [sq_abs]; exact three_ap_squares_poly_param m n
    have hx_pos : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hAB_ne)
    have hxz : |A - B| < A + B := by
      rcases lt_or_gt_of_ne hAB_ne with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨hxy, hyz⟩ := three_ap_squares_strict_mono_int hx_pos hy_pos hxz hap
    refine ⟨hx_pos, hxy, hyz, hap, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, hcop_iff⟩ :=
      three_ap_squares_int_characterization |A - B| (m ^ 2 + n ^ 2) (A + B) hx_pos hxy hyz hap
    rw [hcop_iff]
    rcases lt_or_gt_of_ne hAB_ne with hlt | hgt
    · have ha : |A - B| = B - A := by rw [abs_of_neg (by linarith)]; ring
      have ep : (A + B - |A - B|) / 2 = A := by rw [ha]; omega
      have eq' : (A + B + |A - B|) / 2 = B := by rw [ha]; omega
      rw [ep, eq']
      exact ⟨hpt_cop.2, by omega⟩
    · have ha : |A - B| = A - B := abs_of_pos (by linarith)
      have ep : (A + B - |A - B|) / 2 = B := by rw [ha]; omega
      have eq' : (A + B + |A - B|) / 2 = A := by rw [ha]; omega
      rw [ep, eq', Int.gcd_comm]
      exact ⟨hpt_cop.2, by omega⟩

end MagicSquared.Core.ThreeAPSquares
