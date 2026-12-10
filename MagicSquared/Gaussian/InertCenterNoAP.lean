import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Inert/Ramified Center Obstruction for 3-Term Progressions and Magic Squares of Squares

If `c : ℕ` has no prime factor `p ≡ 1 (mod 4)` (so every prime divisor of `c` is either `2`, which
ramifies in `ℤ[i]`, or `p ≡ 3 (mod 4)`, which is inert in `ℤ[i]`), then every 3-term arithmetic
progression of squares `x ^ 2 + z ^ 2 = 2 * c ^ 2` in `ℕ` is trivial (`x = c ∧ z = c`).

Consequently:
1. `c ^ 2` cannot be written as `p ^ 2 + q ^ 2` with `0 < p` and `0 < q`.
2. No `3 × 3` magic square of distinct positive squares `S` can have center `S.a11 = (c : ℤ) ^ 2`
   (even if `S` is non-primitive).
3. Every `3 × 3` magic square of distinct positive squares with center `(c : ℤ) ^ 2` must have at
   least one split prime factor `p ≡ 1 (mod 4)` dividing `c`.
-/

namespace MagicSquared.Gaussian.InertCenterNoAP

/-- If `c : ℕ` has no prime factor `p ≡ 1 (mod 4)` (every prime divisor of `c` is `2` or
`3 mod 4`), then any `x z : ℕ` satisfying `x ^ 2 + z ^ 2 = 2 * c ^ 2` must satisfy
`x = c ∧ z = c`. -/
theorem inert_center_three_ap_trivial (c : ℕ)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ c → p = 2 ∨ p % 4 = 3)
    (x z : ℕ) (h : x ^ 2 + z ^ 2 = 2 * c ^ 2) :
    x = c ∧ z = c := by
  induction c using Nat.strong_induction_on generalizing x z with
  | h c ih =>
    rcases eq_or_ne c 0 with rfl | hc0
    · have hx : x ≤ 0 := by nlinarith
      have hz : z ≤ 0 := by nlinarith
      omega
    rcases eq_or_ne c 1 with rfl | hc1
    · have hx : x = 0 ∨ x = 1 := by
        have : x < 2 := by nlinarith
        omega
      have hz : z = 0 ∨ z = 1 := by
        have : z < 2 := by nlinarith
        omega
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at h ⊢
    obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hc1
    have hp2 : 2 ≤ p := hp.two_le
    have hZ : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast h
    have hpcZ : (p : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hpc
    have hxzZ : (p : ℤ) ∣ (x : ℤ) ∧ (p : ℤ) ∣ (z : ℤ) := by
      rcases hc p hp hpc with rfl | hp3
      · exact even_center_dvd_legs (x : ℤ) (c : ℤ) (z : ℤ) hZ (by simpa using hpcZ)
      · exact prime_three_mod_four_dvd_three_ap_legs hp hp3 (x : ℤ) (c : ℤ) (z : ℤ) hZ hpcZ
    obtain ⟨c', rfl⟩ := hpc
    obtain ⟨x', rfl⟩ := Int.natCast_dvd_natCast.mp hxzZ.1
    obtain ⟨z', rfl⟩ := Int.natCast_dvd_natCast.mp hxzZ.2
    have hc'0 : 0 < c' := by
      rcases eq_or_ne c' 0 with rfl | hne
      · simp at hc0
      · omega
    have hc'_lt : c' < p * c' := by nlinarith
    have hc'_primes : ∀ q : ℕ, Nat.Prime q → q ∣ c' → q = 2 ∨ q % 4 = 3 :=
      fun q hq hqc' => hc q hq (dvd_mul_of_dvd_right hqc' p)
    have h' : x' ^ 2 + z' ^ 2 = 2 * c' ^ 2 := by
      have hmul : p ^ 2 * (x' ^ 2 + z' ^ 2) = p ^ 2 * (2 * c' ^ 2) := by
        calc p ^ 2 * (x' ^ 2 + z' ^ 2)
            = (p * x') ^ 2 + (p * z') ^ 2 := by ring
          _ = 2 * (p * c') ^ 2 := h
          _ = p ^ 2 * (2 * c' ^ 2) := by ring
      have hp_sq_pos : 0 < p ^ 2 := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hp_sq_pos hmul
    obtain ⟨rfl, rfl⟩ := ih c' hc'_lt hc'_primes x' z' h'
    exact ⟨rfl, rfl⟩

/-- Integer version: if `c : ℕ` has no prime factor `p ≡ 1 (mod 4)` and `x z : ℤ` satisfy
`x ^ 2 + z ^ 2 = 2 * (c : ℤ) ^ 2`, then `x ^ 2 = (c : ℤ) ^ 2` and `z ^ 2 = (c : ℤ) ^ 2`. -/
theorem inert_center_three_ap_int_sq_eq (c : ℕ)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ c → p = 2 ∨ p % 4 = 3)
    (x z : ℤ) (h : x ^ 2 + z ^ 2 = 2 * (c : ℤ) ^ 2) :
    x ^ 2 = (c : ℤ) ^ 2 ∧ z ^ 2 = (c : ℤ) ^ 2 := by
  have hnatZ : (x.natAbs : ℤ) ^ 2 + (z.natAbs : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by
    rwa [Int.natAbs_sq, Int.natAbs_sq]
  have hnat : x.natAbs ^ 2 + z.natAbs ^ 2 = 2 * c ^ 2 := by exact_mod_cast hnatZ
  obtain ⟨hx, hz⟩ := inert_center_three_ap_trivial c hc x.natAbs z.natAbs hnat
  constructor
  · rw [← Int.natAbs_sq x, hx]
  · rw [← Int.natAbs_sq z, hz]

/-- If `c : ℕ` has no prime factor `p ≡ 1 (mod 4)`, then `c ^ 2` is not the sum of two positive
squares `p ^ 2 + q ^ 2` (`0 < p`, `0 < q`). -/
theorem inert_center_no_pos_pythagorean (c : ℕ)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ c → p = 2 ∨ p % 4 = 3)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    p ^ 2 + q ^ 2 ≠ c ^ 2 := by
  intro hpq
  have hpqZ : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpq
  have hap : ((q : ℤ) - (p : ℤ)) ^ 2 + ((p : ℤ) + (q : ℤ)) ^ 2 = 2 * (c : ℤ) ^ 2 := by
    linear_combination 2 * hpqZ
  obtain ⟨hdiff, hsum⟩ := inert_center_three_ap_int_sq_eq c hc ((q : ℤ) - (p : ℤ))
    ((p : ℤ) + (q : ℤ)) hap
  have hprod : 4 * (p : ℤ) * (q : ℤ) = 0 := by linear_combination hsum - hdiff
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.ofNat_pos.mpr hp
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.ofNat_pos.mpr hq
  nlinarith

/-- No `3 × 3` magic square of distinct positive squares can have center `(c : ℤ) ^ 2` when `c`
has no prime factor `p ≡ 1 (mod 4)`. -/
theorem no_magic_square_inert_center (c : ℕ)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ c → p = 2 ∨ p % 4 = 3)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (c : ℤ) ^ 2 := by
  intro hcen
  obtain ⟨R, _, hR_eq, _⟩ := exists_roots_of_magic S hS
  obtain ⟨⟨M, hM⟩, hdist, _⟩ := hS
  have hM3 : M = 3 * S.a11 := magic_sum_eq_three_center S M hM
  have hd0 : S.a00 + S.a11 + S.a22 = M := hM.2.2.2.2.2.2.1
  have ha00 : (R.r00 : ℤ) ^ 2 = S.a00 := by
    have := congrArg Square3x3.a00 hR_eq
    simpa [RootSquare3x3.toSquare] using this
  have ha22 : (R.r22 : ℤ) ^ 2 = S.a22 := by
    have := congrArg Square3x3.a22 hR_eq
    simpa [RootSquare3x3.toSquare] using this
  have hapZ : (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by linarith
  have hap : R.r00 ^ 2 + R.r22 ^ 2 = 2 * c ^ 2 := by exact_mod_cast hapZ
  obtain ⟨hr00, _⟩ := inert_center_three_ap_trivial c hc R.r00 R.r22 hap
  have ha00_eq_a11 : S.a00 = S.a11 := by
    rw [← ha00, hr00, hcen]
  have hnotmem : S.a00 ∉ [S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22] :=
    (List.nodup_cons.mp hdist).1
  exact hnotmem (by simp [ha00_eq_a11])

/-- Contrapositive form: if `S.a11 = (c : ℤ) ^ 2` for an inert/ramified center root `c`, then
`S` is not a magic square of distinct positive squares. -/
theorem not_isMagicSquareOfSquares_of_inert_center (c : ℕ)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ c → p = 2 ∨ p % 4 = 3)
    (S : Square3x3) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ¬ IsMagicSquareOfSquares S :=
  fun hS => no_magic_square_inert_center c hc S hS hcen

/-- In any `3 × 3` magic square of distinct positive squares with center `(c : ℤ) ^ 2`
(primitive or scaled), `c` must be divisible by at least one prime `p ≡ 1 (mod 4)`. -/
theorem exists_split_prime_dvd_center (c : ℕ) (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ c ∧ p % 4 = 1 := by
  by_contra hno
  refine no_magic_square_inert_center c (fun p hp hpc => ?_) S hS hcen
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact Or.inl rfl
  · have hp1 : p % 4 ≠ 1 := fun h1 => hno ⟨p, hp, hpc, h1⟩
    exact Or.inr (by omega)

end MagicSquared.Gaussian.InertCenterNoAP
