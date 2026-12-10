import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Rabern Entry-Position Prime Divisibility and Line-Propagation Laws

Formalizes and extends the entry-position prime divisibility restrictions on primitive `3×3` magic
squares of squares established by **Landon W. Rabern** (2003), *"Properties of Magic Squares of
Squares"*, *Rose-Hulman Undergraduate Mathematics Journal*, Vol. 4, Issue 1, Article 3.

Combining the four central `3`-term arithmetic progressions (`x^2 + z^2 = 2 * r11^2`) with the four
inscribed knight's-move `3`-term progressions (`e₁^2 + e₂^2 = 2 * corner^2`) and the four outer
line identities (`a^2 + b^2 + d^2 = 3 * r11^2`), we prove for any primitive positive root grid
`R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`):

1. **Middle-Side (Edge) Exclusion & Modulo-`8` Law (Rabern 2003)**:
   - No prime `p ≡ 5 (mod 8)` divides any middle-side root `R.r01, R.r10, R.r12, R.r21`
     (`prime_five_mod_eight_dvd_edge_iff_dvdAll`, `rabern_primitive_edge_not_dvd_five_mod_eight`).
   - Every prime dividing a middle-side root satisfies `p % 8 = 1 ∨ p % 8 = 7`
     (`rabern_primitive_edge_prime_mod_eight`), so every middle-side root itself satisfies
     `r % 8 = 1 ∨ r % 8 = 7` (`rabern_primitive_edge_roots_mod_eight`).
2. **Complete Position-by-Residue Classification (`p = 2` and `p mod 8 ∈ {1, 3, 5, 7}`)**:
   - `p = 2` and `p ≡ 3 (mod 8)` divide none of the `9` roots.
   - Center primes satisfy `p % 4 = 1` (`p % 8 = 1 ∨ p % 8 = 5`), and corner primes satisfy
     `p % 8 ∈ {1, 5, 7}` (`rabern_primitive_corner_prime_mod_eight`).
   - A prime `p ≡ 5 (mod 8)` dividing a corner root divides the opposite corner root and `R.r11`,
     and can divide at most one opposite corner pair (`rabern_five_mod_eight_corner_dichotomy`).
   - A prime `p ≡ 7 (mod 8)` (`p % 4 = 3`) never divides `R.r11`, never divides both entries of an
     antipodal pair, and dividing any corner root forces `p` to divide both opposite-side
     knight's-move edge roots (`rabern_three_mod_four_corner_propagates_knight_edges`).
3. **Line-Propagation and Divisible-Root Multiplicity Laws**:
   - For *every* prime `p`, `p` never divides all `3` roots of an outer row or column on primitives
     (`dvdAll_of_prime_dvd_outer_line`, `rabern_primitive_no_prime_dvd_outer_line`).
   - If a prime `p` divides `2` roots on the same outer row or column of a primitive `R`, then
     `p % 24 = 1` (`p ≥ 73`; `rabern_outer_line_two_dvd_imp_mod_twenty_four_eq_one`).
   - Every prime `p` divides **at most `3`** of the `9` roots (`rabern_countDvd_le_three`), and for
     all primes `p` with `p % 24 ≠ 1`, `countDvd p R ∈ {0, 1, 3}` (never `2`)
     (`rabern_countDvd_ne_two_of_mod_twenty_four_ne_one`).
-/

namespace MagicSquared.Modular.RabernEntryDivisibility

open RootSquare3x3

private theorem rootSquare_eq_lucas_local (R : RootSquare3x3) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.toSquare =
      lucasSquare ((R.r11 : ℤ) ^ 2)
        ((R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2)
        ((R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2) := by
  rcases hmag.1 with ⟨M, hM⟩
  have hS := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  simpa [RootSquare3x3.toSquare] using hS

/-! ### Section 1: Central, Inscribed Knight's-Move, and Outer-Line Identities -/

/-- The four central 3-APs (`x^2 + z^2 = 2 * r11^2`), four inscribed corner-centered knight's-move
3-APs (`e₁^2 + e₂^2 = 2 * corner^2`, Rabern 2003), and four outer-line sum identities
(`a^2 + b^2 + d^2 = 3 * r11^2`) of a magic square of squares. -/
theorem magic_root_line_identities (R : RootSquare3x3) {M : ℤ} (hM : IsMagicSum R.toSquare M) :
    ((R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
     (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
     (R.r01 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 ∧
     (R.r10 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2) ∧
    ((R.r12 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r00 : ℤ) ^ 2 ∧
     (R.r10 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r02 : ℤ) ^ 2 ∧
     (R.r01 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 = 2 * (R.r20 : ℤ) ^ 2 ∧
     (R.r01 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 = 2 * (R.r22 : ℤ) ^ 2) ∧
    ((R.r00 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 + (R.r02 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 ∧
     (R.r20 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 ∧
     (R.r00 : ℤ) ^ 2 + (R.r10 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 ∧
     (R.r02 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2) := by
  have hM3 := magic_sum_eq_three_center R.toSquare M hM
  obtain ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩ := hM
  simp only [RootSquare3x3.toSquare] at hr0 hr1 hr2 hc0 hc1 hc2 hd0 hd1 hM3
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private theorem prime_dvd_of_int_dvd_sq {p a : ℕ} (hp : Nat.Prime p)
    (h : (p : ℤ) ∣ (a : ℤ) ^ 2) : p ∣ a := by
  have hn : p ∣ a ^ 2 := Int.ofNat_dvd.mp (by exact_mod_cast h)
  exact hp.dvd_of_dvd_pow hn

private theorem odd_prime_dvd_of_int_dvd_two_sq {p a : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h : (p : ℤ) ∣ 2 * (a : ℤ) ^ 2) : p ∣ a := by
  have hn : p ∣ 2 * a ^ 2 := Int.ofNat_dvd.mp (by exact_mod_cast h)
  rcases hp.dvd_mul.mp hn with h2 | ha2
  · exfalso
    have hle := Nat.le_of_dvd (by norm_num) h2
    have hge := hp.two_le
    omega
  · exact hp.dvd_of_dvd_pow ha2

private theorem ne_three_prime_dvd_of_int_dvd_three_sq {p a : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (h : (p : ℤ) ∣ 3 * (a : ℤ) ^ 2) : p ∣ a := by
  have hn : p ∣ 3 * a ^ 2 := Int.ofNat_dvd.mp (by exact_mod_cast h)
  rcases hp.dvd_mul.mp hn with h3n | ha2
  · exfalso
    have hle := Nat.le_of_dvd (by norm_num) h3n
    have hge := hp.two_le
    have hp2 : p = 2 := by omega
    subst hp2; norm_num at h3n
  · exact hp.dvd_of_dvd_pow ha2

private theorem dvd_int_sq_of_dvd {p a : ℕ} (h : p ∣ a) : (p : ℤ) ∣ (a : ℤ) ^ 2 :=
  dvd_pow (Int.natCast_dvd_natCast.mpr h) two_ne_zero

/-- For any prime `p`, if `x^2 + z^2 = 2 * y^2`, `p ∣ x`, and `p ∣ y`, then `p ∣ z`. -/
theorem prime_dvd_third_leg_of_three_ap {p x y z : ℕ} (hp : Nat.Prime p)
    (hap : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2) (hx : p ∣ x) (hy : p ∣ y) : p ∣ z := by
  have hz2 : (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 - (x : ℤ) ^ 2 := by linarith
  apply prime_dvd_of_int_dvd_sq hp
  rw [hz2]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_int_sq_of_dvd hy) 2) (dvd_int_sq_of_dvd hx)

/-- For any odd prime `p`, dividing any `2` of `{x, y, z}` in `x^2 + z^2 = 2 * y^2` divides all `3`. -/
theorem odd_prime_two_of_three_ap {p x y z : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hap : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2)
    (h2 : (p ∣ x ∧ p ∣ z) ∨ (p ∣ x ∧ p ∣ y) ∨ (p ∣ y ∧ p ∣ z)) :
    p ∣ x ∧ p ∣ y ∧ p ∣ z := by
  rcases h2 with ⟨hx, hz⟩ | ⟨hx, hy⟩ | ⟨hy, hz⟩
  · refine ⟨hx, odd_prime_dvd_of_int_dvd_two_sq hp hp2 ?_, hz⟩
    rw [← hap]; exact dvd_add (dvd_int_sq_of_dvd hx) (dvd_int_sq_of_dvd hz)
  · exact ⟨hx, hy, prime_dvd_third_leg_of_three_ap hp hap hx hy⟩
  · exact ⟨prime_dvd_third_leg_of_three_ap hp (by linarith) hz hy, hy, hz⟩

private def rReflH (R : RootSquare3x3) : RootSquare3x3 :=
  ⟨R.r02, R.r01, R.r00, R.r12, R.r11, R.r10, R.r22, R.r21, R.r20⟩

private def rTrans (R : RootSquare3x3) : RootSquare3x3 :=
  ⟨R.r00, R.r10, R.r20, R.r01, R.r11, R.r21, R.r02, R.r12, R.r22⟩

private theorem rReflH_preserves (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    (rReflH R).AllPos ∧ (rReflH R).IsPrimitive ∧ IsMagicSquareOfSquares (rReflH R).toSquare := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := hpos
    exact ⟨p02, p01, p00, p12, p11, p10, p22, p21, p20⟩
  · intro p hp ⟨d02, d01, d00, d12, d11, d10, d22, d21, d20⟩
    exact hprim p hp ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  · have hsq : (rReflH R).toSquare = R.toSquare.reflectH := rfl
    rw [hsq]; exact reflectH_preserves_magic _ hmag

private theorem rTrans_preserves (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    (rTrans R).AllPos ∧ (rTrans R).IsPrimitive ∧ IsMagicSquareOfSquares (rTrans R).toSquare := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := hpos
    exact ⟨p00, p10, p20, p01, p11, p21, p02, p12, p22⟩
  · intro p hp ⟨d00, d10, d20, d01, d11, d21, d02, d12, d22⟩
    exact hprim p hp ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  · have hsq : (rTrans R).toSquare = R.toSquare.transpose := rfl
    rw [hsq]; exact transpose_preserves_magic _ hmag

private theorem two_ne_zero_zmod_of_odd {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have hge := hp.two_le
  omega

private theorem zmod_pow_pred_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx0 : x ≠ 0) :
    x ^ (p - 1) = 1 := by
  have hu := pow_card_eq_one (x := Units.mk0 x hx0)
  rw [Fintype.card_units, ZMod.card] at hu
  have hv := congrArg Units.val hu
  simpa [Units.val_pow_eq_pow_val] using hv

/-- Elementary Fermat's-little-theorem proof that `-1` is not a square in `ZMod p` when `p % 4 = 3`
(avoiding heavyweight `LegendreSymbol` imports). -/
theorem not_isSquare_neg_one_of_mod_four_eq_three {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd hp hp2
  rintro ⟨i, hi⟩
  have hi2 : i ^ 2 = -1 := by rw [pow_two, ← hi]
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi2
  have hexp : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  have hferm := zmod_pow_pred_eq_one hi0
  rw [hexp, pow_mul, hi2, pow_add, pow_mul] at hferm
  norm_num at hferm
  exact h2 (by linear_combination -hferm)

private theorem prime_three_mod_four_dvd_three_ap_legs_local {p : ℕ} (hp : Nat.Prime p)
    (hp4 : p % 4 = 3) (x c z : ℕ) (hap : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2)
    (hc : p ∣ c) : p ∣ x ∧ p ∣ z := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  have hZ : (x : ZMod p) ^ 2 + (z : ZMod p) ^ 2 = 2 * (c : ZMod p) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hap; push_cast at this; exact this
  rw [hc0] at hZ
  have hxz : (z : ZMod p) ^ 2 = (-1 : ZMod p) * (x : ZMod p) ^ 2 := by linear_combination hZ
  have hx : p ∣ x := by
    by_contra hnx
    have hx0 : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
    apply not_isSquare_neg_one_of_mod_four_eq_three hp hp4
    refine ⟨(z : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, hxz, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hx0), mul_one]
  exact ⟨hx, prime_dvd_third_leg_of_three_ap hp hap hx hc⟩

private theorem prime_three_mod_four_dvd_all_roots_local {p : ℕ} (hp : Nat.Prime p)
    (hp4 : p % 4 = 3) (R : RootSquare3x3) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hc : p ∣ R.r11) : DvdAll p R := by
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, -, -⟩ := magic_root_line_identities R hM
  obtain ⟨d00, d22⟩ := prime_three_mod_four_dvd_three_ap_legs_local hp hp4 R.r00 R.r11 R.r22 c1 hc
  obtain ⟨d02, d20⟩ := prime_three_mod_four_dvd_three_ap_legs_local hp hp4 R.r02 R.r11 R.r20 c2 hc
  obtain ⟨d01, d21⟩ := prime_three_mod_four_dvd_three_ap_legs_local hp hp4 R.r01 R.r11 R.r21 c3 hc
  obtain ⟨d10, d12⟩ := prime_three_mod_four_dvd_three_ap_legs_local hp hp4 R.r10 R.r11 R.r12 c4 hc
  exact ⟨d00, d01, d02, d10, hc, d12, d20, d21, d22⟩

/-- On a primitive magic square of squares, `2` divides none of the `9` roots (all `9` roots are odd). -/
theorem rabern_primitive_no_two_dvd (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ¬ 2 ∣ R.r00 ∧ ¬ 2 ∣ R.r01 ∧ ¬ 2 ∣ R.r02 ∧
    ¬ 2 ∣ R.r10 ∧ ¬ 2 ∣ R.r11 ∧ ¬ 2 ∣ R.r12 ∧
    ¬ 2 ∣ R.r20 ∧ ¬ 2 ∣ R.r21 ∧ ¬ 2 ∣ R.r22 := by
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, -, -⟩ := magic_root_line_identities R hM
  have two_legs : ∀ (x z : ℕ), (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 → 2 ∣ R.r11 →
      2 ∣ x ∧ 2 ∣ z := by
    intro x z hap ⟨k, hk⟩
    have hx : 2 ∣ x := by
      rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩
      · exact ⟨a, rfl⟩
      · exfalso
        rcases Nat.even_or_odd' z with ⟨b, rfl | rfl⟩
        · have hap' := hap; rw [hk] at hap'; push_cast at hap'
          have hpar : 2 * (2 * (a : ℤ) ^ 2 + 2 * a + 2 * (b : ℤ) ^ 2 - 4 * (k : ℤ) ^ 2) + 1 = 0 := by
            linear_combination hap'
          omega
        · have hap' := hap; rw [hk] at hap'; push_cast at hap'
          have hpar : 4 * ((a : ℤ) ^ 2 + a + (b : ℤ) ^ 2 + b - 2 * (k : ℤ) ^ 2) + 2 = 0 := by
            linear_combination hap'
          omega
    exact ⟨hx, prime_dvd_third_leg_of_three_ap Nat.prime_two hap hx ⟨k, hk⟩⟩
  have n11 : ¬ 2 ∣ R.r11 := fun hc => by
    obtain ⟨d00, d22⟩ := two_legs R.r00 R.r22 c1 hc
    obtain ⟨d02, d20⟩ := two_legs R.r02 R.r20 c2 hc
    obtain ⟨d01, d21⟩ := two_legs R.r01 R.r21 c3 hc
    obtain ⟨d10, d12⟩ := two_legs R.r10 R.r12 c4 hc
    exact hprim 2 Nat.prime_two ⟨d00, d01, d02, d10, hc, d12, d20, d21, d22⟩
  have leg : ∀ (x z : ℕ), (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 → ¬ 2 ∣ x := by
    intro x z hap ⟨a, hx⟩
    have hz_dvd : 2 ∣ z := by
      apply prime_dvd_of_int_dvd_sq Nat.prime_two
      have eqz : (z : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 - (x : ℤ) ^ 2 := by linarith
      rw [eqz, hx]; push_cast
      exact ⟨(R.r11 : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2, by ring⟩
    rcases hz_dvd with ⟨b, hz⟩
    have hc_dvd : 2 ∣ R.r11 := by
      apply prime_dvd_of_int_dvd_sq Nat.prime_two
      refine ⟨(a : ℤ) ^ 2 + (b : ℤ) ^ 2, ?_⟩
      have hsub : (2 * (a : ℤ)) ^ 2 + (2 * (b : ℤ)) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by
        have hap' := hap; rw [hx, hz] at hap'; push_cast at hap'; exact hap'
      push_cast; linarith
    exact n11 hc_dvd
  exact ⟨leg R.r00 R.r22 c1, leg R.r01 R.r21 c3, leg R.r02 R.r20 c2, leg R.r10 R.r12 c4, n11,
    leg R.r12 R.r10 (by linarith [c4]), leg R.r20 R.r02 (by linarith [c2]),
    leg R.r21 R.r01 (by linarith [c3]), leg R.r22 R.r00 (by linarith [c1])⟩

private theorem mod_four_eq_one_of_prime_factors :
    ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, Nat.Prime p → p ∣ n → p % 4 = 1) → n % 4 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0 hall
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have ha0 : a ≠ 0 := right_ne_zero_of_mul hn0
      have ha_lt : a < p * a := by
        have hp2 : 2 ≤ p := hp.two_le
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        nlinarith
      rw [Nat.mul_mod, hall p hp (dvd_mul_right p a),
        ih a ha_lt ha0 (fun q hq hd => hall q hq (dvd_mul_of_dvd_right hd p))]

/-- **Rabern (2003) Center Prime & Modulo-`4` Law**: Every prime dividing `R.r11` on a primitive
magic square of squares satisfies `p % 4 = 1`, and `R.r11 % 4 = 1`. -/
theorem rabern_primitive_center_primes_one_mod_four (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧ R.r11 % 4 = 1 := by
  have hall : ∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1 := by
    intro p hp hd
    have h2 := (rabern_primitive_no_two_dvd R hpos hprim hmag).2.2.2.2.1
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd hd h2
      · exact h
    have hp3 : p % 4 ≠ 3 := fun h3 =>
      hprim p hp (prime_three_mod_four_dvd_all_roots_local hp h3 R hmag hd)
    omega
  exact ⟨hall, mod_four_eq_one_of_prime_factors R.r11 hpos.2.2.2.2.1.ne' hall⟩

/-! ### Section 2: Unified Lagrange Descent for `p ≡ 3, 5 (mod 8)` and Rabern's Middle-Side Law -/

private theorem mod_eight_one_or_seven_of_prime_factors :
    ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, Nat.Prime p → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) →
      n % 8 = 1 ∨ n % 8 = 7 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0 hall
    by_cases hn1 : n = 1
    · subst hn1; exact Or.inl rfl
    · obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have ha0 : a ≠ 0 := right_ne_zero_of_mul hn0
      have ha_lt : a < p * a := by
        have hp2 : 2 ≤ p := hp.two_le
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        nlinarith
      have hp8 := hall p hp (dvd_mul_right p a)
      have ha8 := ih a ha_lt ha0 (fun q hq hd => hall q hq (dvd_mul_of_dvd_right hd p))
      rw [Nat.mul_mod]
      rcases hp8 with hp1 | hp7 <;> rcases ha8 with ha1 | ha7
      · rw [hp1, ha1]; norm_num
      · rw [hp1, ha7]; norm_num
      · rw [hp7, ha1]; norm_num
      · rw [hp7, ha7]; norm_num

/-- Unified Lagrange infinite-descent proof that `2` is not a square modulo any prime
`p ≡ 3 (mod 8)` or `p ≡ 5 (mod 8)` (zero `LegendreSymbol` / `QuadraticReciprocity` imports). -/
theorem not_isSquare_two_of_mod_eight_three_or_five :
    ∀ {p : ℕ}, Nat.Prime p → (p % 8 = 3 ∨ p % 8 = 5) → ¬ IsSquare (2 : ZMod p) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hp8 ⟨s, hs⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by omega
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd hp hp2
    have hs0 : s ≠ 0 := by rintro rfl; exact h2 (by simpa using hs)
    have hval_lt : s.val < p := ZMod.val_lt s
    have hval_pos : 0 < s.val := Nat.pos_of_ne_zero fun h0 => hs0 (by rw [← ZMod.natCast_zmod_val s, h0]; simp)
    set r : ℕ := if s.val % 2 = 1 then s.val else p - s.val
    have hr_odd : r % 2 = 1 := by dsimp [r]; split_ifs with hodd <;> omega
    have hr_lt : r < p := by dsimp [r]; split_ifs with hodd <;> omega
    have hr_sq_zmod : (r : ZMod p) ^ 2 = 2 := by
      dsimp [r]
      split_ifs with hodd
      · rw [ZMod.natCast_zmod_val, pow_two, ← hs]
      · have hsum : ((p - s.val : ℕ) : ZMod p) + s = 0 := by
          calc ((p - s.val : ℕ) : ZMod p) + s
              = ((p - s.val : ℕ) : ZMod p) + (s.val : ZMod p) := by rw [ZMod.natCast_zmod_val]
            _ = ((p - s.val + s.val : ℕ) : ZMod p) := (Nat.cast_add _ _).symm
            _ = (p : ZMod p) := by rw [Nat.sub_add_cancel (by omega)]
            _ = 0 := ZMod.natCast_self p
        have hneg : ((p - s.val : ℕ) : ZMod p) = -s := eq_neg_of_add_eq_zero_left hsum
        rw [hneg, neg_sq, pow_two, ← hs]
    have hr_ge3 : 3 ≤ r := by
      by_contra hlt3
      have hr1 : r = 1 := by omega
      rw [hr1] at hr_sq_zmod
      have h10 : (1 : ZMod p) = 0 := by linear_combination -hr_sq_zmod
      exact one_ne_zero h10
    have hr2_ge9 : 9 ≤ r ^ 2 := by nlinarith
    have hdvd : p ∣ r ^ 2 - 2 := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_sub (by omega)]
      push_cast; linear_combination hr_sq_zmod
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · omega
      · exact hpos
    have hm_lt : m < p := by
      have hr2_lt : r ^ 2 < p * p := by rw [pow_two]; exact Nat.mul_lt_mul'' hr_lt hr_lt
      have hlt_p2 : r ^ 2 - 2 < p * p := by omega
      rw [hm] at hlt_p2
      exact Nat.lt_of_mul_lt_mul_left hlt_p2
    have hr2_mod8 : r ^ 2 % 8 = 1 := by
      set q := r / 2
      set u := q / 2
      have hdiv : r = 2 * q + 1 := by omega
      have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hq2 with hq0 | hq1
      · have hqq : q = 2 * u := by omega
        have hsq : r ^ 2 = 8 * (2 * u ^ 2 + u) + 1 := by rw [hdiv, hqq]; ring
        omega
      · have hqq : q = 2 * u + 1 := by omega
        have hsq : r ^ 2 = 8 * (2 * u ^ 2 + 3 * u + 1) + 1 := by rw [hdiv, hqq]; ring
        omega
    have hm_mod8 : m % 8 = 3 ∨ m % 8 = 5 := by
      have hsub8 : (r ^ 2 - 2) % 8 = 7 := by omega
      rw [hm, Nat.mul_mod] at hsub8
      rcases hp8 with hp3 | hp5 <;> [rw [hp3] at hsub8; rw [hp5] at hsub8] <;> omega
    have hex_q : ∃ q : ℕ, Nat.Prime q ∧ q ∣ m ∧ ¬ (q % 8 = 1 ∨ q % 8 = 7) := by
      by_contra hall_q
      push_neg at hall_q
      have := mod_eight_one_or_seven_of_prime_factors m hm_pos.ne' hall_q
      omega
    obtain ⟨q, hq, hqm, hq_not17⟩ := hex_q
    have hq_odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · exfalso; rcases hqm with ⟨k, hk⟩; omega
      · exact hodd
    have hqr : q ∣ r ^ 2 - 2 := dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩
    have hsq_q : IsSquare (2 : ZMod q) := by
      have hz0 : ((r ^ 2 - 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hqr
      rw [Nat.cast_sub (by omega)] at hz0
      push_cast at hz0
      exact ⟨(r : ZMod q), by rw [← sq]; linear_combination -hz0⟩
    exact ih q (lt_of_le_of_lt (Nat.le_of_dvd hm_pos hqm) hm_lt) hq (by omega) hsq_q

private theorem prime_not_sq2_dvd_leg_imp_center_and_opp {p : ℕ} (hp : Nat.Prime p)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) (x c z : ℕ) (h : (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2)
    (hx : p ∣ x) : p ∣ c ∧ p ∣ z := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hx0 : (x : ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  have hZ : (x : ZMod p) ^ 2 + (z : ZMod p) ^ 2 = 2 * (c : ZMod p) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod p) h; push_cast at this; exact this
  rw [hx0] at hZ
  have hz2 : (z : ZMod p) ^ 2 = 2 * (c : ZMod p) ^ 2 := by simpa using hZ
  have hc : p ∣ c := by
    by_contra hnc
    have hc0 : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
    apply not_isSquare_two_of_mod_eight_three_or_five hp hp8
    refine ⟨(z : ZMod p) * (c : ZMod p)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, hz2, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc0), mul_one]
  exact ⟨hc, prime_dvd_third_leg_of_three_ap hp h hx hc⟩

/-- **Rabern (2003) `p ≡ 3 (mod 8)` Exclusion**: No prime `p ≡ 3 (mod 8)` divides any of the `9`
roots of a primitive magic square of squares. -/
theorem rabern_primitive_no_three_mod_eight_dvd (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    ¬ (p ∣ R.r00 ∨ p ∣ R.r01 ∨ p ∣ R.r02 ∨ p ∣ R.r10 ∨ p ∣ R.r11 ∨ p ∣ R.r12 ∨
       p ∣ R.r20 ∨ p ∣ R.r21 ∨ p ∣ R.r22) := by
  have n11 : ¬ p ∣ R.r11 := fun h11 =>
    hprim p hp (prime_three_mod_four_dvd_all_roots_local hp (by omega) R hmag h11)
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, -, -⟩ := magic_root_line_identities R hM
  intro hd
  apply n11
  rcases hd with h | h | h | h | h | h | h | h | h
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r00 R.r11 R.r22 c1 h).1
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r01 R.r11 R.r21 c3 h).1
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r02 R.r11 R.r20 c2 h).1
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r10 R.r11 R.r12 c4 h).1
  · exact h
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r12 R.r11 R.r10 (by linarith [c4]) h).1
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r20 R.r11 R.r02 (by linarith [c2]) h).1
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r21 R.r11 R.r01 (by linarith [c3]) h).1
  · exact (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl hp8) R.r22 R.r11 R.r00 (by linarith [c1]) h).1

/-- **Rabern (2003) Middle-Side All-or-Nothing Propagation for `p ≡ 5 (mod 8)`**:
A prime `p ≡ 5 (mod 8)` divides a middle-side (edge) root `R.r01, R.r10, R.r12, R.r21` of a magic
square of squares if and only if `p` divides all `9` roots (`DvdAll p R`). -/
theorem prime_five_mod_eight_dvd_edge_iff_dvdAll {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5)
    (R : RootSquare3x3) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (p ∣ R.r01 ∨ p ∣ R.r10 ∨ p ∣ R.r12 ∨ p ∣ R.r21) ↔ DvdAll p R := by
  constructor
  · intro hedge
    rcases hmag.1 with ⟨M, hM⟩
    obtain ⟨⟨c1, c2, c3, _⟩, ⟨_, _, k20, k22⟩, -⟩ := magic_root_line_identities R hM
    have prop : ∀ (x y z : ℕ), (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 → p ∣ x →
        p ∣ y ∧ p ∣ z :=
      fun x y z hap hx => prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inr hp8) x y z hap hx
    have hr01 : p ∣ R.r01 := by
      rcases hedge with h01 | h10 | h12 | h21
      · exact h01
      · exact (prop R.r10 R.r22 R.r01 (by linarith [k22]) h10).2
      · exact (prop R.r12 R.r20 R.r01 (by linarith [k20]) h12).2
      · exact (prop R.r21 R.r11 R.r01 (by linarith [c3]) h21).2
    obtain ⟨d11, d21⟩ := prop R.r01 R.r11 R.r21 c3 hr01
    obtain ⟨d20, d12⟩ := prop R.r01 R.r20 R.r12 k20 hr01
    obtain ⟨d22, d10⟩ := prop R.r01 R.r22 R.r10 k22 hr01
    obtain ⟨_, d00⟩ := prop R.r22 R.r11 R.r00 (by linarith [c1]) d22
    obtain ⟨_, d02⟩ := prop R.r20 R.r11 R.r02 (by linarith [c2]) d20
    exact ⟨d00, hr01, d02, d10, d11, d12, d20, d21, d22⟩
  · intro hd
    exact Or.inl hd.2.1

/-- **Rabern (2003) Primitive Middle-Side Exclusion**: No prime `p ≡ 5 (mod 8)` divides any
middle-side (edge) root of a primitive magic square of squares. -/
theorem rabern_primitive_edge_not_dvd_five_mod_eight (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5) :
    ¬ p ∣ R.r01 ∧ ¬ p ∣ R.r10 ∧ ¬ p ∣ R.r12 ∧ ¬ p ∣ R.r21 := by
  have hnot : ¬ (p ∣ R.r01 ∨ p ∣ R.r10 ∨ p ∣ R.r12 ∨ p ∣ R.r21) := fun h =>
    hprim p hp ((prime_five_mod_eight_dvd_edge_iff_dvdAll hp hp8 R hmag).mp h)
  tauto

/-- **Rabern (2003) Middle-Side Prime Residue Theorem**: Every prime `p` dividing a middle-side
root (`R.r01, R.r10, R.r12, R.r21`) of a primitive magic square of squares satisfies
`p % 8 = 1 ∨ p % 8 = 7`. -/
theorem rabern_primitive_edge_prime_mod_eight (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ R.r01 ∨ p ∣ R.r10 ∨ p ∣ R.r12 ∨ p ∣ R.r21) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have hall2 := rabern_primitive_no_two_dvd R hpos hprim hmag
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hd with h | h | h | h
    · exact hall2.2.1 h
    · exact hall2.2.2.2.1 h
    · exact hall2.2.2.2.2.2.1 h
    · exact hall2.2.2.2.2.2.2.2.1 h
  have hpodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h; exact absurd rfl hp2; exact h
  have hp3 : p % 8 ≠ 3 := fun h3 => by
    have hno := rabern_primitive_no_three_mod_eight_dvd R hpos hprim hmag hp h3
    rcases hd with h | h | h | h
    · exact hno (Or.inr (Or.inl h))
    · exact hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  have hp5 : p % 8 ≠ 5 := fun h5 => by
    obtain ⟨n1, n2, n3, n4⟩ := rabern_primitive_edge_not_dvd_five_mod_eight R hpos hprim hmag hp h5
    rcases hd with h | h | h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
    · exact n4 h
  omega

/-- **Rabern (2003) Middle-Side Root Modulo-`8` Congruence**: Every middle-side (edge) root
`R.r01, R.r10, R.r12, R.r21` of a primitive magic square of squares is congruent to `±1 (mod 8)`
(`r % 8 = 1 ∨ r % 8 = 7`). -/
theorem rabern_primitive_edge_roots_mod_eight (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (R.r01 % 8 = 1 ∨ R.r01 % 8 = 7) ∧ (R.r10 % 8 = 1 ∨ R.r10 % 8 = 7) ∧
    (R.r12 % 8 = 1 ∨ R.r12 % 8 = 7) ∧ (R.r21 % 8 = 1 ∨ R.r21 % 8 = 7) := by
  have hp01 : 0 < R.r01 := hpos.2.1
  have hp10 : 0 < R.r10 := hpos.2.2.2.1
  have hp12 : 0 < R.r12 := hpos.2.2.2.2.2.1
  have hp21 : 0 < R.r21 := hpos.2.2.2.2.2.2.2.1
  exact ⟨mod_eight_one_or_seven_of_prime_factors R.r01 hp01.ne' fun p hp hd =>
      rabern_primitive_edge_prime_mod_eight R hpos hprim hmag hp (Or.inl hd),
    mod_eight_one_or_seven_of_prime_factors R.r10 hp10.ne' fun p hp hd =>
      rabern_primitive_edge_prime_mod_eight R hpos hprim hmag hp (Or.inr (Or.inl hd)),
    mod_eight_one_or_seven_of_prime_factors R.r12 hp12.ne' fun p hp hd =>
      rabern_primitive_edge_prime_mod_eight R hpos hprim hmag hp (Or.inr (Or.inr (Or.inl hd))),
    mod_eight_one_or_seven_of_prime_factors R.r21 hp21.ne' fun p hp hd =>
      rabern_primitive_edge_prime_mod_eight R hpos hprim hmag hp (Or.inr (Or.inr (Or.inr hd)))⟩

/-! ### Section 3: Center and Corner Prime Restrictions (`p = 2`, `p ≡ 3, 5, 7 mod 8`) -/

/-- **Rabern (2003) Corner Prime Residue Theorem**: Every prime `p` dividing a corner root
(`R.r00, R.r02, R.r20, R.r22`) of a primitive magic square of squares satisfies
`p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7` (equivalently `p ≠ 2 ∧ p % 8 ≠ 3`). -/
theorem rabern_primitive_corner_prime_mod_eight (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ R.r00 ∨ p ∣ R.r02 ∨ p ∣ R.r20 ∨ p ∣ R.r22) :
    p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hall2 := rabern_primitive_no_two_dvd R hpos hprim hmag
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hd with h | h | h | h
    · exact hall2.1 h
    · exact hall2.2.2.1 h
    · exact hall2.2.2.2.2.2.2.1 h
    · exact hall2.2.2.2.2.2.2.2.2 h
  have hpodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h; exact absurd rfl hp2; exact h
  have hp3 : p % 8 ≠ 3 := fun h3 => by
    have hno := rabern_primitive_no_three_mod_eight_dvd R hpos hprim hmag hp h3
    rcases hd with h | h | h | h
    · exact hno (Or.inl h)
    · exact hno (Or.inr (Or.inr (Or.inl h)))
    · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
  omega

/-- **Rabern (2003) Corner Coupling and Diagonal Dichotomy for `p ≡ 5 (mod 8)`**:
On a primitive magic square of squares, a prime `p ≡ 5 (mod 8)` satisfies `(p ∣ R.r00 ↔ p ∣ R.r22)`,
`(p ∣ R.r02 ↔ p ∣ R.r20)`, either implies `p ∣ R.r11`, and `p` cannot divide both diagonals
(`¬ (p ∣ R.r00 ∧ p ∣ R.r02)`). -/
theorem rabern_five_mod_eight_corner_dichotomy (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5) :
    (p ∣ R.r00 ↔ p ∣ R.r22) ∧ (p ∣ R.r02 ↔ p ∣ R.r20) ∧
    ((p ∣ R.r00 ∨ p ∣ R.r02) → p ∣ R.r11) ∧ ¬ (p ∣ R.r00 ∧ p ∣ R.r02) := by
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, _, _⟩, -, ⟨o0, _, _, _⟩⟩ := magic_root_line_identities R hM
  have prop : ∀ (x y z : ℕ), (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 → p ∣ x →
      p ∣ y ∧ p ∣ z :=
    fun x y z hap hx => prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inr hp8) x y z hap hx
  have hmain : p ∣ R.r00 ↔ p ∣ R.r22 :=
    ⟨fun h => (prop R.r00 R.r11 R.r22 c1 h).2,
     fun h => (prop R.r22 R.r11 R.r00 (by linarith [c1]) h).2⟩
  have hanti : p ∣ R.r02 ↔ p ∣ R.r20 :=
    ⟨fun h => (prop R.r02 R.r11 R.r20 c2 h).2,
     fun h => (prop R.r20 R.r11 R.r02 (by linarith [c2]) h).2⟩
  have hcen : (p ∣ R.r00 ∨ p ∣ R.r02) → p ∣ R.r11 := by
    rintro (h00 | h02)
    · exact (prop R.r00 R.r11 R.r22 c1 h00).1
    · exact (prop R.r02 R.r11 R.r20 c2 h02).1
  refine ⟨hmain, hanti, hcen, ?_⟩
  rintro ⟨h00, h02⟩
  have h11 : p ∣ R.r11 := hcen (Or.inl h00)
  have h01_sq : (R.r01 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 - (R.r00 : ℤ) ^ 2 - (R.r02 : ℤ) ^ 2 := by
    linarith
  have h01 : p ∣ R.r01 := by
    apply prime_dvd_of_int_dvd_sq hp
    rw [h01_sq]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (dvd_int_sq_of_dvd h11) 3)
      (dvd_int_sq_of_dvd h00)) (dvd_int_sq_of_dvd h02)
  exact (rabern_primitive_edge_not_dvd_five_mod_eight R hpos hprim hmag hp hp8).1 h01

/-- **Rabern (2003) Knight's-Move Edge Propagation for `p ≡ 3 (mod 4)` (`p ≡ 7 mod 8`)**:
If a prime `p ≡ 3 (mod 4)` divides any corner root of a magic square of squares, then `p` divides
both opposite-side knight's-move edge roots; on primitives, `p` never divides `R.r11` and never
divides both entries of any antipodal pair. -/
theorem rabern_three_mod_four_corner_propagates_knight_edges (R : RootSquare3x3)
    (_hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) :
    (p ∣ R.r00 → p ∣ R.r12 ∧ p ∣ R.r21) ∧
    (p ∣ R.r02 → p ∣ R.r10 ∧ p ∣ R.r21) ∧
    (p ∣ R.r20 → p ∣ R.r01 ∧ p ∣ R.r12) ∧
    (p ∣ R.r22 → p ∣ R.r01 ∧ p ∣ R.r10) ∧
    ¬ p ∣ R.r11 ∧
    ¬ (p ∣ R.r00 ∧ p ∣ R.r22) ∧ ¬ (p ∣ R.r02 ∧ p ∣ R.r20) ∧
    ¬ (p ∣ R.r01 ∧ p ∣ R.r21) ∧ ¬ (p ∣ R.r10 ∧ p ∣ R.r12) := by
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, ⟨k00, k02, k20, k22⟩, -⟩ := magic_root_line_identities R hM
  have hp2 : p ≠ 2 := by omega
  have hnot11 : ¬ p ∣ R.r11 := fun h11 =>
    hprim p hp (prime_three_mod_four_dvd_all_roots_local hp hp4 R hmag h11)
  have kprop : ∀ {e1 e2 cor : ℕ}, (e1 : ℤ) ^ 2 + (e2 : ℤ) ^ 2 = 2 * (cor : ℤ) ^ 2 → p ∣ cor →
      p ∣ e1 ∧ p ∣ e2 :=
    fun hap hcor => prime_three_mod_four_dvd_three_ap_legs_local hp hp4 _ _ _ hap hcor
  refine ⟨kprop k00, kprop k02, kprop k20, kprop k22, hnot11,
    fun h => hnot11 (odd_prime_two_of_three_ap hp hp2 c1 (Or.inl h)).2.1,
    fun h => hnot11 (odd_prime_two_of_three_ap hp hp2 c2 (Or.inl h)).2.1,
    fun h => hnot11 (odd_prime_two_of_three_ap hp hp2 c3 (Or.inl h)).2.1,
    fun h => hnot11 (odd_prime_two_of_three_ap hp hp2 c4 (Or.inl h)).2.1⟩

/-! ### Section 4: Outer-Line Propagation, `p ≡ 1 (mod 24)` Pair Law, and `countDvd ≤ 3` -/

private theorem dvdAll_of_top_row_dvd {p : ℕ} (hp : Nat.Prime p) (R : RootSquare3x3)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (h00 : p ∣ R.r00) (h01 : p ∣ R.r01) (h02 : p ∣ R.r02) : DvdAll p R := by
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, ⟨k00, _, k20, _⟩, ⟨o0, _, oc0, oc2⟩⟩ := magic_root_line_identities R hM
  by_cases hp3 : p = 3
  · subst hp3
    have hcen3 : 3 ∣ R.r11 :=
      (prime_not_sq2_dvd_leg_imp_center_and_opp hp (Or.inl rfl) R.r00 R.r11 R.r22 c1 h00).1
    exact prime_three_mod_four_dvd_all_roots_local hp rfl R hmag hcen3
  · have h11 : p ∣ R.r11 := by
      apply ne_three_prime_dvd_of_int_dvd_three_sq hp hp3
      rw [← o0]
      exact dvd_add (dvd_add (dvd_int_sq_of_dvd h00) (dvd_int_sq_of_dvd h01)) (dvd_int_sq_of_dvd h02)
    have h22 : p ∣ R.r22 := prime_dvd_third_leg_of_three_ap hp c1 h00 h11
    have h20 : p ∣ R.r20 := prime_dvd_third_leg_of_three_ap hp c2 h02 h11
    have h21 : p ∣ R.r21 := prime_dvd_third_leg_of_three_ap hp c3 h01 h11
    have h10 : p ∣ R.r10 := by
      apply prime_dvd_of_int_dvd_sq hp
      have eq10 : (R.r10 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 - (R.r00 : ℤ) ^ 2 - (R.r20 : ℤ) ^ 2 := by
        linarith
      rw [eq10]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (dvd_int_sq_of_dvd h11) 3)
        (dvd_int_sq_of_dvd h00)) (dvd_int_sq_of_dvd h20)
    have h12 : p ∣ R.r12 := prime_dvd_third_leg_of_three_ap hp c4 h10 h11
    exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

/-- **Outer-Line All-or-Nothing Propagation**: For *every* prime `p`, if `p` divides all `3` roots
of any outer row or outer column of a magic square of squares, then `DvdAll p R`. -/
theorem dvdAll_of_prime_dvd_outer_line {p : ℕ} (hp : Nat.Prime p) (R : RootSquare3x3)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hout : (p ∣ R.r00 ∧ p ∣ R.r01 ∧ p ∣ R.r02) ∨
            (p ∣ R.r20 ∧ p ∣ R.r21 ∧ p ∣ R.r22) ∨
            (p ∣ R.r00 ∧ p ∣ R.r10 ∧ p ∣ R.r20) ∨
            (p ∣ R.r02 ∧ p ∣ R.r12 ∧ p ∣ R.r22)) :
    DvdAll p R := by
  have symTrans : ∀ T : RootSquare3x3, DvdAll p (rTrans T) → DvdAll p T := by
    rintro T ⟨d00, d10, d20, d01, d11, d21, d02, d12, d22⟩
    exact ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  have symReflH : ∀ T : RootSquare3x3, DvdAll p (rReflH T) → DvdAll p T := by
    rintro T ⟨d02, d01, d00, d12, d11, d10, d22, d21, d20⟩
    exact ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  have mTrans : ∀ T : RootSquare3x3, IsMagicSquareOfSquares T.toSquare →
      IsMagicSquareOfSquares (rTrans T).toSquare := fun T h =>
    transpose_preserves_magic T.toSquare h
  have mReflH : ∀ T : RootSquare3x3, IsMagicSquareOfSquares T.toSquare →
      IsMagicSquareOfSquares (rReflH T).toSquare := fun T h =>
    reflectH_preserves_magic T.toSquare h
  rcases hout with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact dvdAll_of_top_row_dvd hp R hmag h1 h2 h3
  · apply symTrans; apply symReflH; apply symTrans
    exact dvdAll_of_top_row_dvd hp _ (mTrans _ (mReflH _ (mTrans R hmag))) h1 h2 h3
  · apply symTrans
    exact dvdAll_of_top_row_dvd hp _ (mTrans R hmag) h1 h2 h3
  · apply symReflH; apply symTrans
    exact dvdAll_of_top_row_dvd hp _ (mTrans _ (mReflH R hmag)) h1 h2 h3

/-- **Rabern Outer-Line Impossibility**: On a primitive magic square of squares, *no* prime `p`
ever divides all `3` roots of an outer row or outer column. -/
theorem rabern_primitive_no_prime_dvd_outer_line (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p) :
    ¬ ((p ∣ R.r00 ∧ p ∣ R.r01 ∧ p ∣ R.r02) ∨
       (p ∣ R.r20 ∧ p ∣ R.r21 ∧ p ∣ R.r22) ∨
       (p ∣ R.r00 ∧ p ∣ R.r10 ∧ p ∣ R.r20) ∨
       (p ∣ R.r02 ∧ p ∣ R.r12 ∧ p ∣ R.r22)) :=
  fun h => hprim p hp (dvdAll_of_prime_dvd_outer_line hp R hmag h)

/-- Elementary cubic-root-of-unity proof that `-3` is a square in `ZMod p` (`p > 3` prime) only
when `p % 3 = 1` (avoiding `QuadraticReciprocity`). -/
private theorem mod_three_eq_one_of_isSquare_neg_three {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hsq : IsSquare (-3 : ZMod p)) : p % 3 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs⟩ := hsq
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd hp hp2
  have e2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  set ω : ZMod p := (s - 1) * (2 : ZMod p)⁻¹
  have h2ω : 2 * ω = s - 1 := by
    dsimp [ω]; linear_combination (s - 1) * e2
  have hcyc : ω ^ 2 + ω + 1 = 0 := by
    have h4 : (2 : ZMod p) ^ 2 * (ω ^ 2 + ω + 1) = 0 := by
      have hs' : s * s = -3 := hs.symm
      linear_combination (2 * ω + s + 1) * h2ω + hs'
    exact (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 h2)
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hcyc
  have hω0 : ω ≠ 0 := by
    intro h0; rw [h0] at hcyc; norm_num at hcyc
  have hω1 : ω ≠ 1 := by
    intro h1
    rw [h1] at hcyc
    have h30 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast (by linear_combination hcyc : (3 : ZMod p) = 0)
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at h30
    have hle := Nat.le_of_dvd (by norm_num) h30
    have hge := hp.two_le
    omega
  by_contra hmod
  have hp_gt3 : 3 < p := by have := hp.two_le; omega
  have hndvd3 : ¬ 3 ∣ p := fun hd => hp3 ((hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by norm_num)).symm
  have hexp : p - 1 = 3 * (p / 3) + 1 := by omega
  have hferm := zmod_pow_pred_eq_one hω0
  rw [hexp, pow_add, pow_mul, hω3, one_pow, one_mul, pow_one] at hferm
  exact hω1 hferm

private theorem prime_mod_twenty_four_eq_one_of_squares {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2sq : IsSquare (2 : ZMod p)) (h3sq : IsSquare (3 : ZMod p)) :
    p % 24 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hi⟩ := hneg1
  obtain ⟨t, ht⟩ := h3sq
  have hpodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with rfl | h; exact absurd rfl hp2; exact h
  have hp4_ne3 : p % 4 ≠ 3 := fun h4 =>
    not_isSquare_neg_one_of_mod_four_eq_three hp h4 ⟨i, hi⟩
  have hp8_ne5 : p % 8 ≠ 5 := fun h5 =>
    not_isSquare_two_of_mod_eight_three_or_five hp (Or.inr h5) h2sq
  have hp8 : p % 8 = 1 := by omega
  have hneg3 : IsSquare (-3 : ZMod p) :=
    ⟨i * t, by calc (-3 : ZMod p) = (-1) * 3 := by ring
        _ = (i * i) * (t * t) := by rw [← hi, ← ht]
        _ = (i * t) * (i * t) := by ring⟩
  have hp3_1 : p % 3 = 1 := mod_three_eq_one_of_isSquare_neg_three hp hp2 hp3 hneg3
  omega

private theorem top_row_two_dvd_mod_twenty_four (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p)
    (htop2 : (p ∣ R.r00 ∧ p ∣ R.r02) ∨ (p ∣ R.r00 ∧ p ∣ R.r01)) : p % 24 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hall2 := rabern_primitive_no_two_dvd R hpos hprim hmag
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases htop2 with ⟨h00, _⟩ | ⟨h00, _⟩ <;> exact hall2.1 h00
  have hp3 : p ≠ 3 := by
    rintro rfl
    have hno := rabern_primitive_no_three_mod_eight_dvd R hpos hprim hmag hp rfl
    rcases htop2 with ⟨h00, _⟩ | ⟨h00, _⟩ <;> exact hno (Or.inl h00)
  have hno_out := rabern_primitive_no_prime_dvd_outer_line R hpos hprim hmag hp
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨_, _, ⟨o0, _, _, _⟩⟩ := magic_root_line_identities R hM
  have hnot11 : ¬ p ∣ R.r11 := by
    intro h11
    rcases htop2 with ⟨h00, h02⟩ | ⟨h00, h01⟩
    · have h01 : p ∣ R.r01 := by
        apply prime_dvd_of_int_dvd_sq hp
        have eq : (R.r01 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 - (R.r00 : ℤ) ^ 2 - (R.r02 : ℤ) ^ 2 := by
          linarith
        rw [eq]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (dvd_int_sq_of_dvd h11) 3)
          (dvd_int_sq_of_dvd h00)) (dvd_int_sq_of_dvd h02)
      exact hno_out (Or.inl ⟨h00, h01, h02⟩)
    · have h02 : p ∣ R.r02 := by
        apply prime_dvd_of_int_dvd_sq hp
        have eq : (R.r02 : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 - (R.r00 : ℤ) ^ 2 - (R.r01 : ℤ) ^ 2 := by
          linarith
        rw [eq]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (dvd_int_sq_of_dvd h11) 3)
          (dvd_int_sq_of_dvd h00)) (dvd_int_sq_of_dvd h01)
      exact hno_out (Or.inl ⟨h00, h01, h02⟩)
  have hc0 : (R.r11 : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
  have hluc := rootSquare_eq_lucas_local R hmag
  set C : ℤ := (R.r11 : ℤ) ^ 2
  set u : ℤ := (R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2
  set v : ℤ := (R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2
  have cast_eq : ∀ {r : ℕ} {e : ℤ}, (r : ℤ) ^ 2 = e → (r : ZMod p) ^ 2 = (e : ZMod p) := by
    intro r e h; have := congrArg (Int.cast : ℤ → ZMod p) h; push_cast at this; exact this
  have z00 : (R.r00 : ZMod p) ^ 2 = (C : ZMod p) - (u : ZMod p) := by
    have h := cast_eq (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a00 hluc)
    push_cast at h; exact h
  have z01 : (R.r01 : ZMod p) ^ 2 = (C : ZMod p) + (u : ZMod p) + (v : ZMod p) := by
    have h := cast_eq (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a01 hluc)
    push_cast at h; exact h
  have z02 : (R.r02 : ZMod p) ^ 2 = (C : ZMod p) - (v : ZMod p) := by
    have h := cast_eq (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a02 hluc)
    push_cast at h; exact h
  have z20 : (R.r20 : ZMod p) ^ 2 = (C : ZMod p) + (v : ZMod p) := by
    have h := cast_eq (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a20 hluc)
    push_cast at h; exact h
  have z21 : (R.r21 : ZMod p) ^ 2 = (C : ZMod p) - (u : ZMod p) - (v : ZMod p) := by
    have h := cast_eq (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a21 hluc)
    push_cast at h; exact h
  have z22 : (R.r22 : ZMod p) ^ 2 = (C : ZMod p) + (u : ZMod p) := by
    have h := cast_eq (by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a22 hluc)
    push_cast at h; exact h
  have hC : (C : ZMod p) = (R.r11 : ZMod p) ^ 2 := by dsimp [C]; push_cast; rfl
  have sq_of_mul_c2 : ∀ {r : ℕ} {a : ZMod p}, (r : ZMod p) ^ 2 = a * (R.r11 : ZMod p) ^ 2 →
      IsSquare a := by
    intro r a hr
    refine ⟨(r : ZMod p) * (R.r11 : ZMod p)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, hr, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc0), mul_one]
  rcases htop2 with ⟨h00, h02⟩ | ⟨h00, h01⟩
  · have r00_0 : (R.r00 : ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr h00
    have r02_0 : (R.r02 : ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr h02
    rw [r00_0, hC] at z00
    rw [r02_0, hC] at z02
    rw [hC] at z01 z21 z22
    exact prime_mod_twenty_four_eq_one_of_squares hp hp2 hp3
      (sq_of_mul_c2 (r := R.r21) (by linear_combination z21 - z00 - z02))
      (sq_of_mul_c2 (r := R.r22) (by linear_combination z22 + z00))
      (sq_of_mul_c2 (r := R.r01) (by linear_combination z01 + z00 + z02))
  · have r00_0 : (R.r00 : ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr h00
    have r01_0 : (R.r01 : ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr h01
    rw [r00_0, hC] at z00
    rw [r01_0, hC] at z01
    rw [hC] at z02 z20 z22
    exact prime_mod_twenty_four_eq_one_of_squares hp hp2 hp3
      (sq_of_mul_c2 (r := R.r20) (by linear_combination z20 - z01 - z00))
      (sq_of_mul_c2 (r := R.r22) (by linear_combination z22 + z00))
      (sq_of_mul_c2 (r := R.r02) (by linear_combination z02 + z01 + z00))

/-- Every outer row or column of `R` contains at most `1` root divisible by `p` unless `OuterLineHasTwoDvd p R`. -/
def OuterLineHasTwoDvd (p : ℕ) (R : RootSquare3x3) : Prop :=
  ((p ∣ R.r00 ∧ p ∣ R.r01) ∨ (p ∣ R.r00 ∧ p ∣ R.r02) ∨ (p ∣ R.r01 ∧ p ∣ R.r02)) ∨
  ((p ∣ R.r20 ∧ p ∣ R.r21) ∨ (p ∣ R.r20 ∧ p ∣ R.r22) ∨ (p ∣ R.r21 ∧ p ∣ R.r22)) ∨
  ((p ∣ R.r00 ∧ p ∣ R.r10) ∨ (p ∣ R.r00 ∧ p ∣ R.r20) ∨ (p ∣ R.r10 ∧ p ∣ R.r20)) ∨
  ((p ∣ R.r02 ∧ p ∣ R.r12) ∨ (p ∣ R.r02 ∧ p ∣ R.r22) ∨ (p ∣ R.r12 ∧ p ∣ R.r22))

/-- **Outer-Line Two-Root Residue Theorem (`p ≡ 1 mod 24`)**: If any prime `p` divides `2` roots on
the same outer row or outer column of a primitive magic square of squares, then `p % 24 = 1`
(in particular `p ≥ 73`). -/
theorem rabern_outer_line_two_dvd_imp_mod_twenty_four_eq_one (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p)
    (h2 : OuterLineHasTwoDvd p R) : p % 24 = 1 := by
  have top3 : ∀ T : RootSquare3x3, T.AllPos → T.IsPrimitive → IsMagicSquareOfSquares T.toSquare →
      ((p ∣ T.r00 ∧ p ∣ T.r01) ∨ (p ∣ T.r00 ∧ p ∣ T.r02) ∨ (p ∣ T.r01 ∧ p ∣ T.r02)) →
      p % 24 = 1 := by
    intro T hpT hprT hmT ht
    rcases ht with h01 | h02 | ⟨h1, h2⟩
    · exact top_row_two_dvd_mod_twenty_four T hpT hprT hmT hp (Or.inr h01)
    · exact top_row_two_dvd_mod_twenty_four T hpT hprT hmT hp (Or.inl h02)
    · obtain ⟨hpH, hprH, hmH⟩ := rReflH_preserves T hpT hprT hmT
      exact top_row_two_dvd_mod_twenty_four (rReflH T) hpH hprH hmH hp (Or.inr ⟨h2, h1⟩)
  rcases h2 with htop | hbot | hleft | hright
  · exact top3 R hpos hprim hmag htop
  · obtain ⟨hp1, hpr1, hm1⟩ := rTrans_preserves R hpos hprim hmag
    obtain ⟨hp2, hpr2, hm2⟩ := rReflH_preserves _ hp1 hpr1 hm1
    obtain ⟨hp3, hpr3, hm3⟩ := rTrans_preserves _ hp2 hpr2 hm2
    exact top3 _ hp3 hpr3 hm3 hbot
  · obtain ⟨hp1, hpr1, hm1⟩ := rTrans_preserves R hpos hprim hmag
    exact top3 _ hp1 hpr1 hm1 hleft
  · obtain ⟨hp1, hpr1, hm1⟩ := rReflH_preserves R hpos hprim hmag
    obtain ⟨hp2, hpr2, hm2⟩ := rTrans_preserves _ hp1 hpr1 hm1
    exact top3 _ hp2 hpr2 hm2 hright

/-- The 9-element list of roots of `R`. -/
def rootList (R : RootSquare3x3) : List ℕ :=
  [R.r00, R.r01, R.r02, R.r10, R.r11, R.r12, R.r20, R.r21, R.r22]

/-- Number of the `9` roots of `R` divisible by `d`. -/
def countDvd (d : ℕ) (R : RootSquare3x3) : ℕ :=
  (if d ∣ R.r00 then 1 else 0) + (if d ∣ R.r01 then 1 else 0) + (if d ∣ R.r02 then 1 else 0) +
  (if d ∣ R.r10 then 1 else 0) + (if d ∣ R.r11 then 1 else 0) + (if d ∣ R.r12 then 1 else 0) +
  (if d ∣ R.r20 then 1 else 0) + (if d ∣ R.r21 then 1 else 0) + (if d ∣ R.r22 then 1 else 0)

private theorem pair_ite_le_one {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 1 ∧
    ((if P then 1 else 0) + (if Q then 1 else 0) = 1 → (P ∨ Q)) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

/-- **Universal `≤ 3` Divisible-Root Bound**: Every prime `p` divides **at most `3`** of the `9`
roots of a primitive magic square of squares (and `0` roots when `p = 2` or `p % 8 = 3`). -/
theorem rabern_countDvd_le_three (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) {p : ℕ} (hp : Nat.Prime p) :
    countDvd p R ≤ 3 ∧ ((p = 2 ∨ p % 8 = 3) → countDvd p R = 0) := by
  have h0_special : (p = 2 ∨ p % 8 = 3) → countDvd p R = 0 := by
    rintro (rfl | hp8)
    · obtain ⟨n00, n01, n02, n10, n11, n12, n20, n21, n22⟩ :=
        rabern_primitive_no_two_dvd R hpos hprim hmag
      simp [countDvd, n00, n01, n02, n10, n11, n12, n20, n21, n22]
    · have hno := rabern_primitive_no_three_mod_eight_dvd R hpos hprim hmag hp hp8
      push_neg at hno
      obtain ⟨n00, n01, n02, n10, n11, n12, n20, n21, n22⟩ := hno
      simp [countDvd, n00, n01, n02, n10, n11, n12, n20, n21, n22]
  refine ⟨?_, h0_special⟩
  by_cases hsp : p = 2 ∨ p % 8 = 3
  · rw [h0_special hsp]; omega
  push_neg at hsp
  obtain ⟨hp2, _⟩ := hsp
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, ⟨k00, k02, k20, k22⟩, ⟨o0, _, oc0, oc2⟩⟩ := magic_root_line_identities R hM
  have hno_out := rabern_primitive_no_prime_dvd_outer_line R hpos hprim hmag hp
  by_cases h11 : p ∣ R.r11
  · have eq1 : p ∣ R.r00 ↔ p ∣ R.r22 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c1 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c1]) h h11⟩
    have eq2 : p ∣ R.r02 ↔ p ∣ R.r20 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c2 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c2]) h h11⟩
    have eq3 : p ∣ R.r01 ↔ p ∣ R.r21 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c3 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c3]) h h11⟩
    have eq4 : p ∣ R.r10 ↔ p ∣ R.r12 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c4 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c4]) h h11⟩
    have out3_step : ∀ (a b d : ℕ), (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (d : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 →
        p ∣ a → p ∣ b → p ∣ d := by
      intro a b d ho ha hb
      apply prime_dvd_of_int_dvd_sq hp
      have eqd : (d : ℤ) ^ 2 = 3 * (R.r11 : ℤ) ^ 2 - (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by linarith
      rw [eqd]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right (dvd_int_sq_of_dvd h11) 3)
        (dvd_int_sq_of_dvd ha)) (dvd_int_sq_of_dvd hb)
    have n12 : ¬ (p ∣ R.r00 ∧ p ∣ R.r02) := fun ⟨h00, h02⟩ =>
      hno_out (Or.inl ⟨h00, out3_step R.r00 R.r02 R.r01 (by linarith [o0]) h00 h02, h02⟩)
    have n13 : ¬ (p ∣ R.r00 ∧ p ∣ R.r01) := fun ⟨h00, h01⟩ =>
      hno_out (Or.inl ⟨h00, h01, out3_step R.r00 R.r01 R.r02 o0 h00 h01⟩)
    have n14 : ¬ (p ∣ R.r00 ∧ p ∣ R.r10) := fun ⟨h00, h10⟩ =>
      hno_out (Or.inr (Or.inr (Or.inl ⟨h00, h10, out3_step R.r00 R.r10 R.r20 oc0 h00 h10⟩)))
    have n23 : ¬ (p ∣ R.r02 ∧ p ∣ R.r01) := fun ⟨h02, h01⟩ =>
      hno_out (Or.inl ⟨out3_step R.r01 R.r02 R.r00 (by linarith [o0]) h01 h02, h01, h02⟩)
    have n24 : ¬ (p ∣ R.r02 ∧ p ∣ R.r12) := fun ⟨h02, h12⟩ =>
      hno_out (Or.inr (Or.inr (Or.inr ⟨h02, h12, out3_step R.r02 R.r12 R.r22 oc2 h02 h12⟩)))
    have n34 : ¬ (p ∣ R.r01 ∧ p ∣ R.r10) := fun ⟨h01, h10⟩ =>
      n13 ⟨eq1.mpr (odd_prime_two_of_three_ap hp hp2 k22 (Or.inl ⟨h01, h10⟩)).2.1, h01⟩
    obtain ⟨b12, f12⟩ := pair_ite_le_one n12
    obtain ⟨b34, f34⟩ := pair_ite_le_one n34
    have hcnt : countDvd p R = 1 + 2 *
        (((if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r02 then 1 else 0)) +
         ((if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r10 then 1 else 0))) := by
      unfold countDvd
      simp only [h11, ← eq1, ← eq2, ← eq3, ← eq4, ite_true]
      ring
    generalize (if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r02 then 1 else 0) = u12 at b12 f12 hcnt
    generalize (if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r10 then 1 else 0) = u34 at b34 f34 hcnt
    have hboth : ¬ (u12 = 1 ∧ u34 = 1) := by
      rintro ⟨e12, e34⟩
      rcases f12 e12 with h00 | h02 <;> rcases f34 e34 with h01 | h10
      · exact n13 ⟨h00, h01⟩
      · exact n14 ⟨h00, h10⟩
      · exact n23 ⟨h02, h01⟩
      · exact n24 ⟨h02, eq4.mp h10⟩
    omega
  · have na1 : ¬ (p ∣ R.r00 ∧ p ∣ R.r22) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c1 (Or.inl h)).2.1
    have na2 : ¬ (p ∣ R.r02 ∧ p ∣ R.r20) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c2 (Or.inl h)).2.1
    have na3 : ¬ (p ∣ R.r01 ∧ p ∣ R.r21) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c3 (Or.inl h)).2.1
    have na4 : ¬ (p ∣ R.r10 ∧ p ∣ R.r12) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c4 (Or.inl h)).2.1
    have no_all4 : ¬ ((p ∣ R.r00 ∨ p ∣ R.r22) ∧ (p ∣ R.r02 ∨ p ∣ R.r20) ∧
        (p ∣ R.r01 ∨ p ∣ R.r21) ∧ (p ∣ R.r10 ∨ p ∣ R.r12)) := by
      rintro ⟨hc1, hc2, he1, he2⟩
      rcases he1 with h01 | h21 <;> rcases he2 with h10 | h12
      · have h22 : p ∣ R.r22 := (odd_prime_two_of_three_ap hp hp2 k22 (Or.inl ⟨h01, h10⟩)).2.1
        rcases hc1 with h00 | _
        · exact na1 ⟨h00, h22⟩
        · rcases hc2 with h02 | h20
          · exact na3 ⟨h01, prime_dvd_third_leg_of_three_ap hp k02 h10 h02⟩
          · exact na4 ⟨h10, prime_dvd_third_leg_of_three_ap hp k20 h01 h20⟩
      · have h20 : p ∣ R.r20 := (odd_prime_two_of_three_ap hp hp2 k20 (Or.inl ⟨h01, h12⟩)).2.1
        rcases hc2 with h02 | _
        · exact na2 ⟨h02, h20⟩
        · rcases hc1 with h00 | h22
          · exact na3 ⟨h01, prime_dvd_third_leg_of_three_ap hp k00 h12 h00⟩
          · exact na4 ⟨prime_dvd_third_leg_of_three_ap hp k22 h01 h22, h12⟩
      · have h02 : p ∣ R.r02 := (odd_prime_two_of_three_ap hp hp2 k02 (Or.inl ⟨h10, h21⟩)).2.1
        rcases hc2 with _ | h20
        · rcases hc1 with h00 | h22
          · exact na4 ⟨h10, prime_dvd_third_leg_of_three_ap hp (by linarith [k00]) h21 h00⟩
          · exact na3 ⟨prime_dvd_third_leg_of_three_ap hp (by linarith [k22]) h10 h22, h21⟩
        · exact na2 ⟨h02, h20⟩
      · have h00 : p ∣ R.r00 := (odd_prime_two_of_three_ap hp hp2 k00 (Or.inl ⟨h12, h21⟩)).2.1
        rcases hc1 with _ | h22
        · rcases hc2 with h02 | h20
          · exact na4 ⟨prime_dvd_third_leg_of_three_ap hp (by linarith [k02]) h21 h02, h12⟩
          · exact na3 ⟨prime_dvd_third_leg_of_three_ap hp (by linarith [k20]) h12 h20, h21⟩
        · exact na1 ⟨h00, h22⟩
    obtain ⟨b1, f1⟩ := pair_ite_le_one na1
    obtain ⟨b2, f2⟩ := pair_ite_le_one na2
    obtain ⟨b3, f3⟩ := pair_ite_le_one na3
    obtain ⟨b4, f4⟩ := pair_ite_le_one na4
    have hsum : countDvd p R =
        ((if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r22 then 1 else 0)) +
        ((if p ∣ R.r02 then 1 else 0) + (if p ∣ R.r20 then 1 else 0)) +
        ((if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r21 then 1 else 0)) +
        ((if p ∣ R.r10 then 1 else 0) + (if p ∣ R.r12 then 1 else 0)) := by
      unfold countDvd; simp only [h11, ite_false]; ring
    generalize (if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r22 then 1 else 0) = s1 at b1 f1 hsum
    generalize (if p ∣ R.r02 then 1 else 0) + (if p ∣ R.r20 then 1 else 0) = s2 at b2 f2 hsum
    generalize (if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r21 then 1 else 0) = s3 at b3 f3 hsum
    generalize (if p ∣ R.r10 then 1 else 0) + (if p ∣ R.r12 then 1 else 0) = s4 at b4 f4 hsum
    by_contra hgt
    exact no_all4 ⟨f1 (by omega), f2 (by omega), f3 (by omega), f4 (by omega)⟩

private theorem four_bits_sum_two {s1 s2 s3 s4 : ℕ} (b1 : s1 ≤ 1) (b2 : s2 ≤ 1)
    (b3 : s3 ≤ 1) (b4 : s4 ≤ 1) (h : s1 + s2 + s3 + s4 = 2) :
    (s1 = 1 ∧ s2 = 1 ∧ s3 = 0 ∧ s4 = 0) ∨
    (s1 = 1 ∧ s2 = 0 ∧ s3 = 1 ∧ s4 = 0) ∨
    (s1 = 1 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 1) ∨
    (s1 = 0 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 0) ∨
    (s1 = 0 ∧ s2 = 1 ∧ s3 = 0 ∧ s4 = 1) ∨
    (s1 = 0 ∧ s2 = 0 ∧ s3 = 1 ∧ s4 = 1) := by
  rcases (by omega : s1 = 0 ∨ s1 = 1) with rfl | rfl <;>
    rcases (by omega : s2 = 0 ∨ s2 = 1) with rfl | rfl <;>
    rcases (by omega : s3 = 0 ∨ s3 = 1) with rfl | rfl <;>
    rcases (by omega : s4 = 0 ∨ s4 = 1) with rfl | rfl <;> simp_all

/-- **Exact `{0, 1, 3}` Multiplicity Dichotomy for `p ≢ 1 (mod 24)`**: For every prime `p` with
`p % 24 ≠ 1` (`7/8` of all primes, and every prime `p < 73`), `p` never divides `2` roots of a
primitive magic square of squares, so `countDvd p R ∈ ({0, 1, 3} : Set ℕ)`. -/
theorem rabern_countDvd_ne_two_of_mod_twenty_four_ne_one (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hp24 : p % 24 ≠ 1) :
    countDvd p R = 0 ∨ countDvd p R = 1 ∨ countDvd p R = 3 := by
  obtain ⟨hle3, h0_sp⟩ := rabern_countDvd_le_three R hpos hprim hmag hp
  suffices hne2 : countDvd p R ≠ 2 by omega
  intro heq2
  by_cases hsp : p = 2 ∨ p % 8 = 3
  · have := h0_sp hsp; omega
  push_neg at hsp
  obtain ⟨hp2, _⟩ := hsp
  rcases hmag.1 with ⟨M, hM⟩
  obtain ⟨⟨c1, c2, c3, c4⟩, ⟨k00, k02, k20, k22⟩, -⟩ := magic_root_line_identities R hM
  by_cases h11 : p ∣ R.r11
  · have eq1 : p ∣ R.r00 ↔ p ∣ R.r22 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c1 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c1]) h h11⟩
    have eq2 : p ∣ R.r02 ↔ p ∣ R.r20 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c2 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c2]) h h11⟩
    have eq3 : p ∣ R.r01 ↔ p ∣ R.r21 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c3 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c3]) h h11⟩
    have eq4 : p ∣ R.r10 ↔ p ∣ R.r12 :=
      ⟨fun h => prime_dvd_third_leg_of_three_ap hp c4 h h11,
       fun h => prime_dvd_third_leg_of_three_ap hp (by linarith [c4]) h h11⟩
    have hodd_cnt : countDvd p R = 1 + 2 *
        ((if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r02 then 1 else 0) +
         (if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r10 then 1 else 0)) := by
      unfold countDvd
      simp only [h11, ← eq1, ← eq2, ← eq3, ← eq4, ite_true]
      ring
    generalize ((if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r02 then 1 else 0) +
        (if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r10 then 1 else 0)) = u at hodd_cnt
    omega
  · have hno_out2 : ¬ OuterLineHasTwoDvd p R := fun h2 =>
      hp24 (rabern_outer_line_two_dvd_imp_mod_twenty_four_eq_one R hpos hprim hmag hp h2)
    have na1 : ¬ (p ∣ R.r00 ∧ p ∣ R.r22) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c1 (Or.inl h)).2.1
    have na2 : ¬ (p ∣ R.r02 ∧ p ∣ R.r20) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c2 (Or.inl h)).2.1
    have na3 : ¬ (p ∣ R.r01 ∧ p ∣ R.r21) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c3 (Or.inl h)).2.1
    have na4 : ¬ (p ∣ R.r10 ∧ p ∣ R.r12) := fun h =>
      h11 (odd_prime_two_of_three_ap hp hp2 c4 (Or.inl h)).2.1
    have three_of_adj : ∀ {x y z : ℕ}, (x : ℤ) ^ 2 + (z : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 →
        ((p ∣ x ∧ p ∣ z) ∨ (p ∣ x ∧ p ∣ y) ∨ (p ∣ y ∧ p ∣ z)) → p ∣ x ∧ p ∣ y ∧ p ∣ z :=
      fun hap h2 => odd_prime_two_of_three_ap hp hp2 hap h2
    obtain ⟨b1, f1⟩ := pair_ite_le_one na1
    obtain ⟨b2, f2⟩ := pair_ite_le_one na2
    obtain ⟨b3, f3⟩ := pair_ite_le_one na3
    obtain ⟨b4, f4⟩ := pair_ite_le_one na4
    have hsum : countDvd p R =
        ((if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r22 then 1 else 0)) +
        ((if p ∣ R.r02 then 1 else 0) + (if p ∣ R.r20 then 1 else 0)) +
        ((if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r21 then 1 else 0)) +
        ((if p ∣ R.r10 then 1 else 0) + (if p ∣ R.r12 then 1 else 0)) := by
      unfold countDvd; simp only [h11, ite_false]; ring
    have pos_of_dvd1 : (p ∣ R.r00 ∨ p ∣ R.r22) →
        1 ≤ (if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r22 then 1 else 0) := by
      rintro (h | h) <;> simp [h]
    have pos_of_dvd2 : (p ∣ R.r02 ∨ p ∣ R.r20) →
        1 ≤ (if p ∣ R.r02 then 1 else 0) + (if p ∣ R.r20 then 1 else 0) := by
      rintro (h | h) <;> simp [h]
    have pos_of_dvd3 : (p ∣ R.r01 ∨ p ∣ R.r21) →
        1 ≤ (if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r21 then 1 else 0) := by
      rintro (h | h) <;> simp [h]
    have pos_of_dvd4 : (p ∣ R.r10 ∨ p ∣ R.r12) →
        1 ≤ (if p ∣ R.r10 then 1 else 0) + (if p ∣ R.r12 then 1 else 0) := by
      rintro (h | h) <;> simp [h]
    generalize (if p ∣ R.r00 then 1 else 0) + (if p ∣ R.r22 then 1 else 0) = s1 at b1 f1 hsum pos_of_dvd1
    generalize (if p ∣ R.r02 then 1 else 0) + (if p ∣ R.r20 then 1 else 0) = s2 at b2 f2 hsum pos_of_dvd2
    generalize (if p ∣ R.r01 then 1 else 0) + (if p ∣ R.r21 then 1 else 0) = s3 at b3 f3 hsum pos_of_dvd3
    generalize (if p ∣ R.r10 then 1 else 0) + (if p ∣ R.r12 then 1 else 0) = s4 at b4 f4 hsum pos_of_dvd4
    rcases four_bits_sum_two b1 b2 b3 b4 (by omega) with
      ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
      ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · -- `s1 = 1, s2 = 1`: two adjacent corners on an outer line!
      rcases f1 e1 with h00 | h22 <;> rcases f2 e2 with h02 | h20
      · exact hno_out2 (Or.inl (Or.inr (Or.inl ⟨h00, h02⟩)))
      · exact hno_out2 (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨h00, h20⟩)))))
      · exact hno_out2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h02, h22⟩)))))
      · exact hno_out2 (Or.inr (Or.inl (Or.inr (Or.inl ⟨h20, h22⟩))))
    · -- `s1 = 1, s3 = 1, s4 = 0`: either same outer row or `k00`/`k22` forces `s4 ≥ 1`!
      rcases f1 e1 with h00 | h22 <;> rcases f3 e3 with h01 | h21
      · exact hno_out2 (Or.inl (Or.inl ⟨h00, h01⟩))
      · have := pos_of_dvd4 (Or.inr (prime_dvd_third_leg_of_three_ap hp (by linarith [k00]) h21 h00)); omega
      · have := pos_of_dvd4 (Or.inl (prime_dvd_third_leg_of_three_ap hp k22 h01 h22)); omega
      · exact hno_out2 (Or.inr (Or.inl (Or.inr (Or.inr ⟨h21, h22⟩))))
    · -- `s1 = 1, s4 = 1, s3 = 0`: either same outer col or `k00`/`k22` forces `s3 ≥ 1`!
      rcases f1 e1 with h00 | h22 <;> rcases f4 e4 with h10 | h12
      · exact hno_out2 (Or.inr (Or.inr (Or.inl (Or.inl ⟨h00, h10⟩))))
      · have := pos_of_dvd3 (Or.inr (prime_dvd_third_leg_of_three_ap hp k00 h12 h00)); omega
      · have := pos_of_dvd3 (Or.inl (prime_dvd_third_leg_of_three_ap hp (by linarith [k22]) h10 h22)); omega
      · exact hno_out2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h12, h22⟩)))))
    · -- `s2 = 1, s3 = 1, s4 = 0`: either same outer row or `k02`/`k20` forces `s4 ≥ 1`!
      rcases f2 e2 with h02 | h20 <;> rcases f3 e3 with h01 | h21
      · exact hno_out2 (Or.inl (Or.inr (Or.inr ⟨h01, h02⟩)))
      · have := pos_of_dvd4 (Or.inl (prime_dvd_third_leg_of_three_ap hp (by linarith [k02]) h21 h02)); omega
      · have := pos_of_dvd4 (Or.inr (prime_dvd_third_leg_of_three_ap hp k20 h01 h20)); omega
      · exact hno_out2 (Or.inr (Or.inl (Or.inl ⟨h20, h21⟩)))
    · -- `s2 = 1, s4 = 1, s3 = 0`: either same outer col or `k02`/`k20` forces `s3 ≥ 1`!
      rcases f2 e2 with h02 | h20 <;> rcases f4 e4 with h10 | h12
      · have := pos_of_dvd3 (Or.inr (prime_dvd_third_leg_of_three_ap hp k02 h10 h02)); omega
      · exact hno_out2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h02, h12⟩))))
      · exact hno_out2 (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨h10, h20⟩)))))
      · have := pos_of_dvd3 (Or.inl (prime_dvd_third_leg_of_three_ap hp (by linarith [k20]) h12 h20)); omega
    · -- `s3 = 1, s4 = 1, s1 = 0, s2 = 0`: adjacent edges force a corner via `k00..k22`!
      rcases f3 e3 with h01 | h21 <;> rcases f4 e4 with h10 | h12
      · have := pos_of_dvd1 (Or.inr (three_of_adj k22 (Or.inl ⟨h01, h10⟩)).2.1); omega
      · have := pos_of_dvd2 (Or.inr (three_of_adj k20 (Or.inl ⟨h01, h12⟩)).2.1); omega
      · have := pos_of_dvd2 (Or.inl (three_of_adj k02 (Or.inl ⟨h10, h21⟩)).2.1); omega
      · have := pos_of_dvd1 (Or.inl (three_of_adj k00 (Or.inl ⟨h12, h21⟩)).2.1); omega

/-! ### Section 5: Master Rabern Entry-Divisibility Summary -/

/-- **Master Entry-Position Prime Divisibility & Line-Propagation Theorem (Rabern 2003 + Extensions)**:
On any primitive positive magic square of squares `R`:
1. All `9` roots are odd (`r % 2 = 1`), `R.r11 % 4 = 1`, and **all `4` middle-side (edge) roots
   satisfy `r % 8 = 1 ∨ r % 8 = 7`**.
2. Center primes satisfy `p % 4 = 1`; middle-side primes satisfy `p % 8 ∈ {1, 7}` (no `5 mod 8`
   prime ever divides an edge root); corner primes satisfy `p % 8 ∈ {1, 5, 7}`; and `3 mod 8`
   primes divide no root.
3. No prime `p` divides all `3` roots of an outer row or column; dividing `2` roots on an outer
   row or column requires `p % 24 = 1`; every prime divides at most `3` roots (`countDvd p R ≤ 3`);
   and every prime `p ≢ 1 (mod 24)` satisfies `countDvd p R ∈ {0, 1, 3}`. -/
theorem rabern_entry_divisibility_summary (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r11 % 4 = 1 ∧
    ((R.r01 % 8 = 1 ∨ R.r01 % 8 = 7) ∧ (R.r10 % 8 = 1 ∨ R.r10 % 8 = 7) ∧
     (R.r12 % 8 = 1 ∨ R.r12 % 8 = 7) ∧ (R.r21 % 8 = 1 ∨ R.r21 % 8 = 7)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
    (∀ p : ℕ, Nat.Prime p → (p ∣ R.r01 ∨ p ∣ R.r10 ∨ p ∣ R.r12 ∨ p ∣ R.r21) →
      p % 8 = 1 ∨ p % 8 = 7) ∧
    (∀ p : ℕ, Nat.Prime p → (p ∣ R.r00 ∨ p ∣ R.r02 ∨ p ∣ R.r20 ∨ p ∣ R.r22) →
      p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7) ∧
    (∀ p : ℕ, Nat.Prime p → countDvd p R ≤ 3) ∧
    (∀ p : ℕ, Nat.Prime p → p % 24 ≠ 1 →
      countDvd p R = 0 ∨ countDvd p R = 1 ∨ countDvd p R = 3) := by
  exact ⟨(rabern_primitive_center_primes_one_mod_four R hpos hprim hmag).2,
    rabern_primitive_edge_roots_mod_eight R hpos hprim hmag,
    (rabern_primitive_center_primes_one_mod_four R hpos hprim hmag).1,
    fun p hp hd => rabern_primitive_edge_prime_mod_eight R hpos hprim hmag hp hd,
    fun p hp hd => rabern_primitive_corner_prime_mod_eight R hpos hprim hmag hp hd,
    fun p hp => (rabern_countDvd_le_three R hpos hprim hmag hp).1,
    fun p hp hp24 => rabern_countDvd_ne_two_of_mod_twenty_four_ne_one R hpos hprim hmag hp hp24⟩

end MagicSquared.Modular.RabernEntryDivisibility
