import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Elliptic.HomogeneousTwoCover
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Elliptic.SimultaneousSelmerConditions
import MagicSquared.Descent.PellCornerAndEdgeEquations
import MagicSquared.Descent.P2QAntipodalGCDRigidity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reduced Pell Quotients, Zero-Cancellation `[2]`-Duplication Weil Heights, and `p ^ a * q ^ b` Rigidity

Completing Wave-5 Frontier Path `P019` (item 3: multiplicative height and Pell-discriminant descent
bounds) and bridging to `P018` (`c = p ^ a * q ^ b` and arbitrary prime support), we establish:

1. **Universal Reduced-Pell Quotient Bound & Four-Chord Height Sandwich**:
   - In every non-trivial natural-number 3-AP of squares `r ^ 2 + r' ^ 2 = 2 * c ^ 2` (`0 < r < r'`),
     the GCD-reduced center `c / Nat.gcd c r` satisfies `5 ≤ c / Nat.gcd c r` (`5 * g ≤ c`).
   - Across any `R : RootSquare3x3` (`R.AllPos`, `IsMagicSquareOfSquares R.toSquare`), every
     `g ∈ antipodalGCDList R` satisfies `5 * g ≤ R.r11`, and the 4-chord sum product `chordProd R`
     satisfies the sharp archimedean height sandwich `4 * R.r11 ^ 4 < chordProd R < 16 * R.r11 ^ 4`.
2. **Exact `[2]`-Preimage Height Band & Zero-Cancellation `[2]`-Duplication Weil Height**:
   - Every positive integer 2-covering `(x, c, z)` (`x ≠ z`) has `[2]`-preimage abscissa
     `2 * c ^ 2 + 2 * c < halfPointX c x z < 4 * c ^ 2`, giving `16 * c ^ 8 < halfAbscissaProd R < 256 * c ^ 8`.
   - On every odd coprime positive 3-AP (`x ^ 2 + z ^ 2 = 2 * c ^ 2`, `c % 2 = 1`, `Nat.Coprime c x`,
     `d = c ^ 2 - x ^ 2`), we have `8 ∣ d` and **exact lowest-terms coprimality**
     `Nat.Coprime ((c ^ 4 + d ^ 2) ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2)` for `X2 d (c ^ 2) (c * x * z)`,
     with exact multiplicative Weil height `max ((c ^ 4 + d ^ 2) ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2) = (c ^ 4 + d ^ 2) ^ 2`.
3. **Global 4-Curve Multiplicative Weil Height Product & Pell-Discriminant Step Divisor on Primitives**:
   - On any primitive magic square of squares `R` with `G = (antipodalGCDList R).prod`, all 4 reduced
     `[2]`-duplication abscissas are in lowest terms, `4096 * G ^ 2 ∣ (u * v * (u + v) * (u - v)).natAbs`,
     and the 4-curve Weil height product satisfies `(c / G) ^ 8 * c ^ 24 < reducedDupHeightProd R < 256 * (c / G) ^ 8 * c ^ 24`
     (in particular `c ^ 24 < reducedDupHeightProd R`).
4. **Universal `c = p ^ a * q ^ b` (`∀ a, b ≥ 1`) Exact `[1, 1, p ^ i, q ^ j]` Permutation**:
   - On any primitive `R` with `R.r11 = p ^ a * q ^ b` (`p ≠ q` primes, `1 ≤ a`, `1 ≤ b`), there exist
     `1 ≤ i ≤ a` and `1 ≤ j ≤ b` with `¬ (i = a ∧ j = b)` and `(antipodalGCDList R).Perm [1, 1, p ^ i, q ^ j]`,
     forcing `4096 * p ^ (2 * i) * q ^ (2 * j) ∣ (u * v * (u + v) * (u - v)).natAbs` and
     `5 ^ 8 * c ^ 24 < (p ^ (a - i) * q ^ (b - j)) ^ 8 * c ^ 24 < reducedDupHeightProd R`
     (`p ^ 56 * q ^ 24 < reducedDupHeightProd R` on `c = p ^ 2 * q`).
-/

namespace MagicSquared.Descent.ReducedPellAndDuplicationHeight

open RootSquare3x3
open MagicSquared.Elliptic.HomogeneousTwoCover
open MagicSquared.Elliptic.DuplicationFormula
open MagicSquared.Elliptic.SimultaneousSelmerConditions
open MagicSquared.Descent.PellCornerAndEdgeEquations
open MagicSquared.Descent.P2QAntipodalGCDRigidity

/-! ### Section 1: Universal Reduced-Pell Quotient Bound (`5 ≤ c / g`) & Four-Chord Product -/

private theorem nat_lt_of_sq_lt {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge
  have hle : b ≤ a := Nat.le_of_not_lt hge
  have hsq : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hle 2
  omega

private theorem five_le_of_ap_sq_lt {x c z : ℕ} (hx : 0 < x) (hxc : x < c) (hcz : c < z)
    (hap : x ^ 2 + z ^ 2 = 2 * c ^ 2) : 5 ≤ c := by
  by_contra hlt5
  have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases hc_cases with rfl | rfl | rfl
  · have hx1 : x = 1 := by omega
    rw [hx1] at hap
    rcases (by omega : z = 3 ∨ 4 ≤ z) with rfl | hz4
    · omega
    · have : 16 ≤ z ^ 2 := Nat.pow_le_pow_left hz4 2; omega
  · rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl
    · rcases (by omega : z = 4 ∨ 5 ≤ z) with rfl | hz5
      · omega
      · have : 25 ≤ z ^ 2 := Nat.pow_le_pow_left hz5 2; omega
    · rcases (by omega : z = 4 ∨ 5 ≤ z) with rfl | hz5
      · omega
      · have : 25 ≤ z ^ 2 := Nat.pow_le_pow_left hz5 2; omega
  · rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl
    · rcases (by omega : z = 5 ∨ 6 ≤ z) with rfl | hz6
      · omega
      · have : 36 ≤ z ^ 2 := Nat.pow_le_pow_left hz6 2; omega
    · rcases (by omega : z = 5 ∨ 6 ≤ z) with rfl | hz6
      · omega
      · have : 36 ≤ z ^ 2 := Nat.pow_le_pow_left hz6 2; omega
    · rcases (by omega : z = 5 ∨ 6 ≤ z) with rfl | hz6
      · omega
      · have : 36 ≤ z ^ 2 := Nat.pow_le_pow_left hz6 2; omega

/-- In any non-trivial natural-number 3-AP of squares `r ^ 2 + r' ^ 2 = 2 * c ^ 2` with `0 < r < r'`,
dividing by `g = Nat.gcd c r` yields a pairwise-coprime 3-AP `(r / g, c / g, r' / g)` with
`5 ≤ c / g` and `5 * g ≤ c`. -/
theorem reduced_pell_center_ge_five {r r' c : ℕ} (hr : 0 < r) (hrr' : r < r')
    (hap : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    let g := Nat.gcd c r
    0 < g ∧ 5 ≤ c / g ∧ 5 * g ≤ c ∧ g < c ∧
    0 < r / g ∧ r / g < c / g ∧ c / g < r' / g ∧
    (r / g) ^ 2 + (r' / g) ^ 2 = 2 * (c / g) ^ 2 ∧
    Nat.Coprime (c / g) (r / g) ∧ Nat.Coprime (r' / g) (r / g) ∧ Nat.Coprime (c / g) (r' / g) := by
  dsimp only
  obtain ⟨hg_pos, hg_rr', hg_cr', hpellZ, hcop_cr, hcop_r'r, hcop_cr'⟩ := reduced_pell_of_ap_sq hr hap
  have hap_redZ : ((r / Nat.gcd c r : ℕ) : ℤ) ^ 2 + ((r' / Nat.gcd c r : ℕ) : ℤ) ^ 2 =
      2 * ((c / Nat.gcd c r : ℕ) : ℤ) ^ 2 := by linarith
  have hap_red : (r / Nat.gcd c r) ^ 2 + (r' / Nat.gcd c r) ^ 2 = 2 * (c / Nat.gcd c r) ^ 2 := by
    exact_mod_cast hap_redZ
  have hdr : Nat.gcd c r ∣ r := Nat.gcd_dvd_right c r
  have hdc : Nat.gcd c r ∣ c := Nat.gcd_dvd_left c r
  have hdr' : Nat.gcd c r ∣ r' := by rw [hg_cr']; exact Nat.gcd_dvd_right c r'
  have hrc : r < c := nat_lt_of_sq_lt (by nlinarith)
  have hcr' : c < r' := nat_lt_of_sq_lt (by nlinarith)
  have hx_mul : (r / Nat.gcd c r) * Nat.gcd c r = r := Nat.div_mul_cancel hdr
  have hc_mul : (c / Nat.gcd c r) * Nat.gcd c r = c := Nat.div_mul_cancel hdc
  have hz_mul : (r' / Nat.gcd c r) * Nat.gcd c r = r' := Nat.div_mul_cancel hdr'
  have hx'_pos : 0 < r / Nat.gcd c r :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hx_mul; omega
  have hxc' : r / Nat.gcd c r < c / Nat.gcd c r :=
    lt_of_mul_lt_mul_right (by rw [hx_mul, hc_mul]; exact hrc) (Nat.zero_le _)
  have hcz' : c / Nat.gcd c r < r' / Nat.gcd c r :=
    lt_of_mul_lt_mul_right (by rw [hc_mul, hz_mul]; exact hcr') (Nat.zero_le _)
  have hc'_ge5 : 5 ≤ c / Nat.gcd c r := five_le_of_ap_sq_lt hx'_pos hxc' hcz' hap_red
  have h5g : 5 * Nat.gcd c r ≤ c := by
    calc 5 * Nat.gcd c r ≤ (c / Nat.gcd c r) * Nat.gcd c r := Nat.mul_le_mul_right _ hc'_ge5
      _ = c := hc_mul
  exact ⟨hg_pos, hc'_ge5, h5g, by omega, hx'_pos, hxc', hcz', hap_red, hcop_cr, hcop_r'r, hcop_cr'⟩

private theorem antipodal_roots_ne_of_magic (R : RootSquare3x3)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r00 ≠ R.r22 ∧ R.r02 ≠ R.r20 ∧ R.r21 ≠ R.r01 ∧ R.r12 ≠ R.r10 := by
  have hnd : R.toSquare.toList.Nodup := hmag.2.1
  dsimp [Square3x3.toList, RootSquare3x3.toSquare] at hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  refine ⟨fun h => hnd.1.2.2.2.2.2.2.2 (congrArg (fun n : ℕ => (n : ℤ) ^ 2) h),
    fun h => hnd.2.2.1.2.2.2.1 (congrArg (fun n : ℕ => (n : ℤ) ^ 2) h),
    fun h => hnd.2.1.2.2.2.2.2.1 (congrArg (fun n : ℕ => (n : ℤ) ^ 2) h.symm),
    fun h => hnd.2.2.2.1.2.1 (congrArg (fun n : ℕ => (n : ℤ) ^ 2) h.symm)⟩

private theorem five_mul_gcd_le_of_ap_ne {r r' c : ℕ} (hr : 0 < r) (hr' : 0 < r') (hne : r ≠ r')
    (hap : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    5 * Nat.gcd r' r ≤ c ∧ 5 ≤ c / Nat.gcd r' r := by
  obtain ⟨h1, h2, _⟩ := ap_sq_gcd_eq hap
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨_, hdiv, hmul, _⟩ := reduced_pell_center_ge_five hr hlt hap
    rw [h1]; exact ⟨hmul, hdiv⟩
  · have hap' : r' ^ 2 + r ^ 2 = 2 * c ^ 2 := by linarith
    obtain ⟨_, hdiv, hmul, _⟩ := reduced_pell_center_ge_five hr' hgt hap'
    rw [h2]; exact ⟨hmul, hdiv⟩

/-- For **every** `R : RootSquare3x3` (`R.AllPos`, `IsMagicSquareOfSquares R.toSquare`), each of the
4 antipodal GCDs satisfies `5 * g ≤ R.r11` and `5 ≤ R.r11 / g` (with no primitivity assumption). -/
theorem four_antipodal_gcds_five_mul_le_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    ∀ g ∈ antipodalGCDList R, 5 * g ≤ R.r11 ∧ 5 ≤ R.r11 / g ∧ g < R.r11 := by
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  obtain ⟨ne1, ne2, ne3, ne4⟩ := antipodal_roots_ne_of_magic R hmag
  intro g hg
  simp only [antipodalGCDList, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · obtain ⟨hm, hd⟩ := five_mul_gcd_le_of_ap_ne hpos.1 hpos.2.2.2.2.2.2.2.2 ne1 h1
    have hgpos : 0 < Nat.gcd R.r22 R.r00 := Nat.gcd_pos_of_pos_right _ hpos.1
    exact ⟨hm, hd, by omega⟩
  · obtain ⟨hm, hd⟩ := five_mul_gcd_le_of_ap_ne hpos.2.2.1 hpos.2.2.2.2.2.2.1 ne2 h2
    have hgpos : 0 < Nat.gcd R.r20 R.r02 := Nat.gcd_pos_of_pos_right _ hpos.2.2.1
    exact ⟨hm, hd, by omega⟩
  · obtain ⟨hm, hd⟩ := five_mul_gcd_le_of_ap_ne hpos.2.2.2.2.2.2.2.1 hpos.2.1 ne3 h3
    have hgpos : 0 < Nat.gcd R.r01 R.r21 := Nat.gcd_pos_of_pos_right _ hpos.2.2.2.2.2.2.2.1
    exact ⟨hm, hd, by omega⟩
  · obtain ⟨hm, hd⟩ := five_mul_gcd_le_of_ap_ne hpos.2.2.2.2.2.1 hpos.2.2.2.1 ne4 h4
    have hgpos : 0 < Nat.gcd R.r10 R.r12 := Nat.gcd_pos_of_pos_right _ hpos.2.2.2.2.2.1
    exact ⟨hm, hd, by omega⟩

/-- Product of the four antipodal root-pair sums `(r22+r00)*(r20+r02)*(r01+r21)*(r10+r12)`. -/
def chordProd (R : RootSquare3x3) : ℕ :=
  (R.r22 + R.r00) * (R.r20 + R.r02) * (R.r01 + R.r21) * (R.r10 + R.r12)

private theorem chord_sum_sq_sandwich {r r' c : ℕ} (hr : 0 < r) (hr' : 0 < r') (hne : r ≠ r')
    (hap : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    2 * c ^ 2 < (r' + r) ^ 2 ∧ (r' + r) ^ 2 < 4 * c ^ 2 := by
  have hexp : (r' + r) ^ 2 = 2 * c ^ 2 + 2 * r * r' := by linear_combination hap
  have hpos_rr' : 0 < 2 * r * r' := Nat.mul_pos (Nat.mul_pos (by decide) hr) hr'
  have hZ : (r : ℤ) ^ 2 + (r' : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hap
  have hchordZ := (pell_and_chord_norm_of_ap_sq_int hZ).2.2
  have hdiff_pos : 0 < ((r' : ℤ) - (r : ℤ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
  have hltZ : ((r' : ℤ) + (r : ℤ)) ^ 2 < 4 * (c : ℤ) ^ 2 := by linarith
  exact ⟨by omega, by exact_mod_cast hltZ⟩

/-- **Four-Chord Multiplicative Height Sandwich**:
For every `R : RootSquare3x3` (`R.AllPos`, `IsMagicSquareOfSquares R.toSquare`),
`16 * R.r11 ^ 8 < (chordProd R) ^ 2 < 256 * R.r11 ^ 8` and `4 * R.r11 ^ 4 < chordProd R < 16 * R.r11 ^ 4`. -/
theorem four_chord_product_bounds (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    16 * R.r11 ^ 8 < (chordProd R) ^ 2 ∧
    (chordProd R) ^ 2 < 256 * R.r11 ^ 8 ∧
    4 * R.r11 ^ 4 < chordProd R ∧
    chordProd R < 16 * R.r11 ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  obtain ⟨ne1, ne2, ne3, ne4⟩ := antipodal_roots_ne_of_magic R hmag
  obtain ⟨l1, u1⟩ := chord_sum_sq_sandwich hpos.1 hpos.2.2.2.2.2.2.2.2 ne1 h1
  obtain ⟨l2, u2⟩ := chord_sum_sq_sandwich hpos.2.2.1 hpos.2.2.2.2.2.2.1 ne2 h2
  obtain ⟨l3, u3⟩ := chord_sum_sq_sandwich hpos.2.2.2.2.2.2.2.1 hpos.2.1 ne3 h3
  obtain ⟨l4, u4⟩ := chord_sum_sq_sandwich hpos.2.2.2.2.2.1 hpos.2.2.2.1 ne4 h4
  have hc_pos : 0 < 2 * R.r11 ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos hpos.2.2.2.2.1)
  have l12 : (2 * R.r11 ^ 2) * (2 * R.r11 ^ 2) < (R.r22 + R.r00) ^ 2 * (R.r20 + R.r02) ^ 2 :=
    Nat.mul_lt_mul'' l1 l2
  have l34 : (2 * R.r11 ^ 2) * (2 * R.r11 ^ 2) < (R.r01 + R.r21) ^ 2 * (R.r10 + R.r12) ^ 2 :=
    Nat.mul_lt_mul'' l3 l4
  have l_all := Nat.mul_lt_mul'' l12 l34
  have u12 := Nat.mul_lt_mul'' u1 u2
  have u34 := Nat.mul_lt_mul'' u3 u4
  have u_all := Nat.mul_lt_mul'' u12 u34
  have hsq_eq : (chordProd R) ^ 2 =
      ((R.r22 + R.r00) ^ 2 * (R.r20 + R.r02) ^ 2) * ((R.r01 + R.r21) ^ 2 * (R.r10 + R.r12) ^ 2) := by
    unfold chordProd; ring
  have hl_sq : 16 * R.r11 ^ 8 < (chordProd R) ^ 2 := by
    rw [hsq_eq]; calc 16 * R.r11 ^ 8 = ((2 * R.r11 ^ 2) * (2 * R.r11 ^ 2)) *
        ((2 * R.r11 ^ 2) * (2 * R.r11 ^ 2)) := by ring
      _ < _ := l_all
  have hu_sq : (chordProd R) ^ 2 < 256 * R.r11 ^ 8 := by
    rw [hsq_eq]; calc _ < ((4 * R.r11 ^ 2) * (4 * R.r11 ^ 2)) *
        ((4 * R.r11 ^ 2) * (4 * R.r11 ^ 2)) := u_all
      _ = 256 * R.r11 ^ 8 := by ring
  refine ⟨hl_sq, hu_sq, nat_lt_of_sq_lt ?_, nat_lt_of_sq_lt ?_⟩
  · calc (4 * R.r11 ^ 4) ^ 2 = 16 * R.r11 ^ 8 := by ring
      _ < (chordProd R) ^ 2 := hl_sq
  · calc (chordProd R) ^ 2 < 256 * R.r11 ^ 8 := hu_sq
      _ = (16 * R.r11 ^ 4) ^ 2 := by ring

/-! ### Section 2: `[2]`-Preimage Height Band & Reduced `[2]`-Duplication Coprimality -/

/-- Exact dyadic height band for the integral Bachet–Fermat `[2]`-preimage abscissa
`halfPointX c x z = (c + x) * (c + z)` of any non-trivial positive integer 2-covering:
`2 * c ^ 2 + 2 * c < halfPointX c x z < 4 * c ^ 2`. -/
theorem halfPointX_dyadic_height_band {d c x z : ℤ} (hcov : TwoCoverInt d c x z)
    (hc : 0 < c) (hx : 0 < x) (hz : 0 < z) (hne : x ≠ z) :
    2 * halfPointX c x z = (x + z) * (2 * c + x + z) ∧
    8 * c ^ 2 - 2 * halfPointX c x z = (2 * c - x - z) * (4 * c + x + z) ∧
    2 * c ^ 2 + 2 * c < halfPointX c x z ∧
    halfPointX c x z < 4 * c ^ 2 := by
  rcases hcov with ⟨hx_eq, hz_eq⟩
  have hap : x ^ 2 + z ^ 2 = 2 * c ^ 2 := by linarith
  have hid1 : 2 * halfPointX c x z = (x + z) * (2 * c + x + z) := by
    unfold halfPointX; linear_combination -hap
  have hid2 : 8 * c ^ 2 - 2 * halfPointX c x z = (2 * c - x - z) * (4 * c + x + z) := by
    unfold halfPointX; linear_combination hap
  have hchord : (x + z) ^ 2 + (z - x) ^ 2 = 4 * c ^ 2 := by linear_combination 2 * hap
  have hdiff_pos : 0 < (z - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  have hsum_lt : x + z < 2 * c := by nlinarith
  have hsum_gt : c + 2 ≤ x + z := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcz : c < z := by nlinarith
      omega
    · have hcx : c < x := by nlinarith
      omega
  have hlow : 2 * c ^ 2 + 2 * c < halfPointX c x z := by
    unfold halfPointX
    have hexp : (c + x) * (c + z) - (2 * c ^ 2 + 2 * c) = c * (x + z - c - 2) + x * z := by ring
    have h1 : 0 ≤ c * (x + z - c - 2) := mul_nonneg (le_of_lt hc) (by omega)
    have h2 : 0 < x * z := mul_pos hx hz
    linarith
  have hhigh : halfPointX c x z < 4 * c ^ 2 := by
    have hpos_rhs : 0 < (2 * c - x - z) * (4 * c + x + z) := mul_pos (by linarith) (by linarith)
    linarith
  exact ⟨hid1, hid2, hlow, hhigh⟩

/-- Product of the four integral `[2]`-preimage abscissas `X_1 * X_2 * X_3 * X_4` of `R`. -/
def halfAbscissaProd (R : RootSquare3x3) : ℕ :=
  ((R.r11 + R.r00) * (R.r11 + R.r22)) *
  ((R.r11 + R.r02) * (R.r11 + R.r20)) *
  ((R.r11 + R.r21) * (R.r11 + R.r01)) *
  ((R.r11 + R.r12) * (R.r11 + R.r10))

private theorem halfAbscissa_nat_bounds {r r' c : ℕ} (hr : 0 < r) (hr' : 0 < r')
    (hc : 0 < c) (hne : r ≠ r') (hap : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    2 * c ^ 2 < (c + r) * (c + r') ∧ (c + r) * (c + r') < 4 * c ^ 2 := by
  have hcov : TwoCoverInt ((r' : ℤ) ^ 2 - (c : ℤ) ^ 2) (c : ℤ) (r : ℤ) (r' : ℤ) := by
    have hapZ : (r : ℤ) ^ 2 + (r' : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hap
    exact ⟨by linarith, by ring⟩
  obtain ⟨_, _, hlowZ, hhighZ⟩ := halfPointX_dyadic_height_band hcov
    (by exact_mod_cast hc) (by exact_mod_cast hr) (by exact_mod_cast hr') (by exact_mod_cast hne)
  have hlowZ' : 2 * (c : ℤ) ^ 2 < ((c : ℤ) + (r : ℤ)) * ((c : ℤ) + (r' : ℤ)) := by
    unfold halfPointX at hlowZ
    have hcZ : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
    linarith
  have hhighZ' : ((c : ℤ) + (r : ℤ)) * ((c : ℤ) + (r' : ℤ)) < 4 * (c : ℤ) ^ 2 := by
    simpa [halfPointX] using hhighZ
  exact ⟨by exact_mod_cast hlowZ', by exact_mod_cast hhighZ'⟩

/-- Across all 4 congruent curves of `R`, the product of the integral `[2]`-preimage abscissas
satisfies `16 * R.r11 ^ 8 < halfAbscissaProd R < 256 * R.r11 ^ 8`. -/
theorem four_halfAbscissa_product_bounds (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    16 * R.r11 ^ 8 < halfAbscissaProd R ∧ halfAbscissaProd R < 256 * R.r11 ^ 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  obtain ⟨ne1, ne2, ne3, ne4⟩ := antipodal_roots_ne_of_magic R hmag
  have hc := hpos.2.2.2.2.1
  obtain ⟨l1, u1⟩ := halfAbscissa_nat_bounds hpos.1 hpos.2.2.2.2.2.2.2.2 hc ne1 h1
  obtain ⟨l2, u2⟩ := halfAbscissa_nat_bounds hpos.2.2.1 hpos.2.2.2.2.2.2.1 hc ne2 h2
  obtain ⟨l3, u3⟩ := halfAbscissa_nat_bounds hpos.2.2.2.2.2.2.2.1 hpos.2.1 hc ne3 h3
  obtain ⟨l4, u4⟩ := halfAbscissa_nat_bounds hpos.2.2.2.2.2.1 hpos.2.2.2.1 hc ne4 h4
  have l_all := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' l1 l2) (Nat.mul_lt_mul'' l3 l4)
  have u_all := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' u1 u2) (Nat.mul_lt_mul'' u3 u4)
  unfold halfAbscissaProd
  refine ⟨?_, ?_⟩
  · calc 16 * R.r11 ^ 8 = ((2 * R.r11 ^ 2) * (2 * R.r11 ^ 2)) *
        ((2 * R.r11 ^ 2) * (2 * R.r11 ^ 2)) := by ring
      _ < _ := by simpa [mul_assoc] using l_all
  · calc _ < ((4 * R.r11 ^ 2) * (4 * R.r11 ^ 2)) *
        ((4 * R.r11 ^ 2) * (4 * R.r11 ^ 2)) := by simpa [mul_assoc] using u_all
      _ = 256 * R.r11 ^ 8 := by ring

private theorem odd_nat_sq_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  set q := n / 2
  have hneq : n = 2 * q + 1 := by have hd := (Nat.div_add_mod n 2).symm; omega
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq0 | hq1
  · set k := q / 2
    have hqeq : q = 2 * k := by have hd := (Nat.div_add_mod q 2).symm; omega
    have hsq : n ^ 2 = 8 * (2 * k ^ 2 + k) + 1 := by rw [hneq, hqeq]; ring
    omega
  · set k := q / 2
    have hqeq : q = 2 * k + 1 := by have hd := (Nat.div_add_mod q 2).symm; omega
    have hsq : n ^ 2 = 8 * (2 * k ^ 2 + 3 * k + 1) + 1 := by rw [hneq, hqeq]; ring
    omega

private theorem both_odd_of_ap_sq_odd {x z c : ℕ} (hap : x ^ 2 + z ^ 2 = 2 * c ^ 2)
    (hc : c % 2 = 1) : x % 2 = 1 ∧ z % 2 = 1 := by
  have hc8 := odd_nat_sq_mod_eight hc
  have hmod4 : ∀ n : ℕ, n % 2 = 0 → n ^ 2 % 4 = 0 := fun n hn => by
    set k := n / 2
    have heq : n = 2 * k := by have hd := (Nat.div_add_mod n 2).symm; omega
    have hsq : n ^ 2 = 4 * k ^ 2 := by rw [heq]; ring
    omega
  have hmod4_odd : ∀ n : ℕ, n % 2 = 1 → n ^ 2 % 4 = 1 := fun n hn => by
    have h8 := odd_nat_sq_mod_eight hn; omega
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx0 | hx1 <;>
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with hz0 | hz1
  · have := hmod4 x hx0; have := hmod4 z hz0; omega
  · have := hmod4 x hx0; have := hmod4_odd z hz1; omega
  · have := hmod4_odd x hx1; have := hmod4 z hz0; omega
  · exact ⟨hx1, hz1⟩

/-- **Zero-Cancellation `[2]`-Duplication Multiplicative Weil Height Theorem**:
For any odd coprime positive 3-AP of squares (`0 < x < z`, `x ^ 2 + z ^ 2 = 2 * c ^ 2`,
`c % 2 = 1`, `Nat.Coprime c x`) with step `d = c ^ 2 - x ^ 2`:
1. `5 ≤ c`, `8 ∣ d`, and `(c ^ 4 + d ^ 2) % 2 = 1`;
2. `X2 (d : ℚ) ((c : ℚ) ^ 2) ((c : ℚ) * x * z) = ((c ^ 4 + d ^ 2) ^ 2 : ℚ) / (4 * c ^ 2 * x ^ 2 * z ^ 2)`;
3. `Nat.Coprime ((c ^ 4 + d ^ 2) ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2)` (exact lowest terms);
4. `4 * c ^ 2 * x ^ 2 * z ^ 2 < c ^ 8 < (c ^ 4 + d ^ 2) ^ 2 < 4 * c ^ 8`, so the exact
   multiplicative Weil height `max num den` equals `(c ^ 4 + d ^ 2) ^ 2`. -/
theorem reduced_duplication_abscissa_coprime {x c z : ℕ} (hx : 0 < x) (hxz : x < z)
    (hap : x ^ 2 + z ^ 2 = 2 * c ^ 2) (hc_odd : c % 2 = 1) (hcop : Nat.Coprime c x) :
    let d := c ^ 2 - x ^ 2
    5 ≤ c ∧ 0 < d ∧ d < c ^ 2 ∧ 8 ∣ d ∧ (c ^ 4 + d ^ 2) % 2 = 1 ∧
    Nat.Coprime ((c ^ 4 + d ^ 2) ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2) ∧
    4 * c ^ 2 * x ^ 2 * z ^ 2 < c ^ 8 ∧
    c ^ 8 < (c ^ 4 + d ^ 2) ^ 2 ∧
    (c ^ 4 + d ^ 2) ^ 2 < 4 * c ^ 8 ∧
    max ((c ^ 4 + d ^ 2) ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2) = (c ^ 4 + d ^ 2) ^ 2 ∧
    X2 (d : ℚ) ((c : ℚ) ^ 2) ((c : ℚ) * (x : ℚ) * (z : ℚ)) =
      (((c ^ 4 + d ^ 2) ^ 2 : ℕ) : ℚ) / ((4 * c ^ 2 * x ^ 2 * z ^ 2 : ℕ) : ℚ) := by
  dsimp only
  obtain ⟨_, hc5_div, _, _, _, hxc_div, hcz_div, _, _, _, _⟩ := reduced_pell_center_ge_five hx hxz hap
  simp only [hcop.gcd_eq_one, Nat.div_one] at hc5_div hxc_div hcz_div
  have hx_sq_lt : x ^ 2 < c ^ 2 := Nat.pow_lt_pow_left hxc_div (by decide)
  set d := c ^ 2 - x ^ 2
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hx_sq_lt
  have hc_sq_eq : x ^ 2 + d = c ^ 2 := Nat.add_sub_of_le (Nat.le_of_lt hx_sq_lt)
  have hz_sq_eq : c ^ 2 + d = z ^ 2 := by omega
  have hd_lt : d < c ^ 2 := by
    have hx_pos_sq : 0 < x ^ 2 := Nat.pow_pos hx
    omega
  obtain ⟨hx_odd, _hz_odd⟩ := both_odd_of_ap_sq_odd hap hc_odd
  have hc8 := odd_nat_sq_mod_eight hc_odd
  have hx8 := odd_nat_sq_mod_eight hx_odd
  have hd8 : 8 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
  have hc4_odd : c ^ 4 % 2 = 1 := by
    have hc4_eq : c ^ 4 = (c ^ 2) ^ 2 := by ring
    have hc2_odd : c ^ 2 % 2 = 1 := by omega
    have h8 := odd_nat_sq_mod_eight hc2_odd
    omega
  have hd2_even : d ^ 2 % 2 = 0 := by
    obtain ⟨k, hk⟩ := hd8
    have : d ^ 2 = 2 * (32 * k ^ 2) := by rw [hk]; ring
    omega
  have hnum_odd : (c ^ 4 + d ^ 2) % 2 = 1 := by omega
  have hxz_sq_add : x ^ 2 * z ^ 2 + d ^ 2 = c ^ 4 := by
    have hZ : (((x ^ 2 * z ^ 2 + d ^ 2 : ℕ) : ℤ)) = ((c ^ 4 : ℕ) : ℤ) := by
      have e1 : (x : ℤ) ^ 2 + (d : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast hc_sq_eq
      have e2 : (c : ℤ) ^ 2 + (d : ℤ) = (z : ℤ) ^ 2 := by exact_mod_cast hz_sq_eq
      push_cast; linear_combination ((c : ℤ) ^ 2 + (d : ℤ)) * e1 - (x : ℤ) ^ 2 * e2
    exact Int.ofNat.inj hZ
  have hcop_base : Nat.Coprime (c ^ 4 + d ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2) := by
    refine Nat.coprime_of_dvd fun p hp hp_num hp_den => ?_
    have hp_ne2 : p ≠ 2 := fun h2 => by rw [h2] at hp_num; obtain ⟨k, hk⟩ := hp_num; omega
    have hp2_cop : Nat.Coprime p 2 :=
      hp.coprime_iff_not_dvd.mpr fun hdv => hp_ne2 (le_antisymm (Nat.le_of_dvd (by decide) hdv) hp.two_le)
    have hnot_cd : ¬ (p ∣ c ∧ p ∣ d) := by
      rintro ⟨hpc, hpd⟩
      have hpx2 : p ∣ x ^ 2 := (Nat.dvd_add_left hpd).mp (hc_sq_eq.symm ▸ dvd_pow hpc (by decide))
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpc (hp.dvd_of_dvd_pow hpx2))
    have h4c2_xz : 4 * c ^ 2 * x ^ 2 * z ^ 2 = (4 * c ^ 2) * (x ^ 2 * z ^ 2) := by ring
    rw [h4c2_xz] at hp_den
    rcases hp.dvd_mul.mp hp_den with hp_4c2 | hp_xz
    · rcases hp.dvd_mul.mp hp_4c2 with hp4 | hpc2
      · have h22 : (4 : ℕ) = 2 ^ 2 := rfl
        rw [h22] at hp4
        exact hp_ne2 (le_antisymm (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hp4)) hp.two_le)
      · have hpc : p ∣ c := hp.dvd_of_dvd_pow hpc2
        have hpd2 : p ∣ d ^ 2 := (Nat.dvd_add_right (dvd_pow hpc (by decide))).mp hp_num
        exact hnot_cd ⟨hpc, hp.dvd_of_dvd_pow hpd2⟩
    · have hp_sum : p ∣ (c ^ 4 + d ^ 2) + x ^ 2 * z ^ 2 := Nat.dvd_add hp_num hp_xz
      have h2c4 : (c ^ 4 + d ^ 2) + x ^ 2 * z ^ 2 = 2 * c ^ 4 := by omega
      rw [h2c4] at hp_sum
      have hpc4 : p ∣ c ^ 4 := hp2_cop.dvd_of_dvd_mul_left hp_sum
      have hpc : p ∣ c := hp.dvd_of_dvd_pow hpc4
      have hpd2 : p ∣ d ^ 2 := (Nat.dvd_add_right hpc4).mp hp_num
      exact hnot_cd ⟨hpc, hp.dvd_of_dvd_pow hpd2⟩
  have hcop_sq : Nat.Coprime ((c ^ 4 + d ^ 2) ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2) :=
    (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mpr hcop_base
  have hden_lt_c8 : 4 * c ^ 2 * x ^ 2 * z ^ 2 < c ^ 8 := by
    have hxz_lt_c4 : x ^ 2 * z ^ 2 < c ^ 4 := by
      have hd2_pos : 0 < d ^ 2 := Nat.pow_pos hd_pos
      omega
    have hc2_pos : 0 < 4 * c ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have hlt1 : 4 * c ^ 2 * (x ^ 2 * z ^ 2) < 4 * c ^ 2 * c ^ 4 :=
      Nat.mul_lt_mul_of_pos_left hxz_lt_c4 hc2_pos
    have h4_lt_c2 : 4 < c ^ 2 :=
      lt_of_lt_of_le (by decide : 4 < 5 ^ 2) (Nat.pow_le_pow_left hc5_div 2)
    have hc6_pos : 0 < c ^ 6 := Nat.pow_pos (by omega)
    calc 4 * c ^ 2 * x ^ 2 * z ^ 2 = 4 * c ^ 2 * (x ^ 2 * z ^ 2) := by ring
      _ < 4 * c ^ 2 * c ^ 4 := hlt1
      _ = 4 * c ^ 6 := by ring
      _ < c ^ 2 * c ^ 6 := Nat.mul_lt_mul_of_pos_right h4_lt_c2 hc6_pos
      _ = c ^ 8 := by ring
  have hc8_lt_num : c ^ 8 < (c ^ 4 + d ^ 2) ^ 2 := by
    have hd2_pos : 0 < d ^ 2 := Nat.pow_pos hd_pos
    have hc4_lt : c ^ 4 < c ^ 4 + d ^ 2 := by omega
    calc c ^ 8 = (c ^ 4) ^ 2 := by ring
      _ < (c ^ 4 + d ^ 2) ^ 2 := Nat.pow_lt_pow_left hc4_lt (by decide)
  have hnum_lt_4c8 : (c ^ 4 + d ^ 2) ^ 2 < 4 * c ^ 8 := by
    have hd2_lt_c4 : d ^ 2 < c ^ 4 := by
      calc d ^ 2 < (c ^ 2) ^ 2 := Nat.pow_lt_pow_left hd_lt (by decide)
        _ = c ^ 4 := by ring
    have hsum_lt : c ^ 4 + d ^ 2 < 2 * c ^ 4 := by omega
    calc (c ^ 4 + d ^ 2) ^ 2 < (2 * c ^ 4) ^ 2 := Nat.pow_lt_pow_left hsum_lt (by decide)
      _ = 4 * c ^ 8 := by ring
  have hmax : max ((c ^ 4 + d ^ 2) ^ 2) (4 * c ^ 2 * x ^ 2 * z ^ 2) = (c ^ 4 + d ^ 2) ^ 2 :=
    Nat.max_eq_left (Nat.le_of_lt (lt_trans hden_lt_c8 hc8_lt_num))
  have hX2 : X2 (d : ℚ) ((c : ℚ) ^ 2) ((c : ℚ) * (x : ℚ) * (z : ℚ)) =
      (((c ^ 4 + d ^ 2) ^ 2 : ℕ) : ℚ) / ((4 * c ^ 2 * x ^ 2 * z ^ 2 : ℕ) : ℚ) := by
    unfold X2
    push_cast
    congr 1 <;> ring
  exact ⟨hc5_div, hd_pos, hd_lt, hd8, hnum_odd, hcop_sq, hden_lt_c8, hc8_lt_num,
    hnum_lt_4c8, hmax, hX2⟩

/-! ### Section 3: Global 4-Curve Multiplicative Weil Height Product & Step Divisor on Primitives -/

/-- GCD-reduced center `c / Nat.gcd r' r` of an antipodal root pair `(r, r')`. -/
def reducedCenterNat (c r r' : ℕ) : ℕ :=
  c / Nat.gcd r' r

/-- GCD-reduced positive step `|(r' : ℤ) ^ 2 - (c : ℤ) ^ 2| / (Nat.gcd r' r) ^ 2`. -/
def reducedStepNat (c r r' : ℕ) : ℕ :=
  ((r' : ℤ) ^ 2 - (c : ℤ) ^ 2).natAbs / (Nat.gcd r' r) ^ 2

/-- Exact reduced `[2]`-duplication multiplicative Weil height `(c' ^ 4 + d' ^ 2) ^ 2` of `(r, c, r')`. -/
def reducedDupWeilHeight (c r r' : ℕ) : ℕ :=
  (reducedCenterNat c r r' ^ 4 + reducedStepNat c r r' ^ 2) ^ 2

/-- Product of the four reduced `[2]`-duplication multiplicative Weil heights across `R`. -/
def reducedDupHeightProd (R : RootSquare3x3) : ℕ :=
  reducedDupWeilHeight R.r11 R.r00 R.r22 *
  reducedDupWeilHeight R.r11 R.r02 R.r20 *
  reducedDupWeilHeight R.r11 R.r21 R.r01 *
  reducedDupWeilHeight R.r11 R.r12 R.r10

private theorem sq_diff_factor_upper {x' z' c' g r' c : ℕ}
    (hz_mul : z' * g = r') (hc_mul : c' * g = c) (hap' : x' ^ 2 + z' ^ 2 = 2 * c' ^ 2)
    (hxc' : x' < c') : r' ^ 2 - c ^ 2 = g ^ 2 * (c' ^ 2 - x' ^ 2) := by
  have hx_le : x' ^ 2 ≤ c' ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hxc') 2
  have hcz_sq : z' ^ 2 - c' ^ 2 = c' ^ 2 - x' ^ 2 := by omega
  have h1 : r' ^ 2 - c ^ 2 = (z' ^ 2 - c' ^ 2) * g ^ 2 := by
    rw [← hz_mul, ← hc_mul]
    have hmul1 : (z' * g) ^ 2 = z' ^ 2 * g ^ 2 := by ring
    have hmul2 : (c' * g) ^ 2 = c' ^ 2 * g ^ 2 := by ring
    rw [hmul1, hmul2, ← Nat.sub_mul]
  rw [h1, hcz_sq, mul_comm]

private theorem sq_diff_factor_lower {x' c' g r' c : ℕ}
    (hx_mul : x' * g = r') (hc_mul : c' * g = c) :
    c ^ 2 - r' ^ 2 = g ^ 2 * (c' ^ 2 - x' ^ 2) := by
  rw [← hx_mul, ← hc_mul]
  have hmul1 : (c' * g) ^ 2 = c' ^ 2 * g ^ 2 := by ring
  have hmul2 : (x' * g) ^ 2 = x' ^ 2 * g ^ 2 := by ring
  rw [hmul1, hmul2, ← Nat.sub_mul, mul_comm]

private theorem odd_quot_of_mul_odd {q g c : ℕ} (hmul : q * g = c) (hc_odd : c % 2 = 1) :
    q % 2 = 1 := by
  rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
  · exfalso; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    have : c = 2 * (k * g) := by rw [← hmul, hk]; ring
    omega
  · exact h1

private theorem reduced_pair_props {r r' c : ℕ} (hr : 0 < r) (hr' : 0 < r') (hne : r ≠ r')
    (hap : r ^ 2 + r' ^ 2 = 2 * c ^ 2) (hc_odd : c % 2 = 1) :
    let g := Nat.gcd r' r
    let c' := reducedCenterNat c r r'
    let d' := reducedStepNat c r r'
    let H := reducedDupWeilHeight c r r'
    g ∣ c ∧ c' * g = c ∧
    ((r' : ℤ) ^ 2 - (c : ℤ) ^ 2).natAbs = g ^ 2 * d' ∧
    8 ∣ d' ∧ 5 ≤ c' ∧
    c' ^ 8 < H ∧ H < 4 * c' ^ 8 ∧
    ∃ x' z' : ℕ, 0 < x' ∧ x' < z' ∧ x' ^ 2 + z' ^ 2 = 2 * c' ^ 2 ∧
      d' = c' ^ 2 - x' ^ 2 ∧
      Nat.Coprime ((c' ^ 4 + d' ^ 2) ^ 2) (4 * c' ^ 2 * x' ^ 2 * z' ^ 2) ∧
      max H (4 * c' ^ 2 * x' ^ 2 * z' ^ 2) = H := by
  dsimp only
  obtain ⟨hg_cr, hg_cr', _⟩ := ap_sq_gcd_eq hap
  have hdc : Nat.gcd r' r ∣ c := by rw [hg_cr]; exact Nat.gcd_dvd_left c r
  have hc'_mul : reducedCenterNat c r r' * Nat.gcd r' r = c := Nat.div_mul_cancel hdc
  have hc'_odd : reducedCenterNat c r r' % 2 = 1 := odd_quot_of_mul_odd hc'_mul hc_odd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcr' : c < r' := nat_lt_of_sq_lt (by nlinarith)
    obtain ⟨hg_pos, hc'5, _, _, hx'_pos, hxc', hcz', hap', hcop_cr, _, _⟩ :=
      reduced_pell_center_ge_five hr hlt hap
    rw [← hg_cr] at hc'5 hxc' hcz' hap' hcop_cr hx'_pos
    change 5 ≤ reducedCenterNat c r r' at hc'5
    have hxz' : r / Nat.gcd r' r < r' / Nat.gcd r' r := lt_trans hxc' hcz'
    obtain ⟨_, _, _, hd8, _, hcop_dup, _, hc8_lt, hlt_4c8, hmax, _⟩ :=
      reduced_duplication_abscissa_coprime hx'_pos hxz' hap' hc'_odd hcop_cr
    have hdr' : Nat.gcd r' r ∣ r' := Nat.gcd_dvd_left r' r
    have hstep_abs : ((r' : ℤ) ^ 2 - (c : ℤ) ^ 2).natAbs = r' ^ 2 - c ^ 2 := by
      have hle_sq : c ^ 2 ≤ r' ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hcr') 2
      have hZ : (r' : ℤ) ^ 2 - (c : ℤ) ^ 2 = ((r' ^ 2 - c ^ 2 : ℕ) : ℤ) :=
        (Int.ofNat_sub hle_sq).symm
      rw [hZ, Int.natAbs_ofNat]
    have hfactor : r' ^ 2 - c ^ 2 =
        (Nat.gcd r' r) ^ 2 * (reducedCenterNat c r r' ^ 2 - (r / Nat.gcd r' r) ^ 2) :=
      sq_diff_factor_upper (Nat.div_mul_cancel hdr') hc'_mul hap' hxc'
    have hd'_eq : reducedStepNat c r r' = reducedCenterNat c r r' ^ 2 - (r / Nat.gcd r' r) ^ 2 := by
      unfold reducedStepNat
      rw [hstep_abs, hfactor, Nat.mul_div_right _ (Nat.pow_pos (hg_cr ▸ hg_pos))]
    have hH_eq : reducedDupWeilHeight c r r' =
        (reducedCenterNat c r r' ^ 4 + (reducedCenterNat c r r' ^ 2 - (r / Nat.gcd r' r) ^ 2) ^ 2) ^ 2 := by
      unfold reducedDupWeilHeight; rw [hd'_eq]
    refine ⟨hdc, hc'_mul, by rw [hstep_abs, hfactor, hd'_eq], hd'_eq.symm ▸ hd8, hc'5,
      hH_eq.symm ▸ hc8_lt, hH_eq.symm ▸ hlt_4c8, r / Nat.gcd r' r, r' / Nat.gcd r' r,
      hx'_pos, hxz', hap', hd'_eq, hd'_eq.symm ▸ hcop_dup, ?_⟩
    rw [hH_eq]; exact hmax
  · have hr'c : r' < c := nat_lt_of_sq_lt (by nlinarith)
    have hap_symm : r' ^ 2 + r ^ 2 = 2 * c ^ 2 := by linarith
    obtain ⟨hg_pos, hc'5, _, _, hx'_pos, hxc', hcz', hap', hcop_cr', _, _⟩ :=
      reduced_pell_center_ge_five hr' hgt hap_symm
    rw [← hg_cr'] at hc'5 hxc' hcz' hap' hcop_cr' hx'_pos
    change 5 ≤ reducedCenterNat c r r' at hc'5
    have hxz' : r' / Nat.gcd r' r < r / Nat.gcd r' r := lt_trans hxc' hcz'
    obtain ⟨_, _, _, hd8, _, hcop_dup, _, hc8_lt, hlt_4c8, hmax, _⟩ :=
      reduced_duplication_abscissa_coprime hx'_pos hxz' hap' hc'_odd hcop_cr'
    have hdr' : Nat.gcd r' r ∣ r' := Nat.gcd_dvd_left r' r
    have hstep_abs : ((r' : ℤ) ^ 2 - (c : ℤ) ^ 2).natAbs = c ^ 2 - r' ^ 2 := by
      have hle_sq : r' ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hr'c) 2
      have hZ : (r' : ℤ) ^ 2 - (c : ℤ) ^ 2 = - (((c ^ 2 - r' ^ 2 : ℕ) : ℤ)) := by
        rw [Int.ofNat_sub hle_sq]; push_cast; ring
      rw [hZ, Int.natAbs_neg, Int.natAbs_ofNat]
    have hfactor : c ^ 2 - r' ^ 2 =
        (Nat.gcd r' r) ^ 2 * (reducedCenterNat c r r' ^ 2 - (r' / Nat.gcd r' r) ^ 2) :=
      sq_diff_factor_lower (Nat.div_mul_cancel hdr') hc'_mul
    have hd'_eq : reducedStepNat c r r' = reducedCenterNat c r r' ^ 2 - (r' / Nat.gcd r' r) ^ 2 := by
      unfold reducedStepNat
      rw [hstep_abs, hfactor, Nat.mul_div_right _ (Nat.pow_pos (hg_cr' ▸ hg_pos))]
    have hH_eq : reducedDupWeilHeight c r r' =
        (reducedCenterNat c r r' ^ 4 + (reducedCenterNat c r r' ^ 2 - (r' / Nat.gcd r' r) ^ 2) ^ 2) ^ 2 := by
      unfold reducedDupWeilHeight; rw [hd'_eq]
    refine ⟨hdc, hc'_mul, by rw [hstep_abs, hfactor, hd'_eq], hd'_eq.symm ▸ hd8, hc'5,
      hH_eq.symm ▸ hc8_lt, hH_eq.symm ▸ hlt_4c8, r' / Nat.gcd r' r, r / Nat.gcd r' r,
      hx'_pos, hxz', hap', hd'_eq, hd'_eq.symm ▸ hcop_dup, ?_⟩
    rw [hH_eq]; exact hmax

/-- **Global 4-Curve Multiplicative Weil Height Product & Pell-Discriminant Step Divisor Theorem**:
For any primitive magic square of squares `R` (`c = R.r11`, `G = (antipodalGCDList R).prod`):
1. `G ∣ c` and `1 ≤ c / G`;
2. `4096 * G ^ 2 ∣ ((R.toSquare.a22 - R.toSquare.a11) * (R.toSquare.a20 - R.toSquare.a11) *
   ((R.toSquare.a22 - R.toSquare.a11) + (R.toSquare.a20 - R.toSquare.a11)) *
   ((R.toSquare.a22 - R.toSquare.a11) - (R.toSquare.a20 - R.toSquare.a11))).natAbs`;
3. `(c / G) ^ 8 * c ^ 24 < reducedDupHeightProd R` and
   `reducedDupHeightProd R < 256 * (c / G) ^ 8 * c ^ 24` (in particular `c ^ 24 < reducedDupHeightProd R`). -/
theorem primitive_four_reduced_duplication_heights (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    let c := R.r11
    let G := (antipodalGCDList R).prod
    let u := R.toSquare.a22 - R.toSquare.a11
    let v := R.toSquare.a20 - R.toSquare.a11
    G ∣ c ∧ 0 < c / G ∧
    4096 * G ^ 2 ∣ (u * v * (u + v) * (u - v)).natAbs ∧
    (c / G) ^ 8 * c ^ 24 < reducedDupHeightProd R ∧
    reducedDupHeightProd R < 256 * (c / G) ^ 8 * c ^ 24 ∧
    c ^ 24 < reducedDupHeightProd R := by
  dsimp only
  set c := R.r11
  set G := (antipodalGCDList R).prod
  set u := R.toSquare.a22 - R.toSquare.a11
  set v := R.toSquare.a20 - R.toSquare.a11
  have hc_odd : c % 2 = 1 := MagicSquared.Core.CenterParityAndSign.primitive_center_mod_two R hpos hprim hmag
  obtain ⟨_, _, _, _, _, _, hG_dvd_raw⟩ := primitive_four_antipodal_gcds_pairwise_coprime R hpos hprim hmag
  have hG_eq : G = Nat.gcd R.r22 R.r00 * Nat.gcd R.r20 R.r02 * Nat.gcd R.r01 R.r21 * Nat.gcd R.r10 R.r12 := by
    simp only [G, antipodalGCDList, List.prod_cons, List.prod_nil]; ring
  have hG_dvd : G ∣ c := hG_eq ▸ hG_dvd_raw
  have hc_pos : 0 < c := hpos.2.2.2.2.1
  have hG_pos : 0 < G := Nat.pos_of_dvd_of_pos hG_dvd hc_pos
  have hcG_mul : (c / G) * G = c := Nat.div_mul_cancel hG_dvd
  have hcG_pos : 0 < c / G := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hcG_mul; omega
  obtain ⟨h1, h2, h3, h4⟩ := antipodal_root_sq_sums R hpos hmag
  obtain ⟨ne1, ne2, ne3, ne4⟩ := antipodal_roots_ne_of_magic R hmag
  obtain ⟨_, hm1, hs1, hd8_1, _, hl1, hu1, _⟩ :=
    reduced_pair_props hpos.1 hpos.2.2.2.2.2.2.2.2 ne1 h1 hc_odd
  obtain ⟨_, hm2, hs2, hd8_2, _, hl2, hu2, _⟩ :=
    reduced_pair_props hpos.2.2.1 hpos.2.2.2.2.2.2.1 ne2 h2 hc_odd
  obtain ⟨_, hm3, hs3, hd8_3, _, hl3, hu3, _⟩ :=
    reduced_pair_props hpos.2.2.2.2.2.2.2.1 hpos.2.1 ne3 h3 hc_odd
  obtain ⟨_, hm4, hs4, hd8_4, _, hl4, hu4, _⟩ :=
    reduced_pair_props hpos.2.2.2.2.2.1 hpos.2.2.2.1 ne4 h4 hc_odd
  have hluc := MagicSquared.Core.CenterParityAndSign.rootSquare_eq_lucas R hmag
  have eu : u = (R.r22 : ℤ) ^ 2 - (c : ℤ) ^ 2 := by dsimp [u, c, RootSquare3x3.toSquare]
  have ev : v = (R.r20 : ℤ) ^ 2 - (c : ℤ) ^ 2 := by dsimp [v, c, RootSquare3x3.toSquare]
  have euv_add : u + v = (R.r01 : ℤ) ^ 2 - (c : ℤ) ^ 2 := by
    have e01_raw : (R.r01 : ℤ) ^ 2 =
        (R.r11 : ℤ) ^ 2 + ((R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2) +
          ((R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2) := congrArg Square3x3.a01 hluc
    rw [eu, ev]; dsimp [c]; linarith
  have euv_sub : u - v = (R.r10 : ℤ) ^ 2 - (c : ℤ) ^ 2 := by
    have e10_raw : (R.r10 : ℤ) ^ 2 =
        (R.r11 : ℤ) ^ 2 + ((R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2) -
          ((R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2) := congrArg Square3x3.a10 hluc
    rw [eu, ev]; dsimp [c]; linarith
  obtain ⟨k1, hk1⟩ := hd8_1; obtain ⟨k2, hk2⟩ := hd8_2
  obtain ⟨k3, hk3⟩ := hd8_3; obtain ⟨k4, hk4⟩ := hd8_4
  have hstep_dvd : 4096 * G ^ 2 ∣ (u * v * (u + v) * (u - v)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, euv_add, euv_sub, eu, ev,
      hs1, hs2, hs3, hs4, hk1, hk2, hk3, hk4, hG_eq]
    refine ⟨k1 * k2 * k3 * k4, ?_⟩
    ring
  set c1 := reducedCenterNat c R.r00 R.r22
  set c2 := reducedCenterNat c R.r02 R.r20
  set c3 := reducedCenterNat c R.r21 R.r01
  set c4 := reducedCenterNat c R.r12 R.r10
  have hc_prod : c1 * c2 * c3 * c4 = (c / G) * c ^ 3 := by
    apply Nat.mul_right_cancel hG_pos
    calc (c1 * c2 * c3 * c4) * G
        = (c1 * Nat.gcd R.r22 R.r00) * (c2 * Nat.gcd R.r20 R.r02) *
          (c3 * Nat.gcd R.r01 R.r21) * (c4 * Nat.gcd R.r10 R.r12) := by rw [hG_eq]; ring
      _ = c * c * c * c := by rw [hm1, hm2, hm3, hm4]
      _ = ((c / G) * G) * c ^ 3 := by rw [hcG_mul]; ring
      _ = ((c / G) * c ^ 3) * G := by ring
  have hl_all := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hl1 hl2) (Nat.mul_lt_mul'' hl3 hl4)
  have hu_all := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hu1 hu2) (Nat.mul_lt_mul'' hu3 hu4)
  have hlow : (c / G) ^ 8 * c ^ 24 < reducedDupHeightProd R := by
    unfold reducedDupHeightProd
    calc (c / G) ^ 8 * c ^ 24 = ((c / G) * c ^ 3) ^ 8 := by ring
      _ = (c1 * c2 * c3 * c4) ^ 8 := by rw [← hc_prod]
      _ = (c1 ^ 8 * c2 ^ 8) * (c3 ^ 8 * c4 ^ 8) := by ring
      _ < _ := by simpa [mul_assoc] using hl_all
  have hhigh : reducedDupHeightProd R < 256 * (c / G) ^ 8 * c ^ 24 := by
    unfold reducedDupHeightProd
    calc _ < ((4 * c1 ^ 8) * (4 * c2 ^ 8)) * ((4 * c3 ^ 8) * (4 * c4 ^ 8)) := by
          simpa [mul_assoc] using hu_all
      _ = 256 * (c1 * c2 * c3 * c4) ^ 8 := by ring
      _ = 256 * ((c / G) * c ^ 3) ^ 8 := by rw [hc_prod]
      _ = 256 * (c / G) ^ 8 * c ^ 24 := by ring
  have hc24 : c ^ 24 < reducedDupHeightProd R := by
    have h1_le : 1 ≤ (c / G) ^ 8 := Nat.one_le_pow 8 (c / G) hcG_pos
    calc c ^ 24 = 1 * c ^ 24 := (one_mul _).symm
      _ ≤ (c / G) ^ 8 * c ^ 24 := Nat.mul_le_mul_right _ h1_le
      _ < reducedDupHeightProd R := hlow
  exact ⟨hG_dvd, hcG_pos, hstep_dvd, hlow, hhigh, hc24⟩

/-! ### Section 4: Universal `c = p ^ a * q ^ b` Exact `[1, 1, p ^ i, q ^ j]` Rigidity (`P018`) -/

private theorem perm_four_one_one_ab {g₁ g₂ g₃ g₄ P Q : ℕ}
    (hP1 : P ≠ 1) (hQ1 : Q ≠ 1) (hPQ : P ≠ Q)
    (hc1 : [g₁, g₂, g₃, g₄].count 1 = 2)
    (hPm : P ∈ [g₁, g₂, g₃, g₄]) (hQm : Q ∈ [g₁, g₂, g₃, g₄])
    (htri : ∀ g ∈ [g₁, g₂, g₃, g₄], g = 1 ∨ g = P ∨ g = Q) :
    [g₁, g₂, g₃, g₄].Perm [1, 1, P, Q] := by
  have m1 := htri g₁ (by simp); have m2 := htri g₂ (by simp)
  have m3 := htri g₃ (by simp); have m4 := htri g₄ (by simp)
  rw [List.perm_iff_count]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, List.mem_cons,
    List.not_mem_nil, or_false] at hc1 hPm hQm
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
  rcases m3 with rfl | rfl | rfl <;> rcases m4 with rfl | rfl | rfl <;>
  simp only [hP1, hQ1, hPQ, hP1.symm, hQ1.symm, hPQ.symm, ite_true, ite_false,
    or_true, or_false, false_or] at hc1 hPm hQm <;>
  first
  | omega
  | (intro x; simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega)

private theorem unique_mem_of_pairwise_coprime_four {g₁ g₂ g₃ g₄ p : ℕ} (hp : Nat.Prime p)
    (hc12 : Nat.Coprime g₁ g₂) (hc13 : Nat.Coprime g₁ g₃) (hc14 : Nat.Coprime g₁ g₄)
    (hc23 : Nat.Coprime g₂ g₃) (hc24 : Nat.Coprime g₂ g₄) (hc34 : Nat.Coprime g₃ g₄)
    {x y : ℕ} (hx : x ∈ [g₁, g₂, g₃, g₄]) (hy : y ∈ [g₁, g₂, g₃, g₄])
    (hpx : p ∣ x) (hpy : p ∣ y) : x = y := by
  have not_both : ∀ {a b : ℕ}, Nat.Coprime a b → p ∣ a → p ∣ b → False :=
    fun hc da db => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd da db)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · rfl
  · exact False.elim (not_both hc12 hpx hpy)
  · exact False.elim (not_both hc13 hpx hpy)
  · exact False.elim (not_both hc14 hpx hpy)
  · exact False.elim (not_both hc12 hpy hpx)
  · rfl
  · exact False.elim (not_both hc23 hpx hpy)
  · exact False.elim (not_both hc24 hpx hpy)
  · exact False.elim (not_both hc13 hpy hpx)
  · exact False.elim (not_both hc23 hpy hpx)
  · rfl
  · exact False.elim (not_both hc34 hpx hpy)
  · exact False.elim (not_both hc14 hpy hpx)
  · exact False.elim (not_both hc24 hpy hpx)
  · exact False.elim (not_both hc34 hpy hpx)
  · rfl

/-- **Universal Two-Prime-Power `[1, 1, p ^ i, q ^ j]` Permutation & Weil Height Theorem (`∀ a, b ≥ 1`)**:
In any primitive magic square of squares `R` with `R.r11 = p ^ a * q ^ b` (`p ≠ q` primes,
`1 ≤ a`, `1 ≤ b`), there exist `1 ≤ i ≤ a` and `1 ≤ j ≤ b` with `¬ (i = a ∧ j = b)` such that:
1. `(antipodalGCDList R).Perm [1, 1, p ^ i, q ^ j]`;
2. `(antipodalGCDList R).prod = p ^ i * q ^ j` and `(antipodalGCDList R).sum = p ^ i + q ^ j + 2`;
3. `4096 * p ^ (2 * i) * q ^ (2 * j) ∣ (u * v * (u + v) * (u - v)).natAbs`;
4. `(p ^ (a - i) * q ^ (b - j)) ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R` and
   `5 ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R`. -/
theorem two_prime_power_antipodal_gcds_perm_and_height {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b) :
    let u := R.toSquare.a22 - R.toSquare.a11
    let v := R.toSquare.a20 - R.toSquare.a11
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ a ∧ 1 ≤ j ∧ j ≤ b ∧ ¬ (i = a ∧ j = b) ∧
      (antipodalGCDList R).Perm [1, 1, p ^ i, q ^ j] ∧
      (antipodalGCDList R).prod = p ^ i * q ^ j ∧
      (antipodalGCDList R).sum = p ^ i + q ^ j + 2 ∧
      ((antipodalGCDList R).map (R.r11 / ·)).Perm
        [p ^ a * q ^ b, p ^ a * q ^ b, p ^ (a - i) * q ^ b, p ^ a * q ^ (b - j)] ∧
      4096 * p ^ (2 * i) * q ^ (2 * j) ∣ (u * v * (u + v) * (u - v)).natAbs ∧
      (p ^ (a - i) * q ^ (b - j)) ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R ∧
      5 ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R := by
  dsimp only
  obtain ⟨hc1, ⟨gp, hgp_mem, i, hi1, hia, hgp_eq⟩, ⟨gq, hgq_mem, j, hj1, hjb, hgq_eq⟩,
    htri, hnot_both⟩ :=
    primitive_two_prime_power_antipodal_gcd_structure hp hq hpq ha hb R hpos hprim hmag hcen
  obtain ⟨c12, c13, c14, c23, c24, c34, _⟩ :=
    primitive_four_antipodal_gcds_pairwise_coprime R hpos hprim hmag
  rw [hgp_eq] at hgp_mem
  rw [hgq_eq] at hgq_mem
  have hpi_ne1 : p ^ i ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
  have hqj_ne1 : q ^ j ≠ 1 := (Nat.one_lt_pow (by omega) hq.one_lt).ne'
  have hp_dvd_pi : p ∣ p ^ i := dvd_pow_self p (by omega)
  have hq_dvd_qj : q ∣ q ^ j := dvd_pow_self q (by omega)
  have hpi_ne_qj : p ^ i ≠ q ^ j := fun heq =>
    hpq ((hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow (heq ▸ hp_dvd_pi))).resolve_left hp.ne_one)
  have htri_exact : ∀ g ∈ antipodalGCDList R, g = 1 ∨ g = p ^ i ∨ g = q ^ j := by
    intro g hg
    rcases htri g hg with rfl | ⟨hpg, _, _⟩ | ⟨hqg, _, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (unique_mem_of_pairwise_coprime_four hp c12 c13 c14 c23 c24 c34
        hg hgp_mem hpg hp_dvd_pi))
    · exact Or.inr (Or.inr (unique_mem_of_pairwise_coprime_four hq c12 c13 c14 c23 c24 c34
        hg hgq_mem hqg hq_dvd_qj))
  have hperm : (antipodalGCDList R).Perm [1, 1, p ^ i, q ^ j] :=
    perm_four_one_one_ab hpi_ne1 hqj_ne1 hpi_ne_qj hc1 hgp_mem hgq_mem htri_exact
  have hnot_ab : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl, rfl⟩
    exact hnot_both ⟨hgp_mem, hgq_mem⟩
  have hprod : (antipodalGCDList R).prod = p ^ i * q ^ j := by
    have := hperm.prod_eq; simp only [List.prod_cons, List.prod_nil] at this; linarith
  have hsum : (antipodalGCDList R).sum = p ^ i + q ^ j + 2 := by
    have := hperm.sum_eq; simp only [List.sum_cons, List.sum_nil] at this; omega
  have hpi_pos : 0 < p ^ i := Nat.pow_pos hp.pos
  have hqj_pos : 0 < q ^ j := Nat.pow_pos hq.pos
  have hdiv_pi : (p ^ a * q ^ b) / p ^ i = p ^ (a - i) * q ^ b := by
    have hpa : p ^ a = p ^ (a - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hia]
    calc (p ^ a * q ^ b) / p ^ i = ((p ^ (a - i) * q ^ b) * p ^ i) / p ^ i := by rw [hpa]; ring_nf
      _ = p ^ (a - i) * q ^ b := Nat.mul_div_left _ hpi_pos
  have hdiv_qj : (p ^ a * q ^ b) / q ^ j = p ^ a * q ^ (b - j) := by
    have hqb : q ^ b = q ^ (b - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hjb]
    calc (p ^ a * q ^ b) / q ^ j = ((p ^ a * q ^ (b - j)) * q ^ j) / q ^ j := by rw [hqb]; ring_nf
      _ = p ^ a * q ^ (b - j) := Nat.mul_div_left _ hqj_pos
  have hmap_perm : ((antipodalGCDList R).map (R.r11 / ·)).Perm
      [p ^ a * q ^ b, p ^ a * q ^ b, p ^ (a - i) * q ^ b, p ^ a * q ^ (b - j)] := by
    have hm := hperm.map (R.r11 / ·)
    simpa [hcen, Nat.div_one, hdiv_pi, hdiv_qj] using hm
  obtain ⟨_, _, hstep_dvd, hlow_G, _, _⟩ :=
    primitive_four_reduced_duplication_heights R hpos hprim hmag
  have hstep_pq : 4096 * p ^ (2 * i) * q ^ (2 * j) ∣
      ((R.toSquare.a22 - R.toSquare.a11) * (R.toSquare.a20 - R.toSquare.a11) *
       ((R.toSquare.a22 - R.toSquare.a11) + (R.toSquare.a20 - R.toSquare.a11)) *
       ((R.toSquare.a22 - R.toSquare.a11) - (R.toSquare.a20 - R.toSquare.a11))).natAbs := by
    have hG2 : 4096 * (antipodalGCDList R).prod ^ 2 = 4096 * p ^ (2 * i) * q ^ (2 * j) := by
      rw [hprod]; ring
    rwa [← hG2]
  have hc_div_G : R.r11 / (antipodalGCDList R).prod = p ^ (a - i) * q ^ (b - j) := by
    rw [hcen, hprod]
    have hpa : p ^ a = p ^ (a - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel hia]
    have hqb : q ^ b = q ^ (b - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hjb]
    calc (p ^ a * q ^ b) / (p ^ i * q ^ j)
        = ((p ^ (a - i) * q ^ (b - j)) * (p ^ i * q ^ j)) / (p ^ i * q ^ j) := by
          rw [hpa, hqb]; ring_nf
      _ = p ^ (a - i) * q ^ (b - j) := Nat.mul_div_left _ (Nat.mul_pos hpi_pos hqj_pos)
  rw [hc_div_G] at hlow_G
  obtain ⟨hprimes_mod4, _⟩ := primitive_center_primes_one_mod_four R hpos hprim hmag
  have hp_dvd_c : p ∣ R.r11 := hcen ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hq_dvd_c : q ∣ R.r11 := hcen ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hp5 : 5 ≤ p := by
    have hm4 := hprimes_mod4 p hp hp_dvd_c
    have hp2 := hp.two_le; omega
  have hq5 : 5 ≤ q := by
    have hm4 := hprimes_mod4 q hq hq_dvd_c
    have hq2 := hq.two_le; omega
  have hquot_ge5 : 5 ≤ p ^ (a - i) * q ^ (b - j) := by
    rcases (by omega : 1 ≤ a - i ∨ 1 ≤ b - j) with hai | hbj
    · calc 5 ≤ p ^ 1 * 1 := by simp [hp5]
        _ ≤ p ^ (a - i) * q ^ (b - j) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hai) (Nat.one_le_pow _ _ hq.pos)
    · calc 5 ≤ 1 * q ^ 1 := by simp [hq5]
        _ ≤ p ^ (a - i) * q ^ (b - j) :=
          Nat.mul_le_mul (Nat.one_le_pow _ _ hp.pos) (Nat.pow_le_pow_right hq.pos hbj)
  have hlow_5 : 5 ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R := by
    calc 5 ^ 8 * R.r11 ^ 24 ≤ (p ^ (a - i) * q ^ (b - j)) ^ 8 * R.r11 ^ 24 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hquot_ge5 8)
      _ < reducedDupHeightProd R := hlow_G
  exact ⟨i, j, hi1, hia, hj1, hjb, hnot_ab, hperm, hprod, hsum, hmap_perm,
    hstep_pq, hlow_G, hlow_5⟩

/-- Sharpened `c = p ^ 2 * q` specialization: reduced Pell centers permute `[p^2*q, p^2*q, p*q, p^2]`,
`4096 * p ^ 2 * q ^ 2 ∣ (u * v * (u + v) * (u - v)).natAbs`, and `p ^ 56 * q ^ 24 < reducedDupHeightProd R`. -/
theorem p_sq_q_reduced_pell_and_height {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q) :
    let u := R.toSquare.a22 - R.toSquare.a11
    let v := R.toSquare.a20 - R.toSquare.a11
    ((antipodalGCDList R).map (R.r11 / ·)).Perm [p ^ 2 * q, p ^ 2 * q, p * q, p ^ 2] ∧
    4096 * p ^ 2 * q ^ 2 ∣ (u * v * (u + v) * (u - v)).natAbs ∧
    p ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R ∧
    p ^ 56 * q ^ 24 < reducedDupHeightProd R := by
  dsimp only
  have hcen1 : R.r11 = p ^ 2 * q ^ 1 := by simpa using hcen
  obtain ⟨i, j, hi1, hi2, hj1, hj1', hnot_ab, _, _, _, hmap_perm, hstep, hlow_G, _⟩ :=
    two_prime_power_antipodal_gcds_perm_and_height hp hq hpq (by decide) (le_refl 1)
      R hpos hprim hmag hcen1
  have hj_eq : j = 1 := le_antisymm hj1' hj1
  have hi_eq : i = 1 := by omega
  subst hi_eq hj_eq
  have h21 : 2 - 1 = 1 := rfl
  simp only [h21, pow_one, Nat.sub_self, pow_zero, mul_one] at hmap_perm hstep hlow_G
  have hp56 : p ^ 56 * q ^ 24 = p ^ 8 * R.r11 ^ 24 := by rw [hcen]; ring
  exact ⟨hmap_perm, by simpa [mul_assoc] using hstep, hlow_G, hp56 ▸ hlow_G⟩

end MagicSquared.Descent.ReducedPellAndDuplicationHeight
