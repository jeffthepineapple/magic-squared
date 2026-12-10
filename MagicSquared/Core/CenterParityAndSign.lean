import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.EntryBounds
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Center Parity, Root Parity, Sign, and Ordering for Primitive Magic Squares of Squares

For any primitive positive root grid `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
`IsMagicSquareOfSquares R.toSquare`), this file consolidates structural parity, congruence,
sign/straddling, and ordering properties:

1. Center congruences and lower bound: `R.r11 % 4 = 1`, `R.r11 % 2 = 1`, `Odd R.r11`,
   `5 ≤ R.r11`, and `((R.r11 : ℤ) ^ 2) % 8 = 1` (`% 24 = 1`).
2. Entry congruences via `twenty_four_dvd_steps`: all 9 entries of `R.toSquare` satisfy
   `x % 24 = 1` and `x % 8 = 1`.
3. Root parity: all 9 roots of `R` satisfy `r % 2 = 1` (`Odd r`), and all four opposite root
   sums `R.r00 + R.r22`, `R.r01 + R.r21`, `R.r02 + R.r20`, `R.r10 + R.r12` are even (`2 ∣ ·`).
4. Sign and ordering: all 9 roots satisfy `r < 2 * R.r11`, opposite root pairs strictly straddle
   `R.r11`, normalized Lucas parameters `0 < v < u` induce a strict partial order on the 9 roots
   with unique minimum `R.r21` and unique maximum `R.r01`, and `D₄` normalization preserves
   primitivity (`exists_primitive_normalized_rootSquare`).
-/

namespace MagicSquared.Core.CenterParityAndSign

/-! ### Section 1: Lucas Form and Entry Congruences Mod 24 and Mod 8 -/

/-- Every `RootSquare3x3` whose squares form a magic square of squares equals the Lucas square
with center `R.r11 ^ 2` and steps `R.r22 ^ 2 - R.r11 ^ 2`, `R.r20 ^ 2 - R.r11 ^ 2`. -/
theorem rootSquare_eq_lucas (R : RootSquare3x3) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.toSquare =
      lucasSquare ((R.r11 : ℤ) ^ 2)
        ((R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2)
        ((R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2) := by
  rcases hmag.1 with ⟨M, hM⟩
  have hS := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  simpa [RootSquare3x3.toSquare] using hS

/-- In a primitive magic square of squares, the center root is congruent to `1` modulo `4`. -/
theorem primitive_center_mod_four (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r11 % 4 = 1 :=
  (primitive_center_primes_one_mod_four R hpos hprim hmag).2

/-- In a primitive magic square of squares, the center root is congruent to `1` modulo `2`. -/
theorem primitive_center_mod_two (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r11 % 2 = 1 := by
  have h4 := primitive_center_mod_four R hpos hprim hmag
  omega

/-- In a primitive magic square of squares, the center root `R.r11` is odd. -/
theorem primitive_center_odd (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    Odd R.r11 :=
  Nat.odd_iff.mpr (primitive_center_mod_two R hpos hprim hmag)

/-- In a primitive magic square of squares, `R.r11 ^ 2 ≡ 1 (mod 8)` in both `ℤ` and `ℕ`. -/
theorem primitive_center_sq_mod_eight (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ((R.r11 : ℤ) ^ 2) % 8 = 1 ∧ (R.r11 ^ 2) % 8 = 1 := by
  have h4 := primitive_center_mod_four R hpos hprim hmag
  have hr_eq : R.r11 = 4 * (R.r11 / 4) + 1 := by
    have hdiv := (Nat.div_add_mod R.r11 4).symm; omega
  set q : ℕ := R.r11 / 4
  have hsqZ : (R.r11 : ℤ) ^ 2 = 8 * (2 * (q : ℤ) ^ 2 + (q : ℤ)) + 1 := by
    have hZ : (R.r11 : ℤ) = 4 * (q : ℤ) + 1 := by exact_mod_cast hr_eq
    rw [hZ]; ring
  have hsqN : R.r11 ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hr_eq]; ring
  exact ⟨by omega, by omega⟩

/-- In a primitive magic square of squares, `R.r11 ^ 2 ≡ 1 (mod 24)`. -/
theorem primitive_center_sq_mod_twenty_four (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ((R.r11 : ℤ) ^ 2) % 24 = 1 := by
  have hcop := (primitive_all_roots_coprime_six R hpos hprim hmag).2.2.2.2.1
  have h2 : ¬ (2 : ℤ) ∣ (R.r11 : ℤ) := fun h => hcop.1 (Int.ofNat_dvd.mp h)
  have h3 : ¬ (3 : ℤ) ∣ (R.r11 : ℤ) := fun h => hcop.2 (Int.ofNat_dvd.mp h)
  rcases twenty_four_dvd_sq_sub_one (R.r11 : ℤ) h2 h3 with ⟨k, hk⟩
  omega

/-- By `twenty_four_dvd_steps`, all 9 entries of `R.toSquare` are congruent to `R.r11 ^ 2 ≡ 1`
modulo `24`. -/
theorem primitive_entries_mod_twenty_four_eq_one (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ∀ x ∈ R.toSquare.toList, x % 24 = 1 := by
  have hluc := rootSquare_eq_lucas R hmag
  set C : ℤ := (R.r11 : ℤ) ^ 2
  set u : ℤ := (R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2
  set v : ℤ := (R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2
  obtain ⟨⟨ku, hku⟩, ⟨kv, hkv⟩, _, _⟩ := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  have hC : C % 24 = 1 := primitive_center_sq_mod_twenty_four R hpos hprim hmag
  rw [hluc]
  intro x hx
  simp only [Square3x3.toList, lucasSquare, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- By `twenty_four_dvd_steps`, all 9 entries of `R.toSquare` are congruent to `R.r11 ^ 2 ≡ 1`
modulo `8`. -/
theorem primitive_entries_mod_eight_eq_one (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ∀ x ∈ R.toSquare.toList, x % 8 = 1 := by
  intro x hx
  have h24 := primitive_entries_mod_twenty_four_eq_one R hpos hprim hmag x hx
  omega

/-! ### Section 2: Oddness of All 9 Roots and Evenness of Opposite Root Sums -/

private theorem nat_mod_two_eq_one_of_sq_mod_eight {r : ℕ} (h : ((r : ℤ) ^ 2) % 8 = 1) :
    r % 2 = 1 := by
  rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
  · exfalso
    have hr : (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) := by
      have hd := (Nat.div_add_mod r 2).symm; omega
    set q : ℤ := ((r / 2 : ℕ) : ℤ)
    have hsq : (r : ℤ) ^ 2 = 4 * q ^ 2 := by rw [hr]; ring
    have hq_eq : q = 2 * (q / 2) + q % 2 := (Int.ediv_add_emod q 2).symm
    set t : ℤ := q / 2
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with hq0 | hq1
    · have h8 : (r : ℤ) ^ 2 = 8 * (2 * t ^ 2) := by
        have hq' : q = 2 * t := by omega
        rw [hsq, hq']; ring
      omega
    · have h8 : (r : ℤ) ^ 2 = 8 * (2 * t ^ 2 + 2 * t) + 4 := by
        have hq' : q = 2 * t + 1 := by omega
        rw [hsq, hq']; ring
      omega
  · exact h1

/-- All 9 roots of a primitive magic square of squares satisfy `r % 2 = 1` (since all 9 entries
of `R.toSquare` satisfy `r ^ 2 ≡ 1 (mod 8)` via `twenty_four_dvd_steps`). -/
theorem primitive_all_roots_mod_two (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r00 % 2 = 1 ∧ R.r01 % 2 = 1 ∧ R.r02 % 2 = 1 ∧
    R.r10 % 2 = 1 ∧ R.r11 % 2 = 1 ∧ R.r12 % 2 = 1 ∧
    R.r20 % 2 = 1 ∧ R.r21 % 2 = 1 ∧ R.r22 % 2 = 1 := by
  have hall := primitive_entries_mod_eight_eq_one R hpos hprim hmag
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact nat_mod_two_eq_one_of_sq_mod_eight
      (hall _ (by simp [RootSquare3x3.toSquare, Square3x3.toList]))

/-- All 9 roots of a primitive magic square of squares are odd. -/
theorem primitive_all_roots_odd (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    Odd R.r00 ∧ Odd R.r01 ∧ Odd R.r02 ∧
    Odd R.r10 ∧ Odd R.r11 ∧ Odd R.r12 ∧
    Odd R.r20 ∧ Odd R.r21 ∧ Odd R.r22 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    primitive_all_roots_mod_two R hpos hprim hmag
  exact ⟨Nat.odd_iff.mpr h00, Nat.odd_iff.mpr h01, Nat.odd_iff.mpr h02,
    Nat.odd_iff.mpr h10, Nat.odd_iff.mpr h11, Nat.odd_iff.mpr h12,
    Nat.odd_iff.mpr h20, Nat.odd_iff.mpr h21, Nat.odd_iff.mpr h22⟩

/-- In any primitive magic square of squares, all four opposite root sums through the center are
divisible by `2`. -/
theorem primitive_opposite_root_sums_even (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    2 ∣ (R.r00 + R.r22) ∧ 2 ∣ (R.r01 + R.r21) ∧
    2 ∣ (R.r02 + R.r20) ∧ 2 ∣ (R.r10 + R.r12) := by
  obtain ⟨h00, h01, h02, h10, _h11, h12, h20, h21, h22⟩ :=
    primitive_all_roots_mod_two R hpos hprim hmag
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Nat.dvd_of_mod_eq_zero (by omega)

/-- In any primitive magic square of squares, all four opposite root differences in `ℤ` are
divisible by `2`. -/
theorem primitive_opposite_root_diffs_even_int (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (2 : ℤ) ∣ ((R.r22 : ℤ) - R.r00) ∧ (2 : ℤ) ∣ ((R.r01 : ℤ) - R.r21) ∧
    (2 : ℤ) ∣ ((R.r20 : ℤ) - R.r02) ∧ (2 : ℤ) ∣ ((R.r10 : ℤ) - R.r12) := by
  obtain ⟨h00, h01, h02, h10, _h11, h12, h20, h21, h22⟩ :=
    primitive_all_roots_mod_two R hpos hprim hmag
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Int.dvd_of_emod_eq_zero (by omega)

/-! ### Section 3: Center Lower Bound, Root Upper Bounds, and Sign / Ordering -/

/-- Every primitive magic square of squares has center root `R.r11 ≥ 5` (since `R.r11 % 4 = 1`,
`R.r11 > 0`, and `R.r11 = 1` would force all entries `< 2` by `lucas_all_entries_lt_two_center`). -/
theorem primitive_center_ge_five (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    5 ≤ R.r11 := by
  have h4 := primitive_center_mod_four R hpos hprim hmag
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  by_contra hlt
  have hr11_eq : R.r11 = 1 := by omega
  have hluc := rootSquare_eq_lucas R hmag
  have hbound := lucas_all_entries_lt_two_center _ _ _
    (hluc ▸ RootSquare3x3.allPositiveSquares_toSquare hpos)
  rw [← hluc] at hbound
  have ha00_lt : (R.r00 : ℤ) ^ 2 < 2 * (R.r11 : ℤ) ^ 2 :=
    hbound _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])
  have ha00_pos : 0 < (R.r00 : ℤ) ^ 2 := by have := hpos.1; positivity
  have ha00_eq : (R.r00 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 := by rw [hr11_eq] at ha00_lt ⊢; omega
  have hdist : AllDistinct R.toSquare := hmag.2.1
  unfold AllDistinct Square3x3.toList RootSquare3x3.toSquare at hdist
  simp only [List.nodup_cons, List.mem_cons] at hdist
  exact hdist.1 (Or.inr (Or.inr (Or.inr (Or.inl ha00_eq))))

private theorem nat_lt_of_sq_lt_four_sq {r c : ℕ} (h : (r : ℤ) ^ 2 < 2 * (c : ℤ) ^ 2)
    (hc : 0 < c) : r < 2 * c := by
  by_contra hge
  have hle : (2 * (c : ℤ)) ≤ (r : ℤ) := by exact_mod_cast Nat.le_of_not_lt hge
  have hcZ : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  nlinarith

/-- Every root of a positive magic square of squares is strictly less than `2 * R.r11`. -/
theorem all_roots_lt_two_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r00 < 2 * R.r11 ∧ R.r01 < 2 * R.r11 ∧ R.r02 < 2 * R.r11 ∧
    R.r10 < 2 * R.r11 ∧ R.r11 < 2 * R.r11 ∧ R.r12 < 2 * R.r11 ∧
    R.r20 < 2 * R.r11 ∧ R.r21 < 2 * R.r11 ∧ R.r22 < 2 * R.r11 := by
  have hluc := rootSquare_eq_lucas R hmag
  have hbound := lucas_all_entries_lt_two_center _ _ _
    (hluc ▸ RootSquare3x3.allPositiveSquares_toSquare hpos)
  rw [← hluc] at hbound
  have hc : 0 < R.r11 := hpos.2.2.2.2.1
  have f : ∀ x : ℤ, x ∈ R.toSquare.toList → x < 2 * (R.r11 : ℤ) ^ 2 := hbound
  refine ⟨?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩ <;>
    exact nat_lt_of_sq_lt_four_sq (f _ (by simp [RootSquare3x3.toSquare, Square3x3.toList])) hc

private theorem nat_lt_of_int_sq_lt {a b : ℕ} (h : (a : ℤ) ^ 2 < (b : ℤ) ^ 2) : a < b := by
  by_contra hge
  have hle : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast Nat.le_of_not_lt hge
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := by positivity
  nlinarith

private theorem ap_roots_straddle {a c b : ℕ}
    (hap : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2)
    (hne : (a : ℤ) ^ 2 ≠ (b : ℤ) ^ 2) :
    (a < c ∧ c < b) ∨ (b < c ∧ c < a) := by
  rcases lt_trichotomy ((a : ℤ) ^ 2) ((b : ℤ) ^ 2) with hlt | heq | hgt
  · exact Or.inl ⟨nat_lt_of_int_sq_lt (by linarith), nat_lt_of_int_sq_lt (by linarith)⟩
  · exact absurd heq hne
  · exact Or.inr ⟨nat_lt_of_int_sq_lt (by linarith), nat_lt_of_int_sq_lt (by linarith)⟩

/-- Each of the four opposite root pairs strictly straddles the center root `R.r11` (one root is
strictly smaller than `R.r11` and the opposite root is strictly larger). -/
theorem opposite_roots_straddle_center (R : RootSquare3x3)
    (hmag : IsMagicSquareOfSquares R.toSquare) :
    ((R.r00 < R.r11 ∧ R.r11 < R.r22) ∨ (R.r22 < R.r11 ∧ R.r11 < R.r00)) ∧
    ((R.r01 < R.r11 ∧ R.r11 < R.r21) ∨ (R.r21 < R.r11 ∧ R.r11 < R.r01)) ∧
    ((R.r02 < R.r11 ∧ R.r11 < R.r20) ∨ (R.r20 < R.r11 ∧ R.r11 < R.r02)) ∧
    ((R.r10 < R.r11 ∧ R.r11 < R.r12) ∨ (R.r12 < R.r11 ∧ R.r11 < R.r10)) := by
  have hluc := rootSquare_eq_lucas R hmag
  have haps := lucas_arithmetic_progressions
    ((R.r11 : ℤ) ^ 2) ((R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2) ((R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2)
  rw [← hluc] at haps
  dsimp [RootSquare3x3.toSquare] at haps
  have hdist : AllDistinct R.toSquare := hmag.2.1
  unfold AllDistinct Square3x3.toList RootSquare3x3.toSquare at hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  exact ⟨ap_roots_straddle haps.1 hdist.1.2.2.2.2.2.2.2,
    ap_roots_straddle (by linarith [haps.2.2.1]) hdist.2.1.2.2.2.2.2.1,
    ap_roots_straddle haps.2.1 hdist.2.2.1.2.2.2.1,
    ap_roots_straddle (by linarith [haps.2.2.2]) hdist.2.2.2.1.2.1⟩

/-- Under normalized Lucas parameters `0 < v < u`, `u + v < C` and the 9 roots satisfy the strict
ordering chain `r21 < r00 < r12 < r11`, `r02 < r11`, `r11 < r20 < r22 < r01`, `r11 < r10 < r22`,
with `r21` the unique minimum root and `r01` the unique maximum root. -/
theorem normalized_lucas_root_ordering (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hluc : R.toSquare = lucasSquare C u v) (hv : 0 < v) (hvu : v < u) :
    u + v < C ∧
    R.r21 < R.r00 ∧ R.r00 < R.r12 ∧ R.r12 < R.r11 ∧ R.r02 < R.r11 ∧
    R.r11 < R.r20 ∧ R.r11 < R.r10 ∧ R.r20 < R.r22 ∧ R.r10 < R.r22 ∧ R.r22 < R.r01 := by
  have hposSq : AllPositiveSquares (lucasSquare C u v) :=
    hluc ▸ RootSquare3x3.allPositiveSquares_toSquare hpos
  have huvC : u + v < C := lucas_u_add_v_lt_center C u v hposSq
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a00 hluc
  have e01 : (R.r01 : ℤ) ^ 2 = C + u + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a01 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a02 hluc
  have e10 : (R.r10 : ℤ) ^ 2 = C + u - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a10 hluc
  have e11 : (R.r11 : ℤ) ^ 2 = C := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a11 hluc
  have e12 : (R.r12 : ℤ) ^ 2 = C - u + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a12 hluc
  have e20 : (R.r20 : ℤ) ^ 2 = C + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a20 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = C - u - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a21 hluc
  have e22 : (R.r22 : ℤ) ^ 2 = C + u := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a22 hluc
  exact ⟨huvC, nat_lt_of_int_sq_lt (by linarith), nat_lt_of_int_sq_lt (by linarith),
    nat_lt_of_int_sq_lt (by linarith), nat_lt_of_int_sq_lt (by linarith),
    nat_lt_of_int_sq_lt (by linarith), nat_lt_of_int_sq_lt (by linarith),
    nat_lt_of_int_sq_lt (by linarith), nat_lt_of_int_sq_lt (by linarith),
    nat_lt_of_int_sq_lt (by linarith)⟩

/-! ### Section 4: `D₄` Normalization Preserving Primitivity and Consolidated Summary -/

private def rootReflectH (R : RootSquare3x3) : RootSquare3x3 :=
  ⟨R.r02, R.r01, R.r00, R.r12, R.r11, R.r10, R.r22, R.r21, R.r20⟩

private def rootTranspose (R : RootSquare3x3) : RootSquare3x3 :=
  ⟨R.r00, R.r10, R.r20, R.r01, R.r11, R.r21, R.r02, R.r12, R.r22⟩

private theorem rootReflectH_props (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive) :
    (rootReflectH R).AllPos ∧ (rootReflectH R).IsPrimitive ∧
    (rootReflectH R).toSquare = R.toSquare.reflectH ∧ (rootReflectH R).r11 = R.r11 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · dsimp [rootReflectH, RootSquare3x3.AllPos] at *; tauto
  · intro p hp h; exact hprim p hp (by dsimp [rootReflectH] at h; tauto)

private theorem rootTranspose_props (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive) :
    (rootTranspose R).AllPos ∧ (rootTranspose R).IsPrimitive ∧
    (rootTranspose R).toSquare = R.toSquare.transpose ∧ (rootTranspose R).r11 = R.r11 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · dsimp [rootTranspose, RootSquare3x3.AllPos] at *; tauto
  · intro p hp h; exact hprim p hp (by dsimp [rootTranspose] at h; tauto)

/-- Every primitive magic square of squares can be normalized via `D₄` symmetries to a primitive
root grid `R` with the same center root `R.r11 = R₀.r11` and Lucas parameters `0 < v < u`,
`u ≠ 2 * v`, `u + v < R.r11 ^ 2`, `(24 : ℤ) ∣ u`, `(24 : ℤ) ∣ v`, `R.r11 % 4 = 1`, `5 ≤ R.r11`. -/
theorem exists_primitive_normalized_rootSquare (R₀ : RootSquare3x3)
    (hpos : R₀.AllPos) (hprim : R₀.IsPrimitive) (hmag : IsMagicSquareOfSquares R₀.toSquare) :
    ∃ R : RootSquare3x3, ∃ u v : ℤ,
      R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      R.r11 = R₀.r11 ∧ 0 < v ∧ v < u ∧ u ≠ 2 * v ∧ u + v < (R.r11 : ℤ) ^ 2 ∧
      R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v ∧
      R.r11 % 4 = 1 ∧ 5 ≤ R.r11 ∧ (24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v := by
  set C : ℤ := (R₀.r11 : ℤ) ^ 2
  set u0 : ℤ := (R₀.r22 : ℤ) ^ 2 - (R₀.r11 : ℤ) ^ 2
  set v0 : ℤ := (R₀.r20 : ℤ) ^ 2 - (R₀.r11 : ℤ) ^ 2
  have hluc0 : R₀.toSquare = lucasSquare C u0 v0 := rootSquare_eq_lucas R₀ hmag
  have h1 : ∃ R₁ : RootSquare3x3, ∃ u1 : ℤ, R₁.AllPos ∧ R₁.IsPrimitive ∧
      IsMagicSquareOfSquares R₁.toSquare ∧ R₁.r11 = R₀.r11 ∧ 0 < u1 ∧
      R₁.toSquare = lucasSquare C u1 v0 := by
    have hu0 : u0 ≠ 0 := ((distinct_lucas_iff C u0 v0).mp (hluc0 ▸ hmag.2.1)).1
    by_cases hpu : 0 < u0
    · exact ⟨R₀, u0, hpos, hprim, hmag, rfl, hpu, hluc0⟩
    · obtain ⟨hpA, hprA, hsqA, hrA⟩ := rootReflectH_props R₀ hpos hprim
      obtain ⟨hpB, hprB, hsqB, hrB⟩ := rootTranspose_props _ hpA hprA
      obtain ⟨hpC, hprC, hsqC, hrC⟩ := rootReflectH_props _ hpB hprB
      refine ⟨rootReflectH (rootTranspose (rootReflectH R₀)), -u0, hpC, hprC, ?_,
        by omega, by omega, ?_⟩
      · rw [hsqC, hsqB, hsqA]
        exact reflectH_preserves_magic _ (transpose_preserves_magic _ (reflectH_preserves_magic _ hmag))
      · rw [hsqC, hsqB, hsqA, hluc0, negate_u_lucasSquare]
  obtain ⟨R₁, u1, hp1, hpr1, hm1, hr1, hu1, hluc1⟩ := h1
  have h2 : ∃ R₂ : RootSquare3x3, ∃ v1 : ℤ, R₂.AllPos ∧ R₂.IsPrimitive ∧
      IsMagicSquareOfSquares R₂.toSquare ∧ R₂.r11 = R₀.r11 ∧ 0 < v1 ∧
      R₂.toSquare = lucasSquare C u1 v1 := by
    have hv0 : v0 ≠ 0 := ((distinct_lucas_iff C u1 v0).mp (hluc1 ▸ hm1.2.1)).2.1
    by_cases hpv : 0 < v0
    · exact ⟨R₁, v0, hp1, hpr1, hm1, hr1, hpv, hluc1⟩
    · obtain ⟨hpT, hprT, hsqT, hrT⟩ := rootTranspose_props R₁ hp1 hpr1
      refine ⟨rootTranspose R₁, -v0, hpT, hprT, ?_, by omega, by omega, ?_⟩
      · rw [hsqT]; exact transpose_preserves_magic _ hm1
      · rw [hsqT, hluc1, transpose_lucasSquare]
  obtain ⟨R₂, v1, hp2, hpr2, hm2, hr2, hv1, hluc2⟩ := h2
  have huv1 : u1 ≠ v1 := ((distinct_lucas_iff C u1 v1).mp (hluc2 ▸ hm2.2.1)).2.2.1
  have finish : ∀ (R : RootSquare3x3) (u v : ℤ), R.AllPos → R.IsPrimitive →
      IsMagicSquareOfSquares R.toSquare → R.r11 = R₀.r11 → 0 < v → v < u →
      R.toSquare = lucasSquare C u v →
      ∃ R' : RootSquare3x3, ∃ u' v' : ℤ,
        R'.AllPos ∧ R'.IsPrimitive ∧ IsMagicSquareOfSquares R'.toSquare ∧
        R'.r11 = R₀.r11 ∧ 0 < v' ∧ v' < u' ∧ u' ≠ 2 * v' ∧ u' + v' < (R'.r11 : ℤ) ^ 2 ∧
        R'.toSquare = lucasSquare ((R'.r11 : ℤ) ^ 2) u' v' ∧
        R'.r11 % 4 = 1 ∧ 5 ≤ R'.r11 ∧ (24 : ℤ) ∣ u' ∧ (24 : ℤ) ∣ v' := by
    intro R u v hp hpr hm hr hv hvu hluc
    have hCeq : (R.r11 : ℤ) ^ 2 = C := by rw [hr]
    have hluc' : R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v := hCeq.symm ▸ hluc
    have hu2v : u ≠ 2 * v := ((distinct_lucas_iff _ u v).mp (hluc' ▸ hm.2.1)).2.2.2.2.1
    have huvC := (normalized_lucas_root_ordering R ((R.r11 : ℤ) ^ 2) u v hp hluc' hv hvu).1
    have hd24 := twenty_four_dvd_steps R ((R.r11 : ℤ) ^ 2) u v hp hpr hm hluc'
    exact ⟨R, u, v, hp, hpr, hm, hr, hv, hvu, hu2v, huvC, hluc',
      primitive_center_mod_four R hp hpr hm, primitive_center_ge_five R hp hpr hm,
      hd24.1, hd24.2.1⟩
  by_cases hlt : v1 < u1
  · exact finish R₂ u1 v1 hp2 hpr2 hm2 hr2 hv1 hlt hluc2
  · obtain ⟨hpH, hprH, hsqH, hrH⟩ := rootReflectH_props R₂ hp2 hpr2
    refine finish (rootReflectH R₂) v1 u1 hpH hprH ?_ (by omega) hu1 (by omega) ?_
    · rw [hsqH]; exact reflectH_preserves_magic _ hm2
    · rw [hsqH, hluc2, reflectH_lucasSquare]

/-- Consolidated parity and center-bound bundle for any primitive magic square of squares. -/
theorem primitive_parity_and_bounds_summary (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r11 % 2 = 1 ∧ R.r11 % 4 = 1 ∧ 5 ≤ R.r11 ∧
    (R.r00 % 2 = 1 ∧ R.r01 % 2 = 1 ∧ R.r02 % 2 = 1 ∧
     R.r10 % 2 = 1 ∧ R.r11 % 2 = 1 ∧ R.r12 % 2 = 1 ∧
     R.r20 % 2 = 1 ∧ R.r21 % 2 = 1 ∧ R.r22 % 2 = 1) ∧
    (2 ∣ (R.r00 + R.r22) ∧ 2 ∣ (R.r01 + R.r21) ∧
     2 ∣ (R.r02 + R.r20) ∧ 2 ∣ (R.r10 + R.r12)) :=
  ⟨primitive_center_mod_two R hpos hprim hmag, primitive_center_mod_four R hpos hprim hmag,
   primitive_center_ge_five R hpos hprim hmag, primitive_all_roots_mod_two R hpos hprim hmag,
   primitive_opposite_root_sums_even R hpos hprim hmag⟩

end MagicSquared.Core.CenterParityAndSign
