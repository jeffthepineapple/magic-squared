import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Descent.StepSumAndDifferenceBounds
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Barning–Pell Ternary Tree of Square 3-APs, Pell Center Splitting, and Multiplicative Height

Addressing `P019` (Global Infinite Descent Invariants, Center-Splitting Obstruction Theory, and
Multiplicative Height / Pell-Discriminant Descent Bounds), this module establishes three general
structural results valid for arbitrarily large centers (with zero finite search and zero
`native_decide`):

1. **Complete `SO⁺_{2,1}(ℤ)` Barning–Pell Ternary Tree of Ordered Square 3-APs**:
   Every ordered 3-term arithmetic progression of positive squares `IsOrderedThreeAP r c s`
   (`0 < r < c < s`, `r ^ 2 + s ^ 2 = 2 * c ^ 2`) admits the hyperbolic Pell reflection
   `(a', c', r) = (|3 * s - 4 * c|, 3 * c - 2 * s, r)` satisfying `0 < a'`, `0 < c' < c`,
   `a' ^ 2 + r ^ 2 = 2 * c' ^ 2`, and `Nat.gcd a' r = Nat.gcd r s`.
   - `a' = r` holds iff `5 * s = 7 * c` iff `(r, c, s) = (g, 5 * g, 7 * g)` (`g = Nat.gcd r s`),
   - Every non-root progression (`5 * s ≠ 7 * c`) arises uniquely from a smaller progression
     `c' < c` via one of three slope-disjoint generators `barningB1`, `barningB2`, `barningB3`
     partitioning `s / c ∈ (1, √2)` at `4 / 3` and `7 / 5`,
   - Well-founded descent yields `5 * Nat.gcd r s ≤ c` universally and `13 * Nat.gcd r s ≤ c`
     for every non-root progression (`5 * s ≠ 7 * c`).

2. **Pell Center-Splitting Obstruction & Depth `≥ 2` Theorem on Magic Squares**:
   Applying Pell descent across the four antipodal lines of a normalized `RootSquare3x3` yields
   four strictly positive descended centers `c'_k = 3 * c - 2 * s_k < c` that are pairwise
   distinct (`Nodup`) in strict anti-monotone order of step size `d_k`. Moreover, at most one
   of the four lines can lie on the Barning root ray `5 * s_k = 7 * c` (forcing `5 ∣ c`), so
   at least three lines always have Barning depth `≥ 2` and satisfy `13 * g_k ≤ c`.

3. **Multiplicative Naive Height (`entryProd`) & Genus-3 Hyperelliptic Curve Realization**:
   `entryProd (lucasSquare C u v) = C * ∏_{k=1}^4 (C ^ 2 - d_k ^ 2)`, realizing an explicit
   integral square `(perimeterRootProd R) ^ 2 = ∏_{k=1}^4 (C ^ 2 - d_k ^ 2)` on the master
   genus-3 octic curve, with universal strict bounds
   `S.a11 * (2 * S.a11 - 1) ^ 4 < entryProd S < S.a11 ^ 9`.
-/

namespace MagicSquared.Descent.BarningPellTreeAndDescent

open MagicSquared.Core.CenterParityAndSign
open MagicSquared.Descent.StepSumAndDifferenceBounds

/-! ### Helper Arithmetic Lemmas -/

private theorem sq_dvd_two_mul_sq {d c : ℕ} (h : d ^ 2 ∣ 2 * c ^ 2) : d ∣ c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), zero_dvd_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or, sq_eq_zero_iff] at h
    rw [h]
  · have hg_pos : 0 < Nat.gcd d c := Nat.gcd_pos_of_pos_left c hd_pos
    obtain ⟨g, d', c', hg, hco, rfl, rfl⟩ := Nat.exists_coprime' hg_pos
    have hd'2 : d' ^ 2 ∣ 2 * c' ^ 2 := by
      apply (mul_dvd_mul_iff_right (pow_pos hg 2).ne').mp
      simpa [mul_pow, mul_assoc, mul_left_comm] using h
    have hd'_dvd2 : d' ^ 2 ∣ 2 := (hco.pow 2 2).dvd_of_dvd_mul_right hd'2
    have hd'_le2 : d' ^ 2 ≤ 2 := Nat.le_of_dvd (by decide) hd'_dvd2
    have hd'_pos : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; simp at hd_pos)
    have hd'_le1 : d' ≤ 1 := by nlinarith
    have hd'_eq1 : d' = 1 := by omega
    rw [hd'_eq1, one_mul]
    exact dvd_mul_left g c'

private theorem sq_ne_two_mul_sq (b : ℕ) (hb : b ≠ 0) (a : ℕ) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hab : a ∣ b := sq_dvd_two_mul_sq ⟨1, by linarith⟩
  have hle : a ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hab
  have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hle 2
  have hb2 : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb) 2
  omega

private theorem nat_lt_of_sq_sub_neg {a b : ℕ} (h : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 < 0) : a < b := by
  nlinarith

private theorem nat_eq_of_sq_sub_zero {a b : ℕ} (h : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = 0) : a = b := by
  nlinarith

private theorem natAbs_linear_pos {s c : ℕ} (h : 4 * c ≤ 3 * s) :
    (3 * (s : ℤ) - 4 * (c : ℤ)).natAbs = 3 * s - 4 * c := by
  omega

private theorem natAbs_linear_neg {s c : ℕ} (h : 3 * s ≤ 4 * c) :
    (3 * (s : ℤ) - 4 * (c : ℤ)).natAbs = 4 * c - 3 * s := by
  omega

private theorem nodup_four_nat {a b c d : ℕ}
    (h12 : a ≠ b) (h13 : a ≠ c) (h14 : a ≠ d)
    (h23 : b ≠ c) (h24 : b ≠ d) (h34 : c ≠ d) :
    [a, b, c, d].Nodup := by
  simp [h12, h13, h14, h23, h24, h34]

/-! ### Part 1: Complete `SO⁺_{2,1}(ℤ)` Barning–Pell Ternary Tree of Ordered Square 3-APs -/

/-- An ordered 3-term arithmetic progression of positive squares `r ^ 2 < c ^ 2 < s ^ 2`
satisfying `r ^ 2 + s ^ 2 = 2 * c ^ 2`. -/
def IsOrderedThreeAP (r c s : ℕ) : Prop :=
  0 < r ∧ r < c ∧ c < s ∧ r ^ 2 + s ^ 2 = 2 * c ^ 2

/-- Three upward Barning–Pell tree generators on `(a, c, b)`. -/
def barningB1 (a c b : ℕ) : ℕ × ℕ × ℕ := (a, 3 * c + 2 * b, 4 * c + 3 * b)
def barningB2 (a c b : ℕ) : ℕ × ℕ × ℕ := (b, 3 * c + 2 * a, 4 * c + 3 * a)
def barningB3 (a c b : ℕ) : ℕ × ℕ × ℕ := (b, 3 * c - 2 * a, 4 * c - 3 * a)

/-- In any ordered 3-AP of squares, `Nat.gcd r s` also divides `c`. -/
theorem gcd_dvd_center_of_isOrderedThreeAP {r c s : ℕ} (h : IsOrderedThreeAP r c s) :
    Nat.gcd r s ∣ c := by
  obtain ⟨_, _, _, hap⟩ := h
  set g := Nat.gcd r s
  obtain ⟨r', hr'⟩ : g ∣ r := Nat.gcd_dvd_left r s
  obtain ⟨s', hs'⟩ : g ∣ s := Nat.gcd_dvd_right r s
  apply sq_dvd_two_mul_sq
  refine ⟨r' ^ 2 + s' ^ 2, ?_⟩
  calc 2 * c ^ 2 = r ^ 2 + s ^ 2 := hap.symm
    _ = (g * r') ^ 2 + (g * s') ^ 2 := by rw [← hr', ← hs']
    _ = g ^ 2 * (r' ^ 2 + s' ^ 2) := by ring

/-- In any ordered 3-AP of squares, `3 * s ≠ 4 * c` (since `2 * c ^ 2 = 9 * r ^ 2` is impossible). -/
theorem three_mul_ne_four_mul_of_isOrderedThreeAP {r c s : ℕ} (h : IsOrderedThreeAP r c s) :
    3 * s ≠ 4 * c := by
  obtain ⟨hr, hrc, _, hap⟩ := h
  intro heq
  have hc0 : c ≠ 0 := by omega
  have h2 : (3 * r) ^ 2 = 2 * c ^ 2 := by
    have h9 : 9 * r ^ 2 + (3 * s) ^ 2 = 18 * c ^ 2 := by linarith
    rw [heq] at h9
    linarith
  exact sq_ne_two_mul_sq c hc0 (3 * r) h2

/-- Core hyperbolic Pell reflection properties on `IsOrderedThreeAP r c s`:
`2 * s < 3 * c` (so `0 < 3 * c - 2 * s < c`), `(3 * s - 4 * c).natAbs > 0`,
`a' ^ 2 + r ^ 2 = 2 * c' ^ 2`, `(c' : ℤ) ^ 2 - r ^ 2 = (5 * s - 7 * c) * (s - c)`,
and `Nat.gcd a' r = Nat.gcd r s`. -/
theorem pellDown_properties {r c s : ℕ} (h : IsOrderedThreeAP r c s) :
    let c' : ℕ := 3 * c - 2 * s
    let a' : ℕ := (3 * (s : ℤ) - 4 * (c : ℤ)).natAbs
    2 * s < 3 * c ∧ 0 < c' ∧ c' < c ∧ 0 < a' ∧
    a' ^ 2 + r ^ 2 = 2 * c' ^ 2 ∧
    ((c' : ℤ) ^ 2 - (r : ℤ) ^ 2 = (5 * (s : ℤ) - 7 * (c : ℤ)) * ((s : ℤ) - (c : ℤ))) ∧
    Nat.gcd a' r = Nat.gcd r s := by
  have ⟨hr, hrc, hcs, hap⟩ := h
  have hapZ : (r : ℤ) ^ 2 + (s : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hap
  have h2s_lt_3c : 2 * s < 3 * c := by
    by_contra hge
    have hsq : (3 * c) ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  set c' : ℕ := 3 * c - 2 * s
  set aZ : ℤ := 3 * (s : ℤ) - 4 * (c : ℤ)
  set a' : ℕ := aZ.natAbs
  have hc'Z : (c' : ℤ) = 3 * (c : ℤ) - 2 * (s : ℤ) := by omega
  have haZ_ne : aZ ≠ 0 := by
    have hne := three_mul_ne_four_mul_of_isOrderedThreeAP h
    dsimp [aZ]; omega
  have ha'_pos : 0 < a' := Int.natAbs_pos.mpr haZ_ne
  have ha'_sq : (a' : ℤ) ^ 2 = aZ ^ 2 := Int.natAbs_sq aZ
  have hap'_int : (a' : ℤ) ^ 2 + (r : ℤ) ^ 2 = 2 * (c' : ℤ) ^ 2 := by
    rw [ha'_sq, hc'Z]; dsimp [aZ]; linarith
  have hap'_nat : a' ^ 2 + r ^ 2 = 2 * c' ^ 2 := by exact_mod_cast hap'_int
  have hdiff : (c' : ℤ) ^ 2 - (r : ℤ) ^ 2 =
      (5 * (s : ℤ) - 7 * (c : ℤ)) * ((s : ℤ) - (c : ℤ)) := by
    rw [hc'Z]; linarith
  have hgcd : Nat.gcd a' r = Nat.gcd r s := by
    apply Nat.dvd_antisymm
    · have hd_a' : (Nat.gcd a' r : ℤ) ∣ aZ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a' r)) (Int.natAbs_dvd_self)
      have hd_c' : Nat.gcd a' r ∣ c' := by
        apply sq_dvd_two_mul_sq
        obtain ⟨u1, hu1⟩ := Nat.gcd_dvd_left a' r
        obtain ⟨u2, hu2⟩ := Nat.gcd_dvd_right a' r
        refine ⟨u1 ^ 2 + u2 ^ 2, ?_⟩
        calc 2 * c' ^ 2 = a' ^ 2 + r ^ 2 := hap'_nat.symm
          _ = (Nat.gcd a' r * u1) ^ 2 + (Nat.gcd a' r * u2) ^ 2 := by rw [← hu1, ← hu2]
          _ = (Nat.gcd a' r) ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
      have hd_sZ : (Nat.gcd a' r : ℤ) ∣ (s : ℤ) := by
        have hs_lin : (s : ℤ) = 3 * aZ + 4 * (c' : ℤ) := by rw [hc'Z]; dsimp [aZ]; ring
        rw [hs_lin]
        exact dvd_add (dvd_mul_of_dvd_right hd_a' 3)
          (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd_c') 4)
      exact Nat.dvd_gcd (Nat.gcd_dvd_right a' r) (Int.natCast_dvd_natCast.mp hd_sZ)
    · have hd_c : Nat.gcd r s ∣ c := gcd_dvd_center_of_isOrderedThreeAP h
      have hd_aZ : (Nat.gcd r s : ℤ) ∣ aZ := by
        dsimp [aZ]
        exact dvd_sub
          (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right r s)) 3)
          (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd_c) 4)
      have hd_a' : Nat.gcd r s ∣ a' := Int.natAbs_dvd_natAbs.mpr hd_aZ
      exact Nat.dvd_gcd hd_a' (Nat.gcd_dvd_left r s)
  exact ⟨h2s_lt_3c, by omega, by omega, ha'_pos, hap'_nat, hdiff, hgcd⟩

/-- Each of the three Barning generators maps any `IsOrderedThreeAP a c b` into its respective
disjoint slope cone while preserving `IsOrderedThreeAP` and `Nat.gcd`. -/
theorem barning_branches_preserve {a c b : ℕ} (h : IsOrderedThreeAP a c b) :
    (IsOrderedThreeAP a (3 * c + 2 * b) (4 * c + 3 * b) ∧
      7 * (3 * c + 2 * b) < 5 * (4 * c + 3 * b)) ∧
    (IsOrderedThreeAP b (3 * c + 2 * a) (4 * c + 3 * a) ∧
      4 * (3 * c + 2 * a) < 3 * (4 * c + 3 * a) ∧
      5 * (4 * c + 3 * a) < 7 * (3 * c + 2 * a)) ∧
    (2 * a < 3 * c ∧ IsOrderedThreeAP b (3 * c - 2 * a) (4 * c - 3 * a) ∧
      3 * (4 * c - 3 * a) < 4 * (3 * c - 2 * a)) := by
  obtain ⟨ha, hac, hcb, hap⟩ := h
  have hb_lt_2c : b < 2 * c := by nlinarith
  have h_b3_gt : b < 3 * c - 2 * a := by
    by_contra hle
    have h1 : 3 * c - 2 * a ≤ b := by omega
    have h2 : (3 * c - 2 * a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := by
      have hnn : (0 : ℤ) ≤ 3 * (c : ℤ) - 2 * (a : ℤ) := by omega
      have hleZ : 3 * (c : ℤ) - 2 * (a : ℤ) ≤ (b : ℤ) := by omega
      nlinarith
    have hapZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hap
    have hdiff : (3 * (c : ℤ) - 2 * (a : ℤ)) ^ 2 - (b : ℤ) ^ 2 =
        (7 * (c : ℤ) - 5 * (a : ℤ)) * ((c : ℤ) - (a : ℤ)) := by linarith
    have hpos : 0 < (7 * (c : ℤ) - 5 * (a : ℤ)) * ((c : ℤ) - (a : ℤ)) :=
      mul_pos (by omega) (by omega)
    have hcast : (3 * c - 2 * a : ℤ) = 3 * (c : ℤ) - 2 * (a : ℤ) := by omega
    rw [hcast] at h2
    linarith
  refine ⟨⟨⟨ha, by omega, by omega, by nlinarith⟩, by omega⟩,
    ⟨⟨by omega, by omega, by omega, by nlinarith⟩, by omega, by omega⟩,
    ⟨by omega, ⟨by omega, h_b3_gt, by omega, ?_⟩, by omega⟩⟩
  zify [show 2 * a ≤ 3 * c by omega, show 3 * a ≤ 4 * c by omega]
  have hapZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hap
  linarith

/-- **Barning–Pell Decomposition Theorem for Square 3-APs.**
Every `IsOrderedThreeAP r c s` is either on the fundamental root ray `(g, 5 * g, 7 * g)`
(`5 * s = 7 * c`, `g = Nat.gcd r s`) or arises from a strictly smaller `IsOrderedThreeAP a c' b`
(`c' < c`, `Nat.gcd a b = Nat.gcd r s`) via `barningB1`, `barningB2`, or `barningB3`. -/
theorem orderedThreeAP_barning_decomposition {r c s : ℕ} (h : IsOrderedThreeAP r c s) :
    let g := Nat.gcd r s
    (5 * s = 7 * c ∧ r = g ∧ c = 5 * g ∧ s = 7 * g ∧ s ^ 2 - c ^ 2 = 24 * g ^ 2) ∨
    (7 * c < 5 * s ∧ ∃ a c' b : ℕ, IsOrderedThreeAP a c' b ∧ c' < c ∧
      Nat.gcd a b = g ∧ barningB1 a c' b = (r, c, s)) ∨
    (4 * c < 3 * s ∧ 5 * s < 7 * c ∧ ∃ a c' b : ℕ, IsOrderedThreeAP a c' b ∧ c' < c ∧
      Nat.gcd a b = g ∧ barningB2 a c' b = (r, c, s)) ∨
    (3 * s < 4 * c ∧ ∃ a c' b : ℕ, IsOrderedThreeAP a c' b ∧ c' < c ∧
      Nat.gcd a b = g ∧ barningB3 a c' b = (r, c, s)) := by
  obtain ⟨h2s3c, hc'_pos, hc'_lt, ha'_pos, hap', hdiff, hgcd⟩ := pellDown_properties h
  have ⟨hr, hrc, hcs, hap⟩ := h
  set c' : ℕ := 3 * c - 2 * s
  set a' : ℕ := (3 * (s : ℤ) - 4 * (c : ℤ)).natAbs
  rcases lt_trichotomy (5 * s) (7 * c) with hlt57 | heq57 | hgt57
  · -- 5 * s < 7 * c: here c' < r and a' < c' < r
    right; right
    have hc'_lt_r : c' < r := by
      apply nat_lt_of_sq_sub_neg
      rw [hdiff]
      exact mul_neg_of_neg_of_pos (by omega) (by omega)
    have hne34 := three_mul_ne_four_mul_of_isOrderedThreeAP h
    rcases lt_or_gt_of_ne hne34 with hlt34 | hgt34
    · right
      have ha'_eq : a' = 4 * c - 3 * s := natAbs_linear_neg (le_of_lt hlt34)
      have ha'_lt_c' : a' < c' := by omega
      have hap_sub : IsOrderedThreeAP a' c' r := ⟨ha'_pos, ha'_lt_c', hc'_lt_r, hap'⟩
      refine ⟨hlt34, a', c', r, hap_sub, hc'_lt, hgcd, ?_⟩
      dsimp [barningB3]; ext <;> simp <;> omega
    · left
      have ha'_eq : a' = 3 * s - 4 * c := natAbs_linear_pos (le_of_lt hgt34)
      have ha'_lt_c' : a' < c' := by omega
      have hap_sub : IsOrderedThreeAP a' c' r := ⟨ha'_pos, ha'_lt_c', hc'_lt_r, hap'⟩
      refine ⟨hgt34, hlt57, a', c', r, hap_sub, hc'_lt, hgcd, ?_⟩
      dsimp [barningB2]; ext <;> simp <;> omega
  · -- Root ray: 5 * s = 7 * c
    left
    have hc'_eq_r : c' = r := by
      apply nat_eq_of_sq_sub_zero
      have h0 : 5 * (s : ℤ) - 7 * (c : ℤ) = 0 := by omega
      rw [hdiff, h0, zero_mul]
    have hr_eq : 5 * r = c := by omega
    have hs_eq : s = 7 * r := by omega
    have hg_eq : Nat.gcd r s = r := by
      rw [hs_eq]
      exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl r) (dvd_mul_left r 7))
    refine ⟨heq57, hg_eq.symm, by omega, by omega, ?_⟩
    change s ^ 2 - c ^ 2 = 24 * (Nat.gcd r s) ^ 2
    rw [hg_eq, hs_eq, ← hr_eq]
    have hsub_sq : (7 * r) ^ 2 = 24 * r ^ 2 + (5 * r) ^ 2 := by ring
    exact Nat.sub_eq_of_eq_add hsub_sq
  · -- 7 * c < 5 * s: here r < c' < a' and 4 * c < 3 * s
    right; left
    have hr_lt_c' : r < c' := by
      apply nat_lt_of_sq_sub_neg
      have hpos : 0 < (c' : ℤ) ^ 2 - (r : ℤ) ^ 2 := by
        rw [hdiff]; exact mul_pos (by omega) (by omega)
      linarith
    have ha'_eq : a' = 3 * s - 4 * c := natAbs_linear_pos (by omega)
    have hc'_lt_a' : c' < a' := by omega
    have hap_sub : IsOrderedThreeAP r c' a' := ⟨hr, hr_lt_c', hc'_lt_a', by rw [Nat.add_comm]; exact hap'⟩
    refine ⟨hgt57, r, c', a', hap_sub, hc'_lt, by rw [Nat.gcd_comm]; exact hgcd, ?_⟩
    dsimp [barningB1]; ext <;> simp <;> omega

/-- Universal well-founded Barning lower bound: every `IsOrderedThreeAP r c s` satisfies
`5 * Nat.gcd r s ≤ c`, with equality iff `5 * s = 7 * c`. -/
theorem orderedThreeAP_center_ge_five_gcd :
    ∀ c r s : ℕ, IsOrderedThreeAP r c s → 5 * Nat.gcd r s ≤ c
  | c, r, s, h => by
    rcases orderedThreeAP_barning_decomposition h with
      ⟨_, _, hc5, _, _⟩ | ⟨_, a, c', b, hsub, hlt, hg, _⟩ |
      ⟨_, _, a, c', b, hsub, hlt, hg, _⟩ | ⟨_, a, c', b, hsub, hlt, hg, _⟩
    · omega
    · have ih := orderedThreeAP_center_ge_five_gcd c' a b hsub; omega
    · have ih := orderedThreeAP_center_ge_five_gcd c' a b hsub; omega
    · have ih := orderedThreeAP_center_ge_five_gcd c' a b hsub; omega
termination_by c => c

/-- Sharpened non-root Barning height bound: every `IsOrderedThreeAP r c s` with `5 * s ≠ 7 * c`
(depth `≥ 1` above the root ray) satisfies `13 * Nat.gcd r s ≤ c` (attained at `(7g, 13g, 17g)`). -/
theorem orderedThreeAP_nonroot_center_ge_thirteen_gcd {r c s : ℕ}
    (h : IsOrderedThreeAP r c s) (hnroot : 5 * s ≠ 7 * c) :
    13 * Nat.gcd r s ≤ c := by
  rcases orderedThreeAP_barning_decomposition h with
    ⟨heq, _⟩ | ⟨_, a, c', b, hsub, _, hg, hB1⟩ |
    ⟨_, _, a, c', b, hsub, _, hg, hB2⟩ | ⟨_, a, c', b, hsub, _, hg, hB3⟩
  · exact absurd heq hnroot
  · have hc'5 := orderedThreeAP_center_ge_five_gcd c' a b hsub
    have hb_gt : c' < b := hsub.2.2.1
    have hc_eq : 3 * c' + 2 * b = c := congrArg (fun x => x.2.1) hB1
    omega
  · have hc'5 := orderedThreeAP_center_ge_five_gcd c' a b hsub
    have hg_le_a : Nat.gcd a b ≤ a := Nat.le_of_dvd hsub.1 (Nat.gcd_dvd_left a b)
    have hc_eq : 3 * c' + 2 * a = c := congrArg (fun x => x.2.1) hB2
    omega
  · by_cases hsub_root : 5 * b = 7 * c'
    · rcases orderedThreeAP_barning_decomposition hsub with
        ⟨_, ha_g, hc'_5g, _, _⟩ | ⟨hgt, _⟩ | ⟨_, hlt, _⟩ | ⟨hlt34, _⟩
      · have hc_eq : 3 * c' - 2 * a = c := congrArg (fun x => x.2.1) hB3
        omega
      · omega
      · omega
      · omega
    · have hc'13 := orderedThreeAP_nonroot_center_ge_thirteen_gcd hsub hsub_root
      have hac' : a < c' := hsub.2.1
      have hc_eq : 3 * c' - 2 * a = c := congrArg (fun x => x.2.1) hB3
      omega
termination_by c

/-! ### Part 2: Pell Center-Splitting Obstruction & Depth `≥ 2` Law on Magic Squares -/

/-- Exact integer cross-difference identity for Pell-descended centers across two lines:
`((3 * c - 2 * s₁) - (3 * c - 2 * s₂)) * (s₁ + s₂) = -2 * (d₁ - d₂)`. -/
theorem pell_descended_center_diff_identity {c s₁ s₂ d₁ d₂ : ℤ}
    (hs₁ : s₁ ^ 2 = c ^ 2 + d₁) (hs₂ : s₂ ^ 2 = c ^ 2 + d₂) :
    ((3 * c - 2 * s₁) - (3 * c - 2 * s₂)) * (s₁ + s₂) = -2 * (d₁ - d₂) := by
  linarith [show ((3 * c - 2 * s₁) - (3 * c - 2 * s₂)) * (s₁ + s₂) =
      -2 * (s₁ ^ 2 - s₂ ^ 2) by ring]

/-- **Pell Center-Splitting Obstruction & Barning Depth `≥ 2` Theorem.**
For any normalized `RootSquare3x3` (`R.AllPos`, `IsMagicSquareOfSquares R.toSquare`,
`R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v`, `0 < v < u`), the four Pell-descended centers
`c₁' = 3 * r11 - 2 * r22`, `c₂' = 3 * r11 - 2 * r20`, `c₃' = 3 * r11 - 2 * r01`,
`c₄' = 3 * r11 - 2 * r10` satisfy:
1. `0 < c₃' < c₁' < c₂' < R.r11` and `c₁' < c₄' < R.r11`, with `[c₁', c₂', c₃', c₄'].Nodup`;
2. At most **one** of `[R.r22, R.r20, R.r01, R.r10]` lies on the Barning root ray `5 * s = 7 * R.r11`
   (and if one does, `5 ∣ R.r11`), so at least **three** lines lie at Barning tree depth `≥ 2`
   and satisfy `13 * Nat.gcd r_k s_k ≤ R.r11`. -/
theorem pell_center_splitting_and_depth_obstruction (R : RootSquare3x3) (u v : ℤ)
    (hpos : R.AllPos) (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v)
    (hv : 0 < v) (hvu : v < u) :
    let c := R.r11
    let c₁' := 3 * c - 2 * R.r22
    let c₂' := 3 * c - 2 * R.r20
    let c₃' := 3 * c - 2 * R.r01
    let c₄' := 3 * c - 2 * R.r10
    (0 < c₃' ∧ c₃' < c₁' ∧ c₁' < c₂' ∧ c₂' < c ∧ c₁' < c₄' ∧ c₄' < c ∧
      [c₁', c₂', c₃', c₄'].Nodup) ∧
    ([R.r22, R.r20, R.r01, R.r10].countP (fun s => 5 * s == 7 * c) ≤ 1) ∧
    ((∃ s ∈ [R.r22, R.r20, R.r01, R.r10], 5 * s = 7 * c) → 5 ∣ c) := by
  obtain ⟨_, hr21_00, hr00_12, hr12_11, hr02_11, hr11_20, hr11_10, hr20_22, hr10_22, hr22_01⟩ :=
    normalized_lucas_root_ordering R ((R.r11 : ℤ) ^ 2) u v hpos hluc hv hvu
  have e00 : (R.r00 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 - u := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a00 hluc
  have e22 : (R.r22 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 + u := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a22 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a02 hluc
  have e20 : (R.r20 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a20 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 - u - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a21 hluc
  have e01 : (R.r01 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 + u + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a01 hluc
  have e12 : (R.r12 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 - u + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a12 hluc
  have e10 : (R.r10 : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 + u - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a10 hluc
  have hap3 : IsOrderedThreeAP R.r21 R.r11 R.r01 :=
    ⟨hpos.2.2.2.2.2.2.2.1, by omega, by omega, by exact_mod_cast (show (R.r21 : ℤ) ^ 2 + (R.r01 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 by linarith)⟩
  have h2r01 : 2 * R.r01 < 3 * R.r11 := (pellDown_properties hap3).1
  have hu2v : u ≠ 2 * v := ((distinct_lucas_iff ((R.r11 : ℤ) ^ 2) u v).mp (hluc ▸ hmag.2.1)).2.2.2.2.1
  have hr20_ne_r10 : R.r20 ≠ R.r10 := by
    intro heq
    have hsq : (R.r20 : ℤ) ^ 2 = (R.r10 : ℤ) ^ 2 := by rw [heq]
    omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩, ?_, ?_⟩
  · exact nodup_four_nat (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [List.countP_cons, List.countP_nil, beq_iff_eq]
    have hne12 : R.r22 ≠ R.r20 := by omega
    have hne13 : R.r22 ≠ R.r01 := by omega
    have hne14 : R.r22 ≠ R.r10 := by omega
    have hne23 : R.r20 ≠ R.r01 := by omega
    have hne34 : R.r01 ≠ R.r10 := by omega
    split_ifs <;> omega
  · rintro ⟨s, hs_mem, hs_eq⟩
    have hdvd25 : 25 ∣ 49 * R.r11 ^ 2 := by
      have hsq : (5 * s) ^ 2 = (7 * R.r11) ^ 2 := by rw [hs_eq]
      exact ⟨s ^ 2, by linarith⟩
    have hdvd_c2 : 25 ∣ R.r11 ^ 2 :=
      (by decide : Nat.Coprime 25 49).dvd_of_dvd_mul_left hdvd25
    have h5_prime : Nat.Prime 5 := by decide
    exact h5_prime.dvd_of_dvd_pow (dvd_trans ⟨5, rfl⟩ hdvd_c2)

/-! ### Part 3: Multiplicative Naive Height (`entryProd`) & Master Genus-3 Curve Point -/

/-- Product of all 9 entries of a `3 × 3` square (the naive multiplicative height invariant). -/
def entryProd (S : Square3x3) : ℤ :=
  S.a00 * S.a01 * S.a02 * S.a10 * S.a11 * S.a12 * S.a20 * S.a21 * S.a22

/-- Product of the 8 perimeter roots of a `RootSquare3x3`. -/
def perimeterRootProd (R : RootSquare3x3) : ℕ :=
  R.r00 * R.r22 * R.r02 * R.r20 * R.r01 * R.r21 * R.r10 * R.r12

/-- Exact polynomial factorization of `entryProd` on `lucasSquare C u v`. -/
theorem entryProd_lucasSquare (C u v : ℤ) :
    entryProd (lucasSquare C u v) =
      C * ((C ^ 2 - u ^ 2) * (C ^ 2 - v ^ 2) *
        (C ^ 2 - (u + v) ^ 2) * (C ^ 2 - (u - v) ^ 2)) := by
  dsimp [entryProd, lucasSquare]
  ring

/-- **Genus-3 Octic Hyperelliptic Curve Realization.**
On any `RootSquare3x3` with `R.toSquare = lucasSquare C u v`, the perimeter root product
`Y = perimeterRootProd R` satisfies `Y ^ 2 = ∏_{k=1}^4 (C ^ 2 - d_k ^ 2)`. -/
theorem perimeterRootProd_sq_eq_octic_product (R : RootSquare3x3) (C u v : ℤ)
    (hluc : R.toSquare = lucasSquare C u v) :
    (perimeterRootProd R : ℤ) ^ 2 =
      (C ^ 2 - u ^ 2) * (C ^ 2 - v ^ 2) *
        (C ^ 2 - (u + v) ^ 2) * (C ^ 2 - (u - v) ^ 2) := by
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a00 hluc
  have e22 : (R.r22 : ℤ) ^ 2 = C + u := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a22 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a02 hluc
  have e20 : (R.r20 : ℤ) ^ 2 = C + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a20 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = C - u - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a21 hluc
  have e01 : (R.r01 : ℤ) ^ 2 = C + u + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a01 hluc
  have e12 : (R.r12 : ℤ) ^ 2 = C - u + v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a12 hluc
  have e10 : (R.r10 : ℤ) ^ 2 = C + u - v := by simpa [RootSquare3x3.toSquare, lucasSquare] using congrArg Square3x3.a10 hluc
  dsimp [perimeterRootProd]
  push_cast
  calc ((R.r00 : ℤ) * R.r22 * R.r02 * R.r20 * R.r01 * R.r21 * R.r10 * R.r12) ^ 2
      = ((R.r00 : ℤ) ^ 2 * (R.r22 : ℤ) ^ 2) * ((R.r02 : ℤ) ^ 2 * (R.r20 : ℤ) ^ 2) *
          ((R.r21 : ℤ) ^ 2 * (R.r01 : ℤ) ^ 2) * ((R.r12 : ℤ) ^ 2 * (R.r10 : ℤ) ^ 2) := by ring
    _ = ((C - u) * (C + u)) * ((C - v) * (C + v)) *
          ((C - u - v) * (C + u + v)) * ((C - u + v) * (C + u - v)) := by
        rw [e00, e22, e02, e20, e21, e01, e12, e10]
    _ = (C ^ 2 - u ^ 2) * (C ^ 2 - v ^ 2) *
          (C ^ 2 - (u + v) ^ 2) * (C ^ 2 - (u - v) ^ 2) := by ring

private def octicFactorProd (C x y : ℤ) : ℤ :=
  (C ^ 2 - x ^ 2) * (C ^ 2 - y ^ 2) * (C ^ 2 - (x + y) ^ 2) * (C ^ 2 - (x - y) ^ 2)

private theorem octicFactorProd_abs (C x y : ℤ) :
    octicFactorProd C |x| |y| = octicFactorProd C x y := by
  have hx : octicFactorProd C |x| y = octicFactorProd C x y := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; dsimp [octicFactorProd]; ring
  have hy : octicFactorProd C |x| |y| = octicFactorProd C |x| y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; dsimp [octicFactorProd]; ring
  exact hy.trans hx

private theorem octicFactorProd_comm (C x y : ℤ) :
    octicFactorProd C y x = octicFactorProd C x y := by
  dsimp [octicFactorProd]; ring

private theorem single_factor_bounds {C d lo : ℤ}
    (hd_lo : 1 ≤ d) (hd_hi : d ≤ C - lo) :
    lo * (2 * C - lo) ≤ C ^ 2 - d ^ 2 ∧ C ^ 2 - d ^ 2 < C ^ 2 := by
  constructor <;> nlinarith

private theorem mul_lt_mul_pos {a b c d : ℤ} (h1 : a ≤ b) (h2 : c < d)
    (ha : 0 < a) (hc : 0 < c) : a * c < b * d := by
  calc a * c ≤ b * c := mul_le_mul_of_nonneg_right h1 (le_of_lt hc)
    _ < b * d := mul_lt_mul_of_pos_left h2 (lt_of_lt_of_le ha h1)

private theorem octicFactorProd_strict_bounds {C A B : ℤ}
    (hC : 5 ≤ C) (hB : 1 ≤ B) (hBA : B < A) (hAB : A + B ≤ C - 1) :
    (2 * C - 1) ^ 4 < octicFactorProd C A B ∧ octicFactorProd C A B < C ^ 8 := by
  obtain ⟨f1_lo, f1_hi⟩ := single_factor_bounds (by omega : 1 ≤ A) (by omega : A ≤ C - 2)
  obtain ⟨f2_lo, f2_hi⟩ := single_factor_bounds hB (by omega : B ≤ C - 2)
  obtain ⟨f3_lo, f3_hi⟩ := single_factor_bounds (by omega : 1 ≤ A + B) hAB
  obtain ⟨f4_lo, f4_hi⟩ := single_factor_bounds (by omega : 1 ≤ A - B) (by omega : A - B ≤ C - 2)
  have hbase_pos : 0 < 2 * C - 1 := by omega
  have f1_gt : 2 * C - 1 < C ^ 2 - A ^ 2 := by linarith
  have f2_gt : 2 * C - 1 < C ^ 2 - B ^ 2 := by linarith
  have f3_ge : 2 * C - 1 ≤ C ^ 2 - (A + B) ^ 2 := by linarith
  have f4_gt : 2 * C - 1 < C ^ 2 - (A - B) ^ 2 := by linarith
  have f1_pos : 0 < C ^ 2 - A ^ 2 := lt_trans hbase_pos f1_gt
  have f2_pos : 0 < C ^ 2 - B ^ 2 := lt_trans hbase_pos f2_gt
  have f3_pos : 0 < C ^ 2 - (A + B) ^ 2 := lt_of_lt_of_le hbase_pos f3_ge
  have f4_pos : 0 < C ^ 2 - (A - B) ^ 2 := lt_trans hbase_pos f4_gt
  have p12_lo : (2 * C - 1) * (2 * C - 1) < (C ^ 2 - A ^ 2) * (C ^ 2 - B ^ 2) :=
    mul_lt_mul_pos (le_of_lt f1_gt) f2_gt hbase_pos hbase_pos
  have p34_lo : (2 * C - 1) * (2 * C - 1) < (C ^ 2 - (A + B) ^ 2) * (C ^ 2 - (A - B) ^ 2) :=
    mul_lt_mul_pos f3_ge f4_gt hbase_pos hbase_pos
  have hp2_pos : 0 < (2 * C - 1) * (2 * C - 1) := mul_pos hbase_pos hbase_pos
  have p1234_lo := mul_lt_mul_pos (le_of_lt p12_lo) p34_lo hp2_pos hp2_pos
  have p12_hi := mul_lt_mul_pos (le_of_lt f1_hi) f2_hi f1_pos f2_pos
  have p34_hi := mul_lt_mul_pos (le_of_lt f3_hi) f4_hi f3_pos f4_pos
  have p1234_hi := mul_lt_mul_pos (le_of_lt p12_hi) p34_hi (mul_pos f1_pos f2_pos) (mul_pos f3_pos f4_pos)
  dsimp [octicFactorProd]
  constructor
  · linarith [show (2 * C - 1) ^ 4 = ((2 * C - 1) * (2 * C - 1)) * ((2 * C - 1) * (2 * C - 1)) by ring,
      show ((C ^ 2 - A ^ 2) * (C ^ 2 - B ^ 2)) *
        ((C ^ 2 - (A + B) ^ 2) * (C ^ 2 - (A - B) ^ 2)) =
      (C ^ 2 - A ^ 2) * (C ^ 2 - B ^ 2) *
        (C ^ 2 - (A + B) ^ 2) * (C ^ 2 - (A - B) ^ 2) by ring]
  · linarith [show (C ^ 2 * C ^ 2) * (C ^ 2 * C ^ 2) = C ^ 8 by ring,
      show ((C ^ 2 - A ^ 2) * (C ^ 2 - B ^ 2)) *
        ((C ^ 2 - (A + B) ^ 2) * (C ^ 2 - (A - B) ^ 2)) =
      (C ^ 2 - A ^ 2) * (C ^ 2 - B ^ 2) *
        (C ^ 2 - (A + B) ^ 2) * (C ^ 2 - (A - B) ^ 2) by ring]

/-- **Sharp Two-Sided Multiplicative Height Bounds (`C * (2C - 1) ^ 4 < entryProd S < C ^ 9`).**
For every `3 × 3` magic square of distinct positive squares `S`, its 9-entry product strictly
satisfies `S.a11 * (2 * S.a11 - 1) ^ 4 < entryProd S` and `entryProd S < S.a11 ^ 9`. -/
theorem entryProd_strict_height_bounds (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 * (2 * S.a11 - 1) ^ 4 < entryProd S ∧ entryProd S < S.a11 ^ 9 := by
  obtain ⟨C, u, v, hv, hvu, _, hnorm, hC_eq⟩ := exists_normalized_lucas_of_magic S hS
  rcases hS.1 with ⟨M, hM⟩
  have hSluc := ((isMagic_iff_lucas S M).mp hM).2
  set C₀ := S.a11
  set u₀ := S.a22 - S.a11
  set v₀ := S.a20 - S.a11
  have hmag₀ : IsMagicSquareOfSquares (lucasSquare C₀ u₀ v₀) := hSluc ▸ hS
  obtain ⟨_, hu₀, hv₀, huv₀, hsub₀⟩ := lucas_four_steps_distinct C₀ u₀ v₀ hmag₀.2.1
  obtain ⟨habs_le, _, _, _⟩ := unnormalized_quadratic_step_bounds C₀ u₀ v₀ hmag₀
  have hC₀_ge5 : 5 ≤ C₀ := by
    obtain ⟨_, _, _, _, h5⟩ := normalized_step_lower_bounds C u v hnorm hv hvu
    dsimp [lucasSquare] at hC_eq
    linarith
  have hu_pos : 1 ≤ |u₀| := by have := abs_pos.mpr hu₀; omega
  have hv_pos : 1 ≤ |v₀| := by have := abs_pos.mpr hv₀; omega
  have hne_abs : |u₀| ≠ |v₀| := by
    intro heq
    rcases le_or_gt 0 u₀ with hu | hu <;> rcases le_or_gt 0 v₀ with hv' | hv' <;>
      simp only [abs_of_nonneg, abs_of_neg, *] at heq <;> omega
  have hoctic : (2 * C₀ - 1) ^ 4 < octicFactorProd C₀ u₀ v₀ ∧ octicFactorProd C₀ u₀ v₀ < C₀ ^ 8 := by
    rw [← octicFactorProd_abs]
    rcases lt_or_gt_of_ne hne_abs with hlt | hgt
    · rw [← octicFactorProd_comm]
      exact octicFactorProd_strict_bounds hC₀_ge5 hu_pos hlt (by linarith)
    · exact octicFactorProd_strict_bounds hC₀_ge5 hv_pos hgt habs_le
  have hprod_eq : entryProd S = C₀ * octicFactorProd C₀ u₀ v₀ := by
    calc entryProd S = entryProd (lucasSquare C₀ u₀ v₀) := congrArg entryProd hSluc
      _ = C₀ * octicFactorProd C₀ u₀ v₀ := entryProd_lucasSquare C₀ u₀ v₀
  rw [hprod_eq]
  constructor
  · exact mul_lt_mul_of_pos_left hoctic.1 (by omega)
  · have hhi := mul_lt_mul_of_pos_left hoctic.2 (show 0 < C₀ by omega)
    linarith [show C₀ * C₀ ^ 8 = C₀ ^ 9 by ring]

end MagicSquared.Descent.BarningPellTreeAndDescent
