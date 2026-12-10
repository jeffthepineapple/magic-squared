import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.CenterParityAndSign
import MagicSquared.Modular.Mod24
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Elliptic.FourTorsionAbsence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exact 2-Adic Pole Growth and Elementary Infinite-Order Proofs on Magic-Square Curves

Extending `MagicSquared.Elliptic.FourTorsionAbsence` (`iterDup`), this module gives a Mazur-free
proof via 2-adic denominator growth (`HasExactTwoAdicPole k X Y`: `X = u / (2^k * m)^2`,
`Y = v / (2^k * m)^3` with `u, v, m` odd) that any odd 3-AP of squares — and simultaneously all
four curves `E_u, E_v, E_{u+v}, E_{u-v}` of any `IsMagicSquareOfSquares S` — possess strictly
injective `[2^n]`-orbits of non-2-torsion rational points with nonzero square abscissas.
-/

namespace MagicSquared.Elliptic.InfiniteOrderTwoAdic

open MagicSquared.Elliptic.DuplicationFormula (X2 Y2 X2_scale Y2_scale)
open MagicSquared.Elliptic.FourTorsionAbsence
  (dupPoint iterDup iterDup_zero iterDup_succ iterDup_isNonTwoTorsionRat iterDup_pos_iter_properties)
open MagicSquared.Core.CenterParityAndSign (rootSquare_eq_lucas primitive_all_roots_odd)

/-! ### 1. Exact 2-Adic Pole Representation -/

/-- `(X, Y) ∈ ℚ × ℚ` has an exact 2-adic pole of order `(2k, 3k)` if
`X = u / (2^k * m)^2` and `Y = v / (2^k * m)^3` for odd integers `u, v, m`. -/
def HasExactTwoAdicPole (k : ℕ) (X Y : ℚ) : Prop :=
  ∃ u v m : ℤ, Odd u ∧ Odd v ∧ Odd m ∧
    X = (u : ℚ) / ((2 ^ k : ℤ) * m : ℚ) ^ 2 ∧
    Y = (v : ℚ) / ((2 ^ k : ℤ) * m : ℚ) ^ 3

private theorem int_ne_zero_of_odd {a : ℤ} (ha : Odd a) : a ≠ 0 := by
  rintro rfl; rcases ha with ⟨r, hr⟩; omega

private theorem odd_int_of_odd_nat {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  rcases hn with ⟨k, rfl⟩
  exact ⟨(k : ℤ), by push_cast; ring⟩

private theorem odd_add_two_mul {a t : ℤ} (ha : Odd a) : Odd (a + 2 * t) := by
  rcases ha with ⟨r, rfl⟩
  exact ⟨r + t, by ring⟩

/-! ### 2. Exact 2-Adic Pole Increment Under Point Duplication -/

/-- Unified pole-increment lemma: if `HasExactTwoAdicPole k X Y` with `b = 2^k * m` and
`Even (d * b^2)`, then `HasExactTwoAdicPole (k + 1) (X2 d X Y) (Y2 d X Y)`. -/
theorem hasExactTwoAdicPole_succ_of_even_term {k : ℕ} {d : ℤ} {X Y : ℚ}
    (hpole : HasExactTwoAdicPole k X Y)
    (heven : ∀ m : ℤ, Odd m → Even (d * ((2 ^ k : ℤ) * m) ^ 2)) :
    HasExactTwoAdicPole (k + 1) (X2 (d : ℚ) X Y) (Y2 (d : ℚ) X Y) := by
  obtain ⟨u, v, m, hu, hv, hm, hX, hY⟩ := hpole
  set b : ℤ := (2 ^ k : ℤ) * m
  obtain ⟨r, hr⟩ := heven m hm
  have hr2 : d * b ^ 2 = 2 * r := by dsimp [b]; linarith
  set A : ℤ := u ^ 2 + d ^ 2 * b ^ 4
  set B : ℤ := u ^ 4 - 6 * d ^ 2 * b ^ 4 * u ^ 2 + d ^ 4 * b ^ 8
  have hdb4 : d ^ 2 * b ^ 4 = 4 * r ^ 2 := by linear_combination (d * b ^ 2 + 2 * r) * hr2
  have hdb8 : d ^ 4 * b ^ 8 = 16 * r ^ 4 := by linear_combination (d ^ 2 * b ^ 4 + 4 * r ^ 2) * hdb4
  have hA_odd : Odd A := by
    have hA_eq : A = u ^ 2 + 2 * (2 * r ^ 2) := by dsimp [A]; linear_combination hdb4
    rw [hA_eq]; exact odd_add_two_mul (hu.pow (n := 2))
  have hB_odd : Odd B := by
    have hB_eq : B = u ^ 4 + 2 * (-12 * r ^ 2 * u ^ 2 + 8 * r ^ 4) := by
      dsimp [B]; linear_combination -6 * u ^ 2 * hdb4 + hdb8
    rw [hB_eq]; exact odd_add_two_mul (hu.pow (n := 4))
  have hb_ne : (b : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero k (by decide)) (int_ne_zero_of_odd hm))
  have hb_cast : ((2 ^ k : ℤ) * m : ℚ) = (b : ℚ) := by dsimp [b]; push_cast; ring
  have hden_next : ((2 ^ (k + 1) : ℤ) * ((m * v : ℤ) : ℚ)) = 2 * (b : ℚ) * (v : ℚ) := by
    dsimp [b]; push_cast; rw [pow_succ]; ring
  refine ⟨A ^ 2, A * B, m * v, hA_odd.pow, hA_odd.mul hB_odd, hm.mul hv, ?_, ?_⟩
  · unfold X2; rw [hX, hY, hb_cast, hden_next]
    have hnum : (((u : ℚ) / (b : ℚ) ^ 2) ^ 2 + (d : ℚ) ^ 2) ^ 2 =
        ((A ^ 2 : ℤ) : ℚ) / (b : ℚ) ^ 8 := by dsimp [A]; field_simp [hb_ne]; ring
    have hden : 4 * ((v : ℚ) / (b : ℚ) ^ 3) ^ 2 = (2 * (b : ℚ) * (v : ℚ)) ^ 2 / (b : ℚ) ^ 8 := by
      field_simp [hb_ne]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 8 hb_ne)]
  · unfold Y2; rw [hX, hY, hb_cast, hden_next]
    have hnum : (((u : ℚ) / (b : ℚ) ^ 2) ^ 2 + (d : ℚ) ^ 2) *
        (((u : ℚ) / (b : ℚ) ^ 2) ^ 4 - 6 * (d : ℚ) ^ 2 * ((u : ℚ) / (b : ℚ) ^ 2) ^ 2 +
          (d : ℚ) ^ 4) = ((A * B : ℤ) : ℚ) / (b : ℚ) ^ 12 := by
      dsimp [A, B]; field_simp [hb_ne]; ring
    have hden : 8 * ((v : ℚ) / (b : ℚ) ^ 3) ^ 3 = (2 * (b : ℚ) * (v : ℚ)) ^ 3 / (b : ℚ) ^ 12 := by
      field_simp [hb_ne]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 12 hb_ne)]

/-- Base step (`k = 0 → 1`): if `HasExactTwoAdicPole 0 X Y` and `Even d`, then doubling yields
`HasExactTwoAdicPole 1 (X2 d X Y) (Y2 d X Y)`. -/
theorem hasExactTwoAdicPole_zero_to_one {d : ℤ} {X Y : ℚ}
    (hd : Even d) (hpole : HasExactTwoAdicPole 0 X Y) :
    HasExactTwoAdicPole 1 (X2 (d : ℚ) X Y) (Y2 (d : ℚ) X Y) := by
  refine hasExactTwoAdicPole_succ_of_even_term hpole (fun m _hm => ?_)
  rcases hd with ⟨t, rfl⟩
  exact ⟨t * ((2 ^ 0 : ℤ) * m) ^ 2, by ring⟩

/-- Inductive step (`k ≥ 1 → k + 1`): for *any* integer `d : ℤ`, `HasExactTwoAdicPole k X Y`
with `1 ≤ k` implies `HasExactTwoAdicPole (k + 1) (X2 d X Y) (Y2 d X Y)`. -/
theorem hasExactTwoAdicPole_succ_of_pos {k : ℕ} (hk : 1 ≤ k) {d : ℤ} {X Y : ℚ}
    (hpole : HasExactTwoAdicPole k X Y) :
    HasExactTwoAdicPole (k + 1) (X2 (d : ℚ) X Y) (Y2 (d : ℚ) X Y) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine hasExactTwoAdicPole_succ_of_even_term hpole (fun m _hm => ?_)
  exact ⟨2 * d * ((2 ^ j : ℤ) * m) ^ 2, by rw [pow_succ]; ring⟩

/-- For any `d : ℤ` with `Even d` and initial point `P` satisfying `HasExactTwoAdicPole 0 P.1 P.2`,
every iterate `iterDup d n P` (`n : ℕ`) has exact 2-adic pole order `n`. -/
theorem iterDup_hasExactTwoAdicPole {d : ℤ} (hd : Even d) {P : ℚ × ℚ}
    (hP : HasExactTwoAdicPole 0 P.1 P.2) (n : ℕ) :
    HasExactTwoAdicPole n (iterDup (d : ℚ) n P).1 (iterDup (d : ℚ) n P).2 := by
  induction' n with n ih
  · exact hP
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hasExactTwoAdicPole_zero_to_one hd ih
    · exact hasExactTwoAdicPole_succ_of_pos hn ih

/-! ### 3. Denominator Separation and Strict Injectivity of `iterDup` -/

/-- Distinct 2-adic pole orders force distinct abscissas (`i < j → Xi ≠ Xj`). -/
theorem abscissa_ne_of_lt_poles {i j : ℕ} {Xi Yi Xj Yj : ℚ}
    (hij : i < j) (hi : HasExactTwoAdicPole i Xi Yi) (hj : HasExactTwoAdicPole j Xj Yj) :
    Xi ≠ Xj := by
  obtain ⟨ui, _vi, mi, hui, _hvi, hmi, hXi, _⟩ := hi
  obtain ⟨uj, _vj, mj, huj, _hvj, hmj, hXj, _⟩ := hj
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = i + (t + 1) := ⟨j - i - 1, by omega⟩
  intro hEq
  have hpi : ((2 : ℚ) ^ i) ≠ 0 := pow_ne_zero i two_ne_zero
  have hpt : ((2 : ℚ) ^ (t + 1)) ≠ 0 := pow_ne_zero (t + 1) two_ne_zero
  have hmiQ : (mi : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (int_ne_zero_of_odd hmi)
  have hmjQ : (mj : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (int_ne_zero_of_odd hmj)
  have hdi : ((2 ^ i : ℤ) * mi : ℚ) = (2 : ℚ) ^ i * (mi : ℚ) := by push_cast; ring
  have hdj : ((2 ^ (i + (t + 1)) : ℤ) * mj : ℚ) =
      (2 : ℚ) ^ i * ((2 : ℚ) ^ (t + 1) * (mj : ℚ)) := by push_cast; rw [pow_add]; ring
  rw [hdi] at hXi
  rw [hdj] at hXj
  have hden_i : ((2 : ℚ) ^ i * (mi : ℚ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hpi hmiQ)
  have hden_j : ((2 : ℚ) ^ i * ((2 : ℚ) ^ (t + 1) * (mj : ℚ))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hpi (mul_ne_zero hpt hmjQ))
  have hcross : (ui : ℚ) * ((2 : ℚ) ^ i * ((2 : ℚ) ^ (t + 1) * (mj : ℚ))) ^ 2 =
      (uj : ℚ) * ((2 : ℚ) ^ i * (mi : ℚ)) ^ 2 :=
    (div_eq_div_iff hden_i hden_j).mp (hXi.symm.trans (hEq.trans hXj))
  have hcancelQ : (ui : ℚ) * ((2 : ℚ) ^ (t + 1) * (mj : ℚ)) ^ 2 = (uj : ℚ) * (mi : ℚ) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hpi)
    linear_combination hcross
  have hcancelZ : ui * ((2 : ℤ) ^ (t + 1) * mj) ^ 2 = uj * mi ^ 2 := by exact_mod_cast hcancelQ
  rcases (by rw [← hcancelZ, pow_succ]; exact ⟨2 * (2 : ℤ) ^ (2 * t) * ui * mj ^ 2, by ring⟩ :
    Even (uj * mi ^ 2)) with ⟨re, hre⟩
  rcases huj.mul (hmi.pow (n := 2)) with ⟨ro, hro⟩
  omega

/-- Whenever `Even d` and `HasExactTwoAdicPole 0 P.1 P.2`, the abscissa map
`n ↦ (iterDup d n P).1` is strictly injective on `ℕ`. -/
theorem iterDup_abscissa_injective {d : ℤ} (hd : Even d) {P : ℚ × ℚ}
    (hP : HasExactTwoAdicPole 0 P.1 P.2) :
    Function.Injective (fun n : ℕ => (iterDup (d : ℚ) n P).1) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (abscissa_ne_of_lt_poles hlt
      (iterDup_hasExactTwoAdicPole hd hP i) (iterDup_hasExactTwoAdicPole hd hP j) hij)
  · rfl
  · exact False.elim (abscissa_ne_of_lt_poles hgt
      (iterDup_hasExactTwoAdicPole hd hP j) (iterDup_hasExactTwoAdicPole hd hP i) hij.symm)

/-- Corollary: `n ↦ iterDup d n P` is strictly injective on `ℕ`. -/
theorem iterDup_injective {d : ℤ} (hd : Even d) {P : ℚ × ℚ}
    (hP : HasExactTwoAdicPole 0 P.1 P.2) :
    Function.Injective (fun n : ℕ => iterDup (d : ℚ) n P) :=
  fun _ _ h => iterDup_abscissa_injective hd hP (congrArg Prod.fst h)

/-- Quadratic scaling equivariance of `iterDup`: for `k ≠ 0` and any non-2-torsion point `P` on
`E_d` (`d ≠ 0`), `iterDup (k^2 * d) n (k^2 * P.1, k^3 * P.2)` scales by `(k^2, k^3)`. -/
theorem iterDup_scale (k d : ℚ) (hk : k ≠ 0) (hd : d ≠ 0) (n : ℕ) (P : ℚ × ℚ)
    (hP : IsNonTwoTorsionPointRat d P.1 P.2) :
    iterDup (k ^ 2 * d) n (k ^ 2 * P.1, k ^ 3 * P.2) =
      (k ^ 2 * (iterDup d n P).1, k ^ 3 * (iterDup d n P).2) := by
  induction' n with n ih
  · rfl
  · simp only [iterDup_succ, ih, dupPoint]
    have hQn := iterDup_isNonTwoTorsionRat d hd n P hP
    exact Prod.ext (X2_scale k d _ _ hk hQn.2) (Y2_scale k d _ _ hk hQn.2)

/-! ### 4. Odd 3-APs and Simultaneous Infinite Order Across All 4 Magic-Square Curves -/

/-- **General Odd 3-AP Infinite-Order Theorem.**
Any 3-term arithmetic progression of odd squares `(x^2, c^2, z^2)` with nonzero step `d`
(`c^2 - x^2 = d`, `z^2 - c^2 = d`) automatically has `Even d` and produces an infinite, strictly
injective `[2^n]`-orbit of non-2-torsion rational points with nonzero square abscissas on `E_d`. -/
theorem odd_three_ap_infinite_order {d x c z : ℤ}
    (hd : d ≠ 0) (hx : Odd x) (hc : Odd c) (hz : Odd z)
    (h1 : c ^ 2 - x ^ 2 = d) (h2 : z ^ 2 - c ^ 2 = d) :
    let P₀ : ℚ × ℚ := (((c ^ 2 : ℤ) : ℚ), ((c * x * z : ℤ) : ℚ))
    Even d ∧
    (∀ n : ℕ, HasExactTwoAdicPole n (iterDup (d : ℚ) n P₀).1 (iterDup (d : ℚ) n P₀).2) ∧
    (∀ n : ℕ, IsNonTwoTorsionPointRat (d : ℚ) (iterDup (d : ℚ) n P₀).1 (iterDup (d : ℚ) n P₀).2) ∧
    (∀ n : ℕ, ∃ r : ℚ, r ≠ 0 ∧ (iterDup (d : ℚ) n P₀).1 = r ^ 2) ∧
    Function.Injective (fun n : ℕ => (iterDup (d : ℚ) n P₀).1) ∧
    Function.Injective (fun n : ℕ => iterDup (d : ℚ) n P₀) := by
  intro P₀
  have hd_even : Even d := by
    rcases hc with ⟨rc, hrc⟩
    rcases hx with ⟨rx, hrx⟩
    exact ⟨2 * rc ^ 2 + 2 * rc - 2 * rx ^ 2 - 2 * rx, by rw [← h1, hrc, hrx]; ring⟩
  have hP0_pole : HasExactTwoAdicPole 0 P₀.1 P₀.2 :=
    ⟨c ^ 2, c * x * z, 1, hc.pow, (hc.mul hx).mul hz, odd_one, by simp [P₀], by simp [P₀]⟩
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hP0_nt : IsNonTwoTorsionPointRat (d : ℚ) P₀.1 P₀.2 := by
    refine ⟨?_, Int.cast_ne_zero.mpr (int_ne_zero_of_odd ((hc.mul hx).mul hz))⟩
    unfold OnCongruentCurveRat
    dsimp [P₀]
    have hx2 : x ^ 2 = c ^ 2 - d := by linarith
    have hz2 : z ^ 2 = c ^ 2 + d := by linarith
    have hZ : (c * x * z) ^ 2 = (c ^ 2) ^ 3 - d ^ 2 * c ^ 2 := by
      calc (c * x * z) ^ 2 = c ^ 2 * x ^ 2 * z ^ 2 := by ring
      _ = c ^ 2 * (c ^ 2 - d) * (c ^ 2 + d) := by rw [hx2, hz2]
      _ = (c ^ 2) ^ 3 - d ^ 2 * c ^ 2 := by ring
    exact_mod_cast hZ
  refine ⟨hd_even, iterDup_hasExactTwoAdicPole hd_even hP0_pole,
    fun n => iterDup_isNonTwoTorsionRat (d : ℚ) hdQ n P₀ hP0_nt,
    fun n => ?_, iterDup_abscissa_injective hd_even hP0_pole, iterDup_injective hd_even hP0_pole⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨(c : ℚ), Int.cast_ne_zero.mpr (int_ne_zero_of_odd hc), by dsimp [P₀]; push_cast; ring⟩
  · exact (iterDup_pos_iter_properties (d : ℚ) hdQ n hn P₀.1 P₀.2 hP0_nt.1 hP0_nt.2).1

/-- Explicit unconditional witness on `E_{24}` (`(x, c, z) = (1, 5, 7)`): `P₀ = (25, 35)` generates
an infinite, strictly injective sequence of square-abscissa rational points on `E_{24}(ℚ)`. -/
theorem curve_E24_infinite_order :
    Function.Injective (fun n : ℕ => (iterDup 24 n (25, 35)).1) ∧
    (∀ n : ℕ, IsNonTwoTorsionPointRat 24 (iterDup 24 n (25, 35)).1 (iterDup 24 n (25, 35)).2) := by
  have h := odd_three_ap_infinite_order (d := 24) (x := 1) (c := 5) (z := 7)
    (by decide) odd_one ⟨2, by ring⟩ ⟨3, by ring⟩ (by ring) (by ring)
  simpa using ⟨h.2.2.2.2.1, h.2.2.1⟩

/-- **Simultaneous Infinite Order on All Four Curves of Any Primitive Magic Square of Squares.**
For any primitive `R : RootSquare3x3` with `R.toSquare = lucasSquare C u v`, the four integral
points sharing abscissa `C = R.r11^2` on `E_u, E_v, E_{u+v}, E_{u-v}` each satisfy
`HasExactTwoAdicPole n` for all `n : ℕ` and generate strictly injective `[2^n]`-orbits. -/
theorem primitive_magic_square_four_curves_infinite_order
    (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hluc : R.toSquare = lucasSquare C u v) :
    let P₁ : ℚ × ℚ := ((C : ℚ), (((R.r11 : ℤ) * (R.r00 : ℤ) * (R.r22 : ℤ) : ℤ) : ℚ))
    let P₂ : ℚ × ℚ := ((C : ℚ), (((R.r11 : ℤ) * (R.r02 : ℤ) * (R.r20 : ℤ) : ℤ) : ℚ))
    let P₃ : ℚ × ℚ := ((C : ℚ), (((R.r11 : ℤ) * (R.r21 : ℤ) * (R.r01 : ℤ) : ℤ) : ℚ))
    let P₄ : ℚ × ℚ := ((C : ℚ), (((R.r11 : ℤ) * (R.r12 : ℤ) * (R.r10 : ℤ) : ℤ) : ℚ))
    (24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v) ∧
    (∀ n : ℕ, HasExactTwoAdicPole n (iterDup (u : ℚ) n P₁).1 (iterDup (u : ℚ) n P₁).2 ∧
              HasExactTwoAdicPole n (iterDup (v : ℚ) n P₂).1 (iterDup (v : ℚ) n P₂).2 ∧
              HasExactTwoAdicPole n (iterDup ((u + v : ℤ) : ℚ) n P₃).1
                (iterDup ((u + v : ℤ) : ℚ) n P₃).2 ∧
              HasExactTwoAdicPole n (iterDup ((u - v : ℤ) : ℚ) n P₄).1
                (iterDup ((u - v : ℤ) : ℚ) n P₄).2) ∧
    Function.Injective (fun n : ℕ => (iterDup (u : ℚ) n P₁).1) ∧
    Function.Injective (fun n : ℕ => (iterDup (v : ℚ) n P₂).1) ∧
    Function.Injective (fun n : ℕ => (iterDup ((u + v : ℤ) : ℚ) n P₃).1) ∧
    Function.Injective (fun n : ℕ => (iterDup ((u - v : ℤ) : ℚ) n P₄).1) := by
  intro P₁ P₂ P₃ P₄
  have h24 := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := primitive_all_roots_odd R hpos hprim hmag
  have hdist : AllDistinct (lucasSquare C u v) := hluc ▸ hmag.2.1
  obtain ⟨_, hu0, hv0, huv0, hsub0⟩ := lucas_four_steps_distinct C u v hdist
  have e00 := congrArg Square3x3.a00 hluc; have e01 := congrArg Square3x3.a01 hluc
  have e02 := congrArg Square3x3.a02 hluc; have e10 := congrArg Square3x3.a10 hluc
  have e11 := congrArg Square3x3.a11 hluc; have e12 := congrArg Square3x3.a12 hluc
  have e20 := congrArg Square3x3.a20 hluc; have e21 := congrArg Square3x3.a21 hluc
  have e22 := congrArg Square3x3.a22 hluc
  dsimp [RootSquare3x3.toSquare, lucasSquare] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  have o1 := odd_three_ap_infinite_order hu0 (odd_int_of_odd_nat h00) (odd_int_of_odd_nat h11)
    (odd_int_of_odd_nat h22) (by linarith) (by linarith)
  have o2 := odd_three_ap_infinite_order hv0 (odd_int_of_odd_nat h02) (odd_int_of_odd_nat h11)
    (odd_int_of_odd_nat h20) (by linarith) (by linarith)
  have o3 := odd_three_ap_infinite_order huv0 (odd_int_of_odd_nat h21) (odd_int_of_odd_nat h11)
    (odd_int_of_odd_nat h01) (by linarith) (by linarith)
  have o4 := odd_three_ap_infinite_order hsub0 (odd_int_of_odd_nat h12) (odd_int_of_odd_nat h11)
    (odd_int_of_odd_nat h10) (by linarith) (by linarith)
  have hC_eq : (((R.r11 : ℤ) ^ 2 : ℤ) : ℚ) = (C : ℚ) := by exact_mod_cast e11
  dsimp only at o1 o2 o3 o4
  rw [hC_eq] at o1 o2 o3 o4
  exact ⟨h24.1, h24.2.1, h24.2.2.1, h24.2.2.2,
    fun n => ⟨o1.2.1 n, o2.2.1 n, o3.2.1 n, o4.2.1 n⟩,
    o1.2.2.2.2.1, o2.2.2.2.2.1, o3.2.2.2.2.1, o4.2.2.2.2.1⟩

/-- **Unconditional Simultaneous Infinite Order on Any `IsMagicSquareOfSquares S` (Primitive or
Scaled).** Every `3 × 3` magic square of squares `S = lucasSquare C u v` yields non-2-torsion
integral points sharing abscissa `C` across `E_u, E_v, E_{u+v}, E_{u-v}` whose `[2^n]`-abscissa
sequences are all strictly injective (`Function.Injective`) on `ℕ`. -/
theorem magic_square_four_curves_infinite_order
    (S : Square3x3) (C u v : ℤ) (hS : IsMagicSquareOfSquares S) (hluc : S = lucasSquare C u v) :
    ∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u C Y₁ ∧ IsNonTwoTorsionPoint v C Y₂ ∧
      IsNonTwoTorsionPoint (u + v) C Y₃ ∧ IsNonTwoTorsionPoint (u - v) C Y₄ ∧
      Function.Injective (fun n : ℕ => (iterDup (u : ℚ) n (C, Y₁)).1) ∧
      Function.Injective (fun n : ℕ => (iterDup (v : ℚ) n (C, Y₂)).1) ∧
      Function.Injective (fun n : ℕ => (iterDup ((u + v : ℤ) : ℚ) n (C, Y₃)).1) ∧
      Function.Injective (fun n : ℕ => (iterDup ((u - v : ℤ) : ℚ) n (C, Y₄)).1) := by
  obtain ⟨_R₀, R, g, _, _, hRpos, hRprim, hRmag, hg, _, _, _, _, _, _, hscale, _⟩ :=
    exists_primitive_of_magic_explicit S hS
  set C₀ : ℤ := (R.r11 : ℤ) ^ 2
  set u₀ : ℤ := (R.r22 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2
  set v₀ : ℤ := (R.r20 : ℤ) ^ 2 - (R.r11 : ℤ) ^ 2
  have hRluc : R.toSquare = lucasSquare C₀ u₀ v₀ := rootSquare_eq_lucas R hRmag
  have hprim_inf := primitive_magic_square_four_curves_infinite_order R C₀ u₀ v₀
    hRpos hRprim hRmag hRluc
  have hRpts := CongruentCurve.rootSquare_to_four_congruent_curves R C₀ u₀ v₀ hRpos hRluc
  obtain ⟨_, hu₀, hv₀, huv₀, hsub₀⟩ := lucas_four_steps_distinct C₀ u₀ v₀ (hRluc ▸ hRmag.2.1)
  have heqS : lucasSquare C u v = (lucasSquare C₀ u₀ v₀).scale ((g : ℤ) ^ 2) :=
    hluc.symm.trans (hscale.trans (congrArg _ hRluc))
  have hC_rel : C = (g : ℤ) ^ 2 * C₀ := by
    have h11 := congrArg Square3x3.a11 heqS; dsimp [Square3x3.scale, lucasSquare] at h11; exact h11
  have hu_rel : u = (g : ℤ) ^ 2 * u₀ := by
    have h22 := congrArg Square3x3.a22 heqS; dsimp [Square3x3.scale, lucasSquare] at h22; linarith
  have hv_rel : v = (g : ℤ) ^ 2 * v₀ := by
    have h20 := congrArg Square3x3.a20 heqS; dsimp [Square3x3.scale, lucasSquare] at h20; linarith
  have hgZ : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg)
  have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg)
  have lift_pt : ∀ {d₀ d Y₀ : ℤ}, d₀ ≠ 0 → d = (g : ℤ) ^ 2 * d₀ →
      IsNonTwoTorsionPoint d₀ C₀ Y₀ →
      Function.Injective (fun n : ℕ => (iterDup (d₀ : ℚ) n (C₀, Y₀)).1) →
      IsNonTwoTorsionPoint d C ((g : ℤ) ^ 3 * Y₀) ∧
      Function.Injective (fun n : ℕ => (iterDup (d : ℚ) n (C, ((g : ℤ) ^ 3 * Y₀ : ℤ))).1) := by
    intro d₀ d Y₀ hd₀ hd_eq hnt hinj
    refine ⟨⟨?_, mul_ne_zero (pow_ne_zero 3 hgZ) hnt.2⟩, fun i j hij => ?_⟩
    · have hcurve₀ : Y₀ ^ 2 = C₀ ^ 3 - d₀ ^ 2 * C₀ := hnt.1
      unfold OnCongruentCurve; rw [hd_eq, hC_rel]
      linear_combination (g : ℤ) ^ 6 * hcurve₀
    · dsimp only at hij
      have hsc : ∀ n : ℕ, (iterDup (d : ℚ) n (C, ((g : ℤ) ^ 3 * Y₀ : ℤ))).1 =
          (g : ℚ) ^ 2 * (iterDup (d₀ : ℚ) n (C₀, Y₀)).1 := fun n => by
        have h1 : (d : ℚ) = (g : ℚ) ^ 2 * (d₀ : ℚ) := by rw [hd_eq]; push_cast; ring
        have h2 : (C : ℚ) = (g : ℚ) ^ 2 * (C₀ : ℚ) := by rw [hC_rel]; push_cast; ring
        have h3 : (((g : ℤ) ^ 3 * Y₀ : ℤ) : ℚ) = (g : ℚ) ^ 3 * (Y₀ : ℚ) := by push_cast; ring
        rw [h1, h2, h3, iterDup_scale (g : ℚ) (d₀ : ℚ) hgQ (Int.cast_ne_zero.mpr hd₀) n
          (C₀, Y₀) (CongruentCurve.isNonTwoTorsionPointRat_of_int hnt)]
      rw [hsc i, hsc j] at hij
      exact hinj (mul_left_cancel₀ (pow_ne_zero 2 hgQ) hij)
  obtain ⟨hnt1, hinj1⟩ := lift_pt (d := u) hu₀ hu_rel hRpts.2.1 hprim_inf.2.2.2.2.2.1
  obtain ⟨hnt2, hinj2⟩ := lift_pt (d := v) hv₀ hv_rel hRpts.2.2.1 hprim_inf.2.2.2.2.2.2.1
  obtain ⟨hnt3, hinj3⟩ := lift_pt (d := u + v) huv₀ (by linarith) hRpts.2.2.2.1
    hprim_inf.2.2.2.2.2.2.2.1
  obtain ⟨hnt4, hinj4⟩ := lift_pt (d := u - v) hsub₀ (by linarith) hRpts.2.2.2.2
    hprim_inf.2.2.2.2.2.2.2.2
  exact ⟨_, _, _, _, hnt1, hnt2, hnt3, hnt4, hinj1, hinj2, hinj3, hinj4⟩

end MagicSquared.Elliptic.InfiniteOrderTwoAdic
