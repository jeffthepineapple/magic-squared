import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Infinite Unscaled Family of 5-Square Central Crosses

This module constructs an explicit infinite **unscaled** family of `3×3` magic squares
`centralCrossSquare k = lucasSquare ((crossCenter k : ℤ) ^ 2) (crossU k) (crossV k)` (`k ≥ 2`)
by composing `(3, 4, 5)` (`3^2 + 4^2 = 5^2`) via the Brahmagupta–Fibonacci identity with the
primitive Pythagorean family `(2*k*(k+1), 2*k+1, 2*k^2 + 2*k + 1)`.

For every `k ≥ 2`:
1. `centralCrossSquare k` satisfies `IsMagicSum` (`M = 3 * c_k^2`) and `AllDistinct`.
2. All **5 X/cross entries** (`C, C - u, C + u, C - v, C + v`, i.e. `a11, a00, a22, a02, a20`)
   are distinct positive perfect squares (`IsPosSquare`).
3. Every member is **strictly primitive / unscaled**: an explicit polynomial Bézout identity in
   `ℤ[k]` proves `gcd(c_k^2, u_k, v_k) = 1`.
4. The normalized step ratios `u_k / c_k^2` are strictly increasing, hence pairwise
   non-proportional (`k ≠ m → u_k * c_m^2 ≠ u_m * c_k^2`).
5. Companion `orthogonalCrossSquare k` places the 5 distinct positive squares on the orthogonal
   `+`-cross (`a11, a01, a21, a10, a12`).
-/

namespace MagicSquared.Geometry.CentralCrossInfiniteFamily

/-! ## 1. Brahmagupta–Fibonacci Composition & Base Primitive Family -/

/-- First Brahmagupta–Fibonacci composition identity. -/
theorem brahmagupta_fibonacci_sub (a b x y : ℤ) :
    (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2 = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring

/-- Second Brahmagupta–Fibonacci composition identity. -/
theorem brahmagupta_fibonacci_add (a b x y : ℤ) :
    (b * x - a * y) ^ 2 + (a * x + b * y) ^ 2 = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring

/-- Base primitive Pythagorean family `(2*k*(k+1), 2*k+1, 2*k^2 + 2*k + 1)`. -/
def baseLegA (k : ℕ) : ℤ := 2 * (k : ℤ) * ((k : ℤ) + 1)
def baseLegB (k : ℕ) : ℤ := 2 * (k : ℤ) + 1
def baseHyp (k : ℕ) : ℕ := 2 * k ^ 2 + 2 * k + 1

theorem base_pythagorean (k : ℕ) :
    (baseLegA k) ^ 2 + (baseLegB k) ^ 2 = (baseHyp k : ℤ) ^ 2 := by
  unfold baseLegA baseLegB baseHyp; push_cast; ring

private theorem int_eq_one_or_neg_one_of_dvd_one {d : ℤ} (hd : d ∣ 1) : d = 1 ∨ d = -1 := by
  rcases hd with ⟨q, hq⟩
  by_cases h1 : 2 ≤ d
  · by_cases hq1 : 1 ≤ q
    · linarith [show 2 ≤ d * q by nlinarith]
    · have hq0 : q ≤ 0 := by omega
      linarith [show d * q ≤ 0 by nlinarith]
  · by_cases h2 : d ≤ -2
    · by_cases hq0 : 0 ≤ q
      · linarith [show d * q ≤ 0 by nlinarith]
      · have hqn1 : q ≤ -1 := by omega
        linarith [show 2 ≤ d * q by nlinarith]
    · by_cases h0 : d = 0
      · subst h0; omega
      · omega

/-- Every member of `(2*k*(k+1), 2*k+1, 2*k^2+2*k+1)` is primitive (`baseHyp k - baseLegA k = 1`). -/
theorem base_family_coprime (k : ℕ) {d : ℤ}
    (hA : d ∣ baseLegA k) (hH : d ∣ (baseHyp k : ℤ)) : d = 1 ∨ d = -1 := by
  apply int_eq_one_or_neg_one_of_dvd_one
  have hdiff : (baseHyp k : ℤ) - baseLegA k = 1 := by unfold baseHyp baseLegA; push_cast; ring
  rw [← hdiff]; exact dvd_sub hH hA

/-- The leg ratios `baseLegB k / baseLegA k` are strictly decreasing for `1 ≤ k`, hence distinct. -/
theorem base_ratio_strictAnti {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    baseLegB m * baseLegA k < baseLegB k * baseLegA m := by
  unfold baseLegA baseLegB
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by omega
  have hmZ : (0 : ℤ) ≤ (m : ℤ) := by omega
  have hfac : (0 : ℤ) < 2 * (k : ℤ) * (m : ℤ) + (k : ℤ) + (m : ℤ) + 1 := by nlinarith
  have hprod : (0 : ℤ) < ((m : ℤ) - (k : ℤ)) *
      (2 * (k : ℤ) * (m : ℤ) + (k : ℤ) + (m : ℤ) + 1) := mul_pos (by omega) hfac
  have hid :
      (2 * (k : ℤ) + 1) * (2 * (m : ℤ) * ((m : ℤ) + 1)) -
        (2 * (m : ℤ) + 1) * (2 * (k : ℤ) * ((k : ℤ) + 1)) =
      2 * (((m : ℤ) - (k : ℤ)) * (2 * (k : ℤ) * (m : ℤ) + (k : ℤ) + (m : ℤ) + 1)) := by ring
  linarith

/-! ## 2. Composed Center & Two Independent Pythagorean Decompositions -/

/-- Center root `c_k = 5 * (2 * k^2 + 2 * k + 1)` and composed legs / Lucas steps. -/
def crossCenter (k : ℕ) : ℕ := 5 * baseHyp k
def legP1 (k : ℕ) : ℤ := 3 * baseLegA k - 4 * baseLegB k
def legQ1 (k : ℕ) : ℤ := 4 * baseLegA k + 3 * baseLegB k
def legP2 (k : ℕ) : ℤ := 4 * baseLegA k - 3 * baseLegB k
def legQ2 (k : ℕ) : ℤ := 3 * baseLegA k + 4 * baseLegB k
def crossU (k : ℕ) : ℤ := 2 * legP1 k * legQ1 k
def crossV (k : ℕ) : ℤ := 2 * legP2 k * legQ2 k

/-- The `3×3` Lucas square `lucasSquare (c_k^2) u_k v_k` realizing the 5-square X-cross. -/
def centralCrossSquare (k : ℕ) : Square3x3 :=
  lucasSquare ((crossCenter k : ℤ) ^ 2) (crossU k) (crossV k)

theorem crossCenter_pos (k : ℕ) : 0 < crossCenter k := by unfold crossCenter baseHyp; omega

theorem leg1_pythagorean (k : ℕ) :
    (legP1 k) ^ 2 + (legQ1 k) ^ 2 = (crossCenter k : ℤ) ^ 2 := by
  unfold legP1 legQ1 crossCenter
  rw [brahmagupta_fibonacci_sub, base_pythagorean]; push_cast; ring

theorem leg2_pythagorean (k : ℕ) :
    (legP2 k) ^ 2 + (legQ2 k) ^ 2 = (crossCenter k : ℤ) ^ 2 := by
  unfold legP2 legQ2 crossCenter
  rw [brahmagupta_fibonacci_add, base_pythagorean]; push_cast; ring

theorem legs_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < legP1 k ∧ 0 < legQ1 k ∧ 0 < legP2 k ∧ 0 < legQ2 k := by
  unfold legP1 legQ1 legP2 legQ2 baseLegA baseLegB
  have hd : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
  have hd2 : (0 : ℤ) ≤ ((k : ℤ) - 2) ^ 2 := by nlinarith
  have hp1 : 3 * (2 * (k : ℤ) * ((k : ℤ) + 1)) - 4 * (2 * (k : ℤ) + 1) =
      6 * ((k : ℤ) - 2) ^ 2 + 22 * ((k : ℤ) - 2) + 16 := by ring
  have hq1 : 4 * (2 * (k : ℤ) * ((k : ℤ) + 1)) + 3 * (2 * (k : ℤ) + 1) =
      8 * ((k : ℤ) - 2) ^ 2 + 46 * ((k : ℤ) - 2) + 63 := by ring
  have hp2 : 4 * (2 * (k : ℤ) * ((k : ℤ) + 1)) - 3 * (2 * (k : ℤ) + 1) =
      8 * ((k : ℤ) - 2) ^ 2 + 34 * ((k : ℤ) - 2) + 33 := by ring
  have hq2 : 3 * (2 * (k : ℤ) * ((k : ℤ) + 1)) + 4 * (2 * (k : ℤ) + 1) =
      6 * ((k : ℤ) - 2) ^ 2 + 38 * ((k : ℤ) - 2) + 56 := by ring
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## 3. Step Inequalities, Magic Sum & Full 9-Entry Distinctness -/

theorem crossU_pos {k : ℕ} (hk : 2 ≤ k) : 0 < crossU k := by
  have ⟨hp1, hq1, _, _⟩ := legs_pos hk; unfold crossU; nlinarith

theorem crossU_lt_crossV {k : ℕ} (hk : 2 ≤ k) : crossU k < crossV k := by
  unfold crossU crossV legP1 legQ1 legP2 legQ2 baseLegA baseLegB
  have hd : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
  have hd2 : (0 : ℤ) ≤ ((k : ℤ) - 2) ^ 2 := by nlinarith
  have hd3 : (0 : ℤ) ≤ ((k : ℤ) - 2) ^ 3 := by nlinarith
  have hid :
      2 * (4 * (2 * (k : ℤ) * ((k : ℤ) + 1)) - 3 * (2 * (k : ℤ) + 1)) *
        (3 * (2 * (k : ℤ) * ((k : ℤ) + 1)) + 4 * (2 * (k : ℤ) + 1)) -
      2 * (3 * (2 * (k : ℤ) * ((k : ℤ) + 1)) - 4 * (2 * (k : ℤ) + 1)) *
        (4 * (2 * (k : ℤ) * ((k : ℤ) + 1)) + 3 * (2 * (k : ℤ) + 1)) =
      112 * ((k : ℤ) - 2) ^ 3 + 840 * ((k : ℤ) - 2) ^ 2 +
        2072 * ((k : ℤ) - 2) + 1680 := by ring
  linarith

theorem crossV_lt_two_crossU {k : ℕ} (hk : 2 ≤ k) : crossV k < 2 * crossU k := by
  unfold crossU crossV legP1 legQ1 legP2 legQ2 baseLegA baseLegB
  have hd : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
  have hd2 : (0 : ℤ) ≤ ((k : ℤ) - 2) ^ 2 := by nlinarith
  have hd3 : (0 : ℤ) ≤ ((k : ℤ) - 2) ^ 3 := by nlinarith
  have hd4 : (0 : ℤ) ≤ ((k : ℤ) - 2) ^ 4 := by nlinarith
  have hid :
      2 * (2 * (3 * (2 * (k : ℤ) * ((k : ℤ) + 1)) - 4 * (2 * (k : ℤ) + 1)) *
        (4 * (2 * (k : ℤ) * ((k : ℤ) + 1)) + 3 * (2 * (k : ℤ) + 1))) -
      2 * (4 * (2 * (k : ℤ) * ((k : ℤ) + 1)) - 3 * (2 * (k : ℤ) + 1)) *
        (3 * (2 * (k : ℤ) * ((k : ℤ) + 1)) + 4 * (2 * (k : ℤ) + 1)) =
      96 * ((k : ℤ) - 2) ^ 4 + 792 * ((k : ℤ) - 2) ^ 3 +
        2196 * ((k : ℤ) - 2) ^ 2 + 2172 * ((k : ℤ) - 2) + 336 := by ring
  linarith

/-- Every `centralCrossSquare k` satisfies `IsMagicSum` with magic sum `3 * c_k^2`. -/
theorem centralCrossSquare_isMagicSum (k : ℕ) :
    IsMagicSum (centralCrossSquare k) (3 * (crossCenter k : ℤ) ^ 2) :=
  lucasSquare_isMagicSum ((crossCenter k : ℤ) ^ 2) (crossU k) (crossV k)

/-- For every `k ≥ 2`, all 9 entries of `centralCrossSquare k` are pairwise distinct. -/
theorem centralCrossSquare_allDistinct {k : ℕ} (hk : 2 ≤ k) :
    AllDistinct (centralCrossSquare k) := by
  unfold centralCrossSquare; rw [distinct_lucas_iff]
  have hu := crossU_pos hk; have huv := crossU_lt_crossV hk; have hv2u := crossV_lt_two_crossU hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 4. The 5 X/Cross Entries Are Distinct Positive Squares -/

/-- The 5 X/diagonal-cross entries (`a11, a00, a22, a02, a20`, i.e. `C, C±u, C±v`) are positive squares. -/
def IsXCrossOfPosSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a11 ∧ IsPosSquare S.a00 ∧ IsPosSquare S.a22 ∧
  IsPosSquare S.a02 ∧ IsPosSquare S.a20

theorem cross_center_isPosSquare (k : ℕ) : IsPosSquare ((crossCenter k : ℤ) ^ 2) := by
  have hc : (0 : ℤ) < (crossCenter k : ℤ) := by exact_mod_cast crossCenter_pos k
  exact ⟨by nlinarith, ⟨(crossCenter k : ℤ), rfl⟩⟩

theorem cross_sub_u_eq_sq (k : ℕ) :
    (crossCenter k : ℤ) ^ 2 - crossU k = (legQ1 k - legP1 k) ^ 2 := by
  rw [← leg1_pythagorean k]; unfold crossU; ring

theorem cross_add_u_eq_sq (k : ℕ) :
    (crossCenter k : ℤ) ^ 2 + crossU k = (legQ1 k + legP1 k) ^ 2 := by
  rw [← leg1_pythagorean k]; unfold crossU; ring

theorem cross_sub_v_eq_sq (k : ℕ) :
    (crossCenter k : ℤ) ^ 2 - crossV k = (legP2 k - legQ2 k) ^ 2 := by
  rw [← leg2_pythagorean k]; unfold crossV; ring

theorem cross_add_v_eq_sq (k : ℕ) :
    (crossCenter k : ℤ) ^ 2 + crossV k = (legP2 k + legQ2 k) ^ 2 := by
  rw [← leg2_pythagorean k]; unfold crossV; ring

theorem legQ1_sub_legP1_pos (k : ℕ) : 0 < legQ1 k - legP1 k := by
  unfold legQ1 legP1 baseLegA baseLegB
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
  have hid :
      (4 * (2 * (k : ℤ) * ((k : ℤ) + 1)) + 3 * (2 * (k : ℤ) + 1)) -
        (3 * (2 * (k : ℤ) * ((k : ℤ) + 1)) - 4 * (2 * (k : ℤ) + 1)) =
      2 * (k : ℤ) ^ 2 + 16 * (k : ℤ) + 7 := by ring
  nlinarith

theorem legP2_ne_legQ2 (k : ℕ) : legP2 k ≠ legQ2 k := by
  intro heq
  have hodd : legP2 k - legQ2 k = 2 * ((k : ℤ) ^ 2 - 6 * (k : ℤ) - 4) + 1 := by
    unfold legP2 legQ2 baseLegA baseLegB; ring
  omega

/-- All 5 X/cross entries (`C, C - u, C + u, C - v, C + v`) of `centralCrossSquare k` (`k ≥ 2`)
are positive perfect squares. -/
theorem centralCrossSquare_isXCrossOfPosSquares {k : ℕ} (hk : 2 ≤ k) :
    IsXCrossOfPosSquares (centralCrossSquare k) := by
  have ⟨hp1, hq1, hp2, hq2⟩ := legs_pos hk
  have hdiff1 := legQ1_sub_legP1_pos k
  have hne2 := legP2_ne_legQ2 k
  refine ⟨cross_center_isPosSquare k, ?_, ?_, ?_, ?_⟩
  · dsimp [centralCrossSquare, lucasSquare]; rw [cross_sub_u_eq_sq]
    exact ⟨by nlinarith, ⟨legQ1 k - legP1 k, rfl⟩⟩
  · dsimp [centralCrossSquare, lucasSquare]; rw [cross_add_u_eq_sq]
    exact ⟨by nlinarith, ⟨legQ1 k + legP1 k, rfl⟩⟩
  · dsimp [centralCrossSquare, lucasSquare]; rw [cross_sub_v_eq_sq]
    have hsq_pos : 0 < (legP2 k - legQ2 k) ^ 2 := by
      have hor : legP2 k - legQ2 k ≤ -1 ∨ 1 ≤ legP2 k - legQ2 k := by omega
      rcases hor with h | h <;> nlinarith
    exact ⟨hsq_pos, ⟨legP2 k - legQ2 k, rfl⟩⟩
  · dsimp [centralCrossSquare, lucasSquare]; rw [cross_add_v_eq_sq]
    exact ⟨by nlinarith, ⟨legP2 k + legQ2 k, rfl⟩⟩

/-- The 5 X/cross entries `[C, C - u, C + u, C - v, C + v]` are pairwise distinct for `k ≥ 2`. -/
theorem centralCross_five_entries_nodup {k : ℕ} (hk : 2 ≤ k) :
    [(centralCrossSquare k).a11, (centralCrossSquare k).a00, (centralCrossSquare k).a22,
     (centralCrossSquare k).a02, (centralCrossSquare k).a20].Nodup := by
  dsimp [centralCrossSquare, lucasSquare]
  have hu := crossU_pos hk; have huv := crossU_lt_crossV hk
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

/-! ## 5. Primitivity (Unscaledness) & Pairwise Non-Proportionality -/

/-- Exact degree-3 polynomial Bézout identity in `ℤ[k]` witnessing `(c_k^2, u_k, v_k) = (1)`. -/
theorem cross_bezout_eq_one (k : ℕ) :
    (-6407 - 15348 * (k : ℤ) + 7164 * (k : ℤ) ^ 2 + 12096 * (k : ℤ) ^ 3) *
        (crossCenter k : ℤ) ^ 2 +
      (-3458 - 20177 * (k : ℤ) - 18575 * (k : ℤ) ^ 2 - 14865 * (k : ℤ) ^ 3) * crossU k +
      (-3216 + 4472 * (k : ℤ) + 1120 * (k : ℤ) ^ 2 + 2265 * (k : ℤ) ^ 3) * crossV k = 1 := by
  unfold crossCenter crossU crossV legP1 legQ1 legP2 legQ2 baseHyp baseLegA baseLegB
  push_cast; ring

/-- The triple `((crossCenter k)^2, crossU k, crossV k)` is globally coprime for every `k : ℕ`. -/
theorem cross_params_coprime (k : ℕ) {d : ℤ}
    (hc : d ∣ (crossCenter k : ℤ) ^ 2) (hu : d ∣ crossU k) (hv : d ∣ crossV k) :
    d = 1 ∨ d = -1 := by
  apply int_eq_one_or_neg_one_of_dvd_one
  rw [← cross_bezout_eq_one k]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hu _))
    (dvd_mul_of_dvd_right hv _)

/-- Every `centralCrossSquare k` is **unscaled**: any integer dividing `a11, a00, a02` is `±1`. -/
theorem centralCrossSquare_unscaled (k : ℕ) {d : ℤ}
    (h11 : d ∣ (centralCrossSquare k).a11)
    (h00 : d ∣ (centralCrossSquare k).a00)
    (h02 : d ∣ (centralCrossSquare k).a02) : d = 1 ∨ d = -1 := by
  dsimp [centralCrossSquare, lucasSquare] at h11 h00 h02
  have hu : d ∣ crossU k := by
    have hsub : (crossCenter k : ℤ) ^ 2 - ((crossCenter k : ℤ) ^ 2 - crossU k) = crossU k := by ring
    rw [← hsub]; exact dvd_sub h11 h00
  have hv : d ∣ crossV k := by
    have hsub : (crossCenter k : ℤ) ^ 2 - ((crossCenter k : ℤ) ^ 2 - crossV k) = crossV k := by ring
    rw [← hsub]; exact dvd_sub h11 h02
  exact cross_params_coprime k h11 hu hv

/-- Strict monotonicity of the normalized step ratio `crossU k / (crossCenter k)^2` for `k ≥ 1`. -/
theorem crossU_ratio_strictMono {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    crossU k * (crossCenter m : ℤ) ^ 2 < crossU m * (crossCenter k : ℤ) ^ 2 := by
  have hkZ : (1 : ℤ) ≤ (k : ℤ) := by omega
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by omega
  have hd_m : 0 < legQ1 m - legP1 m := legQ1_sub_legP1_pos m
  have hc_k : (0 : ℤ) < (crossCenter k : ℤ) := by exact_mod_cast crossCenter_pos k
  have hpos_left : 0 < (legQ1 m - legP1 m) * (crossCenter k : ℤ) := mul_pos hd_m hc_k
  have hfac : (0 : ℤ) < 28 * (k : ℤ) * (m : ℤ) + 12 * ((k : ℤ) + (m : ℤ)) - 2 := by nlinarith
  have hprod : (0 : ℤ) < ((m : ℤ) - (k : ℤ)) *
      (28 * (k : ℤ) * (m : ℤ) + 12 * ((k : ℤ) + (m : ℤ)) - 2) := mul_pos (by omega) hfac
  have hlin :
      (legQ1 k - legP1 k) * (crossCenter m : ℤ) -
        (legQ1 m - legP1 m) * (crossCenter k : ℤ) =
      5 * (((m : ℤ) - (k : ℤ)) *
        (28 * (k : ℤ) * (m : ℤ) + 12 * ((k : ℤ) + (m : ℤ)) - 2)) := by
    unfold legQ1 legP1 crossCenter baseHyp baseLegA baseLegB; push_cast; ring
  have hlt_root :
      (legQ1 m - legP1 m) * (crossCenter k : ℤ) <
        (legQ1 k - legP1 k) * (crossCenter m : ℤ) := by linarith
  have hlt_sq :
      ((legQ1 m - legP1 m) * (crossCenter k : ℤ)) ^ 2 <
        ((legQ1 k - legP1 k) * (crossCenter m : ℤ)) ^ 2 := by nlinarith
  have hid :
      crossU m * (crossCenter k : ℤ) ^ 2 - crossU k * (crossCenter m : ℤ) ^ 2 =
        ((legQ1 k - legP1 k) * (crossCenter m : ℤ)) ^ 2 -
          ((legQ1 m - legP1 m) * (crossCenter k : ℤ)) ^ 2 := by
    calc
      crossU m * (crossCenter k : ℤ) ^ 2 - crossU k * (crossCenter m : ℤ) ^ 2
          = ((crossCenter k : ℤ) ^ 2 - crossU k) * (crossCenter m : ℤ) ^ 2 -
              ((crossCenter m : ℤ) ^ 2 - crossU m) * (crossCenter k : ℤ) ^ 2 := by ring
      _ = (legQ1 k - legP1 k) ^ 2 * (crossCenter m : ℤ) ^ 2 -
            (legQ1 m - legP1 m) ^ 2 * (crossCenter k : ℤ) ^ 2 := by
            rw [cross_sub_u_eq_sq k, cross_sub_u_eq_sq m]
      _ = ((legQ1 k - legP1 k) * (crossCenter m : ℤ)) ^ 2 -
            ((legQ1 m - legP1 m) * (crossCenter k : ℤ)) ^ 2 := by ring
  linarith

/-- Pairwise non-proportionality of `(crossU k, (crossCenter k)^2)` for distinct `k, m ≥ 2`. -/
theorem crossU_ratio_nonproportional {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hne : k ≠ m) :
    crossU k * (crossCenter m : ℤ) ^ 2 ≠ crossU m * (crossCenter k : ℤ) ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (crossU_ratio_strictMono (by omega) hlt)
  · exact ne_of_gt (crossU_ratio_strictMono (by omega) hgt)

theorem crossCenter_strictMono {k m : ℕ} (hkm : k < m) : crossCenter k < crossCenter m := by
  unfold crossCenter baseHyp; nlinarith

/-- Injectivity of the family `centralCrossSquare`. -/
theorem centralCrossSquare_injective {k m : ℕ} (hne : k ≠ m) :
    centralCrossSquare k ≠ centralCrossSquare m := by
  intro heq
  have ha11 : (centralCrossSquare k).a11 = (centralCrossSquare m).a11 :=
    congrArg Square3x3.a11 heq
  dsimp [centralCrossSquare, lucasSquare] at ha11
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : (crossCenter k : ℤ) < (crossCenter m : ℤ) := by
      exact_mod_cast crossCenter_strictMono hlt
    have hc0 : (0 : ℤ) < (crossCenter k : ℤ) := by exact_mod_cast crossCenter_pos k
    nlinarith
  · have hc : (crossCenter m : ℤ) < (crossCenter k : ℤ) := by
      exact_mod_cast crossCenter_strictMono hgt
    have hc0 : (0 : ℤ) < (crossCenter m : ℤ) := by exact_mod_cast crossCenter_pos m
    nlinarith

/-! ## 6. Orthogonal `+`-Cross Companion Family & Headline Summary -/

/-- Orthogonal `+`-cross companion square (`u' = (v+u)/2`, `v' = (v-u)/2`), placing the 5 distinct
positive squares on the central row and central column (`a11, a01, a21, a10, a12`). -/
def orthogonalCrossSquare (k : ℕ) : Square3x3 :=
  lucasSquare ((crossCenter k : ℤ) ^ 2)
    (legP2 k * legQ2 k + legP1 k * legQ1 k)
    (legP2 k * legQ2 k - legP1 k * legQ1 k)

/-- The 5 orthogonal `+`-cross entries (`a11, a01, a21, a10, a12`) are all positive squares. -/
def IsPlusCrossOfPosSquares (S : Square3x3) : Prop :=
  IsPosSquare S.a11 ∧ IsPosSquare S.a01 ∧ IsPosSquare S.a21 ∧
  IsPosSquare S.a10 ∧ IsPosSquare S.a12

theorem orthogonalCrossSquare_properties {k : ℕ} (hk : 2 ≤ k) :
    IsMagicSum (orthogonalCrossSquare k) (3 * (crossCenter k : ℤ) ^ 2) ∧
    AllDistinct (orthogonalCrossSquare k) ∧
    IsPlusCrossOfPosSquares (orthogonalCrossSquare k) := by
  refine ⟨lucasSquare_isMagicSum _ _ _, ?_, ?_⟩
  · unfold orthogonalCrossSquare; rw [distinct_lucas_iff]
    have hu : 0 < crossU k := crossU_pos hk
    have huv : crossU k < crossV k := crossU_lt_crossV hk
    have hv2u : crossV k < 2 * crossU k := crossV_lt_two_crossU hk
    have eu : crossU k = 2 * (legP1 k * legQ1 k) := by unfold crossU; ring
    have ev : crossV k = 2 * (legP2 k * legQ2 k) := by unfold crossV; ring
    have hA : 0 < legP1 k * legQ1 k := by linarith
    have hAB : legP1 k * legQ1 k < legP2 k * legQ2 k := by linarith
    have hB2A : legP2 k * legQ2 k < 2 * (legP1 k * legQ1 k) := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rcases centralCrossSquare_isXCrossOfPosSquares hk with ⟨h11, h00, h22, h02, h20⟩
    dsimp [centralCrossSquare, lucasSquare] at h11 h00 h22 h02 h20
    refine ⟨h11, ?_, ?_, ?_, ?_⟩ <;> dsimp [orthogonalCrossSquare, lucasSquare]
    · convert h20 using 1; unfold crossV; ring
    · convert h02 using 1; unfold crossV; ring
    · convert h22 using 1; unfold crossU; ring
    · convert h00 using 1; unfold crossU; ring

/-- Master summary theorem for Card 5H: `(crossCenter, crossU, crossV)` (`k ≥ 2`) yields infinitely
many pairwise non-proportional, globally unscaled `AllDistinct` `3×3` magic squares whose 5 X/cross
entries (`C, C - u, C + u, C - v, C + v`) are all distinct positive squares. -/
theorem infinite_unscaled_central_cross_family :
    ∃ (c : ℕ → ℕ) (u v : ℕ → ℤ),
      (∀ k, 2 ≤ k → 0 < c k) ∧
      (∀ k, 2 ≤ k → IsMagicSum (lucasSquare ((c k : ℤ) ^ 2) (u k) (v k)) (3 * (c k : ℤ) ^ 2)) ∧
      (∀ k, 2 ≤ k → AllDistinct (lucasSquare ((c k : ℤ) ^ 2) (u k) (v k))) ∧
      (∀ k, 2 ≤ k → IsXCrossOfPosSquares (lucasSquare ((c k : ℤ) ^ 2) (u k) (v k))) ∧
      (∀ k, 2 ≤ k →
        [(c k : ℤ) ^ 2, (c k : ℤ) ^ 2 - u k, (c k : ℤ) ^ 2 + u k,
         (c k : ℤ) ^ 2 - v k, (c k : ℤ) ^ 2 + v k].Nodup) ∧
      (∀ k (d : ℤ), 2 ≤ k → d ∣ (c k : ℤ) ^ 2 → d ∣ u k → d ∣ v k → d = 1 ∨ d = -1) ∧
      (∀ k m, 2 ≤ k → 2 ≤ m → k ≠ m → u k * (c m : ℤ) ^ 2 ≠ u m * (c k : ℤ) ^ 2) :=
  ⟨crossCenter, crossU, crossV,
    fun k _ => crossCenter_pos k,
    fun k _ => centralCrossSquare_isMagicSum k,
    fun _ hk => centralCrossSquare_allDistinct hk,
    fun _ hk => centralCrossSquare_isXCrossOfPosSquares hk,
    fun _ hk => centralCross_five_entries_nodup hk,
    fun k _ _ hc hu hv => cross_params_coprime k hc hu hv,
    fun _ _ hk hm hne => crossU_ratio_nonproportional hk hm hne⟩

end MagicSquared.Geometry.CentralCrossInfiniteFamily
