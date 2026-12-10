import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.EntryBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Root and Opposite-Pair Ratio Bounds for Magic Squares of Squares

For any `3×3` positive root grid `R : RootSquare3x3` (`R.AllPos`) whose square grid `R.toSquare`
is a magic square of distinct positive squares (`IsMagicSquareOfSquares R.toSquare`) with center
root `c = R.r11`, this file establishes:

1. **Individual root bounds**: Every root `r` of `R` satisfies `r ^ 2 < 2 * c ^ 2`, and hence
   `2 * r < 3 * c`.
2. **Opposite root pair identities and bounds**: Each of the four opposite root pairs `(r, r')`
   — namely `(r00, r22)`, `(r02, r20)`, `(r01, r21)`, and `(r10, r12)` — satisfies
   `r ^ 2 + r' ^ 2 = 2 * c ^ 2` and `r ≠ r'`, hence over `ℤ`
   `(r + r') ^ 2 = 2 * (r ^ 2 + r' ^ 2) - (r - r') ^ 2 < 4 * c ^ 2`, and in `ℕ`
   `2 * c ^ 2 < (r + r') ^ 2 < 4 * c ^ 2`, yielding `c < r + r' < 2 * c` (and `7 * c < 5 * (r + r')`).
3. **Total root sum bounds**: The sum of all 9 roots satisfies
   `5 * c < R.r00 + R.r01 + R.r02 + R.r10 + R.r11 + R.r12 + R.r20 + R.r21 + R.r22 < 9 * c`
   (as well as the sharpened lower bound `33 * c < 5 * rootSum R`).
-/

namespace MagicSquared.Descent.RootRatioBounds

/-- Row-major list of the 9 natural-number roots of `R`. -/
def rootList (R : RootSquare3x3) : List ℕ :=
  [R.r00, R.r01, R.r02, R.r10, R.r11, R.r12, R.r20, R.r21, R.r22]

/-- The 4 opposite root pairs through the center `R.r11`. -/
def oppositePairs (R : RootSquare3x3) : List (ℕ × ℕ) :=
  [(R.r00, R.r22), (R.r02, R.r20), (R.r01, R.r21), (R.r10, R.r12)]

/-- Sum of all 9 roots of `R`. -/
def rootSum (R : RootSquare3x3) : ℕ :=
  R.r00 + R.r01 + R.r02 + R.r10 + R.r11 + R.r12 + R.r20 + R.r21 + R.r22

theorem toSquare_toList_eq_map_rootList (R : RootSquare3x3) :
    R.toSquare.toList = (rootList R).map (fun r : ℕ => (r : ℤ) ^ 2) := rfl

theorem rootSum_eq_rootList_sum (R : RootSquare3x3) :
    rootSum R = (rootList R).sum := by
  simp only [rootSum, rootList, List.sum_cons, List.sum_nil]
  omega

/-- All 9 roots of `R` are pairwise distinct whenever `AllDistinct R.toSquare` holds. -/
theorem rootList_nodup (R : RootSquare3x3) (hdist : AllDistinct R.toSquare) :
    (rootList R).Nodup := by
  unfold AllDistinct at hdist
  rw [toSquare_toList_eq_map_rootList] at hdist
  exact List.Nodup.of_map _ hdist

/-! ### Part 1: Individual root bounds (`r ^ 2 < 2 * c ^ 2` and `2 * r < 3 * c`) -/

/-- If `r ^ 2 < 2 * c ^ 2` in `ℕ`, then `2 * r < 3 * c` (since `4 * r ^ 2 < 8 * c ^ 2 ≤ 9 * c ^ 2`). -/
theorem two_mul_lt_three_mul_of_sq_lt_two_sq {r c : ℕ} (h : r ^ 2 < 2 * c ^ 2) :
    2 * r < 3 * c := by
  rcases Nat.lt_or_ge (2 * r) (3 * c) with hlt | hge
  · exact hlt
  · exfalso
    nlinarith

/-- Every root `r` of a magic square of positive squares satisfies `r ^ 2 < 2 * R.r11 ^ 2`. -/
theorem root_sq_lt_two_center_sq (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ∀ r ∈ rootList R, r ^ 2 < 2 * R.r11 ^ 2 := by
  obtain ⟨⟨M, hM⟩, _, _⟩ := hmagic
  have hS : R.toSquare = lucasSquare R.toSquare.a11
      (R.toSquare.a22 - R.toSquare.a11) (R.toSquare.a20 - R.toSquare.a11) :=
    ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have hpos_lucas : AllPositiveSquares (lucasSquare R.toSquare.a11
      (R.toSquare.a22 - R.toSquare.a11) (R.toSquare.a20 - R.toSquare.a11)) := by
    rw [← hS]
    exact RootSquare3x3.allPositiveSquares_toSquare hpos
  have hlt_all := lucas_all_entries_lt_two_center _ _ _ hpos_lucas
  rw [← hS] at hlt_all
  intro r hr
  have hmem : ((r : ℤ) ^ 2) ∈ R.toSquare.toList := by
    rw [toSquare_toList_eq_map_rootList]
    exact List.mem_map_of_mem _ hr
  have hltZ : (r : ℤ) ^ 2 < 2 * (R.r11 : ℤ) ^ 2 := hlt_all ((r : ℤ) ^ 2) hmem
  exact_mod_cast hltZ

/-- Every root `r` of a magic square of positive squares satisfies `2 * r < 3 * R.r11`. -/
theorem two_mul_root_lt_three_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ∀ r ∈ rootList R, 2 * r < 3 * R.r11 := by
  intro r hr
  exact two_mul_lt_three_mul_of_sq_lt_two_sq (root_sq_lt_two_center_sq R hpos hmagic r hr)

/-- Explicit 9-entry form of `root_sq_lt_two_center_sq`. -/
theorem all_roots_sq_lt_two_center_sq (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    R.r00 ^ 2 < 2 * R.r11 ^ 2 ∧ R.r01 ^ 2 < 2 * R.r11 ^ 2 ∧ R.r02 ^ 2 < 2 * R.r11 ^ 2 ∧
    R.r10 ^ 2 < 2 * R.r11 ^ 2 ∧ R.r11 ^ 2 < 2 * R.r11 ^ 2 ∧ R.r12 ^ 2 < 2 * R.r11 ^ 2 ∧
    R.r20 ^ 2 < 2 * R.r11 ^ 2 ∧ R.r21 ^ 2 < 2 * R.r11 ^ 2 ∧ R.r22 ^ 2 < 2 * R.r11 ^ 2 := by
  have h := root_sq_lt_two_center_sq R hpos hmagic
  exact ⟨h _ (by simp [rootList]), h _ (by simp [rootList]), h _ (by simp [rootList]),
         h _ (by simp [rootList]), h _ (by simp [rootList]), h _ (by simp [rootList]),
         h _ (by simp [rootList]), h _ (by simp [rootList]), h _ (by simp [rootList])⟩

/-- Explicit 9-entry form of `two_mul_root_lt_three_center`. -/
theorem all_roots_two_mul_lt_three_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    2 * R.r00 < 3 * R.r11 ∧ 2 * R.r01 < 3 * R.r11 ∧ 2 * R.r02 < 3 * R.r11 ∧
    2 * R.r10 < 3 * R.r11 ∧ 2 * R.r11 < 3 * R.r11 ∧ 2 * R.r12 < 3 * R.r11 ∧
    2 * R.r20 < 3 * R.r11 ∧ 2 * R.r21 < 3 * R.r11 ∧ 2 * R.r22 < 3 * R.r11 := by
  have h := two_mul_root_lt_three_center R hpos hmagic
  exact ⟨h _ (by simp [rootList]), h _ (by simp [rootList]), h _ (by simp [rootList]),
         h _ (by simp [rootList]), h _ (by simp [rootList]), h _ (by simp [rootList]),
         h _ (by simp [rootList]), h _ (by simp [rootList]), h _ (by simp [rootList])⟩

/-! ### Part 2: Opposite root pair identities and bounds -/

/-- Parallelogram identity rearranged for `(a + b) ^ 2`. -/
theorem add_sq_eq_two_mul_sum_sq_sub_sub_sq (a b : ℤ) :
    (a + b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a - b) ^ 2 := by
  ring

/-- Over `ℤ`, if `r ^ 2 + r' ^ 2 = 2 * c ^ 2` and `r ≠ r'`, then
`((r : ℤ) + r') ^ 2 = 2 * ((r : ℤ) ^ 2 + r' ^ 2) - ((r : ℤ) - r') ^ 2 < 4 * c ^ 2`. -/
theorem opposite_pair_add_sq_int {r r' c : ℕ}
    (hsum : r ^ 2 + r' ^ 2 = 2 * c ^ 2) (hne : r ≠ r') :
    ((r : ℤ) + (r' : ℤ)) ^ 2 =
      2 * ((r : ℤ) ^ 2 + (r' : ℤ) ^ 2) - ((r : ℤ) - (r' : ℤ)) ^ 2 ∧
    ((r : ℤ) + (r' : ℤ)) ^ 2 < 4 * (c : ℤ) ^ 2 := by
  have hid := add_sq_eq_two_mul_sum_sq_sub_sub_sq (r : ℤ) (r' : ℤ)
  refine ⟨hid, ?_⟩
  have hsumZ : (r : ℤ) ^ 2 + (r' : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by exact_mod_cast hsum
  have hdiff_pos : 0 < ((r : ℤ) - (r' : ℤ)) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 ≤ (r' : ℤ) - (r : ℤ) := by omega
      nlinarith
    · have h1 : 1 ≤ (r : ℤ) - (r' : ℤ) := by omega
      nlinarith
  linarith

/-- Natural-number upper bound `(r + r') ^ 2 < 4 * c ^ 2` for distinct opposite roots. -/
theorem opposite_pair_add_sq_lt_four_sq {r r' c : ℕ}
    (hsum : r ^ 2 + r' ^ 2 = 2 * c ^ 2) (hne : r ≠ r') :
    (r + r') ^ 2 < 4 * c ^ 2 := by
  exact_mod_cast (opposite_pair_add_sq_int hsum hne).2

/-- Natural-number lower bound `2 * c ^ 2 < (r + r') ^ 2` for positive opposite roots. -/
theorem opposite_pair_two_sq_lt_add_sq {r r' c : ℕ}
    (hr : 0 < r) (hr' : 0 < r') (hsum : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    2 * c ^ 2 < (r + r') ^ 2 := by
  nlinarith

/-- Linear sum bounds `c < r + r'` and `r + r' < 2 * c` for any positive distinct opposite pair. -/
theorem opposite_pair_sum_bounds {r r' c : ℕ}
    (hr : 0 < r) (hr' : 0 < r') (hsum : r ^ 2 + r' ^ 2 = 2 * c ^ 2) (hne : r ≠ r') :
    c < r + r' ∧ r + r' < 2 * c := by
  have hlo : 2 * c ^ 2 < (r + r') ^ 2 := opposite_pair_two_sq_lt_add_sq hr hr' hsum
  have hhi : (r + r') ^ 2 < 4 * c ^ 2 := opposite_pair_add_sq_lt_four_sq hsum hne
  constructor
  · rcases Nat.lt_or_ge c (r + r') with hlt | hge
    · exact hlt
    · exfalso
      nlinarith
  · rcases Nat.lt_or_ge (r + r') (2 * c) with hlt | hge
    · exact hlt
    · exfalso
      nlinarith

/-- Sharpened lower bound `7 * c < 5 * (r + r')` from `25 * (r + r') ^ 2 > 50 * c ^ 2 ≥ 49 * c ^ 2`. -/
theorem opposite_pair_five_mul_sum_gt_seven_center {r r' c : ℕ}
    (hr : 0 < r) (hr' : 0 < r') (hsum : r ^ 2 + r' ^ 2 = 2 * c ^ 2) :
    7 * c < 5 * (r + r') := by
  have hlo : 2 * c ^ 2 < (r + r') ^ 2 := opposite_pair_two_sq_lt_add_sq hr hr' hsum
  rcases Nat.lt_or_ge (7 * c) (5 * (r + r')) with hlt | hge
  · exact hlt
  · exfalso
    nlinarith

/-- The 4 opposite root pairs of `R` satisfy `r ^ 2 + r' ^ 2 = 2 * R.r11 ^ 2`. -/
theorem opposite_roots_sum_sq (R : RootSquare3x3) {M : ℤ} (hM : IsMagicSum R.toSquare M) :
    R.r00 ^ 2 + R.r22 ^ 2 = 2 * R.r11 ^ 2 ∧
    R.r02 ^ 2 + R.r20 ^ 2 = 2 * R.r11 ^ 2 ∧
    R.r01 ^ 2 + R.r21 ^ 2 = 2 * R.r11 ^ 2 ∧
    R.r10 ^ 2 + R.r12 ^ 2 = 2 * R.r11 ^ 2 := by
  have hM3 : M = 3 * R.toSquare.a11 := magic_sum_eq_three_center R.toSquare M hM
  obtain ⟨_, hr1, _, _, hc1, _, hd0, hd1⟩ := hM
  dsimp only [RootSquare3x3.toSquare] at hr1 hc1 hd0 hd1 hM3
  have e1 : (R.r00 : ℤ) ^ 2 + (R.r22 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  have e2 : (R.r02 : ℤ) ^ 2 + (R.r20 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  have e3 : (R.r01 : ℤ) ^ 2 + (R.r21 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  have e4 : (R.r10 : ℤ) ^ 2 + (R.r12 : ℤ) ^ 2 = 2 * (R.r11 : ℤ) ^ 2 := by linarith
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3, by exact_mod_cast e4⟩

/-- The 4 opposite root pairs of `R` have distinct components whenever `AllDistinct R.toSquare`. -/
theorem opposite_roots_ne (R : RootSquare3x3) (hdist : AllDistinct R.toSquare) :
    R.r00 ≠ R.r22 ∧ R.r02 ≠ R.r20 ∧ R.r01 ≠ R.r21 ∧ R.r10 ≠ R.r12 := by
  have hnd : (rootList R).Nodup := rootList_nodup R hdist
  simp only [rootList, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or] at hnd
  obtain ⟨⟨_, _, _, _, _, _, _, h00_22⟩,
          ⟨_, _, _, _, _, h01_21, _⟩,
          ⟨_, _, _, h02_20, _, _⟩,
          ⟨_, h10_12, _, _, _⟩, _, _, _, _, _⟩ := hnd
  exact ⟨h00_22, h02_20, h01_21, h10_12⟩

/-- Complete characterization of every opposite root pair `(r, r') ∈ oppositePairs R`. -/
theorem opposite_pair_properties (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    ∀ p ∈ oppositePairs R,
      p.1 ^ 2 + p.2 ^ 2 = 2 * R.r11 ^ 2 ∧
      p.1 ≠ p.2 ∧
      ((p.1 : ℤ) + (p.2 : ℤ)) ^ 2 =
        2 * ((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2) - ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 ∧
      (p.1 + p.2) ^ 2 < 4 * R.r11 ^ 2 ∧
      R.r11 < p.1 + p.2 ∧
      p.1 + p.2 < 2 * R.r11 := by
  obtain ⟨⟨M, hM⟩, hdist, _⟩ := hmagic
  obtain ⟨hs1, hs2, hs3, hs4⟩ := opposite_roots_sum_sq R hM
  obtain ⟨hn1, hn2, hn3, hn4⟩ := opposite_roots_ne R hdist
  obtain ⟨p00, p01, p02, p10, _, p12, p20, p21, p22⟩ := hpos
  intro p hp
  simp only [oppositePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨hid, _⟩ := opposite_pair_add_sq_int hs1 hn1
    obtain ⟨hlo, hhi⟩ := opposite_pair_sum_bounds p00 p22 hs1 hn1
    exact ⟨hs1, hn1, hid, opposite_pair_add_sq_lt_four_sq hs1 hn1, hlo, hhi⟩
  · obtain ⟨hid, _⟩ := opposite_pair_add_sq_int hs2 hn2
    obtain ⟨hlo, hhi⟩ := opposite_pair_sum_bounds p02 p20 hs2 hn2
    exact ⟨hs2, hn2, hid, opposite_pair_add_sq_lt_four_sq hs2 hn2, hlo, hhi⟩
  · obtain ⟨hid, _⟩ := opposite_pair_add_sq_int hs3 hn3
    obtain ⟨hlo, hhi⟩ := opposite_pair_sum_bounds p01 p21 hs3 hn3
    exact ⟨hs3, hn3, hid, opposite_pair_add_sq_lt_four_sq hs3 hn3, hlo, hhi⟩
  · obtain ⟨hid, _⟩ := opposite_pair_add_sq_int hs4 hn4
    obtain ⟨hlo, hhi⟩ := opposite_pair_sum_bounds p10 p12 hs4 hn4
    exact ⟨hs4, hn4, hid, opposite_pair_add_sq_lt_four_sq hs4 hn4, hlo, hhi⟩

/-- Explicit bounds `R.r11 < r + r' < 2 * R.r11` on all four opposite root pairs of `R`. -/
theorem all_opposite_pairs_sum_bounds (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    (R.r11 < R.r00 + R.r22 ∧ R.r00 + R.r22 < 2 * R.r11) ∧
    (R.r11 < R.r02 + R.r20 ∧ R.r02 + R.r20 < 2 * R.r11) ∧
    (R.r11 < R.r01 + R.r21 ∧ R.r01 + R.r21 < 2 * R.r11) ∧
    (R.r11 < R.r10 + R.r12 ∧ R.r10 + R.r12 < 2 * R.r11) := by
  have h := opposite_pair_properties R hpos hmagic
  obtain ⟨_, _, _, _, h1a, h1b⟩ := h (R.r00, R.r22) (by simp [oppositePairs])
  obtain ⟨_, _, _, _, h2a, h2b⟩ := h (R.r02, R.r20) (by simp [oppositePairs])
  obtain ⟨_, _, _, _, h3a, h3b⟩ := h (R.r01, R.r21) (by simp [oppositePairs])
  obtain ⟨_, _, _, _, h4a, h4b⟩ := h (R.r10, R.r12) (by simp [oppositePairs])
  exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩

/-! ### Part 3: Bounds on the sum of all 9 roots -/

/-- The sum of all 9 roots of `R` strictly lies between `5 * R.r11` and `9 * R.r11`. -/
theorem root_sum_bounds (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    5 * R.r11 < R.r00 + R.r01 + R.r02 + R.r10 + R.r11 + R.r12 + R.r20 + R.r21 + R.r22 ∧
    R.r00 + R.r01 + R.r02 + R.r10 + R.r11 + R.r12 + R.r20 + R.r21 + R.r22 < 9 * R.r11 := by
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩ :=
    all_opposite_pairs_sum_bounds R hpos hmagic
  omega

/-- `rootSum` form of `root_sum_bounds`. -/
theorem rootSum_gt_five_lt_nine_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    5 * R.r11 < rootSum R ∧ rootSum R < 9 * R.r11 :=
  root_sum_bounds R hpos hmagic

/-- Sharpened lower bound `33 * R.r11 < 5 * rootSum R` (since `4 * (7/5) + 1 = 33/5`). -/
theorem five_mul_rootSum_gt_thirty_three_center (R : RootSquare3x3) (hpos : R.AllPos)
    (hmagic : IsMagicSquareOfSquares R.toSquare) :
    33 * R.r11 < 5 * (R.r00 + R.r01 + R.r02 + R.r10 + R.r11 + R.r12 + R.r20 + R.r21 + R.r22) := by
  obtain ⟨⟨M, hM⟩, _, _⟩ := hmagic
  obtain ⟨hs1, hs2, hs3, hs4⟩ := opposite_roots_sum_sq R hM
  obtain ⟨p00, p01, p02, p10, _, p12, p20, p21, p22⟩ := hpos
  have b1 := opposite_pair_five_mul_sum_gt_seven_center p00 p22 hs1
  have b2 := opposite_pair_five_mul_sum_gt_seven_center p02 p20 hs2
  have b3 := opposite_pair_five_mul_sum_gt_seven_center p01 p21 hs3
  have b4 := opposite_pair_five_mul_sum_gt_seven_center p10 p12 hs4
  omega

end MagicSquared.Descent.RootRatioBounds
