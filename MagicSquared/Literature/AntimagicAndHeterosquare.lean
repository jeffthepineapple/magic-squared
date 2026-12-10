import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

/-!
# Antimagic Squares and Heterosquares of Distinct Positive Squares

This file formalizes `3×3` **heterosquares** (all 8 line sums pairwise distinct) and **antimagic
squares** (sorted 8 line sums forming a nondegenerate 8-term arithmetic progression) populated by
9 distinct positive perfect squares, contrasting them sharply with `IsMagicSquareOfSquares`:

1. **First nine squares (`1², 2², ..., 9²`)**:
   - **Heterosquare exists (`exists_heterosquare_of_first_nine_squares`)**: the canonical row-major
     arrangement `[[1, 4, 9], [16, 25, 36], [49, 64, 81]]` has 8 pairwise distinct line sums
     `[14, 77, 194, 66, 93, 126, 107, 83]`.
   - **Magic square impossible (`no_magic_square_perm_first_nine_squares`)**: since
     `1² + 2² + ... + 9² = 285` and any `3×3` magic square satisfies `S.toList.sum = 9 * S.a11`,
     `9 * S.a11 = 285` is impossible (`285 % 9 = 6`).
2. **Antimagic squares of 9 distinct positive squares**:
   - **8-term AP antimagic exists (`exists_antimagic_of_nine_distinct_pos_squares`)**: the primitive
     grid `[[11², 9², 1²], [17², 5², 23²], [7², 15², 21²]]` (`max` entry `529 = 23²`) has sorted
     line sums `[75, 203, 331, 459, 587, 715, 843, 971]` (an 8-term AP with base `75` and common
     difference `d = 128`), and `[[5², 31², 27²], [33², 25², 9²], [29², 7², 35²]]` achieves `d = 80`.
   - **Mod-4 step & parity law (`four_dvd_step_and_uniform_mod_four_of_ap8_squares`)**: for any
     `3×3` square of integer squares whose 8 line sums permute `[a, a + d, ..., a + 7 * d]`,
     necessarily `4 ∣ d` and all 9 entries share the same residue mod 4 (`0` or `1`). Consequently,
     unit-step (`d = 1`) consecutive line sums are impossible for squares
     (`no_unit_step_antimagic_of_squares`), and no permutation of `1²..9²` is antimagic
     (`no_antimagic_perm_first_nine_squares`).
-/

namespace MagicSquared.Literature.AntimagicAndHeterosquare

/-! ## 1. Core Definitions and Structural Relations -/

/-- The 8 line sums of a `3×3` square: rows 0–2, columns 0–2, main diagonal, and anti-diagonal. -/
def lineSums8 (S : Square3x3) : List ℤ :=
  [S.a00 + S.a01 + S.a02, S.a10 + S.a11 + S.a12, S.a20 + S.a21 + S.a22,
   S.a00 + S.a10 + S.a20, S.a01 + S.a11 + S.a21, S.a02 + S.a12 + S.a22,
   S.a00 + S.a11 + S.a22, S.a02 + S.a11 + S.a20]

/-- A `3×3` heterosquare: all 8 line sums are pairwise distinct. -/
def IsHeterosquare (S : Square3x3) : Prop :=
  (lineSums8 S).Nodup

/-- The 8-term arithmetic progression `[a, a + d, a + 2*d, ..., a + 7*d]`. -/
def ap8 (a d : ℤ) : List ℤ :=
  [a, a + d, a + 2 * d, a + 3 * d, a + 4 * d, a + 5 * d, a + 6 * d, a + 7 * d]

/-- A `3×3` antimagic square: sorted `lineSums8 S` forms a nondegenerate 8-term arithmetic
progression `[a, a + d, ..., a + 7 * d]` with positive step `0 < d`. -/
def IsAntimagicConsecutive (S : Square3x3) : Prop :=
  ∃ a d : ℤ, 0 < d ∧ (lineSums8 S).insertionSort (· ≤ ·) = ap8 a d

/-- Strict unit-step (`d = 1`) antimagic predicate: sorted `lineSums8 S` consists of 8 consecutive
integers `[a, a + 1, ..., a + 7]`. -/
def IsUnitStepAntimagic (S : Square3x3) : Prop :=
  ∃ a : ℤ, (lineSums8 S).insertionSort (· ≤ ·) = ap8 a 1

theorem lineSums8_length (S : Square3x3) : (lineSums8 S).length = 8 := rfl

theorem ap8_sorted {a d : ℤ} (hd : 0 ≤ d) : List.Sorted (· ≤ ·) (ap8 a d) := by
  unfold ap8
  simp only [List.sorted_cons, List.mem_cons, List.not_mem_nil, or_false, List.sorted_nil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h⟩ <;> intro b hb
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl <;> omega
  · subst hb; omega

theorem ap8_nodup {a d : ℤ} (hd : 0 < d) : (ap8 a d).Nodup := by
  unfold ap8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

/-- Equivalence between sorted equality with `ap8 a d` and `List.Perm (lineSums8 S) (ap8 a d)`. -/
theorem isAntimagicConsecutive_iff_perm (S : Square3x3) :
    IsAntimagicConsecutive S ↔ ∃ a d : ℤ, 0 < d ∧ (lineSums8 S).Perm (ap8 a d) := by
  constructor
  · rintro ⟨a, d, hd, hsort⟩
    exact ⟨a, d, hd, (List.perm_insertionSort (· ≤ ·) (lineSums8 S)).symm.trans (hsort ▸ .refl _)⟩
  · rintro ⟨a, d, hd, hperm⟩
    refine ⟨a, d, hd, List.eq_of_perm_of_sorted ?_
      (List.sorted_insertionSort (· ≤ ·) (lineSums8 S)) (ap8_sorted (by omega))⟩
    exact (List.perm_insertionSort (· ≤ ·) (lineSums8 S)).trans hperm

/-- Every antimagic square (`0 < d`) is automatically a heterosquare. -/
theorem isHeterosquare_of_isAntimagicConsecutive {S : Square3x3}
    (h : IsAntimagicConsecutive S) : IsHeterosquare S := by
  rw [isAntimagicConsecutive_iff_perm] at h
  rcases h with ⟨a, d, hd, hperm⟩
  exact hperm.nodup_iff.mpr (ap8_nodup hd)

/-- No heterosquare can have a magic sum `M` (row 0 and row 1 alone cannot share `M`). -/
theorem not_isMagicSum_of_isHeterosquare {S : Square3x3} (h : IsHeterosquare S) (M : ℤ) :
    ¬ IsMagicSum S M := by
  intro hm
  unfold IsHeterosquare lineSums8 at h
  rw [List.nodup_cons] at h
  apply h.1
  rw [hm.1, ← hm.2.1]
  exact List.mem_cons_self _ _

/-! ## 2. First Nine Positive Squares (`1², 2², ..., 9²`): Heterosquare vs Magic Impossibility -/

/-- The first nine positive integer squares `[1², 2², 3², 4², 5², 6², 7², 8², 9²]`. -/
def firstNineSquares : List ℤ :=
  [1 ^ 2, 2 ^ 2, 3 ^ 2, 4 ^ 2, 5 ^ 2, 6 ^ 2, 7 ^ 2, 8 ^ 2, 9 ^ 2]

/-- Positive roots `1..9` of `firstNineHeterosquare`. -/
def firstNineRootHeterosquare : RootSquare3x3 where
  r00 := 1; r01 := 2; r02 := 3
  r10 := 4; r11 := 5; r12 := 6
  r20 := 7; r21 := 8; r22 := 9

/-- The natural row-major `3×3` grid of `1², 2², ..., 9²`. -/
def firstNineHeterosquare : Square3x3 where
  a00 := 1;  a01 := 4;  a02 := 9
  a10 := 16; a11 := 25; a12 := 36
  a20 := 49; a21 := 64; a22 := 81

theorem firstNineHeterosquare_toList :
    firstNineHeterosquare.toList = firstNineSquares := by
  norm_num [firstNineHeterosquare, Square3x3.toList, firstNineSquares]

theorem firstNineHeterosquare_allDistinct : AllDistinct firstNineHeterosquare := by
  unfold AllDistinct Square3x3.toList firstNineHeterosquare; decide

theorem firstNineHeterosquare_allPositiveSquares :
    AllPositiveSquares firstNineHeterosquare :=
  RootSquare3x3.allPositiveSquares_toSquare (R := firstNineRootHeterosquare)
    (by unfold RootSquare3x3.AllPos firstNineRootHeterosquare; norm_num)

theorem firstNineHeterosquare_lineSums8 :
    lineSums8 firstNineHeterosquare = [14, 77, 194, 66, 93, 126, 107, 83] := rfl

theorem firstNineHeterosquare_isHeterosquare : IsHeterosquare firstNineHeterosquare := by
  unfold IsHeterosquare lineSums8 firstNineHeterosquare
  decide

/-- The first nine positive squares `1², 2², ..., 9²` form a `3×3` heterosquare. -/
theorem exists_heterosquare_of_first_nine_squares :
    ∃ S : Square3x3,
      S.toList.Perm firstNineSquares ∧
      AllDistinct S ∧
      AllPositiveSquares S ∧
      IsHeterosquare S :=
  ⟨firstNineHeterosquare,
   firstNineHeterosquare_toList ▸ List.Perm.refl _,
   firstNineHeterosquare_allDistinct,
   firstNineHeterosquare_allPositiveSquares,
   firstNineHeterosquare_isHeterosquare⟩

/-- In any `3×3` magic square, the sum of all 9 entries equals `9 * S.a11`. -/
theorem total_sum_eq_nine_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.toList.sum = 9 * S.a11 := by
  have hM := magic_sum_eq_three_center S M h
  rcases h with ⟨hr0, hr1, hr2, _, _, _, _, _⟩
  simp only [Square3x3.toList, List.sum_cons, List.sum_nil]
  linarith

/-- No permutation of `1², 2², ..., 9²` can form a `3×3` magic square (`9 * a11 = 285` is
impossible in `ℤ`). -/
theorem no_magic_square_perm_first_nine_squares (S : Square3x3)
    (hperm : S.toList.Perm firstNineSquares) : ¬ ∃ M : ℤ, IsMagicSum S M := by
  rintro ⟨M, hM⟩
  have hsum : S.toList.sum = 285 := by
    rw [hperm.sum_eq]; norm_num [firstNineSquares]
  have h9 := total_sum_eq_nine_center S M hM
  omega

theorem not_exists_magic_square_perm_first_nine_squares :
    ¬ ∃ S : Square3x3, S.toList.Perm firstNineSquares ∧ IsMagicSquareOfSquares S := by
  rintro ⟨S, hperm, hmag, _, _⟩
  exact no_magic_square_perm_first_nine_squares S hperm hmag

/-! ## 3. Constructive Antimagic Squares of Nine Distinct Positive Squares -/

/-- Positive roots `[[11, 9, 1], [17, 5, 23], [7, 15, 21]]` of the minimal-max-entry antimagic
square of 9 distinct positive squares. -/
def antimagicRootWitness : RootSquare3x3 where
  r00 := 11; r01 := 9;  r02 := 1
  r10 := 17; r11 := 5;  r12 := 23
  r20 := 7;  r21 := 15; r22 := 21

/-- Minimal-max-entry `3×3` antimagic square of 9 distinct positive squares (`max = 529 = 23²`),
whose sorted 8 line sums equal `ap8 75 128 = [75, 203, 331, 459, 587, 715, 843, 971]`. -/
def antimagicSquaresWitness : Square3x3 where
  a00 := 121; a01 := 81;  a02 := 1
  a10 := 289; a11 := 25;  a12 := 529
  a20 := 49;  a21 := 225; a22 := 441

/-- Positive roots `[[5, 31, 27], [33, 25, 9], [29, 7, 35]]` of `antimagicSquaresStep80`. -/
def antimagicRootStep80 : RootSquare3x3 where
  r00 := 5;  r01 := 31; r02 := 27
  r10 := 33; r11 := 25; r12 := 9
  r20 := 29; r21 := 7;  r22 := 35

/-- Second primitive antimagic square of 9 distinct positive squares achieving common difference
`d = 80` (`ap8 1635 80`), with roots `[[5, 31, 27], [33, 25, 9], [29, 7, 35]]`. -/
def antimagicSquaresStep80 : Square3x3 where
  a00 := 25;   a01 := 961; a02 := 729
  a10 := 1089; a11 := 625; a12 := 81
  a20 := 841;  a21 := 49;  a22 := 1225

theorem antimagicRootWitness_toSquare :
    antimagicRootWitness.toSquare = antimagicSquaresWitness := rfl

theorem antimagicRootWitness_allPos : antimagicRootWitness.AllPos := by
  unfold RootSquare3x3.AllPos antimagicRootWitness; norm_num

theorem antimagicRootWitness_isPrimitive : antimagicRootWitness.IsPrimitive := by
  rw [RootSquare3x3.isPrimitive_iff_gcd9_eq_one]; rfl

theorem antimagicSquaresWitness_allDistinct : AllDistinct antimagicSquaresWitness := by
  unfold AllDistinct Square3x3.toList antimagicSquaresWitness; decide

theorem antimagicSquaresWitness_allPositiveSquares :
    AllPositiveSquares antimagicSquaresWitness :=
  RootSquare3x3.allPositiveSquares_toSquare antimagicRootWitness_allPos

theorem antimagicSquaresWitness_lineSums8 :
    lineSums8 antimagicSquaresWitness = [203, 843, 715, 459, 331, 971, 587, 75] := rfl

theorem antimagicSquaresWitness_sorted :
    (lineSums8 antimagicSquaresWitness).insertionSort (· ≤ ·) = ap8 75 128 := by
  decide

theorem antimagicSquaresWitness_isAntimagicConsecutive :
    IsAntimagicConsecutive antimagicSquaresWitness :=
  ⟨75, 128, by norm_num, antimagicSquaresWitness_sorted⟩

theorem antimagicSquaresStep80_spec :
    AllDistinct antimagicSquaresStep80 ∧
    AllPositiveSquares antimagicSquaresStep80 ∧
    (lineSums8 antimagicSquaresStep80).insertionSort (· ≤ ·) = ap8 1635 80 ∧
    IsAntimagicConsecutive antimagicSquaresStep80 :=
  ⟨by unfold AllDistinct Square3x3.toList antimagicSquaresStep80; decide,
   RootSquare3x3.allPositiveSquares_toSquare (R := antimagicRootStep80)
     (by unfold RootSquare3x3.AllPos antimagicRootStep80; norm_num),
   by decide,
   ⟨1635, 80, by norm_num, by decide⟩⟩

/-- **Headline Constructive Theorem**: There exists a `3×3` antimagic square (sorted 8 line sums
forming an 8-term arithmetic progression) of 9 distinct positive perfect squares. -/
theorem exists_antimagic_of_nine_distinct_pos_squares :
    ∃ S : Square3x3,
      AllDistinct S ∧
      AllPositiveSquares S ∧
      IsAntimagicConsecutive S ∧
      IsHeterosquare S :=
  ⟨antimagicSquaresWitness,
   antimagicSquaresWitness_allDistinct,
   antimagicSquaresWitness_allPositiveSquares,
   antimagicSquaresWitness_isAntimagicConsecutive,
   isHeterosquare_of_isAntimagicConsecutive antimagicSquaresWitness_isAntimagicConsecutive⟩

/-! ## 4. Modulo-4 Step and Uniform-Parity Obstruction (`4 ∣ d`, No `d = 1` Antimagic) -/

private def bitNat (b : Bool) : ℕ := if b then 1 else 0

private def bitSums8 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : List ℕ :=
  let x00 := bitNat b00; let x01 := bitNat b01; let x02 := bitNat b02
  let x10 := bitNat b10; let x11 := bitNat b11; let x12 := bitNat b12
  let x20 := bitNat b20; let x21 := bitNat b21; let x22 := bitNat b22
  [x00 + x01 + x02, x10 + x11 + x12, x20 + x21 + x22,
   x00 + x10 + x20, x01 + x11 + x21, x02 + x12 + x22,
   x00 + x11 + x22, x02 + x11 + x20]

private def count4 (L : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (L.count 0, L.count 1, L.count 2, L.count 3)

private def isApCount4 (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  t == (2, 2, 2, 2) || t == (4, 0, 4, 0) || t == (0, 4, 0, 4) ||
  t == (8, 0, 0, 0) || t == (0, 8, 0, 0) || t == (0, 0, 8, 0) || t == (0, 0, 0, 8)

private def checkBitCount4 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Bool :=
  let t := count4 (bitSums8 b00 b01 b02 b10 b11 b12 b20 b21 b22)
  !isApCount4 t ||
  (t == (8, 0, 0, 0) && !b00 && !b01 && !b02 && !b10 && !b11 && !b12 && !b20 && !b21 && !b22) ||
  (t == (0, 0, 0, 8) && b00 && b01 && b02 && b10 && b11 && b12 && b20 && b21 && b22)

private theorem checkBitCount4_all :
    ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
      checkBitCount4 b00 b01 b02 b10 b11 b12 b20 b21 b22 = true := by
  decide

private theorem isSquareInt_mod_four {x : ℤ} (hx : IsSquareInt x) :
    x % 4 = 0 ∨ x % 4 = 1 := by
  rcases hx with ⟨r, rfl⟩
  rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with hr | hr
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, r = 2 * k := ⟨r / 2, by omega⟩
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this]; omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, r = 2 * k + 1 := ⟨r / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [this]; omega

private theorem line_mod4_toNat {x y z : ℤ}
    (hx : x % 4 = 0 ∨ x % 4 = 1) (hy : y % 4 = 0 ∨ y % 4 = 1) (hz : z % 4 = 0 ∨ z % 4 = 1) :
    ((x + y + z) % 4).toNat =
      bitNat (decide (x % 4 = 1)) + bitNat (decide (y % 4 = 1)) + bitNat (decide (z % 4 = 1)) := by
  unfold bitNat
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    simp [hx, hy, hz] <;> omega

private def ap8Mod4 (ra rd : ℕ) : List ℕ :=
  [ra % 4, (ra + rd) % 4, (ra + 2 * rd) % 4, (ra + 3 * rd) % 4,
   (ra + 4 * rd) % 4, (ra + 5 * rd) % 4, (ra + 6 * rd) % 4, (ra + 7 * rd) % 4]

private theorem ap8_map_mod4_eq (a d : ℤ) :
    (ap8 a d).map (fun s => (s % 4).toNat) = ap8Mod4 (a % 4).toNat (d % 4).toNat := by
  unfold ap8 ap8Mod4; simp only [List.map]
  refine congrArg₂ List.cons (by omega) <| congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <| congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <| congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <| congrArg₂ List.cons (by omega) rfl

private def checkAp8Count4 (ra rd : Fin 4) : Bool :=
  let t := count4 (ap8Mod4 ra.1 rd.1)
  isApCount4 t && (!(t == (8, 0, 0, 0) || t == (0, 0, 0, 8)) || rd.1 == 0)

private theorem checkAp8Count4_all : ∀ ra rd : Fin 4, checkAp8Count4 ra rd = true := by
  decide

private theorem lineSums8_map_mod4_eq (S : Square3x3)
    (m00 : S.a00 % 4 = 0 ∨ S.a00 % 4 = 1) (m01 : S.a01 % 4 = 0 ∨ S.a01 % 4 = 1)
    (m02 : S.a02 % 4 = 0 ∨ S.a02 % 4 = 1) (m10 : S.a10 % 4 = 0 ∨ S.a10 % 4 = 1)
    (m11 : S.a11 % 4 = 0 ∨ S.a11 % 4 = 1) (m12 : S.a12 % 4 = 0 ∨ S.a12 % 4 = 1)
    (m20 : S.a20 % 4 = 0 ∨ S.a20 % 4 = 1) (m21 : S.a21 % 4 = 0 ∨ S.a21 % 4 = 1)
    (m22 : S.a22 % 4 = 0 ∨ S.a22 % 4 = 1) :
    (lineSums8 S).map (fun s => (s % 4).toNat) =
      bitSums8 (decide (S.a00 % 4 = 1)) (decide (S.a01 % 4 = 1)) (decide (S.a02 % 4 = 1))
               (decide (S.a10 % 4 = 1)) (decide (S.a11 % 4 = 1)) (decide (S.a12 % 4 = 1))
               (decide (S.a20 % 4 = 1)) (decide (S.a21 % 4 = 1)) (decide (S.a22 % 4 = 1)) := by
  unfold lineSums8 bitSums8
  simp only [List.map, line_mod4_toNat m00 m01 m02, line_mod4_toNat m10 m11 m12,
    line_mod4_toNat m20 m21 m22, line_mod4_toNat m00 m10 m20, line_mod4_toNat m01 m11 m21,
    line_mod4_toNat m02 m12 m22, line_mod4_toNat m00 m11 m22, line_mod4_toNat m02 m11 m20]

/-- **Modulo-4 Step and Uniform-Parity Theorem**: If all 9 entries of `S` are integer squares and
`lineSums8 S` permutes `ap8 a d`, then `4 ∣ d` and all 9 entries share the same residue mod 4. -/
theorem four_dvd_step_and_uniform_mod_four_of_ap8_squares {S : Square3x3} {a d : ℤ}
    (hsq : ∀ x ∈ S.toList, IsSquareInt x) (hperm : (lineSums8 S).Perm (ap8 a d)) :
    (4 : ℤ) ∣ d ∧ ((∀ x ∈ S.toList, x % 4 = 0) ∨ (∀ x ∈ S.toList, x % 4 = 1)) := by
  have m00 := isSquareInt_mod_four (hsq S.a00 (List.mem_cons_self _ _))
  have m01 := isSquareInt_mod_four (hsq S.a01 (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
  have m02 := isSquareInt_mod_four (hsq S.a02 (by simp [Square3x3.toList]))
  have m10 := isSquareInt_mod_four (hsq S.a10 (by simp [Square3x3.toList]))
  have m11 := isSquareInt_mod_four (hsq S.a11 (by simp [Square3x3.toList]))
  have m12 := isSquareInt_mod_four (hsq S.a12 (by simp [Square3x3.toList]))
  have m20 := isSquareInt_mod_four (hsq S.a20 (by simp [Square3x3.toList]))
  have m21 := isSquareInt_mod_four (hsq S.a21 (by simp [Square3x3.toList]))
  have m22 := isSquareInt_mod_four (hsq S.a22 (by simp [Square3x3.toList]))
  have hp := hperm.map (fun s => (s % 4).toNat)
  rw [lineSums8_map_mod4_eq S m00 m01 m02 m10 m11 m12 m20 m21 m22, ap8_map_mod4_eq] at hp
  have ht : count4 (bitSums8 (decide (S.a00 % 4 = 1)) (decide (S.a01 % 4 = 1))
      (decide (S.a02 % 4 = 1)) (decide (S.a10 % 4 = 1)) (decide (S.a11 % 4 = 1))
      (decide (S.a12 % 4 = 1)) (decide (S.a20 % 4 = 1)) (decide (S.a21 % 4 = 1))
      (decide (S.a22 % 4 = 1))) = count4 (ap8Mod4 (a % 4).toNat (d % 4).toNat) := by
    unfold count4; rw [hp.count_eq 0, hp.count_eq 1, hp.count_eq 2, hp.count_eq 3]
  have hb := checkBitCount4_all (decide (S.a00 % 4 = 1)) (decide (S.a01 % 4 = 1))
    (decide (S.a02 % 4 = 1)) (decide (S.a10 % 4 = 1)) (decide (S.a11 % 4 = 1))
    (decide (S.a12 % 4 = 1)) (decide (S.a20 % 4 = 1)) (decide (S.a21 % 4 = 1))
    (decide (S.a22 % 4 = 1))
  have ha := checkAp8Count4_all ⟨(a % 4).toNat, by omega⟩ ⟨(d % 4).toNat, by omega⟩
  unfold checkBitCount4 at hb; unfold checkAp8Count4 at ha; dsimp only at hb ha
  rw [ht] at hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ha hb
  rcases ha with ⟨hisAp, hrd⟩
  rw [hisAp] at hb
  clear hisAp ht hp hperm hsq
  rcases hb with (hfalse | h80) | h08
  · cases hfalse
  · rcases h80 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht80, b00⟩, b01⟩, b02⟩, b10⟩, b11⟩, b12⟩, b20⟩, b21⟩, b22⟩
    have hd0 : (d % 4).toNat = 0 := hrd.resolve_left (by simp [ht80])
    simp only [decide_eq_false_iff_not] at b00 b01 b02 b10 b11 b12 b20 b21 b22
    refine ⟨by omega, Or.inl ?_⟩
    unfold Square3x3.toList; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [m00.resolve_right b00, m01.resolve_right b01, m02.resolve_right b02,
            m10.resolve_right b10, m11.resolve_right b11, m12.resolve_right b12,
            m20.resolve_right b20, m21.resolve_right b21, m22.resolve_right b22]
  · rcases h08 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht08, b00⟩, b01⟩, b02⟩, b10⟩, b11⟩, b12⟩, b20⟩, b21⟩, b22⟩
    have hd0 : (d % 4).toNat = 0 := hrd.resolve_left (by simp [ht08])
    simp only [decide_eq_true_iff] at b00 b01 b02 b10 b11 b12 b20 b21 b22
    refine ⟨by omega, Or.inr ?_⟩
    unfold Square3x3.toList; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [b00, b01, b02, b10, b11, b12, b20, b21, b22]

/-- No `3×3` square of positive squares can be unit-step (`d = 1`) antimagic. -/
theorem no_unit_step_antimagic_of_squares :
    ¬ ∃ S : Square3x3, AllPositiveSquares S ∧ IsUnitStepAntimagic S := by
  rintro ⟨S, hpos, a, hsort⟩
  have hperm : (lineSums8 S).Perm (ap8 a 1) := by
    rw [← hsort]
    exact (List.perm_insertionSort (· ≤ ·) (lineSums8 S)).symm
  have ⟨hdvd, _⟩ := four_dvd_step_and_uniform_mod_four_of_ap8_squares
    (fun x hx => (hpos x hx).2) hperm
  omega

/-- No arrangement of `1², 2², ..., 9²` is antimagic (`1² % 4 = 1` vs `2² % 4 = 0`). -/
theorem no_antimagic_perm_first_nine_squares (S : Square3x3)
    (hperm : S.toList.Perm firstNineSquares) : ¬ IsAntimagicConsecutive S := by
  intro hant
  rw [isAntimagicConsecutive_iff_perm] at hant
  rcases hant with ⟨a, d, _, hp⟩
  have hsq : ∀ x ∈ S.toList, IsSquareInt x := fun x hx =>
    (firstNineHeterosquare_allPositiveSquares x
      (firstNineHeterosquare_toList.symm ▸ hperm.subset hx)).2
  have ⟨_, hunif⟩ := four_dvd_step_and_uniform_mod_four_of_ap8_squares hsq hp
  have h1 : (1 : ℤ) ∈ S.toList := hperm.symm.subset (by decide)
  have h4 : (4 : ℤ) ∈ S.toList := hperm.symm.subset (by decide)
  rcases hunif with h0 | h1'
  · have := h0 1 h1; omega
  · have := h1' 4 h4; omega

end MagicSquared.Literature.AntimagicAndHeterosquare

export MagicSquared.Literature.AntimagicAndHeterosquare
  (lineSums8 IsHeterosquare IsAntimagicConsecutive firstNineSquares
   exists_heterosquare_of_first_nine_squares no_magic_square_perm_first_nine_squares
   exists_antimagic_of_nine_distinct_pos_squares)
