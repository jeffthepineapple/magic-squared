import MagicSquared.Core.Basic
import MagicSquared.Literature.ParkerSquare
import MagicSquared.Literature.RepeatedEightLines
import MagicSquared.Literature.EulerSemiMagic
import MagicSquared.Literature.SallowsSevenLines
import MagicSquared.Literature.BremnerSevenSquares
import MagicSquared.Geometry.FourCenterLinesSolved
import Mathlib.Tactic.NormNum

/-!
# Computable Near-Miss Taxonomic Table for `3 × 3` Squares of Squares

Every candidate `3 × 3` grid `S : Square3x3` and target sum `M : ℤ` is scored along three axes:
1. `countMagicLines S M` (and target-free `maxMagicLines S`): equal-sum magic lines out of `8`;
2. `countDistinctEntries S`: pairwise distinct integer values among the `9` entries;
3. `countSquareEntries S`: strictly positive perfect squares among the `9` entries.

We prove exact soundness and completeness (`IsMagicSquareOfSquares S ↔ bestTaxonomyTuple S =
(8, 9, 9) ↔ ∃ M, SquareTaxonomySpec S M (8, 9, 9) ↔ taxonomyDeficit S = 0`) and establish the
exact `(lines, distinct_entries, pos_squares)` taxonomy tuple and dominance poset for all six
canonical benchmark squares: `(8, 3, 9)` trivial 3-AP, `(7, 6, 9)` Parker, `(6, 9, 9)` Euler,
`(7, 9, 9)` Sallows, `(4, 9, 9)` `65²`-cross, and `(8, 9, 7)` Bremner.
-/

namespace MagicSquared.Literature.NearMissTaxonomicTable

open MagicSquared.Literature.ParkerSquare MagicSquared.Literature.RepeatedEightLines
open MagicSquared.Literature.EulerSemiMagic MagicSquared.Literature.SallowsSevenLines
open MagicSquared.Literature.BremnerSevenSquares MagicSquared.Geometry.FourCenterLinesSolved

/-! ## 1. Pure-Kernel `O(log n)` Positive-Square Checker -/

/-- Fuel-bounded bitwise floor square root (`rfl`-reducible in the Lean kernel). -/
def sqrtFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0
    else let k := 2 * sqrtFuel fuel (n / 4); if (k + 1) * (k + 1) ≤ n then k + 1 else k

/-- Computable floor square root on `ℕ`, using `n / 65536 + 8` steps of fuel. -/
def natSqrt (n : ℕ) : ℕ := sqrtFuel (n / 65536 + 8) n

private theorem mul_65536_le_four_pow : ∀ m : ℕ, 65536 * (m + 1) ≤ 4 ^ (m + 8)
  | 0 => by decide
  | m + 1 => by
    have ih := mul_65536_le_four_pow m
    have hpow : 4 ^ (m + 1 + 8) = 4 * 4 ^ (m + 8) := by ring
    omega

private theorem lt_four_pow_fuel (n : ℕ) : n < 4 ^ (n / 65536 + 8) := by
  have := mul_65536_le_four_pow (n / 65536); omega

private theorem sqrtFuel_spec : ∀ (fuel n : ℕ), n < 4 ^ fuel →
    sqrtFuel fuel n * sqrtFuel fuel n ≤ n ∧ n < (sqrtFuel fuel n + 1) * (sqrtFuel fuel n + 1)
  | 0, n, hn => by have hn0 : n = 0 := by have : 4 ^ 0 = 1 := rfl; omega
                   subst hn0; simp [sqrtFuel]
  | fuel + 1, n, hn => by
    unfold sqrtFuel
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0; simp
    · rw [if_neg h0]
      have hdiv : n / 4 < 4 ^ fuel := by
        have : 4 ^ (fuel + 1) = 4 * 4 ^ fuel := by ring
        omega
      obtain ⟨ih_lo, ih_hi⟩ := sqrtFuel_spec fuel (n / 4) hdiv
      set r := sqrtFuel fuel (n / 4); dsimp only
      by_cases hle : (2 * r + 1) * (2 * r + 1) ≤ n
      · rw [if_pos hle]
        exact ⟨hle, by nlinarith [Nat.div_add_mod n 4, Nat.mod_lt n (by decide : 0 < 4)]⟩
      · rw [if_neg hle]; exact ⟨by nlinarith [Nat.div_mul_le_self n 4], by omega⟩

/-- Exact floor-square-root bounds for `natSqrt`. -/
theorem natSqrt_spec (n : ℕ) :
    natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) :=
  sqrtFuel_spec (n / 65536 + 8) n (lt_four_pow_fuel n)

/-- `natSqrt n * natSqrt n = n` holds if and only if `n` is a square in `ℕ`. -/
theorem natSqrt_sq_eq_iff (n : ℕ) : natSqrt n * natSqrt n = n ↔ ∃ t : ℕ, n = t * t := by
  refine ⟨fun h => ⟨natSqrt n, h.symm⟩, ?_⟩; rintro ⟨t, rfl⟩
  obtain ⟨hlo, hhi⟩ := natSqrt_spec (t * t); set r := natSqrt (t * t)
  have h1 : r ≤ t := by
    by_contra hgt
    have : t + 1 ≤ r := by omega
    nlinarith
  have h2 : t ≤ r := by
    by_contra hgt
    have : r + 1 ≤ t := by omega
    nlinarith
  have heq : r = t := by omega
  rw [heq]

/-- Computable boolean decision procedure for `IsPosSquare`. -/
def isPosSquareBool (n : ℤ) : Bool :=
  match n with
  | Int.ofNat (m + 1) => let r := natSqrt (m + 1); r * r == m + 1
  | _ => false

/-- Soundness and completeness of `isPosSquareBool` with respect to `IsPosSquare`. -/
theorem isPosSquareBool_eq_true_iff (n : ℤ) : isPosSquareBool n = true ↔ IsPosSquare n := by
  constructor
  · intro hb
    cases n with
    | negSucc _ => simp [isPosSquareBool] at hb
    | ofNat m =>
      cases m with
      | zero => simp [isPosSquareBool] at hb
      | succ k =>
        simp only [isPosSquareBool, beq_iff_eq] at hb
        have hcast : Int.ofNat (k + 1) = ((k + 1 : ℕ) : ℤ) := rfl
        have hsq : k + 1 = natSqrt (k + 1) ^ 2 := by rw [sq]; exact hb.symm
        rw [hcast]; exact ⟨by omega, (natSqrt (k + 1) : ℤ), by exact_mod_cast hsq⟩
  · rintro ⟨hpos, s, hs⟩
    cases n with
    | negSucc k => have := Int.negSucc_lt_zero k; omega
    | ofNat m =>
      cases m with
      | zero => simp at hpos
      | succ k =>
        simp only [isPosSquareBool, beq_iff_eq]; rw [natSqrt_sq_eq_iff]; refine ⟨s.natAbs, ?_⟩
        have hcast : Int.ofNat (k + 1) = ((k + 1 : ℕ) : ℤ) := rfl
        rw [hcast] at hs
        have hz : ((k + 1 : ℕ) : ℤ) = ((s.natAbs * s.natAbs : ℕ) : ℤ) := by
          calc ((k + 1 : ℕ) : ℤ) = s ^ 2 := hs
            _ = (s.natAbs : ℤ) ^ 2 := (Int.natAbs_sq s).symm
            _ = ((s.natAbs * s.natAbs : ℕ) : ℤ) := by push_cast; ring
        exact Int.ofNat.inj hz

/-! ## 2. Computable Taxonomic Scoring Functions & Exact Characterizations -/

/-- Number of the `8` rows, columns, and main diagonals of `S` summing to `M`. -/
def countMagicLines (S : Square3x3) (M : ℤ) : ℕ := S.lineSums.countP (fun x => x = M)
/-- Maximum number of the `8` magic lines of `S` sharing any common sum `M : ℤ`. -/
def maxMagicLines (S : Square3x3) : ℕ := (S.lineSums.map (countMagicLines S)).foldr max 0
/-- Number of pairwise distinct integer entries among the `9` cells of `S`. -/
def countDistinctEntries (S : Square3x3) : ℕ := S.toList.dedup.length
/-- Number of entries among the `9` cells of `S` satisfying `IsPosSquare`. -/
def countSquareEntries (S : Square3x3) : ℕ := S.toList.countP isPosSquareBool

theorem countMagicLines_le_eight (S : Square3x3) (M : ℤ) : countMagicLines S M ≤ 8 := by
  simpa [countMagicLines, Square3x3.lineSums] using
    List.countP_le_length (fun x : ℤ => decide (x = M)) (l := S.lineSums)
theorem countMagicLines_eq_eight_iff (S : Square3x3) (M : ℤ) :
    countMagicLines S M = 8 ↔ IsMagicSum S M := by
  have hlen : S.lineSums.length = 8 := rfl
  unfold countMagicLines; rw [← hlen, List.countP_eq_length]; unfold Square3x3.lineSums IsMagicSum
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, decide_eq_true_iff]

private theorem le_foldr_max_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by cases hx
  | _ :: _, _, hx => by
    simp only [List.foldr_cons]; rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact le_trans (le_foldr_max_of_mem hmem) (Nat.le_max_right _ _)
private theorem foldr_max_le_of_forall : ∀ {l : List ℕ} {B : ℕ}, (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B
  | [], _, _ => Nat.zero_le _
  | y :: _, _, hall => by
    simp only [List.foldr_cons]; exact max_le (hall y (List.mem_cons_self _ _))
      (foldr_max_le_of_forall (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
private theorem exists_mem_eq_foldr_max : ∀ {l : List ℕ}, l ≠ [] → ∃ x ∈ l, l.foldr max 0 = x
  | [], hne => absurd rfl hne
  | [y], _ => ⟨y, List.mem_singleton_self y, Nat.max_zero y⟩
  | y :: z :: zs, _ => by
    obtain ⟨x, hx, heq⟩ := exists_mem_eq_foldr_max (l := z :: zs) (List.cons_ne_nil _ _)
    simp only [List.foldr_cons] at heq ⊢; rw [heq]; rcases le_total y x with hyx | hxy
    · exact ⟨x, List.mem_cons_of_mem _ hx, max_eq_right hyx⟩
    · exact ⟨y, List.mem_cons_self _ _, max_eq_left hxy⟩

theorem countMagicLines_le_maxMagicLines (S : Square3x3) (M : ℤ) :
    countMagicLines S M ≤ maxMagicLines S := by
  by_cases hmem : M ∈ S.lineSums
  · exact le_foldr_max_of_mem (List.mem_map_of_mem (countMagicLines S) hmem)
  · have hzero : countMagicLines S M = 0 := by
      unfold countMagicLines; rw [List.countP_eq_zero]
      intro a ha; simp only [decide_eq_true_iff]; rintro rfl; exact hmem ha
    omega
theorem one_le_maxMagicLines (S : Square3x3) : 1 ≤ maxMagicLines S := by
  have hpos : 0 < countMagicLines S (S.a00 + S.a01 + S.a02) := by
    unfold countMagicLines; rw [List.countP_pos_iff]
    exact ⟨S.a00 + S.a01 + S.a02, by simp [Square3x3.lineSums], by simp⟩
  have := countMagicLines_le_maxMagicLines S (S.a00 + S.a01 + S.a02); omega
theorem maxMagicLines_le_eight (S : Square3x3) : maxMagicLines S ≤ 8 := by
  refine foldr_max_le_of_forall fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨M, _, rfl⟩; exact countMagicLines_le_eight S M
theorem exists_countMagicLines_eq_maxMagicLines (S : Square3x3) :
    ∃ M : ℤ, countMagicLines S M = maxMagicLines S := by
  obtain ⟨x, hx, heq⟩ := exists_mem_eq_foldr_max
    (by simp [Square3x3.lineSums] : S.lineSums.map (countMagicLines S) ≠ [])
  rcases List.mem_map.mp hx with ⟨M, _, rfl⟩; exact ⟨M, heq.symm⟩
theorem maxMagicLines_eq_eight_iff (S : Square3x3) :
    maxMagicLines S = 8 ↔ ∃ M : ℤ, IsMagicSum S M := by
  refine ⟨fun h8 => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := exists_countMagicLines_eq_maxMagicLines S
    exact ⟨M, (countMagicLines_eq_eight_iff S M).mp (hM.trans h8)⟩
  · rintro ⟨M, hM⟩
    have hge : 8 ≤ maxMagicLines S := by
      rw [← (countMagicLines_eq_eight_iff S M).mpr hM]; exact countMagicLines_le_maxMagicLines S M
    have := maxMagicLines_le_eight S; omega

theorem one_le_countDistinctEntries (S : Square3x3) : 1 ≤ countDistinctEntries S :=
  List.length_pos_of_mem (List.mem_dedup.mpr (by simp [Square3x3.toList] : S.a00 ∈ S.toList))
theorem countDistinctEntries_le_nine (S : Square3x3) : countDistinctEntries S ≤ 9 := by
  have hlen : S.toList.length = 9 := rfl; rw [← hlen]; exact (List.dedup_sublist S.toList).length_le
theorem countDistinctEntries_eq_nine_iff (S : Square3x3) :
    countDistinctEntries S = 9 ↔ AllDistinct S := by
  have hlen : S.toList.length = 9 := rfl; unfold countDistinctEntries AllDistinct
  rw [← hlen, (List.dedup_sublist S.toList).length_eq, List.dedup_eq_self]
theorem countSquareEntries_le_nine (S : Square3x3) : countSquareEntries S ≤ 9 := by
  simpa [countSquareEntries, Square3x3.toList] using
    List.countP_le_length isPosSquareBool (l := S.toList)
theorem countSquareEntries_eq_nine_iff (S : Square3x3) :
    countSquareEntries S = 9 ↔ AllPositiveSquares S := by
  have hlen : S.toList.length = 9 := rfl; unfold countSquareEntries AllPositiveSquares
  rw [← hlen, List.countP_eq_length]; simp only [isPosSquareBool_eq_true_iff]

/-! ## 3. Taxonomy Tuple, `SquareTaxonomySpec`, Deficit, and `(8, 9, 9)` Equivalence -/

/-- Computable `(lines, distinct_entries, pos_squares)` taxonomy tuple of `S` at target sum `M`. -/
def taxonomyTuple (S : Square3x3) (M : ℤ) : ℕ × ℕ × ℕ :=
  (countMagicLines S M, countDistinctEntries S, countSquareEntries S)
/-- Target-sum-independent `(max_lines, distinct_entries, pos_squares)` taxonomy tuple of `S`. -/
def bestTaxonomyTuple (S : Square3x3) : ℕ × ℕ × ℕ :=
  (maxMagicLines S, countDistinctEntries S, countSquareEntries S)
/-- Exact taxonomic specification of `(S, M)` attaining the global line maximum `maxMagicLines S`. -/
def SquareTaxonomySpec (S : Square3x3) (M : ℤ) (tau : ℕ × ℕ × ℕ) : Prop :=
  taxonomyTuple S M = tau ∧ bestTaxonomyTuple S = tau
/-- Total L1 deficit of `S` from the ideal `(8, 9, 9)` profile of `IsMagicSquareOfSquares`. -/
def taxonomyDeficit (S : Square3x3) : ℕ :=
  (8 - maxMagicLines S) + (9 - countDistinctEntries S) + (9 - countSquareEntries S)
/-- Strict componentwise dominance on `(lines, distinct_entries, pos_squares)` taxonomy tuples. -/
def StrictDominatesTuple (t₁ t₂ : ℕ × ℕ × ℕ) : Prop :=
  t₁.1 ≤ t₂.1 ∧ t₁.2.1 ≤ t₂.2.1 ∧ t₁.2.2 ≤ t₂.2.2 ∧ t₁ ≠ t₂

theorem taxonomyTuple_eq_full_iff (S : Square3x3) (M : ℤ) :
    taxonomyTuple S M = (8, 9, 9) ↔ IsMagicSum S M ∧ AllDistinct S ∧ AllPositiveSquares S := by
  simp only [taxonomyTuple, Prod.mk.injEq, countMagicLines_eq_eight_iff,
    countDistinctEntries_eq_nine_iff, countSquareEntries_eq_nine_iff]

theorem squareTaxonomySpec_full_iff (S : Square3x3) (M : ℤ) :
    SquareTaxonomySpec S M (8, 9, 9) ↔ IsMagicSum S M ∧ AllDistinct S ∧ AllPositiveSquares S := by
  unfold SquareTaxonomySpec; rw [taxonomyTuple_eq_full_iff]
  refine ⟨fun h => h.1, fun ⟨hM, hd, hp⟩ => ⟨⟨hM, hd, hp⟩, ?_⟩⟩
  simp only [bestTaxonomyTuple, Prod.mk.injEq]
  exact ⟨(maxMagicLines_eq_eight_iff S).mpr ⟨M, hM⟩,
    (countDistinctEntries_eq_nine_iff S).mpr hd, (countSquareEntries_eq_nine_iff S).mpr hp⟩

theorem isMagicSquareOfSquares_iff_exists_taxonomyTuple (S : Square3x3) :
    IsMagicSquareOfSquares S ↔ ∃ M : ℤ, taxonomyTuple S M = (8, 9, 9) := by
  unfold IsMagicSquareOfSquares; simp only [taxonomyTuple_eq_full_iff, exists_and_right]
theorem isMagicSquareOfSquares_iff_bestTaxonomyTuple (S : Square3x3) :
    IsMagicSquareOfSquares S ↔ bestTaxonomyTuple S = (8, 9, 9) := by
  unfold IsMagicSquareOfSquares bestTaxonomyTuple
  simp only [Prod.mk.injEq, maxMagicLines_eq_eight_iff, countDistinctEntries_eq_nine_iff,
    countSquareEntries_eq_nine_iff]
theorem isMagicSquareOfSquares_iff_exists_taxonomySpec (S : Square3x3) :
    IsMagicSquareOfSquares S ↔ ∃ M : ℤ, SquareTaxonomySpec S M (8, 9, 9) := by
  unfold IsMagicSquareOfSquares; simp only [squareTaxonomySpec_full_iff, exists_and_right]
theorem taxonomyDeficit_eq_zero_iff (S : Square3x3) :
    taxonomyDeficit S = 0 ↔ IsMagicSquareOfSquares S := by
  rw [isMagicSquareOfSquares_iff_bestTaxonomyTuple]; unfold taxonomyDeficit bestTaxonomyTuple
  have := maxMagicLines_le_eight S; have := countDistinctEntries_le_nine S
  have := countSquareEntries_le_nine S; simp only [Prod.mk.injEq]; omega
theorem not_isMagicSquareOfSquares_of_taxonomySpec_ne {S : Square3x3} {M : ℤ}
    {tau : ℕ × ℕ × ℕ} (hspec : SquareTaxonomySpec S M tau) (hne : tau ≠ (8, 9, 9)) :
    ¬ IsMagicSquareOfSquares S := by
  rw [isMagicSquareOfSquares_iff_bestTaxonomyTuple, hspec.2]; exact hne

/-! ## 4. Exact Taxonomy Tuples for All 6 Canonical Benchmark Squares -/

/-- `(8, 3, 9)` — Trivial 3-AP repeated-entry magic square (`repeatedEightLineSquare`, `M = 75`). -/
theorem repeatedEightLineSquare_taxonomyTuple : taxonomyTuple repeatedEightLineSquare 75 = (8, 3, 9) := rfl
theorem repeatedEightLineSquare_taxonomySpec : SquareTaxonomySpec repeatedEightLineSquare 75 (8, 3, 9) := ⟨rfl, rfl⟩
/-- `(7, 6, 9)` — Matt Parker's near-miss square (`parkerSquare`, `M = 3051`). -/
theorem parkerSquare_taxonomyTuple : taxonomyTuple parkerSquare 3051 = (7, 6, 9) := rfl
theorem parkerSquare_taxonomySpec : SquareTaxonomySpec parkerSquare 3051 (7, 6, 9) := ⟨rfl, rfl⟩
/-- `(6, 9, 9)` — Euler's orthogonal semi-magic square (`eulerSemiMagicSquare`, `M = 3249`). -/
theorem eulerSemiMagicSquare_taxonomyTuple : taxonomyTuple eulerSemiMagicSquare 3249 = (6, 9, 9) := rfl
theorem eulerSemiMagicSquare_taxonomySpec : SquareTaxonomySpec eulerSemiMagicSquare 3249 (6, 9, 9) := ⟨rfl, rfl⟩
/-- `(7, 9, 9)` — Sallows-type 7-of-8-line square (`sevenOfEightLinesSquare`, `M = 21609`). -/
theorem sevenOfEightLinesSquare_taxonomyTuple : taxonomyTuple sevenOfEightLinesSquare 21609 = (7, 9, 9) := rfl
theorem sevenOfEightLinesSquare_taxonomySpec : SquareTaxonomySpec sevenOfEightLinesSquare 21609 (7, 9, 9) := ⟨rfl, rfl⟩
/-- `(4, 9, 9)` — `65²` four-center-lines cross square (`fourCenterLinesSquare`, `M = 12675`). -/
theorem fourCenterLinesSquare_taxonomyTuple : taxonomyTuple fourCenterLinesSquare 12675 = (4, 9, 9) := rfl
theorem fourCenterLinesSquare_taxonomySpec : SquareTaxonomySpec fourCenterLinesSquare 12675 (4, 9, 9) := ⟨rfl, rfl⟩
/-- `(8, 9, 7)` — Bremner's 7-of-9-square magic square (`bremnerSevenSquares`, `M = 541875`). -/
theorem bremnerSevenSquares_taxonomyTuple : taxonomyTuple bremnerSevenSquares 541875 = (8, 9, 7) := rfl
theorem bremnerSevenSquares_taxonomySpec : SquareTaxonomySpec bremnerSevenSquares 541875 (8, 9, 7) := ⟨rfl, rfl⟩

/-! ## 5. Unified Taxonomic Table, Pareto Poset, and Separation from `(8, 9, 9)` -/

/-- Exact L1 deficits `[6, 4, 2, 1, 4, 2]` and dominance poset on the six canonical benchmarks:
`(4, 9, 9) < (6, 9, 9) < (7, 9, 9)` and `(7, 6, 9) < (7, 9, 9)`, leaving `(8, 3, 9)`, `(7, 9, 9)`,
and `(8, 9, 7)` as the three pairwise-incomparable Pareto-maximal near-miss profiles. -/
theorem canonical_benchmark_deficits_and_pareto :
    (taxonomyDeficit repeatedEightLineSquare = 6 ∧ taxonomyDeficit parkerSquare = 4 ∧
      taxonomyDeficit eulerSemiMagicSquare = 2 ∧ taxonomyDeficit sevenOfEightLinesSquare = 1 ∧
      taxonomyDeficit fourCenterLinesSquare = 4 ∧ taxonomyDeficit bremnerSevenSquares = 2) ∧
    StrictDominatesTuple (bestTaxonomyTuple fourCenterLinesSquare)
      (bestTaxonomyTuple eulerSemiMagicSquare) ∧
    StrictDominatesTuple (bestTaxonomyTuple eulerSemiMagicSquare)
      (bestTaxonomyTuple sevenOfEightLinesSquare) ∧
    StrictDominatesTuple (bestTaxonomyTuple parkerSquare)
      (bestTaxonomyTuple sevenOfEightLinesSquare) ∧
    (∀ t₁ ∈ ([(8, 3, 9), (7, 9, 9), (8, 9, 7)] : List (ℕ × ℕ × ℕ)),
      ∀ t₂ ∈ ([(8, 3, 9), (7, 6, 9), (6, 9, 9), (7, 9, 9), (4, 9, 9), (8, 9, 7)] :
        List (ℕ × ℕ × ℕ)), ¬ StrictDominatesTuple t₁ t₂) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  unfold StrictDominatesTuple bestTaxonomyTuple; decide

/-- **Master Near-Miss Taxonomic Table (`near_miss_taxonomic_table`)**:
Simultaneously proves the exact `(lines, distinct_entries, pos_squares)` taxonomy specs for all 6
canonical benchmark squares (`(8, 3, 9)` trivial 3-AP, `(7, 6, 9)` Parker, `(6, 9, 9)` Euler,
`(7, 9, 9)` Sallows, `(4, 9, 9)` `65²`-cross, `(8, 9, 7)` Bremner), pairwise distinctness of all 6
tuples, separation from `(8, 9, 9)` at every `M : ℤ`, and `IsMagicSquareOfSquares` equivalence. -/
theorem near_miss_taxonomic_table :
    SquareTaxonomySpec repeatedEightLineSquare 75 (8, 3, 9) ∧
    SquareTaxonomySpec parkerSquare 3051 (7, 6, 9) ∧
    SquareTaxonomySpec eulerSemiMagicSquare 3249 (6, 9, 9) ∧
    SquareTaxonomySpec sevenOfEightLinesSquare 21609 (7, 9, 9) ∧
    SquareTaxonomySpec fourCenterLinesSquare 12675 (4, 9, 9) ∧
    SquareTaxonomySpec bremnerSevenSquares 541875 (8, 9, 7) ∧
    ([bestTaxonomyTuple repeatedEightLineSquare, bestTaxonomyTuple parkerSquare,
      bestTaxonomyTuple eulerSemiMagicSquare, bestTaxonomyTuple sevenOfEightLinesSquare,
      bestTaxonomyTuple fourCenterLinesSquare, bestTaxonomyTuple bremnerSevenSquares] :
        List (ℕ × ℕ × ℕ)).Nodup ∧
    (∀ S ∈ [repeatedEightLineSquare, parkerSquare, eulerSemiMagicSquare,
            sevenOfEightLinesSquare, fourCenterLinesSquare, bremnerSevenSquares],
      (∀ M : ℤ, taxonomyTuple S M ≠ (8, 9, 9)) ∧ ¬ IsMagicSquareOfSquares S) ∧
    (∀ S : Square3x3, IsMagicSquareOfSquares S ↔ ∃ M : ℤ, SquareTaxonomySpec S M (8, 9, 9)) ∧
    (∀ S : Square3x3, IsMagicSquareOfSquares S ↔ bestTaxonomyTuple S = (8, 9, 9)) := by
  refine ⟨repeatedEightLineSquare_taxonomySpec, parkerSquare_taxonomySpec,
    eulerSemiMagicSquare_taxonomySpec, sevenOfEightLinesSquare_taxonomySpec,
    fourCenterLinesSquare_taxonomySpec, bremnerSevenSquares_taxonomySpec, by decide, ?_,
    isMagicSquareOfSquares_iff_exists_taxonomySpec, isMagicSquareOfSquares_iff_bestTaxonomyTuple⟩
  intro S hS
  have hnot : ¬ IsMagicSquareOfSquares S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_isMagicSquareOfSquares_of_taxonomySpec_ne repeatedEightLineSquare_taxonomySpec (by decide)
    · exact not_isMagicSquareOfSquares_of_taxonomySpec_ne parkerSquare_taxonomySpec (by decide)
    · exact not_isMagicSquareOfSquares_of_taxonomySpec_ne eulerSemiMagicSquare_taxonomySpec (by decide)
    · exact not_isMagicSquareOfSquares_of_taxonomySpec_ne sevenOfEightLinesSquare_taxonomySpec (by decide)
    · exact not_isMagicSquareOfSquares_of_taxonomySpec_ne fourCenterLinesSquare_taxonomySpec (by decide)
    · exact not_isMagicSquareOfSquares_of_taxonomySpec_ne bremnerSevenSquares_taxonomySpec (by decide)
  exact ⟨fun M hfull => hnot ((isMagicSquareOfSquares_iff_exists_taxonomyTuple S).mpr ⟨M, hfull⟩), hnot⟩

end MagicSquared.Literature.NearMissTaxonomicTable

export MagicSquared.Literature.NearMissTaxonomicTable (
  countMagicLines maxMagicLines countDistinctEntries countSquareEntries
  taxonomyTuple bestTaxonomyTuple SquareTaxonomySpec taxonomyDeficit near_miss_taxonomic_table
)
