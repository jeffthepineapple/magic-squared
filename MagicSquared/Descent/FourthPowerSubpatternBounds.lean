import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Descent.NoOppositeFourthPowers
import MagicSquared.Descent.MinimumEntryEdgeOnly
import MagicSquared.Descent.MagicSquareOfFourthPowersImpossible
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fourth-Power Subpattern Obstructions and the `≤ 4`-of-`9` Entry Bound

While `MagicSquareOfFourthPowersImpossible` rules out a `3 × 3` magic square in which *all 9*
entries are positive fourth powers and `NoOppositeFourthPowers` rules out *antipodal* fourth-power
pairs, the `3 × 3` magic-sum equations contain **eight** distinct 3-term arithmetic progressions
whose midpoints are entries of the square:
- **4 antipodal 3-APs** through the center `a11`:
  `(a00, a11, a22)`, `(a01, a11, a21)`, `(a02, a11, a20)`, `(a10, a11, a12)`;
- **4 knight's-move 3-APs** around the four corners:
  `a01 + a10 = 2 * a22`, `a12 + a21 = 2 * a00`, `a01 + a12 = 2 * a20`, `a10 + a21 = 2 * a02`.

Combining all 8 progressions with Fermat's `a ^ 4 - b ^ 4 ≠ c ^ 2` descent yields:

1. **Euler–Ljunggren Negative Pell Fourth-Power Theorem (`negative_pell_fourth_power_iff`)**:
   `s ^ 4 - 2 * c ^ 2 = -1 ↔ s ^ 2 = 1 ∧ c ^ 2 = 1` over `ℤ`.
2. **Complete `K₄` Edge-Clique Exclusion (`no_two_edges_fourth_powers`, `edge_fourth_power_unique`)**:
   Every one of the `C(4, 2) = 6` pairs of edge entries `{a01, a10, a12, a21}` is the endpoint pair
   of either an antipodal 3-AP or a knight's-move 3-AP around a positive-square midpoint, so **at
   most `1` of the `4` edge entries** of any `IsMagicSquareOfSquares S` can be a fourth power
   (or `(4 * k)`-th power for `1 ≤ k`).
3. **Unit-Entry Edge Rigidity (`one_mem_other_edges_not_fourth_powers`)**:
   If `1 ∈ S.toList`, `1 = 1 ^ 4` occupies an edge (`MinimumEntryEdgeOnly`), exhausting the edge
   budget so none of the other 3 edges can be a fourth power (at most `3` non-unit fourth powers in `S`).
4. **Sharp Global `≤ 4`-of-`9` Fourth-Power Bound (`fourth_power_entries_length_le_four`,
   `at_least_five_non_fourth_power_entries`)**:
   Partitioning `S` into `{edges}`, `{a00, a22}`, `{a02, a20}`, and `{a11}` proves **at most `4`
   entries** of any `IsMagicSquareOfSquares S` can be fourth (or `(4 * k)`-th) powers, forcing **at
   least `5` of the `9` entries** to be strictly non-fourth-power positive squares.
-/

namespace MagicSquared.Descent.FourthPowerSubpatternBounds

open MagicSquared.Descent.NoOppositeFourthPowers
open MagicSquared.Descent.MinimumEntryEdgeOnly
open MagicSquared.Descent.MagicSquareOfFourthPowersImpossible

/-! ## 1. Euler–Ljunggren Negative Pell Fourth-Power Theorem (`s ^ 4 - 2 * c ^ 2 = -1`) -/

/-- Over `ℤ`, `s ^ 4 - 2 * c ^ 2 = -1` holds if and only if `s ^ 2 = 1` and `c ^ 2 = 1`. -/
theorem negative_pell_fourth_power_iff (s c : ℤ) :
    s ^ 4 - 2 * c ^ 2 = -1 ↔ s ^ 2 = 1 ∧ c ^ 2 = 1 := by
  constructor
  · intro hpell
    have hap : (1 : ℤ) ^ 4 + s ^ 4 = 2 * c ^ 2 := by linarith
    have hs : s ≠ 0 := by
      rintro rfl
      norm_num at hap
      omega
    have hs4 : s ^ 4 = 1 := by
      by_contra hne
      exact no_fourth_square_fourth_ap 1 s c one_ne_zero hs (by omega) hap
    have hfac : (s ^ 2 - 1) * (s ^ 2 + 1) = 0 := by linarith [show (s ^ 2) ^ 2 = s ^ 4 by ring]
    have hs2_pos : 0 < s ^ 2 + 1 := by nlinarith [sq_nonneg s]
    rcases mul_eq_zero.mp hfac with hs2 | habs
    · exact ⟨by linarith, by linarith⟩
    · omega
  · rintro ⟨hs2, hc2⟩
    have hs4 : s ^ 4 = 1 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hs2]; ring
    linarith

/-- Positive natural-number form: `(s : ℤ) ^ 4 - 2 * (c : ℤ) ^ 2 = -1` forces `s = 1 ∧ c = 1`. -/
theorem negative_pell_pos_fourth_power_unique {s c : ℕ} (hs : 0 < s) (hc : 0 < c)
    (hpell : (s : ℤ) ^ 4 - 2 * (c : ℤ) ^ 2 = -1) : s = 1 ∧ c = 1 := by
  obtain ⟨hs2, hc2⟩ := (negative_pell_fourth_power_iff (s : ℤ) (c : ℤ)).mp hpell
  have hs_nat : s * s = 1 := by exact_mod_cast (by ring_nf at hs2 ⊢; exact hs2 : (s : ℤ) * s = 1)
  have hc_nat : c * c = 1 := by exact_mod_cast (by ring_nf at hc2 ⊢; exact hc2 : (c : ℤ) * c = 1)
  exact ⟨by nlinarith, by nlinarith⟩

/-! ## 2. Knight's-Move 3-APs and Complete `K₄` Edge-Clique Fourth-Power Exclusion -/

/-- In any `3 × 3` magic square (`IsMagicSum S M`), each corner entry is the arithmetic mean of its
two knight's-move opposite edge entries. -/
theorem knights_move_three_aps (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a01 + S.a10 = 2 * S.a22 ∧
    S.a12 + S.a21 = 2 * S.a00 ∧
    S.a01 + S.a12 = 2 * S.a20 ∧
    S.a10 + S.a21 = 2 * S.a02 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem edge_pairs_ne_of_allDistinct {S : Square3x3} (h : AllDistinct S) :
    S.a01 ≠ S.a10 ∧ S.a12 ≠ S.a21 ∧ S.a01 ≠ S.a12 ∧ S.a10 ≠ S.a21 := by
  simp only [AllDistinct, Square3x3.toList, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h
  tauto

/-- **No Knight's-Move Edge Pair of Fourth Powers.**
In any `IsMagicSquareOfSquares S`, none of the four knight's-move edge pairs `(a01, a10)`,
`(a12, a21)`, `(a01, a12)`, `(a10, a21)` can equal `(r ^ 4, s ^ 4)` for any `r, s : ℤ`. -/
theorem no_knights_move_fourth_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (r s : ℤ) :
    (S.a01, S.a10) ≠ (r ^ 4, s ^ 4) ∧
    (S.a12, S.a21) ≠ (r ^ 4, s ^ 4) ∧
    (S.a01, S.a12) ≠ (r ^ 4, s ^ 4) ∧
    (S.a10, S.a21) ≠ (r ^ 4, s ^ 4) := by
  obtain ⟨⟨M, hM⟩, hdist, hpos⟩ := hS
  obtain ⟨hk1, hk2, hk3, hk4⟩ := knights_move_three_aps S M hM
  obtain ⟨hne1, hne2, hne3, hne4⟩ := edge_pairs_ne_of_allDistinct hdist
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare S.a01 S.a10 S.a22
      (hpos _ (by simp [Square3x3.toList])) (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1 hne1 hk1 r s
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare S.a12 S.a21 S.a00
      (hpos _ (by simp [Square3x3.toList])) (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1 hne2 hk2 r s
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare S.a01 S.a12 S.a20
      (hpos _ (by simp [Square3x3.toList])) (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1 hne3 hk3 r s
  · exact no_pos_pair_eq_fourth_powers_of_sum_eq_two_posSquare S.a10 S.a21 S.a02
      (hpos _ (by simp [Square3x3.toList])) (hpos _ (by simp [Square3x3.toList])).1
      (hpos _ (by simp [Square3x3.toList])).1 hne4 hk4 r s

/-- **Complete `K₄` Edge-Clique Fourth-Power Exclusion.**
All `6` unordered pairs among the `4` edge entries `{a01, a10, a12, a21}` fail to be `(r ^ 4, s ^ 4)`. -/
theorem no_two_edges_fourth_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S) (r s : ℤ) :
    (S.a01, S.a10) ≠ (r ^ 4, s ^ 4) ∧
    (S.a01, S.a12) ≠ (r ^ 4, s ^ 4) ∧
    (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
    (S.a10, S.a12) ≠ (r ^ 4, s ^ 4) ∧
    (S.a10, S.a21) ≠ (r ^ 4, s ^ 4) ∧
    (S.a12, S.a21) ≠ (r ^ 4, s ^ 4) := by
  obtain ⟨hk1, hk2, hk3, hk4⟩ := no_knights_move_fourth_powers S hS r s
  obtain ⟨_, ho01, _, ho10⟩ := no_opposite_fourth_powers S hS r s
  exact ⟨hk1, hk3, ho01, ho10, hk4, hk2⟩

/-- Generalization of `no_two_edges_fourth_powers` to `(4 * k)`-th powers (`k : ℕ`). -/
theorem no_two_edges_four_mul_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (k : ℕ) (r s : ℤ) :
    (S.a01, S.a10) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a01, S.a12) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a01, S.a21) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a10, S.a12) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a10, S.a21) ≠ (r ^ (4 * k), s ^ (4 * k)) ∧
    (S.a12, S.a21) ≠ (r ^ (4 * k), s ^ (4 * k)) := by
  have hrk : r ^ (4 * k) = (r ^ k) ^ 4 := by rw [mul_comm, pow_mul]
  have hsk : s ^ (4 * k) = (s ^ k) ^ 4 := by rw [mul_comm, pow_mul]
  rw [hrk, hsk]
  exact no_two_edges_fourth_powers S hS (r ^ k) (s ^ k)

/-- **At Most One Edge Entry Is a Fourth Power.**
If two edge entries `x, y ∈ [S.a01, S.a10, S.a12, S.a21]` are fourth powers, then `x = y`. -/
theorem edge_fourth_power_unique (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    {x y : ℤ} (hx : x ∈ [S.a01, S.a10, S.a12, S.a21]) (hy : y ∈ [S.a01, S.a10, S.a12, S.a21])
    (hr : ∃ r : ℤ, x = r ^ 4) (hs : ∃ s : ℤ, y = s ^ 4) : x = y := by
  rcases hr with ⟨r, hr⟩
  rcases hs with ⟨s, hs⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := no_two_edges_fourth_powers S hS r s
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := no_two_edges_fourth_powers S hS s r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (Prod.ext hr hs) e1
  · exact absurd (Prod.ext hr hs) e2
  · exact absurd (Prod.ext hr hs) e3
  · exact absurd (Prod.ext hs hr) f1
  · rfl
  · exact absurd (Prod.ext hr hs) e4
  · exact absurd (Prod.ext hr hs) e5
  · exact absurd (Prod.ext hs hr) f2
  · exact absurd (Prod.ext hs hr) f4
  · rfl
  · exact absurd (Prod.ext hr hs) e6
  · exact absurd (Prod.ext hs hr) f3
  · exact absurd (Prod.ext hs hr) f5
  · exact absurd (Prod.ext hs hr) f6
  · rfl

/-- **Unit-Entry Edge Rigidity.**
If `1 ∈ S.toList` in `IsMagicSquareOfSquares S`, then `1` occupies one of the 4 edges and **no
other edge entry** can be a fourth power `r ^ 4`. -/
theorem one_mem_other_edges_not_fourth_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (hone : (1 : ℤ) ∈ S.toList) {e : ℤ} (he : e ∈ [S.a01, S.a10, S.a12, S.a21])
    (hne1 : e ≠ 1) (r : ℤ) : e ≠ r ^ 4 := by
  intro her
  obtain ⟨hedge, _⟩ := one_mem_magic_edge_and_negative_pell S hS hone
  have h1mem : (1 : ℤ) ∈ [S.a01, S.a10, S.a12, S.a21] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hedge with h1 | h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr (Or.inl h1.symm))
    · exact Or.inr (Or.inr (Or.inr h1.symm))
  exact hne1 (edge_fourth_power_unique S hS he h1mem ⟨r, her⟩ ⟨1, by norm_num⟩)

/-! ## 3. Diagonal Corner Uniqueness and Sharp Global `≤ 4`-of-`9` Bound -/

/-- At most one main-diagonal corner `{a00, a22}` and at most one anti-diagonal corner `{a02, a20}`
can be a fourth power. -/
theorem diag_corner_fourth_power_unique (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (∀ x ∈ [S.a00, S.a22], ∀ y ∈ [S.a00, S.a22],
      (∃ r : ℤ, x = r ^ 4) → (∃ s : ℤ, y = s ^ 4) → x = y) ∧
    (∀ x ∈ [S.a02, S.a20], ∀ y ∈ [S.a02, S.a20],
      (∃ r : ℤ, x = r ^ 4) → (∃ s : ℤ, y = s ^ 4) → x = y) := by
  constructor
  · intro x hx y hy ⟨r, hr⟩ ⟨s, hs⟩
    have h1 := (no_opposite_fourth_powers S hS r s).1
    have h2 := (no_opposite_fourth_powers S hS s r).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd (Prod.ext hr hs) h1
    · exact absurd (Prod.ext hs hr) h2
    · rfl
  · intro x hx y hy ⟨r, hr⟩ ⟨s, hs⟩
    have h1 := (no_opposite_fourth_powers S hS r s).2.2.1
    have h2 := (no_opposite_fourth_powers S hS s r).2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd (Prod.ext hr hs) h1
    · exact absurd (Prod.ext hs hr) h2
    · rfl

private def cellBucket (S : Square3x3) (x : ℤ) : Fin 4 :=
  if x ∈ [S.a01, S.a10, S.a12, S.a21] then 0
  else if x ∈ [S.a00, S.a22] then 1
  else if x ∈ [S.a02, S.a20] then 2
  else 3

private theorem mem_a11_of_not_other_buckets {S : Square3x3} {x : ℤ} (hx : x ∈ S.toList)
    (h0 : x ∉ [S.a01, S.a10, S.a12, S.a21])
    (h1 : x ∉ [S.a00, S.a22]) (h2 : x ∉ [S.a02, S.a20]) : x = S.a11 := by
  simp only [Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx h0 h1 h2
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1.1
  · exact absurd rfl h0.1
  · exact absurd rfl h2.1
  · exact absurd rfl h0.2.1
  · rfl
  · exact absurd rfl h0.2.2.1
  · exact absurd rfl h2.2
  · exact absurd rfl h0.2.2.2
  · exact absurd rfl h1.2

private theorem cellBucket_inj_on_fourth_powers (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    {x y : ℤ} (hx : x ∈ S.toList) (hy : y ∈ S.toList)
    (px : ∃ r : ℤ, x = r ^ 4) (py : ∃ s : ℤ, y = s ^ 4)
    (hb : cellBucket S x = cellBucket S y) : x = y := by
  dsimp [cellBucket] at hb
  split_ifs at hb with hx0 hy0 hy1 hy2 hx1 hy0 hy1 hy2 hx2 hy0 hy1 hy2 hy0 hy1 hy2
  · exact edge_fourth_power_unique S hS hx0 hy0 px py
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact (diag_corner_fourth_power_unique S hS).1 x hx1 y hy1 px py
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact (diag_corner_fourth_power_unique S hS).2 x hx2 y hy2 px py
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · exact absurd hb (by decide)
  · rw [mem_a11_of_not_other_buckets hx hx0 hx1 hx2,
        mem_a11_of_not_other_buckets hy hy0 hy1 hy2]

private theorem nodup_map_of_inj_on {α β : Type*} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rintro ⟨b, hb, hfb⟩
    exact hnd.1 (hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self a tl) hfb ▸ hb)

private theorem nodup_fin4_length_le : ∀ M : List (Fin 4), M.Nodup → M.length ≤ 4
  | [], _ => by simp
  | [_], _ => by simp
  | [_, _], _ => by simp
  | [_, _, _], _ => by simp
  | [_, _, _, _], _ => by simp
  | a :: b :: c :: d :: e :: _, h => by
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or, Fin.ext_iff] at h
    have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := e.isLt
    omega

/-- **Sharp `≤ 4`-of-`9` Fourth-Power Sublist Bound.**
In any `3 × 3` magic square of 9 distinct positive squares `S`, any `Nodup` list `L` of entries of
`S` that are fourth powers (`∃ r : ℤ, x = r ^ 4`) has length **at most `4`**. -/
theorem fourth_power_entries_length_le_four (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (L : List ℤ) (hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ S.toList)
    (hpow : ∀ x ∈ L, ∃ r : ℤ, x = r ^ 4) : L.length ≤ 4 := by
  have hmap_nd : (L.map (cellBucket S)).Nodup :=
    nodup_map_of_inj_on hnd (fun x hx y hy hfb =>
      cellBucket_inj_on_fourth_powers S hS (hmem x hx) (hmem y hy) (hpow x hx) (hpow y hy) hfb)
  have hlen := nodup_fin4_length_le (L.map (cellBucket S)) hmap_nd
  rwa [List.length_map] at hlen

/-- `(4 * k)`-th power generalization (`1 ≤ k`): any `Nodup` list of positive `(4 * k)`-th power
entries of `S` has length **at most `4`**. -/
theorem four_mul_power_entries_length_le_four (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (k : ℕ) (_hk : 1 ≤ k) (L : List ℤ) (hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ S.toList)
    (hpow : ∀ x ∈ L, IsPosPower (4 * k) x) : L.length ≤ 4 := by
  refine fourth_power_entries_length_le_four S hS L hnd hmem (fun x hx => ?_)
  obtain ⟨r, _, rfl⟩ := isPosPower_four_mul_imp_isPosFourthPower k (hpow x hx)
  exact ⟨r, rfl⟩

private theorem filter_length_add_not (p : ℤ → Bool) :
    ∀ L : List ℤ, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length
  | [] => rfl
  | a :: tl => by
    have ih := filter_length_add_not p tl
    cases hp : p a <;> simp [List.filter_cons, hp] <;> omega

/-- **At Least `5` of the `9` Entries Are Non-Fourth-Powers.**
In any `IsMagicSquareOfSquares S`, filtering `S.toList` leaves at most `4` positive fourth powers
and at least `5` strictly non-fourth-power positive squares. -/
theorem fourth_power_filter_and_complement_bounds (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    letI := Classical.decPred IsPosFourthPower
    (S.toList.filter (fun x => decide (IsPosFourthPower x))).length ≤ 4 ∧
    5 ≤ (S.toList.filter (fun x => !decide (IsPosFourthPower x))).length := by
  letI := Classical.decPred IsPosFourthPower
  have hnd : (S.toList.filter (fun x => decide (IsPosFourthPower x))).Nodup := hS.2.1.filter _
  have hle4 : (S.toList.filter (fun x => decide (IsPosFourthPower x))).length ≤ 4 :=
    fourth_power_entries_length_le_four S hS _ hnd
      (fun x hx => (List.mem_filter.mp hx).1)
      (fun x hx => by
        obtain ⟨r, _, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
        exact ⟨r, rfl⟩)
  have hsum := filter_length_add_not (fun x => decide (IsPosFourthPower x)) S.toList
  have hlen9 : S.toList.length = 9 := rfl
  exact ⟨hle4, by omega⟩

end MagicSquared.Descent.FourthPowerSubpatternBounds
