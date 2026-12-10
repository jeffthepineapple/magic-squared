import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Literature.BremnerSevenSquares
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Labrunie–Bremner Structural Theory of 7-of-9 Magic Squares and Non-Square-Center Contrast

This file formalizes the combinatorial and algebraic structure of `7-of-9` and `6-of-9` near-miss
magic squares (Bremner 1999; Labrunie 2001):

1. **Entry Primitivity & `D₄` Invariance**: `gcdEntries` and `IsEntryPrimitive`, proved equivalent
   to triviality of all common entry divisors and preserved under all `D₄` symmetries.
2. **Knight's-Move Identities & Four-3AP Theorem**: Every `3×3` magic square satisfies
   `2 * a00 = a12 + a21`, `2 * a02 = a10 + a21`, `2 * a20 = a01 + a12`, and `2 * a22 = a01 + a10`.
   Avoiding `{(0, 1), (2, 0)}` leaves four interlocked 3-term arithmetic progressions among the
   remaining 7 entries, realized in squares by `bremnerSevenSquares`.
3. **Complete 8-Element `D₄` Orbit of `bremnerSevenSquares`**: All 8 `D₄`-images of
   `bremnerSevenSquares` are pairwise distinct primitive `7-of-9` magic squares with magic sum
   `541,875`, bijectively realizing all 8 knight's-move `{edge, corner}` pairs on the `3×3` grid.
4. **Square-Center vs Non-Square-Center Near-Misses**: General antipodal sum-of-two-squares theorem
   (`C = p² + q²`, `d = 2pq`) and two verified primitive `6-of-9` magic squares with non-square
   centers (`centerlessSixPerimeterSquare` at `C = 1105 < 65²`, sum `3315`, and
   `centerlessSixRowSquare` at `C = 157441`, sum `472323`).
-/

namespace MagicSquared.Literature.LabrunieSevenOfNine

open MagicSquared.Literature.BremnerSevenSquares

/-! ## 1. Entry-Level Primitivity and `D₄` Symmetry Preservation -/

/-- Greatest common divisor of the absolute values of all 9 entries of `S`. -/
def gcdEntries (S : Square3x3) : ℕ :=
  S.toList.foldr (fun x g => x.natAbs.gcd g) 0

/-- Entry-level primitivity for integer `3×3` grids: `gcd` of all 9 entries equals `1`. -/
def IsEntryPrimitive (S : Square3x3) : Prop := gcdEntries S = 1

private theorem dvd_foldr_gcd_iff (l : List ℤ) (d : ℕ) :
    d ∣ l.foldr (fun x g => x.natAbs.gcd g) 0 ↔ ∀ x ∈ l, (d : ℤ) ∣ x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.dvd_gcd_iff, ih, List.mem_cons, forall_eq_or_imp,
      Int.ofNat_dvd_left]

theorem dvd_gcdEntries_iff (S : Square3x3) (d : ℕ) :
    d ∣ gcdEntries S ↔ ∀ x ∈ S.toList, (d : ℤ) ∣ x :=
  dvd_foldr_gcd_iff S.toList d

theorem isEntryPrimitive_iff_forall_common_divisor_eq_one (S : Square3x3) :
    IsEntryPrimitive S ↔ ∀ d : ℕ, (∀ x ∈ S.toList, (d : ℤ) ∣ x) → d = 1 :=
  ⟨fun hp d hd => Nat.eq_one_of_dvd_one (hp ▸ (dvd_gcdEntries_iff S d).mpr hd),
   fun hall => hall (gcdEntries S) ((dvd_gcdEntries_iff S (gcdEntries S)).mp dvd_rfl)⟩

theorem isEntryPrimitive_of_bezout {S : Square3x3} {x y a b : ℤ}
    (hx : x ∈ S.toList) (hy : y ∈ S.toList) (hb : a * x + b * y = 1) :
    IsEntryPrimitive S := by
  rw [isEntryPrimitive_iff_forall_common_divisor_eq_one]
  exact fun d hd => Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp
    (hb ▸ dvd_add (dvd_mul_of_dvd_right (hd x hx) a) (dvd_mul_of_dvd_right (hd y hy) b)))

theorem perm_preserves_entryPrimitive {S S' : Square3x3} (hp : S'.toList.Perm S.toList) :
    IsEntryPrimitive S' ↔ IsEntryPrimitive S := by
  simp only [isEntryPrimitive_iff_forall_common_divisor_eq_one, hp.mem_iff]

theorem reflectH_preserves_entryPrimitive (S : Square3x3) (h : IsEntryPrimitive S) :
    IsEntryPrimitive S.reflectH := (perm_preserves_entryPrimitive (reflectH_toList_perm S)).mpr h

theorem transpose_preserves_entryPrimitive (S : Square3x3) (h : IsEntryPrimitive S) :
    IsEntryPrimitive S.transpose := (perm_preserves_entryPrimitive (transpose_toList_perm S)).mpr h

theorem bremnerSevenSquares_isEntryPrimitive : IsEntryPrimitive bremnerSevenSquares :=
  isEntryPrimitive_of_bezout (x := bremnerSevenSquares.a00) (y := bremnerSevenSquares.a21)
    (a := 52) (b := -4131) (by simp [Square3x3.toList]) (by simp [Square3x3.toList])
    (by unfold bremnerSevenSquares; norm_num)

/-! ## 2. Labrunie–Bremner Knight's-Move Identities and Four-3AP Structure -/

/-- Corner cells `(0|2, 0|2)` of the `3×3` grid. -/
def IsCornerCell (p : Fin 3 × Fin 3) : Prop := (p.1 = 0 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 2)

/-- Edge midpoint cells of the `3×3` grid. -/
def IsEdgeCell (p : Fin 3 × Fin 3) : Prop :=
  (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 2)) ∨ (p.2 = 1 ∧ (p.1 = 0 ∨ p.1 = 2))

/-- Chess knight's-move pair on the `3×3` grid (`Δi² + Δj² = 5`). -/
def IsKnightsMovePair (p q : Fin 3 × Fin 3) : Prop :=
  ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 = 5

instance (p : Fin 3 × Fin 3) : Decidable (IsCornerCell p) := by unfold IsCornerCell; infer_instance
instance (p : Fin 3 × Fin 3) : Decidable (IsEdgeCell p) := by unfold IsEdgeCell; infer_instance
instance (p q : Fin 3 × Fin 3) : Decidable (IsKnightsMovePair p q) := by
  unfold IsKnightsMovePair; infer_instance

/-- **Universal Corner–Knight-Edge Identities**: Twice each corner equals the sum of its two
knight's-move opposite edge cells. -/
theorem magic_knights_move_identities (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    2 * S.a00 = S.a12 + S.a21 ∧ 2 * S.a02 = S.a10 + S.a21 ∧
    2 * S.a20 = S.a01 + S.a12 ∧ 2 * S.a22 = S.a01 + S.a10 := by
  rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Labrunie–Bremner Four-3AP Theorem**: Avoiding `{(0, 1), (2, 0)}` leaves four simultaneous
3-term arithmetic progressions among the remaining 7 entries. -/
theorem knights_move_avoiding_four_three_aps (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    S.a00 + S.a22 = 2 * S.a11 ∧ S.a12 + S.a10 = 2 * S.a11 ∧
    S.a12 + S.a21 = 2 * S.a00 ∧ S.a10 + S.a21 = 2 * S.a02 := by
  have hk := magic_knights_move_identities S M h
  have hM := magic_sum_eq_three_center S M h
  rcases h with ⟨_, hr1, _, _, _, _, hd0, _⟩
  exact ⟨by linarith, by linarith, hk.1.symm, hk.2.1.symm⟩

theorem bremnerSevenSquares_entry_isSquareInt_iff (i j : Fin 3) :
    IsSquareInt (bremnerSevenSquares.entry i j) ↔ (i, j) ≠ (0, 1) ∧ (i, j) ≠ (2, 0) := by
  refine ⟨fun hsq => ⟨?_, ?_⟩, fun hne => ((bremnerSevenSquares_entry_isPosSquare_iff i j).mpr hne).2⟩
  · rintro h; injection h with hi hj; subst hi hj; exact bremnerSevenSquares_a01_not_square hsq
  · rintro h; injection h with hi hj; subst hi hj; exact bremnerSevenSquares_a20_not_square hsq

/-- **Bremner Knight's-Move Theorem**: In `bremnerSevenSquares`, the two non-square cells `(0, 1)`
and `(2, 0)` form an `{edge, corner}` knight's-move pair satisfying `2 * a22 = a01 + a10` and
`2 * a00 = a12 + a21`. -/
theorem bremnerSevenSquares_knights_move :
    IsEdgeCell (0, 1) ∧ IsCornerCell (2, 0) ∧ IsKnightsMovePair (0, 1) (2, 0) ∧
    (∀ i j : Fin 3, ¬ IsSquareInt (bremnerSevenSquares.entry i j) ↔
      (i, j) = (0, 1) ∨ (i, j) = (2, 0)) ∧
    2 * bremnerSevenSquares.a22 = bremnerSevenSquares.a01 + bremnerSevenSquares.a10 ∧
    2 * bremnerSevenSquares.a00 = bremnerSevenSquares.a12 + bremnerSevenSquares.a21 := by
  have hk := magic_knights_move_identities bremnerSevenSquares 541875 bremnerSevenSquares_isMagicSum
  refine ⟨by decide, by decide, by decide, fun i j => ?_, hk.2.2.2, hk.1⟩
  rw [bremnerSevenSquares_entry_isSquareInt_iff]
  decide +revert

/-! ## 3. Complete `D₄` Orbit of `bremnerSevenSquares` (8 Distinct Primitive 7-of-9 Magic Squares) -/

def symReflectH (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (p.1, ⟨2 - p.2.1, by omega⟩)
def symTranspose (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (p.2, p.1)
def symRot90 (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := symReflectH (symTranspose p)

/-- Primitive `7-of-9` magic square with sum `M` and exact knight's-move non-square pair `(p, q)`. -/
def IsPrimitiveSevenOfNineWithMissingPair (S : Square3x3) (M : ℤ) (p q : Fin 3 × Fin 3) : Prop :=
  IsMagicSum S M ∧ AllDistinct S ∧ IsEntryPrimitive S ∧ (∀ x ∈ S.toList, 0 < x) ∧
  p ≠ q ∧ IsKnightsMovePair p q ∧
  (∀ i j : Fin 3, IsPosSquare (S.entry i j) ↔ (i, j) ≠ p ∧ (i, j) ≠ q) ∧
  (∀ i j : Fin 3, IsSquareInt (S.entry i j) ↔ (i, j) ≠ p ∧ (i, j) ≠ q)

private theorem reflectH_entry (S : Square3x3) (i j : Fin 3) :
    S.reflectH.entry i j = S.entry (symReflectH (i, j)).1 (symReflectH (i, j)).2 := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

private theorem transpose_entry (S : Square3x3) (i j : Fin 3) :
    S.transpose.entry i j = S.entry (symTranspose (i, j)).1 (symTranspose (i, j)).2 := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

private theorem symReflectH_invol (p : Fin 3 × Fin 3) : symReflectH (symReflectH p) = p := by
  revert p; decide

private theorem symTranspose_invol (p : Fin 3 × Fin 3) : symTranspose (symTranspose p) = p := rfl

private theorem symReflectH_eq_iff (a b : Fin 3 × Fin 3) :
    symReflectH a = symReflectH b ↔ a = b :=
  ⟨fun h => by rw [← symReflectH_invol a, h, symReflectH_invol], congrArg symReflectH⟩

private theorem symTranspose_eq_iff (a b : Fin 3 × Fin 3) :
    symTranspose a = symTranspose b ↔ a = b :=
  ⟨fun h => by rw [← symTranspose_invol a, h, symTranspose_invol], congrArg symTranspose⟩

private theorem symReflectH_knights : ∀ p q : Fin 3 × Fin 3,
    IsKnightsMovePair p q → IsKnightsMovePair (symReflectH p) (symReflectH q) := by decide

private theorem symTranspose_knights : ∀ p q : Fin 3 × Fin 3,
    IsKnightsMovePair p q → IsKnightsMovePair (symTranspose p) (symTranspose q) := by decide

theorem reflectH_preserves_sevenOfNine {S : Square3x3} {M : ℤ} {p q : Fin 3 × Fin 3}
    (h : IsPrimitiveSevenOfNineWithMissingPair S M p q) :
    IsPrimitiveSevenOfNineWithMissingPair S.reflectH M (symReflectH p) (symReflectH q) := by
  rcases h with ⟨hM, hdist, hprim, hpos, hpq, hkm, hpsq, hsq⟩
  have hp := reflectH_toList_perm S
  refine ⟨reflectH_preserves_magicSum S M hM, hp.nodup_iff.mpr hdist,
    reflectH_preserves_entryPrimitive S hprim, fun x hx => hpos x (hp.subset hx),
    mt (symReflectH_eq_iff p q).mp hpq, symReflectH_knights p q hkm, fun i j => ?_, fun i j => ?_⟩
  · rw [reflectH_entry, hpsq]
    simp only [Prod.mk.eta, ne_eq, ← symReflectH_eq_iff _ p, ← symReflectH_eq_iff _ q,
      symReflectH_invol]
  · rw [reflectH_entry, hsq]
    simp only [Prod.mk.eta, ne_eq, ← symReflectH_eq_iff _ p, ← symReflectH_eq_iff _ q,
      symReflectH_invol]

theorem transpose_preserves_sevenOfNine {S : Square3x3} {M : ℤ} {p q : Fin 3 × Fin 3}
    (h : IsPrimitiveSevenOfNineWithMissingPair S M p q) :
    IsPrimitiveSevenOfNineWithMissingPair S.transpose M (symTranspose p) (symTranspose q) := by
  rcases h with ⟨hM, hdist, hprim, hpos, hpq, hkm, hpsq, hsq⟩
  have hp := transpose_toList_perm S
  refine ⟨transpose_preserves_magicSum S M hM, hp.nodup_iff.mpr hdist,
    transpose_preserves_entryPrimitive S hprim, fun x hx => hpos x (hp.subset hx),
    mt (symTranspose_eq_iff p q).mp hpq, symTranspose_knights p q hkm, fun i j => ?_, fun i j => ?_⟩
  · rw [transpose_entry, hpsq]
    simp only [Prod.mk.eta, ne_eq, ← symTranspose_eq_iff _ p, ← symTranspose_eq_iff _ q,
      symTranspose_invol]
  · rw [transpose_entry, hsq]
    simp only [Prod.mk.eta, ne_eq, ← symTranspose_eq_iff _ p, ← symTranspose_eq_iff _ q,
      symTranspose_invol]

theorem rot90_preserves_sevenOfNine {S : Square3x3} {M : ℤ} {p q : Fin 3 × Fin 3}
    (h : IsPrimitiveSevenOfNineWithMissingPair S M p q) :
    IsPrimitiveSevenOfNineWithMissingPair S.rot90 M (symRot90 p) (symRot90 q) := by
  rw [Square3x3.rot90_eq_reflectH_transpose]
  exact reflectH_preserves_sevenOfNine (transpose_preserves_sevenOfNine h)

theorem bremnerSevenSquares_sevenOfNine :
    IsPrimitiveSevenOfNineWithMissingPair bremnerSevenSquares 541875 (0, 1) (2, 0) :=
  ⟨bremnerSevenSquares_isMagicSum, bremnerSevenSquares_allDistinct,
   bremnerSevenSquares_isEntryPrimitive, bremnerSevenSquares_entries_pos,
   by decide, by decide, bremnerSevenSquares_entry_isPosSquare_iff,
   bremnerSevenSquares_entry_isSquareInt_iff⟩

/-- All 8 `D₄`-images of `bremnerSevenSquares`: identity, 3 rotations, and 4 reflections. -/
def bremnerD4Orbit : List Square3x3 :=
  [bremnerSevenSquares, bremnerSevenSquares.rot90, bremnerSevenSquares.rot90.rot90,
   bremnerSevenSquares.rot90.rot90.rot90, bremnerSevenSquares.reflectH,
   bremnerSevenSquares.reflectV, bremnerSevenSquares.transpose,
   bremnerSevenSquares.reflectH.transpose.reflectH]

theorem bremnerD4Orbit_length_and_nodup :
    bremnerD4Orbit.length = 8 ∧ bremnerD4Orbit.Nodup := ⟨rfl, by decide⟩

/-- Every `{edge, corner}` knight's-move pair on the `3×3` grid is realized as the exact non-square
pair of a member of `bremnerD4Orbit`. -/
theorem every_knights_move_edge_corner_realized (e c : Fin 3 × Fin 3)
    (he : IsEdgeCell e) (hc : IsCornerCell c) (hkm : IsKnightsMovePair e c) :
    ∃ S ∈ bremnerD4Orbit, IsPrimitiveSevenOfNineWithMissingPair S 541875 e c := by
  have horb : (e, c) ∈ [((0, 1), (2, 0)), ((1, 2), (0, 0)), ((2, 1), (0, 2)), ((1, 0), (2, 2)),
      ((0, 1), (2, 2)), ((2, 1), (0, 0)), ((1, 0), (0, 2)), ((1, 2), (2, 0))] := by
    revert he hc hkm e c; decide
  have h0 := bremnerSevenSquares_sevenOfNine
  have h1 := rot90_preserves_sevenOfNine h0
  have h2 := rot90_preserves_sevenOfNine h1
  have h3 := rot90_preserves_sevenOfNine h2
  have h4 := reflectH_preserves_sevenOfNine h0
  have h5 : IsPrimitiveSevenOfNineWithMissingPair bremnerSevenSquares.reflectV 541875
      (2, 1) (0, 0) :=
    Square3x3.reflectV_eq_rot90_rot90_reflectH _ ▸
      rot90_preserves_sevenOfNine (rot90_preserves_sevenOfNine h4)
  have h6 := transpose_preserves_sevenOfNine h0
  have h7 := reflectH_preserves_sevenOfNine (transpose_preserves_sevenOfNine h4)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at horb
  rcases horb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h0⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h1⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h2⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h3⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h4⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h5⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h6⟩
  · exact ⟨_, by simp [bremnerD4Orbit], h7⟩

/-- Every square in `bremnerD4Orbit` is a primitive `7-of-9` magic square with sum `541,875`
whose two non-square cells form an `{edge, corner}` knight's-move pair. -/
theorem bremnerD4Orbit_all_primitive_sevenOfNine :
    ∀ S ∈ bremnerD4Orbit, ∃ e c : Fin 3 × Fin 3,
      IsEdgeCell e ∧ IsCornerCell c ∧ IsPrimitiveSevenOfNineWithMissingPair S 541875 e c := by
  have h0 := bremnerSevenSquares_sevenOfNine
  have h1 := rot90_preserves_sevenOfNine h0
  have h2 := rot90_preserves_sevenOfNine h1
  have h3 := rot90_preserves_sevenOfNine h2
  have h4 := reflectH_preserves_sevenOfNine h0
  have h5 : IsPrimitiveSevenOfNineWithMissingPair bremnerSevenSquares.reflectV 541875
      (2, 1) (0, 0) :=
    Square3x3.reflectV_eq_rot90_rot90_reflectH _ ▸
      rot90_preserves_sevenOfNine (rot90_preserves_sevenOfNine h4)
  have h6 := transpose_preserves_sevenOfNine h0
  have h7 := reflectH_preserves_sevenOfNine (transpose_preserves_sevenOfNine h4)
  intro S hS
  simp only [bremnerD4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 1), (2, 0), by decide, by decide, h0⟩
  · exact ⟨_, _, by decide, by decide, h1⟩
  · exact ⟨_, _, by decide, by decide, h2⟩
  · exact ⟨_, _, by decide, by decide, h3⟩
  · exact ⟨_, _, by decide, by decide, h4⟩
  · exact ⟨_, _, by decide, by decide, h5⟩
  · exact ⟨_, _, by decide, by decide, h6⟩
  · exact ⟨_, _, by decide, by decide, h7⟩

/-! ## 4. Non-Square-Center Primitive Near-Misses and Square vs Non-Square Center Contrast -/

/-- Antipodal square pairs `(C - d, C + d) = (r², s²)` (`0 < r < s`) force `C = p² + q²` and
`d = 2pq` with `0 < p < q` even when `C` itself is non-square. -/
theorem antipodal_squares_sum_two_squares {C d r s : ℤ}
    (hr : 0 < r) (hrs : r < s) (hm : C - d = r ^ 2) (hp : C + d = s ^ 2) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧
      C = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 ∧ d = 2 * (p : ℤ) * (q : ℤ) := by
  have hsum : r ^ 2 + s ^ 2 = 2 * C := by linarith
  set k : ℤ := (s - r) / 2
  have hrem : (s - r) % 2 = 0 := by
    by_contra hne
    have hodd : 2 * C = 2 * (r ^ 2 + 2 * r * k + r + 2 * k ^ 2 + 2 * k) + 1 := by
      rw [← hsum, show s = r + 2 * k + 1 by omega]; ring
    omega
  have hsr : s = r + 2 * k := by omega
  have hk' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hq' : (((r + k).toNat : ℕ) : ℤ) = r + k := Int.toNat_of_nonneg (by omega)
  refine ⟨k.toNat, (r + k).toNat, by omega, by omega, ?_, ?_⟩ <;> rw [hk', hq']
  · rw [hsr] at hsum; linarith [show (r + 2 * k) ^ 2 + r ^ 2 = 2 * (k ^ 2 + (r + k) ^ 2) by ring]
  · rw [hsr] at hp; linarith [show (r + 2 * k) ^ 2 - r ^ 2 = 4 * k * (r + k) by ring]

private theorem not_isSquareInt_of_between {n k : ℤ} (hk : 0 ≤ k)
    (hlo : k ^ 2 < n) (hhi : n < (k + 1) ^ 2) : ¬ IsSquareInt n := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt 0 r with _ | _ <;> [rcases le_or_gt r k with _ | _;
      rcases le_or_gt (-r) k with _ | _] <;> nlinarith

/-- Minimal non-square-center `6-of-9` primitive magic square (`C = 1105 = 5 · 13 · 17`, `u = 840`,
`v = 264`, sum `3315`), with 6 distinct positive squares (`1², 23², 29², 37², 41², 47²`) on `i ≠ j`. -/
def centerlessSixPerimeterSquare : Square3x3 := lucasSquare 1105 840 264

/-- Second non-square-center `6-of-9` primitive magic square (`C = 157441 = 29 · 61 · 89`,
`u = 135240`, `v = 19800`, sum `472323`), with 6 distinct positive squares on Rows 0 and 2 (`i ≠ 1`). -/
def centerlessSixRowSquare : Square3x3 := lucasSquare 157441 135240 19800

theorem centerlessSixPerimeterSquare_spec :
    IsMagicSum centerlessSixPerimeterSquare 3315 ∧
    AllDistinct centerlessSixPerimeterSquare ∧
    IsEntryPrimitive centerlessSixPerimeterSquare ∧
    (∀ x ∈ centerlessSixPerimeterSquare.toList, 0 < x) ∧
    centerlessSixPerimeterSquare.a11 = 1105 ∧
    centerlessSixPerimeterSquare.a11 < 65 ^ 2 ∧
    ¬ IsSquareInt centerlessSixPerimeterSquare.a11 ∧
    (∀ i j : Fin 3, IsPosSquare (centerlessSixPerimeterSquare.entry i j) ↔ i ≠ j) ∧
    (∀ i j : Fin 3, IsSquareInt (centerlessSixPerimeterSquare.entry i j) ↔ i ≠ j) := by
  have hn00 : ¬ IsSquareInt centerlessSixPerimeterSquare.a00 :=
    not_isSquareInt_of_between (k := 16) (by norm_num)
      (by unfold centerlessSixPerimeterSquare lucasSquare; norm_num)
      (by unfold centerlessSixPerimeterSquare lucasSquare; norm_num)
  have hn11 : ¬ IsSquareInt centerlessSixPerimeterSquare.a11 :=
    not_isSquareInt_of_between (k := 33) (by norm_num)
      (by unfold centerlessSixPerimeterSquare lucasSquare; norm_num)
      (by unfold centerlessSixPerimeterSquare lucasSquare; norm_num)
  have hn22 : ¬ IsSquareInt centerlessSixPerimeterSquare.a22 :=
    not_isSquareInt_of_between (k := 44) (by norm_num)
      (by unfold centerlessSixPerimeterSquare lucasSquare; norm_num)
      (by unfold centerlessSixPerimeterSquare lucasSquare; norm_num)
  have hps : ∀ i j : Fin 3, IsPosSquare (centerlessSixPerimeterSquare.entry i j) ↔ i ≠ j := by
    intro i j; match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact iff_of_false (fun h => hn00 h.2) (by decide +revert)
    | ⟨0, _⟩, ⟨1, _⟩ => exact iff_of_true ⟨by decide +revert, 47, by decide +revert⟩ (by decide +revert)
    | ⟨0, _⟩, ⟨2, _⟩ => exact iff_of_true ⟨by decide +revert, 29, by decide +revert⟩ (by decide +revert)
    | ⟨1, _⟩, ⟨0, _⟩ => exact iff_of_true ⟨by decide +revert, 41, by decide +revert⟩ (by decide +revert)
    | ⟨1, _⟩, ⟨1, _⟩ => exact iff_of_false (fun h => hn11 h.2) (by decide +revert)
    | ⟨1, _⟩, ⟨2, _⟩ => exact iff_of_true ⟨by decide +revert, 23, by decide +revert⟩ (by decide +revert)
    | ⟨2, _⟩, ⟨0, _⟩ => exact iff_of_true ⟨by decide +revert, 37, by decide +revert⟩ (by decide +revert)
    | ⟨2, _⟩, ⟨1, _⟩ => exact iff_of_true ⟨by decide +revert, 1, by decide +revert⟩ (by decide +revert)
    | ⟨2, _⟩, ⟨2, _⟩ => exact iff_of_false (fun h => hn22 h.2) (by decide +revert)
  refine ⟨by unfold IsMagicSum centerlessSixPerimeterSquare lucasSquare; norm_num,
    by unfold AllDistinct Square3x3.toList centerlessSixPerimeterSquare lucasSquare; decide,
    isEntryPrimitive_of_bezout (x := centerlessSixPerimeterSquare.a21)
      (y := centerlessSixPerimeterSquare.a11) (a := 1) (b := 0)
      (by simp [Square3x3.toList]) (by simp [Square3x3.toList])
      (by unfold centerlessSixPerimeterSquare lucasSquare; norm_num),
    by unfold Square3x3.toList centerlessSixPerimeterSquare lucasSquare; decide,
    rfl, by unfold centerlessSixPerimeterSquare lucasSquare; norm_num, hn11, hps, fun i j => ?_⟩
  refine ⟨fun hsq h => ?_, fun hne => ((hps i j).mpr hne).2⟩
  subst h; match i with | ⟨0, _⟩ => exact hn00 hsq | ⟨1, _⟩ => exact hn11 hsq | ⟨2, _⟩ => exact hn22 hsq

theorem centerlessSixRowSquare_spec :
    IsMagicSum centerlessSixRowSquare 472323 ∧
    AllDistinct centerlessSixRowSquare ∧
    IsEntryPrimitive centerlessSixRowSquare ∧
    (∀ x ∈ centerlessSixRowSquare.toList, 0 < x) ∧
    ¬ IsSquareInt centerlessSixRowSquare.a11 ∧
    (∀ i j : Fin 3, IsPosSquare (centerlessSixRowSquare.entry i j) ↔ i ≠ 1) := by
  have hn10 : ¬ IsSquareInt centerlessSixRowSquare.a10 :=
    not_isSquareInt_of_between (k := 522) (by norm_num)
      (by unfold centerlessSixRowSquare lucasSquare; norm_num)
      (by unfold centerlessSixRowSquare lucasSquare; norm_num)
  have hn11 : ¬ IsSquareInt centerlessSixRowSquare.a11 :=
    not_isSquareInt_of_between (k := 396) (by norm_num)
      (by unfold centerlessSixRowSquare lucasSquare; norm_num)
      (by unfold centerlessSixRowSquare lucasSquare; norm_num)
  have hn12 : ¬ IsSquareInt centerlessSixRowSquare.a12 :=
    not_isSquareInt_of_between (k := 204) (by norm_num)
      (by unfold centerlessSixRowSquare lucasSquare; norm_num)
      (by unfold centerlessSixRowSquare lucasSquare; norm_num)
  refine ⟨by unfold IsMagicSum centerlessSixRowSquare lucasSquare; norm_num,
    by unfold AllDistinct Square3x3.toList centerlessSixRowSquare lucasSquare; decide,
    isEntryPrimitive_of_bezout (x := centerlessSixRowSquare.a00)
      (y := centerlessSixRowSquare.a21) (a := 1164) (b := -10763)
      (by simp [Square3x3.toList]) (by simp [Square3x3.toList])
      (by unfold centerlessSixRowSquare lucasSquare; norm_num),
    by unfold Square3x3.toList centerlessSixRowSquare lucasSquare; decide, hn11, fun i j => ?_⟩
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact iff_of_true ⟨by decide +revert, 149, by decide +revert⟩ (by decide +revert)
  | ⟨0, _⟩, ⟨1, _⟩ => exact iff_of_true ⟨by decide +revert, 559, by decide +revert⟩ (by decide +revert)
  | ⟨0, _⟩, ⟨2, _⟩ => exact iff_of_true ⟨by decide +revert, 371, by decide +revert⟩ (by decide +revert)
  | ⟨1, _⟩, ⟨0, _⟩ => exact iff_of_false (fun h => hn10 h.2) (by decide +revert)
  | ⟨1, _⟩, ⟨1, _⟩ => exact iff_of_false (fun h => hn11 h.2) (by decide +revert)
  | ⟨1, _⟩, ⟨2, _⟩ => exact iff_of_false (fun h => hn12 h.2) (by decide +revert)
  | ⟨2, _⟩, ⟨0, _⟩ => exact iff_of_true ⟨by decide +revert, 421, by decide +revert⟩ (by decide +revert)
  | ⟨2, _⟩, ⟨1, _⟩ => exact iff_of_true ⟨by decide +revert, 49, by decide +revert⟩ (by decide +revert)
  | ⟨2, _⟩, ⟨2, _⟩ => exact iff_of_true ⟨by decide +revert, 541, by decide +revert⟩ (by decide +revert)

/-- **Master Square-Center vs Non-Square-Center Near-Miss Theorem**: Contrasts the 8-element `D₄`
orbit of primitive square-center `7-of-9` magic squares (`bremnerD4Orbit`, center `425²`, sum
`541,875`) with two distinct primitive non-square-center `6-of-9` magic squares
(`centerlessSixPerimeterSquare` at `C = 1105 < 65²`, sum `3315`, and `centerlessSixRowSquare` at
`C = 157441`, sum `472,323`). -/
theorem square_vs_nonSquare_center_near_miss_contrast :
    (bremnerD4Orbit.length = 8 ∧ bremnerD4Orbit.Nodup ∧
      ∀ S ∈ bremnerD4Orbit, IsPosSquare S.a11 ∧
        ∃ e c : Fin 3 × Fin 3, IsEdgeCell e ∧ IsCornerCell c ∧
          IsPrimitiveSevenOfNineWithMissingPair S 541875 e c) ∧
    (∃ S₁ S₂ : Square3x3, S₁ ≠ S₂ ∧
      IsMagicSum S₁ 3315 ∧ AllDistinct S₁ ∧ IsEntryPrimitive S₁ ∧
      (∀ x ∈ S₁.toList, 0 < x) ∧ ¬ IsSquareInt S₁.a11 ∧ S₁.a11 < 65 ^ 2 ∧
      (∀ i j : Fin 3, IsPosSquare (S₁.entry i j) ↔ i ≠ j) ∧
      IsMagicSum S₂ 472323 ∧ AllDistinct S₂ ∧ IsEntryPrimitive S₂ ∧
      (∀ x ∈ S₂.toList, 0 < x) ∧ ¬ IsSquareInt S₂.a11 ∧
      (∀ i j : Fin 3, IsPosSquare (S₂.entry i j) ↔ i ≠ 1)) := by
  rcases centerlessSixPerimeterSquare_spec with ⟨h1M, h1d, h1p, h1pos, _, h1lt, h1ns, h1sq, _⟩
  rcases centerlessSixRowSquare_spec with ⟨h2M, h2d, h2p, h2pos, h2ns, h2sq⟩
  refine ⟨⟨rfl, bremnerD4Orbit_length_and_nodup.2, fun S hS => ?_⟩,
    ⟨centerlessSixPerimeterSquare, centerlessSixRowSquare, by decide,
      h1M, h1d, h1p, h1pos, h1ns, h1lt, h1sq,
      h2M, h2d, h2p, h2pos, h2ns, h2sq⟩⟩
  rcases bremnerD4Orbit_all_primitive_sevenOfNine S hS with ⟨e, c, he, hc, h7⟩
  have he1 : (1, 1) ≠ e := by intro h; rw [← h] at he; revert he; decide
  have hc1 : (1, 1) ≠ c := by intro h; rw [← h] at hc; revert hc; decide
  exact ⟨(h7.2.2.2.2.2.2.1 1 1).mpr ⟨he1, hc1⟩, e, c, he, hc, h7⟩

end MagicSquared.Literature.LabrunieSevenOfNine
