import MagicSquared.Core.Basic
import MagicSquared.Core.NormalFormUniqueness
import MagicSquared.Literature.BremnerSevenSquares
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Dihedral `D₄` Orbits of Missing Cells and Pairs (8-of-9 and 7-of-9 Magic Squares)

This module formalizes the covariant dihedral `D₄` symmetry action on grid positions
`CellPos := Fin 3 × Fin 3` compatible with `Square3x3.entry` and `d4Orbit`, and proves:
1. `Fin 3 × Fin 3` decomposes into **exact 3 disjoint `D₄`-orbits** (`centerOrbit` card `1`,
   `cornerOrbit` card `4`, `edgeOrbit` card `4`), reducing every 8-of-9 magic square of squares to
   a unique canonical representative missing `(1, 1)`, `(0, 2)`, or `(2, 1)`.
2. All `C(9, 2) = 36` unordered 2-cell subsets decompose into **exact 8 pairwise-disjoint
   `D₄`-orbits** of sizes `4 + 4 + 4 + 2 + 4 + 2 + 8 + 8 = 36`, reducing every 7-of-9 magic square
   of squares to a unique canonical pattern among the 8 and identifying Bremner's `{(0, 1), (2, 0)}`
   as the size-8 knight's-move orbit (`pairDistSq p q = 5`).
-/

namespace MagicSquared.Geometry.MissingCornerAndEdgeOrbits

open MagicSquared.Literature.BremnerSevenSquares

/-! ### 1. Covariant `D₄` Action on Cell Positions `Fin 3 × Fin 3` -/

/-- A cell position `(i, j)` in the `3×3` grid. -/
abbrev CellPos : Type := Fin 3 × Fin 3

/-- Coordinate reversal `k ↦ 2 - k` on `Fin 3`. -/
def revFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0

/-- 90° clockwise cell rotation `(i, j) ↦ (j, 2 - i)`. -/
def rot90Pos (p : CellPos) : CellPos := (p.2, revFin3 p.1)
/-- 180° cell rotation `(i, j) ↦ (2 - i, 2 - j)`. -/
def rot180Pos (p : CellPos) : CellPos := (revFin3 p.1, revFin3 p.2)
/-- 270° clockwise cell rotation `(i, j) ↦ (2 - j, i)`. -/
def rot270Pos (p : CellPos) : CellPos := (revFin3 p.2, p.1)
/-- Horizontal cell reflection `(i, j) ↦ (i, 2 - j)`. -/
def reflectHPos (p : CellPos) : CellPos := (p.1, revFin3 p.2)
/-- Vertical cell reflection `(i, j) ↦ (2 - i, j)`. -/
def reflectVPos (p : CellPos) : CellPos := (revFin3 p.1, p.2)
/-- Main-diagonal cell transpose `(i, j) ↦ (j, i)`. -/
def transposePos (p : CellPos) : CellPos := (p.2, p.1)
/-- Anti-diagonal cell reflection `(i, j) ↦ (2 - j, 2 - i)`. -/
def reflectAntiDiagPos (p : CellPos) : CellPos := (revFin3 p.2, revFin3 p.1)

/-- The 8 elements of the dihedral group `D₄` matching the order of `d4Orbit`. -/
inductive D4Sym : Type
  | id | rot90 | rot180 | rot270 | reflectH | reflectV | transpose | reflectAntiDiag
  deriving DecidableEq, Repr

/-- `Finset` of all 8 dihedral symmetries. -/
def allD4 : Finset D4Sym :=
  {.id, .rot90, .rot180, .rot270, .reflectH, .reflectV, .transpose, .reflectAntiDiag}

theorem mem_allD4 (g : D4Sym) : g ∈ allD4 := by cases g <;> decide
theorem allD4_card : allD4.card = 8 := by decide

/-- Action of `D₄` on cell positions `Fin 3 × Fin 3`. -/
def D4Sym.actPos : D4Sym → CellPos → CellPos
  | .id => fun p => p | .rot90 => rot90Pos | .rot180 => rot180Pos | .rot270 => rot270Pos
  | .reflectH => reflectHPos | .reflectV => reflectVPos
  | .transpose => transposePos | .reflectAntiDiag => reflectAntiDiagPos

/-- Group inverse in `D₄`. -/
def D4Sym.inv : D4Sym → D4Sym
  | .id => .id | .rot90 => .rot270 | .rot180 => .rot180 | .rot270 => .rot90
  | .reflectH => .reflectH | .reflectV => .reflectV
  | .transpose => .transpose | .reflectAntiDiag => .reflectAntiDiag

/-- Action of `D₄` on `Square3x3` matching `d4Orbit`. -/
def D4Sym.actSquare : D4Sym → Square3x3 → Square3x3
  | .id => fun S => S | .rot90 => Square3x3.rot90
  | .rot180 => fun S => S.rot90.rot90 | .rot270 => fun S => S.rot90.rot90.rot90
  | .reflectH => Square3x3.reflectH | .reflectV => Square3x3.reflectV
  | .transpose => Square3x3.transpose | .reflectAntiDiag => fun S => S.rot90.rot90.transpose

theorem actPos_inv_cancel (g : D4Sym) (p : CellPos) : g.inv.actPos (g.actPos p) = p := by
  cases g <;> revert p <;> decide

theorem inv_actPos_cancel (g : D4Sym) (p : CellPos) : g.actPos (g.inv.actPos p) = p := by
  cases g <;> revert p <;> decide

theorem actPos_injective (g : D4Sym) : Function.Injective g.actPos := fun p q h => by
  simpa [actPos_inv_cancel] using congrArg g.inv.actPos h

theorem exists_comp_actPos (g₁ g₂ : D4Sym) :
    ∃ g₃ : D4Sym, ∀ p : CellPos, g₁.actPos (g₂.actPos p) = g₃.actPos p := by
  have h : ∃ g₃ ∈ allD4, ∀ p : CellPos, g₁.actPos (g₂.actPos p) = g₃.actPos p := by
    cases g₁ <;> cases g₂ <;> decide
  rcases h with ⟨g₃, _, hg₃⟩; exact ⟨g₃, hg₃⟩

/-- `T` belongs to `d4Orbit S` iff `T = g.actSquare S` for some `g : D4Sym`. -/
theorem mem_d4Orbit_iff_exists_d4Sym (S T : Square3x3) :
    T ∈ d4Orbit S ↔ ∃ g : D4Sym, T = g.actSquare S := by
  simp only [d4Orbit, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => by subst hg; cases g <;> simp [D4Sym.actSquare]⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨.id, rfl⟩, ⟨.rot90, rfl⟩, ⟨.rot180, rfl⟩, ⟨.rot270, rfl⟩,
          ⟨.reflectH, rfl⟩, ⟨.reflectV, rfl⟩, ⟨.transpose, rfl⟩, ⟨.reflectAntiDiag, rfl⟩]

private theorem by_cellPos (P : CellPos → Prop)
    (h00 : P (0,0)) (h01 : P (0,1)) (h02 : P (0,2))
    (h10 : P (1,0)) (h11 : P (1,1)) (h12 : P (1,2))
    (h20 : P (2,0)) (h21 : P (2,1)) (h22 : P (2,2)) (p : CellPos) : P p := by
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  match i, hi, j, hj with
  | 0, _, 0, _ => exact h00 | 0, _, 1, _ => exact h01 | 0, _, 2, _ => exact h02
  | 1, _, 0, _ => exact h10 | 1, _, 1, _ => exact h11 | 1, _, 2, _ => exact h12
  | 2, _, 0, _ => exact h20 | 2, _, 1, _ => exact h21 | 2, _, 2, _ => exact h22

theorem rot90_entry_rot90Pos (S : Square3x3) (p : CellPos) :
    (S.rot90).entry (rot90Pos p).1 (rot90Pos p).2 = S.entry p.1 p.2 :=
  by_cellPos (fun q => (S.rot90).entry (rot90Pos q).1 (rot90Pos q).2 = S.entry q.1 q.2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl p

theorem reflectH_entry_reflectHPos (S : Square3x3) (p : CellPos) :
    (S.reflectH).entry (reflectHPos p).1 (reflectHPos p).2 = S.entry p.1 p.2 :=
  by_cellPos (fun q => (S.reflectH).entry (reflectHPos q).1 (reflectHPos q).2 = S.entry q.1 q.2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl p

theorem reflectV_entry_reflectVPos (S : Square3x3) (p : CellPos) :
    (S.reflectV).entry (reflectVPos p).1 (reflectVPos p).2 = S.entry p.1 p.2 :=
  by_cellPos (fun q => (S.reflectV).entry (reflectVPos q).1 (reflectVPos q).2 = S.entry q.1 q.2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl p

theorem transpose_entry_transposePos (S : Square3x3) (p : CellPos) :
    (S.transpose).entry (transposePos p).1 (transposePos p).2 = S.entry p.1 p.2 :=
  by_cellPos (fun q => (S.transpose).entry (transposePos q).1 (transposePos q).2 = S.entry q.1 q.2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl p

/-- Covariant `entry` compatibility: cell `p` of `S` moves to `g.actPos p` of `g.actSquare S`. -/
theorem actSquare_entry_actPos (g : D4Sym) (S : Square3x3) (p : CellPos) :
    (g.actSquare S).entry (g.actPos p).1 (g.actPos p).2 = S.entry p.1 p.2 := by
  cases g with
  | id => rfl | rot90 => exact rot90_entry_rot90Pos S p
  | rot180 =>
    have h : rot180Pos p = rot90Pos (rot90Pos p) := by revert p; decide
    rw [D4Sym.actSquare, D4Sym.actPos, h, rot90_entry_rot90Pos, rot90_entry_rot90Pos]
  | rot270 =>
    have h : rot270Pos p = rot90Pos (rot90Pos (rot90Pos p)) := by revert p; decide
    rw [D4Sym.actSquare, D4Sym.actPos, h, rot90_entry_rot90Pos, rot90_entry_rot90Pos, rot90_entry_rot90Pos]
  | reflectH => exact reflectH_entry_reflectHPos S p
  | reflectV => exact reflectV_entry_reflectVPos S p
  | transpose => exact transpose_entry_transposePos S p
  | reflectAntiDiag =>
    have h : reflectAntiDiagPos p = transposePos (rot90Pos (rot90Pos p)) := by revert p; decide
    rw [D4Sym.actSquare, D4Sym.actPos, h, transpose_entry_transposePos, rot90_entry_rot90Pos, rot90_entry_rot90Pos]

/-- Pullback `entry` formula: entry `p` of `g.actSquare S` is entry `g.inv.actPos p` of `S`. -/
theorem actSquare_entry (g : D4Sym) (S : Square3x3) (p : CellPos) :
    (g.actSquare S).entry p.1 p.2 = S.entry (g.inv.actPos p).1 (g.inv.actPos p).2 := by
  simpa [inv_actPos_cancel] using actSquare_entry_actPos g S (g.inv.actPos p)

/-! ### 2. Exact 3-Orbit Decomposition of `Fin 3 × Fin 3` and 8-of-9 Reduction -/

/-- Squared Euclidean distance of `p` from center `(1, 1)` (`0` center, `1` edge, `2` corner). -/
def centerDistSq (p : CellPos) : ℕ :=
  ((p.1.1 : ℤ) - 1).natAbs ^ 2 + ((p.2.1 : ℤ) - 1).natAbs ^ 2

theorem centerDistSq_actPos (g : D4Sym) (p : CellPos) :
    centerDistSq (g.actPos p) = centerDistSq p := by cases g <;> revert p <;> decide

/-- `D₄` orbit of a single grid position `p : Fin 3 × Fin 3`. -/
def d4PosOrbit (p : CellPos) : Finset CellPos := allD4.image (fun g => g.actPos p)

theorem self_mem_d4PosOrbit (p : CellPos) : p ∈ d4PosOrbit p :=
  Finset.mem_image.mpr ⟨.id, mem_allD4 .id, rfl⟩

theorem d4PosOrbit_eq_of_mem {p q : CellPos} (hq : q ∈ d4PosOrbit p) :
    d4PosOrbit q = d4PosOrbit p := by
  rcases Finset.mem_image.mp hq with ⟨g₀, _, rfl⟩
  ext r; simp only [d4PosOrbit, Finset.mem_image]
  refine ⟨fun ⟨g₁, _, hr⟩ => ?_, fun ⟨g₁, _, hr⟩ => ?_⟩ <;> subst hr
  · rcases exists_comp_actPos g₁ g₀ with ⟨g₂, hg₂⟩; exact ⟨g₂, mem_allD4 g₂, (hg₂ p).symm⟩
  · rcases exists_comp_actPos g₁ g₀.inv with ⟨g₂, hg₂⟩
    exact ⟨g₂, mem_allD4 g₂, by rw [← hg₂ (g₀.actPos p), actPos_inv_cancel]⟩

/-- The 3 `D₄`-orbits on `Fin 3 × Fin 3`: center (size 1), corners (size 4), and edges (size 4). -/
def centerOrbit : Finset CellPos := {(1, 1)}
def cornerOrbit : Finset CellPos := {(0, 0), (0, 2), (2, 2), (2, 0)}
def edgeOrbit : Finset CellPos := {(0, 1), (1, 2), (2, 1), (1, 0)}
def allThreeCellOrbits : List (Finset CellPos) := [centerOrbit, cornerOrbit, edgeOrbit]

theorem d4PosOrbit_canonical_eq :
    d4PosOrbit (1, 1) = centerOrbit ∧ d4PosOrbit (0, 2) = cornerOrbit ∧
    d4PosOrbit (2, 1) = edgeOrbit :=
  ⟨by ext p; revert p; decide, by ext p; revert p; decide, by ext p; revert p; decide⟩

theorem three_cell_orbit_cards :
    centerOrbit.card = 1 ∧ cornerOrbit.card = 4 ∧ edgeOrbit.card = 4 :=
  ⟨by decide, by decide, by decide⟩

theorem three_cell_orbits_pairwise_disjoint : allThreeCellOrbits.Pairwise Disjoint := by
  simp only [allThreeCellOrbits, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, imp_true_iff, List.Pairwise.nil, and_true]
  exact ⟨⟨Finset.disjoint_left.mpr (by decide), Finset.disjoint_left.mpr (by decide)⟩,
    Finset.disjoint_left.mpr (by decide)⟩

theorem allThreeCellOrbits_nodup : allThreeCellOrbits.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {A B} hA _ hdisj heq => ?_) three_cell_orbits_pairwise_disjoint
  subst heq; simp only [allThreeCellOrbits, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact Finset.disjoint_left.mp hdisj (by decide : ((1,1) : CellPos) ∈ centerOrbit) (by decide)
  · exact Finset.disjoint_left.mp hdisj (by decide : ((0,2) : CellPos) ∈ cornerOrbit) (by decide)
  · exact Finset.disjoint_left.mp hdisj (by decide : ((2,1) : CellPos) ∈ edgeOrbit) (by decide)

/-- `Fin 3 × Fin 3` partitions into `centerOrbit ∪ cornerOrbit ∪ edgeOrbit`. -/
theorem three_cell_orbits_partition :
    centerOrbit ∪ cornerOrbit ∪ edgeOrbit = (Finset.univ : Finset CellPos) := by
  ext p; revert p; decide

/-- Every cell position's `D₄`-orbit equals `centerOrbit`, `cornerOrbit`, or `edgeOrbit`. -/
theorem d4PosOrbit_trichotomy (p : CellPos) :
    d4PosOrbit p = centerOrbit ∨ d4PosOrbit p = cornerOrbit ∨ d4PosOrbit p = edgeOrbit := by
  have hp : p ∈ centerOrbit ∨ p ∈ cornerOrbit ∨ p ∈ edgeOrbit := by revert p; decide
  rcases d4PosOrbit_canonical_eq with ⟨hc, hco, hed⟩
  rcases hp with hp | hp | hp
  · exact Or.inl ((d4PosOrbit_eq_of_mem (Eq.mp (congrArg (p ∈ ·) hc.symm) hp)).trans hc)
  · exact Or.inr (Or.inl ((d4PosOrbit_eq_of_mem (Eq.mp (congrArg (p ∈ ·) hco.symm) hp)).trans hco))
  · exact Or.inr (Or.inr ((d4PosOrbit_eq_of_mem (Eq.mp (congrArg (p ∈ ·) hed.symm) hp)).trans hed))

theorem exists_d4Sym_canonical_pos (p : CellPos) :
    ∃ g : D4Sym, g.actPos p = (1, 1) ∨ g.actPos p = (0, 2) ∨ g.actPos p = (2, 1) := by
  have h : ∃ g ∈ allD4, g.actPos p = (1, 1) ∨ g.actPos p = (0, 2) ∨ g.actPos p = (2, 1) := by
    revert p; decide
  rcases h with ⟨g, _, hg⟩; exact ⟨g, hg⟩

/-- `S` is a `3×3` magic square of 9 distinct integers whose positive-square cells are `CellPos \ s`. -/
def IsMagicMissingSquaresAt (S : Square3x3) (s : Finset CellPos) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧
  ∀ q : CellPos, IsPosSquare (S.entry q.1 q.2) ↔ q ∉ s

/-- `S` is an 8-of-9 magic square of squares with unique non-square position `p`. -/
def IsEightOfNineMissingAt (S : Square3x3) (p : CellPos) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧
  (∀ q : CellPos, q ≠ p → IsPosSquare (S.entry q.1 q.2)) ∧ ¬ IsPosSquare (S.entry p.1 p.2)

theorem isEightOfNineMissingAt_iff (S : Square3x3) (p : CellPos) :
    IsEightOfNineMissingAt S p ↔ IsMagicMissingSquaresAt S {p} := by
  unfold IsEightOfNineMissingAt IsMagicMissingSquaresAt; simp only [Finset.mem_singleton]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨h1, h2⟩ q => ⟨fun hsq hqp => by subst hqp; exact h2 hsq, h1 q⟩,
     fun h => ⟨fun q hqp => (h q).mpr hqp, fun hsq => (h p).mp hsq rfl⟩⟩

theorem actSquare_isMagicMissingSquaresAt (g : D4Sym) {S : Square3x3} {s : Finset CellPos}
    (hS : IsMagicMissingSquaresAt S s) :
    IsMagicMissingSquaresAt (g.actSquare S) (s.image g.actPos) := by
  have hmem : g.actSquare S ∈ d4Orbit S := (mem_d4Orbit_iff_exists_d4Sym S _).mpr ⟨g, rfl⟩
  rcases hS with ⟨⟨M, hM⟩, hdist, hsq⟩
  refine ⟨⟨M, MagicSquared.Core.NormalFormUniqueness.d4Orbit_preserves_magicSum hM hmem⟩,
    MagicSquared.Core.NormalFormUniqueness.d4Orbit_preserves_allDistinct hdist hmem, fun q => ?_⟩
  rw [actSquare_entry, hsq]; simp only [Finset.mem_image]
  exact ⟨fun hnot => by rintro ⟨r, hr, rfl⟩; exact hnot (by rwa [actPos_inv_cancel]),
         fun hnot hr => hnot ⟨g.inv.actPos q, hr, inv_actPos_cancel g q⟩⟩

/-- **8-of-9 `D₄` Orbit Reduction**: every 8-of-9 magic square of squares is `D₄`-equivalent to
missing center `(1, 1)`, missing corner `(0, 2)`, or missing edge `(2, 1)`. -/
theorem eight_of_nine_d4_orbit_reduction {S : Square3x3} {p : CellPos}
    (hS : IsEightOfNineMissingAt S p) :
    ∃ T ∈ d4Orbit S, T.a11 = S.a11 ∧
      (IsEightOfNineMissingAt T (1, 1) ∨ IsEightOfNineMissingAt T (0, 2) ∨
       IsEightOfNineMissingAt T (2, 1)) := by
  rcases exists_d4Sym_canonical_pos p with ⟨g, hg⟩
  have hmem : g.actSquare S ∈ d4Orbit S := (mem_d4Orbit_iff_exists_d4Sym S _).mpr ⟨g, rfl⟩
  have himg := actSquare_isMagicMissingSquaresAt g ((isEightOfNineMissingAt_iff S p).mp hS)
  rw [Finset.image_singleton] at himg
  refine ⟨g.actSquare S, hmem, d4Orbit_a11_eq hmem, ?_⟩
  rcases hg with h1 | h2 | h3
  · rw [h1, ← isEightOfNineMissingAt_iff] at himg; exact Or.inl himg
  · rw [h2, ← isEightOfNineMissingAt_iff] at himg; exact Or.inr (Or.inl himg)
  · rw [h3, ← isEightOfNineMissingAt_iff] at himg; exact Or.inr (Or.inr himg)

/-- Uniqueness of the canonical missing-cell representative among `(1, 1)`, `(0, 2)`, `(2, 1)`. -/
theorem eight_of_nine_canonical_unique {S T₁ T₂ : Square3x3} {r₁ r₂ : CellPos}
    (hT₁ : T₁ ∈ d4Orbit S) (hT₂ : T₂ ∈ d4Orbit S)
    (hr₁ : r₁ = (1, 1) ∨ r₁ = (0, 2) ∨ r₁ = (2, 1))
    (hr₂ : r₂ = (1, 1) ∨ r₂ = (0, 2) ∨ r₂ = (2, 1))
    (h₁ : IsEightOfNineMissingAt T₁ r₁) (h₂ : IsEightOfNineMissingAt T₂ r₂) : r₁ = r₂ := by
  have hrel := (MagicSquared.Core.NormalFormUniqueness.mem_d4Orbit_iff_of_mem hT₁ T₂).mpr hT₂
  rcases (mem_d4Orbit_iff_exists_d4Sym T₁ T₂).mp hrel with ⟨g, rfl⟩
  have htr := actSquare_isMagicMissingSquaresAt g ((isEightOfNineMissingAt_iff T₁ r₁).mp h₁)
  rw [Finset.image_singleton] at htr
  have h₂' := (isEightOfNineMissingAt_iff (g.actSquare T₁) r₂).mp h₂
  have heq : g.actPos r₁ = r₂ := by
    by_contra hne
    exact (htr.2.2 _).mp ((h₂'.2.2 _).mpr (Finset.not_mem_singleton.mpr hne))
      (Finset.mem_singleton_self _)
  have hrad : centerDistSq r₁ = centerDistSq r₂ := by rw [← heq, centerDistSq_actPos]
  rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl <;>
    first | rfl | (revert hrad; decide)

/-! ### 3. Exact 8-Orbit Decomposition of the 36 Two-Cell Subsets & Bremner's Orbit -/

/-- All `C(9, 2) = 36` unordered 2-cell subsets of `Fin 3 × Fin 3`. -/
def allTwoCellSubsets : Finset (Finset CellPos) := (Finset.univ : Finset CellPos).powersetCard 2

theorem card_allTwoCellSubsets : allTwoCellSubsets.card = 36 := by
  rw [allTwoCellSubsets, Finset.card_powersetCard]; decide

/-- Induced `D₄` orbit of a cell subset `s : Finset CellPos`. -/
def d4PairOrbit (s : Finset CellPos) : Finset (Finset CellPos) :=
  allD4.image (fun g => s.image g.actPos)

theorem self_mem_d4PairOrbit (s : Finset CellPos) : s ∈ d4PairOrbit s :=
  Finset.mem_image.mpr ⟨.id, mem_allD4 .id, by simp [D4Sym.actPos]⟩

theorem d4PairOrbit_eq_of_mem {s t : Finset CellPos} (ht : t ∈ d4PairOrbit s) :
    d4PairOrbit t = d4PairOrbit s := by
  rcases Finset.mem_image.mp ht with ⟨g₀, _, rfl⟩
  ext u; simp only [d4PairOrbit, Finset.mem_image]
  refine ⟨fun ⟨g₁, _, hu⟩ => ?_, fun ⟨g₁, _, hu⟩ => ?_⟩ <;> subst hu
  · rcases exists_comp_actPos g₁ g₀ with ⟨g₂, hg₂⟩
    exact ⟨g₂, mem_allD4 g₂, by rw [Finset.image_image]; ext x; simp [Function.comp, hg₂]⟩
  · rcases exists_comp_actPos g₁ g₀.inv with ⟨g₂, hg₂⟩
    exact ⟨g₂, mem_allD4 g₂, by
      rw [Finset.image_image]; ext x; simp [Function.comp, ← hg₂, actPos_inv_cancel]⟩

theorem d4PairOrbit_subset_allTwoCellSubsets {s : Finset CellPos} (hs : s ∈ allTwoCellSubsets) :
    d4PairOrbit s ⊆ allTwoCellSubsets := by
  rw [allTwoCellSubsets, Finset.mem_powersetCard] at hs
  intro t ht; rcases Finset.mem_image.mp ht with ⟨g, _, rfl⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    by rw [Finset.card_image_of_injective s (actPos_injective g), hs.2]⟩

/-- Canonical 2-cell representatives for the 8 `D₄`-orbits. -/
def repCenterCorner : Finset CellPos := {(1, 1), (0, 2)}
def repCenterEdge : Finset CellPos := {(1, 1), (2, 1)}
def repAdjCorners : Finset CellPos := {(0, 0), (0, 2)}
def repOppCorners : Finset CellPos := {(0, 0), (2, 2)}
def repAdjEdges : Finset CellPos := {(0, 1), (1, 2)}
def repOppEdges : Finset CellPos := {(1, 0), (1, 2)}
def repAdjCornerEdge : Finset CellPos := {(0, 0), (0, 1)}
def repKnightCornerEdge : Finset CellPos := {(0, 1), (2, 0)}

/-- The 8 explicit `D₄`-orbits of 2-cell non-square subsets (`4+4+4+2+4+2+8+8 = 36`). -/
def orbitCenterCorner : Finset (Finset CellPos) := d4PairOrbit repCenterCorner
def orbitCenterEdge : Finset (Finset CellPos) := d4PairOrbit repCenterEdge
def orbitAdjCorners : Finset (Finset CellPos) := d4PairOrbit repAdjCorners
def orbitOppCorners : Finset (Finset CellPos) := d4PairOrbit repOppCorners
def orbitAdjEdges : Finset (Finset CellPos) := d4PairOrbit repAdjEdges
def orbitOppEdges : Finset (Finset CellPos) := d4PairOrbit repOppEdges
def orbitAdjCornerEdge : Finset (Finset CellPos) := d4PairOrbit repAdjCornerEdge
def orbitKnightCornerEdge : Finset (Finset CellPos) := d4PairOrbit repKnightCornerEdge

def canonicalTwoCellReps : List (Finset CellPos) :=
  [repCenterCorner, repCenterEdge, repAdjCorners, repOppCorners,
   repAdjEdges, repOppEdges, repAdjCornerEdge, repKnightCornerEdge]

def allEightPairOrbits : List (Finset (Finset CellPos)) :=
  [orbitCenterCorner, orbitCenterEdge, orbitAdjCorners, orbitOppCorners,
   orbitAdjEdges, orbitOppEdges, orbitAdjCornerEdge, orbitKnightCornerEdge]

/-- Squared Euclidean distance between cell positions `p` and `q`. -/
def pairDistSq (p q : CellPos) : ℕ :=
  ((p.1.1 : ℤ) - (q.1.1 : ℤ)).natAbs ^ 2 + ((p.2.1 : ℤ) - (q.2.1 : ℤ)).natAbs ^ 2

/-- Complete symmetric `D₄`-invariant signature `(r₁ + r₂, r₁ * r₂, d²)` of a 2-cell pair. -/
def pairSig (p q : CellPos) : ℕ × ℕ × ℕ :=
  (centerDistSq p + centerDistSq q, centerDistSq p * centerDistSq q, pairDistSq p q)

private theorem pairSig_comm (p q : CellPos) : pairSig p q = pairSig q p := by revert p q; decide
private theorem pairSig_actPos (g : D4Sym) (p q : CellPos) :
    pairSig (g.actPos p) (g.actPos q) = pairSig p q := by cases g <;> revert p q <;> decide

private theorem pairSig_eq_of_pair_eq {p₁ q₁ p₂ q₂ : CellPos} (hne : p₁ ≠ q₁)
    (heq : ({p₁, q₁} : Finset CellPos) = {p₂, q₂}) : pairSig p₁ q₁ = pairSig p₂ q₂ := by
  have hp₁ : p₁ ∈ ({p₂, q₂} : Finset CellPos) := by rw [← heq]; exact Finset.mem_insert_self _ _
  have hq₁ : q₁ ∈ ({p₂, q₂} : Finset CellPos) := by
    rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hq₁
  rcases hp₁ with rfl | rfl <;> rcases hq₁ with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact pairSig_comm p₁ q₁
  · exact absurd rfl hne

private theorem disjoint_d4PairOrbit_of_sig_ne (p₁ q₁ p₂ q₂ : CellPos)
    (hne₁ : p₁ ≠ q₁) (hsig : pairSig p₁ q₁ ≠ pairSig p₂ q₂) :
    Disjoint (d4PairOrbit {p₁, q₁}) (d4PairOrbit {p₂, q₂}) := by
  rw [Finset.disjoint_left]; intro s hs₁ hs₂
  rcases Finset.mem_image.mp hs₁ with ⟨g₁, _, rfl⟩
  rcases Finset.mem_image.mp hs₂ with ⟨g₂, _, heq⟩
  rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton] at heq
  have h := pairSig_eq_of_pair_eq (fun h => hne₁ (actPos_injective g₁ h)) heq.symm
  rw [pairSig_actPos, pairSig_actPos] at h; exact hsig h

/-- All 8 two-cell `D₄`-orbits are pairwise disjoint. -/
theorem eight_pair_orbits_pairwise_disjoint : allEightPairOrbits.Pairwise Disjoint := by
  have d := disjoint_d4PairOrbit_of_sig_ne
  simp only [allEightPairOrbits, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, imp_true_iff, List.Pairwise.nil, and_true]
  exact ⟨⟨d (1,1) (0,2) (1,1) (2,1) (by decide) (by decide),
          d (1,1) (0,2) (0,0) (0,2) (by decide) (by decide),
          d (1,1) (0,2) (0,0) (2,2) (by decide) (by decide),
          d (1,1) (0,2) (0,1) (1,2) (by decide) (by decide),
          d (1,1) (0,2) (1,0) (1,2) (by decide) (by decide),
          d (1,1) (0,2) (0,0) (0,1) (by decide) (by decide),
          d (1,1) (0,2) (0,1) (2,0) (by decide) (by decide)⟩,
         ⟨d (1,1) (2,1) (0,0) (0,2) (by decide) (by decide),
          d (1,1) (2,1) (0,0) (2,2) (by decide) (by decide),
          d (1,1) (2,1) (0,1) (1,2) (by decide) (by decide),
          d (1,1) (2,1) (1,0) (1,2) (by decide) (by decide),
          d (1,1) (2,1) (0,0) (0,1) (by decide) (by decide),
          d (1,1) (2,1) (0,1) (2,0) (by decide) (by decide)⟩,
         ⟨d (0,0) (0,2) (0,0) (2,2) (by decide) (by decide),
          d (0,0) (0,2) (0,1) (1,2) (by decide) (by decide),
          d (0,0) (0,2) (1,0) (1,2) (by decide) (by decide),
          d (0,0) (0,2) (0,0) (0,1) (by decide) (by decide),
          d (0,0) (0,2) (0,1) (2,0) (by decide) (by decide)⟩,
         ⟨d (0,0) (2,2) (0,1) (1,2) (by decide) (by decide),
          d (0,0) (2,2) (1,0) (1,2) (by decide) (by decide),
          d (0,0) (2,2) (0,0) (0,1) (by decide) (by decide),
          d (0,0) (2,2) (0,1) (2,0) (by decide) (by decide)⟩,
         ⟨d (0,1) (1,2) (1,0) (1,2) (by decide) (by decide),
          d (0,1) (1,2) (0,0) (0,1) (by decide) (by decide),
          d (0,1) (1,2) (0,1) (2,0) (by decide) (by decide)⟩,
         ⟨d (1,0) (1,2) (0,0) (0,1) (by decide) (by decide),
          d (1,0) (1,2) (0,1) (2,0) (by decide) (by decide)⟩,
         d (0,0) (0,1) (0,1) (2,0) (by decide) (by decide)⟩

private def matchPair (a b r₁ r₂ : CellPos) : Prop := (a = r₁ ∧ b = r₂) ∨ (a = r₂ ∧ b = r₁)
private instance (a b r₁ r₂ : CellPos) : Decidable (matchPair a b r₁ r₂) := by
  unfold matchPair; infer_instance

private theorem exists_d4Sym_canonical_pair (p q : CellPos) (hne : p ≠ q) :
    ∃ g ∈ allD4,
      matchPair (g.actPos p) (g.actPos q) (1, 1) (0, 2) ∨
      matchPair (g.actPos p) (g.actPos q) (1, 1) (2, 1) ∨
      matchPair (g.actPos p) (g.actPos q) (0, 0) (0, 2) ∨
      matchPair (g.actPos p) (g.actPos q) (0, 0) (2, 2) ∨
      matchPair (g.actPos p) (g.actPos q) (0, 1) (1, 2) ∨
      matchPair (g.actPos p) (g.actPos q) (1, 0) (1, 2) ∨
      matchPair (g.actPos p) (g.actPos q) (0, 0) (0, 1) ∨
      matchPair (g.actPos p) (g.actPos q) (0, 1) (2, 0) := by revert p q hne; decide

private theorem mem_d4PairOrbit_of_match {p q r₁ r₂ : CellPos} {g : D4Sym}
    (h : matchPair (g.actPos p) (g.actPos q) r₁ r₂) :
    ({p, q} : Finset CellPos) ∈ d4PairOrbit {r₁, r₂} := by
  refine Finset.mem_image.mpr ⟨g.inv, mem_allD4 g.inv, ?_⟩
  rw [Finset.image_insert, Finset.image_singleton]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, actPos_inv_cancel, actPos_inv_cancel]
  · rw [← h1, ← h2, actPos_inv_cancel, actPos_inv_cancel, Finset.pair_comm]

private theorem pair_sub {p q : CellPos} (hne : p ≠ q) :
    d4PairOrbit {p, q} ⊆ allTwoCellSubsets :=
  d4PairOrbit_subset_allTwoCellSubsets
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩)

/-- **Exact 8-Orbit Partition of All 36 Two-Cell Subsets**. -/
theorem eight_pair_orbits_partition_36 :
    orbitCenterCorner ∪ orbitCenterEdge ∪ orbitAdjCorners ∪ orbitOppCorners ∪
    orbitAdjEdges ∪ orbitOppEdges ∪ orbitAdjCornerEdge ∪ orbitKnightCornerEdge =
      allTwoCellSubsets := by
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (pair_sub (by decide)) (pair_sub (by decide))) (pair_sub (by decide)))
        (pair_sub (by decide))) (pair_sub (by decide))) (pair_sub (by decide)))
        (pair_sub (by decide))) (pair_sub (by decide))
  · intro s hs; rw [allTwoCellSubsets, Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨p, q, hne, rfl⟩
    rcases exists_d4Sym_canonical_pair p q hne with ⟨g, _, hg⟩
    simp only [Finset.mem_union]
    rcases hg with h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_d4PairOrbit_of_match h)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_d4PairOrbit_of_match h)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_d4PairOrbit_of_match h))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_d4PairOrbit_of_match h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_d4PairOrbit_of_match h))))
    · exact Or.inl (Or.inl (Or.inr (mem_d4PairOrbit_of_match h)))
    · exact Or.inl (Or.inr (mem_d4PairOrbit_of_match h))
    · exact Or.inr (mem_d4PairOrbit_of_match h)

private def rot4D4 : Finset D4Sym := {.id, .rot90, .rot180, .rot270}
private def rot2D4 : Finset D4Sym := {.id, .rot90}

private theorem card_pairOrbit_le_sub (sub : Finset D4Sym) {k : ℕ} (hk : sub.card ≤ k) {r₁ r₂ : CellPos}
    (h : ∀ g : D4Sym, ∃ m ∈ sub, matchPair (g.actPos r₁) (g.actPos r₂) (m.actPos r₁) (m.actPos r₂)) :
    (d4PairOrbit {r₁, r₂}).card ≤ k := by
  have hsub : d4PairOrbit {r₁, r₂} ⊆ sub.image (fun m => ({r₁, r₂} : Finset CellPos).image m.actPos) := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨g, _, rfl⟩
    rcases h g with ⟨m, hm, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;> refine Finset.mem_image.mpr ⟨m, hm, ?_⟩ <;>
      rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton, e1, e2]
    exact Finset.pair_comm _ _
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hk)

/-- **Exact Cardinalities `4 + 4 + 4 + 2 + 4 + 2 + 8 + 8 = 36`** of all 8 two-cell `D₄`-orbits. -/
theorem eight_pair_orbit_cards :
    orbitCenterCorner.card = 4 ∧ orbitCenterEdge.card = 4 ∧ orbitAdjCorners.card = 4 ∧
    orbitOppCorners.card = 2 ∧ orbitAdjEdges.card = 4 ∧ orbitOppEdges.card = 2 ∧
    orbitAdjCornerEdge.card = 8 ∧ orbitKnightCornerEdge.card = 8 := by
  have hc1 : orbitCenterCorner.card ≤ 4 := card_pairOrbit_le_sub rot4D4 (by decide) (fun g => by cases g <;> decide)
  have hc2 : orbitCenterEdge.card ≤ 4 := card_pairOrbit_le_sub rot4D4 (by decide) (fun g => by cases g <;> decide)
  have hc3 : orbitAdjCorners.card ≤ 4 := card_pairOrbit_le_sub rot4D4 (by decide) (fun g => by cases g <;> decide)
  have hc4 : orbitOppCorners.card ≤ 2 := card_pairOrbit_le_sub rot2D4 (by decide) (fun g => by cases g <;> decide)
  have hc5 : orbitAdjEdges.card ≤ 4 := card_pairOrbit_le_sub rot4D4 (by decide) (fun g => by cases g <;> decide)
  have hc6 : orbitOppEdges.card ≤ 2 := card_pairOrbit_le_sub rot2D4 (by decide) (fun g => by cases g <;> decide)
  have hc7 : orbitAdjCornerEdge.card ≤ 8 := le_trans Finset.card_image_le (le_of_eq allD4_card)
  have hc8 : orbitKnightCornerEdge.card ≤ 8 := le_trans Finset.card_image_le (le_of_eq allD4_card)
  have u1 := Finset.card_union_le (orbitCenterCorner ∪ orbitCenterEdge ∪ orbitAdjCorners ∪
    orbitOppCorners ∪ orbitAdjEdges ∪ orbitOppEdges ∪ orbitAdjCornerEdge) orbitKnightCornerEdge
  have u2 := Finset.card_union_le (orbitCenterCorner ∪ orbitCenterEdge ∪ orbitAdjCorners ∪
    orbitOppCorners ∪ orbitAdjEdges ∪ orbitOppEdges) orbitAdjCornerEdge
  have u3 := Finset.card_union_le (orbitCenterCorner ∪ orbitCenterEdge ∪ orbitAdjCorners ∪
    orbitOppCorners ∪ orbitAdjEdges) orbitOppEdges
  have u4 := Finset.card_union_le (orbitCenterCorner ∪ orbitCenterEdge ∪ orbitAdjCorners ∪
    orbitOppCorners) orbitAdjEdges
  have u5 := Finset.card_union_le (orbitCenterCorner ∪ orbitCenterEdge ∪ orbitAdjCorners) orbitOppCorners
  have u6 := Finset.card_union_le (orbitCenterCorner ∪ orbitCenterEdge) orbitAdjCorners
  have u7 := Finset.card_union_le orbitCenterCorner orbitCenterEdge
  rw [eight_pair_orbits_partition_36, card_allTwoCellSubsets] at u1; omega

/-- All 8 two-cell `D₄`-orbits are pairwise distinct (`Nodup` of length `8`). -/
theorem allEightPairOrbits_nodup : allEightPairOrbits.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {A B} hA _ hdisj heq => ?_) eight_pair_orbits_pairwise_disjoint
  subst heq; simp only [allEightPairOrbits, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.disjoint_left.mp hdisj (self_mem_d4PairOrbit _) (self_mem_d4PairOrbit _)

theorem allEightPairOrbits_length : allEightPairOrbits.length = 8 := rfl

/-- Complete orbit classification: every 2-cell subset's `D₄`-orbit lies in `allEightPairOrbits`. -/
theorem d4PairOrbit_mem_allEightPairOrbits {s : Finset CellPos} (hs : s ∈ allTwoCellSubsets) :
    d4PairOrbit s ∈ allEightPairOrbits := by
  rw [← eight_pair_orbits_partition_36] at hs; simp only [Finset.mem_union] at hs
  simp only [allEightPairOrbits, List.mem_cons, List.not_mem_nil, or_false]
  rcases hs with ((((((h | h) | h) | h) | h) | h) | h) | h
  exacts [Or.inl (d4PairOrbit_eq_of_mem h),
    Or.inr (Or.inl (d4PairOrbit_eq_of_mem h)),
    Or.inr (Or.inr (Or.inl (d4PairOrbit_eq_of_mem h))),
    Or.inr (Or.inr (Or.inr (Or.inl (d4PairOrbit_eq_of_mem h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d4PairOrbit_eq_of_mem h))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d4PairOrbit_eq_of_mem h)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d4PairOrbit_eq_of_mem h))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (d4PairOrbit_eq_of_mem h)))))))]

/-- `S` is a 7-of-9 magic square of squares missing the 2-cell non-square subset `s`. -/
def IsSevenOfNineMissingAt (S : Square3x3) (s : Finset CellPos) : Prop :=
  s.card = 2 ∧ IsMagicMissingSquaresAt S s

/-- **7-of-9 `D₄` Orbit Reduction**: every 7-of-9 magic square of squares is `D₄`-equivalent to
one of the 8 canonical 2-cell non-square patterns in `canonicalTwoCellReps`. -/
theorem seven_of_nine_d4_orbit_reduction {S : Square3x3} {s : Finset CellPos}
    (hS : IsSevenOfNineMissingAt S s) :
    ∃ T ∈ d4Orbit S, ∃ r ∈ canonicalTwoCellReps, T.a11 = S.a11 ∧ IsSevenOfNineMissingAt T r := by
  have horb := d4PairOrbit_mem_allEightPairOrbits
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hS.1⟩)
  simp only [allEightPairOrbits, List.mem_cons, List.not_mem_nil, or_false] at horb
  have hex : ∃ r ∈ canonicalTwoCellReps, r ∈ d4PairOrbit s := by
    simp only [canonicalTwoCellReps, List.mem_cons, List.not_mem_nil, or_false]
    rcases horb with h | h | h | h | h | h | h | h
    · exact ⟨_, Or.inl rfl, by rw [h]; exact self_mem_d4PairOrbit _⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by rw [h]; exact self_mem_d4PairOrbit _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [h]; exact self_mem_d4PairOrbit _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [h]; exact self_mem_d4PairOrbit _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [h]; exact self_mem_d4PairOrbit _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by rw [h]; exact self_mem_d4PairOrbit _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by rw [h]; exact self_mem_d4PairOrbit _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), by rw [h]; exact self_mem_d4PairOrbit _⟩
  rcases hex with ⟨r, hr_mem, hr_orb⟩
  rcases Finset.mem_image.mp hr_orb with ⟨g, _, hgr⟩
  have hT_mem : g.actSquare S ∈ d4Orbit S := (mem_d4Orbit_iff_exists_d4Sym S _).mpr ⟨g, rfl⟩
  have htr := actSquare_isMagicMissingSquaresAt g hS.2; rw [hgr] at htr
  exact ⟨g.actSquare S, hT_mem, r, hr_mem, d4Orbit_a11_eq hT_mem,
    by rw [← hgr, Finset.card_image_of_injective s (actPos_injective g), hS.1], htr⟩

private theorem inj_on_of_map_nodup {α β : Type*} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x}, x ∈ l → ∀ {y}, y ∈ l → f x = f y → x = y
  | [], _, _, hx, _, _, _ => nomatch hx
  | a :: tl, hnd, x, hx, y, hy, hfeq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (Eq.mp (congrArg (· ∈ tl.map f) hfeq.symm) (List.mem_map_of_mem f hy')) hnd.1
    · exact absurd (Eq.mp (congrArg (· ∈ tl.map f) hfeq) (List.mem_map_of_mem f hx')) hnd.1
    · exact inj_on_of_map_nodup f hnd.2 hx' hy' hfeq

/-- Uniqueness of the canonical 2-cell non-square representative in `canonicalTwoCellReps`. -/
theorem seven_of_nine_canonical_unique {S T₁ T₂ : Square3x3} {r₁ r₂ : Finset CellPos}
    (hT₁ : T₁ ∈ d4Orbit S) (hT₂ : T₂ ∈ d4Orbit S)
    (hr₁ : r₁ ∈ canonicalTwoCellReps) (hr₂ : r₂ ∈ canonicalTwoCellReps)
    (h₁ : IsSevenOfNineMissingAt T₁ r₁) (h₂ : IsSevenOfNineMissingAt T₂ r₂) : r₁ = r₂ := by
  have hrel := (MagicSquared.Core.NormalFormUniqueness.mem_d4Orbit_iff_of_mem hT₁ T₂).mpr hT₂
  rcases (mem_d4Orbit_iff_exists_d4Sym T₁ T₂).mp hrel with ⟨g, rfl⟩
  have htr := actSquare_isMagicMissingSquaresAt g h₁.2
  have heq : r₂ = r₁.image g.actPos := by
    ext q; exact not_iff_not.mp ((h₂.2.2.2 q).symm.trans (htr.2.2 q))
  have horb : d4PairOrbit r₂ = d4PairOrbit r₁ :=
    d4PairOrbit_eq_of_mem (Finset.mem_image.mpr ⟨g, mem_allD4 g, heq.symm⟩)
  exact (inj_on_of_map_nodup (l := canonicalTwoCellReps) d4PairOrbit
    allEightPairOrbits_nodup hr₂ hr₁ horb).symm

/-! ### 4. Knight's-Move Characterization & Bremner's `{(0, 1), (2, 0)}` Identification -/

/-- `orbitKnightCornerEdge` consists of precisely the 2-cell subsets separated by a chess knight's
move (`pairDistSq p q = 5`). -/
theorem mem_orbitKnightCornerEdge_iff_knight_move (s : Finset CellPos) :
    s ∈ orbitKnightCornerEdge ↔ ∃ p q : CellPos, s = {p, q} ∧ pairDistSq p q = 5 := by
  refine ⟨fun hs => ?_, ?_⟩
  · rcases Finset.mem_image.mp hs with ⟨g, _, rfl⟩
    exact ⟨g.actPos (0, 1), g.actPos (2, 0), by simp [repKnightCornerEdge], by cases g <;> decide⟩
  · rintro ⟨p, q, rfl, hdist⟩
    have hg : ∃ g ∈ allD4, matchPair (g.actPos p) (g.actPos q) (0, 1) (2, 0) := by
      revert p q hdist; decide
    rcases hg with ⟨g, _, hg⟩; exact mem_d4PairOrbit_of_match hg

/-- **Bremner's 7-of-9 Square Realizes the Size-8 Knight's-Move Orbit** (`repKnightCornerEdge = {(0, 1), (2, 0)}`). -/
theorem bremner_realizes_knight_orbit :
    IsSevenOfNineMissingAt bremnerSevenSquares repKnightCornerEdge ∧
    d4PairOrbit repKnightCornerEdge = orbitKnightCornerEdge ∧
    orbitKnightCornerEdge.card = 8 ∧
    ∀ s ∈ orbitKnightCornerEdge,
      ∃ T ∈ d4Orbit bremnerSevenSquares,
        (∀ x ∈ T.toList, 0 < x) ∧ IsSevenOfNineMissingAt T s := by
  have hbrem : IsSevenOfNineMissingAt bremnerSevenSquares repKnightCornerEdge := by
    refine ⟨by decide, ⟨541875, bremnerSevenSquares_isMagicSum⟩, bremnerSevenSquares_allDistinct, ?_⟩
    intro ⟨i, j⟩; rw [bremnerSevenSquares_entry_isPosSquare_iff]
    simp [repKnightCornerEdge, not_or]
  refine ⟨hbrem, rfl, eight_pair_orbit_cards.2.2.2.2.2.2.2, fun s hs => ?_⟩
  rcases Finset.mem_image.mp hs with ⟨g, _, rfl⟩
  have hmem : g.actSquare bremnerSevenSquares ∈ d4Orbit bremnerSevenSquares :=
    (mem_d4Orbit_iff_exists_d4Sym _ _).mpr ⟨g, rfl⟩
  have hperm := MagicSquared.Core.NormalFormUniqueness.d4Orbit_toList_perm hmem
  exact ⟨g.actSquare bremnerSevenSquares, hmem,
    fun x hx => bremnerSevenSquares_entries_pos x (hperm.subset hx),
    by rw [Finset.card_image_of_injective _ (actPos_injective g), hbrem.1],
    actSquare_isMagicMissingSquaresAt g hbrem.2⟩

end MagicSquared.Geometry.MissingCornerAndEdgeOrbits
