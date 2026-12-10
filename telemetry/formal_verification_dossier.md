# MagicSquared — Verbatim Lean 4 Source & Kernel Verification Dossier (`P023`)

> Auto-generated idempotently by `orchestrator/build_verification_dossier.py`. Every source listing below is extracted **character-for-character verbatim** from SHA-256-frozen `.lean` modules on disk, and every `collectAxioms` list is queried live from the compiled `.olean` environment inside the **Lean v4.16.0 kernel** (`Lean.Util.CollectAxioms`).
>
> **Companion Artifacts**: [`telemetry/attribution_matrix.md`](attribution_matrix.md) *(4-tier epistemic & historical literature attribution matrix)* · [`telemetry/theorem_catalog.md`](theorem_catalog.md) *(complete division-grouped compendium of all gated declarations)* · [`telemetry/fast_audit.json`](fast_audit.json) *(whole-library transitive kernel check)*.

## 1. Whole-Library Artifact, Freeze & Kernel Environment Audit

- **Latest Gate Snapshot**: `2026-12-10T01:43:35` · **State Digest**: `38d8b2c127ff4426`
- **Toolchain**: `leanprover/lean4:v4.16.0` + `Mathlib v4.16.0`
- **Gated Modules Audited**: **237 / 237** (**203** pure `VERIFIED` + **34** `CERTIFIED`)
- **SHA-256 Freeze & `.olean` Integrity**: **237 / 237** intact (`377,339,544` bytes of compiled `.olean` artifacts verified on disk)
- **Banned-Token Source Scan** (`sorry`, `admit`, `skipKernelTC`, `unsafe`, `implemented_by`, `@[extern]`, `@[csimp]`, custom `axiom`, `maxHeartbeats 0`): **0 violations** across all 237 gated `.lean` files
- **Live Lean 4 Kernel Environment Check**: `env.header.trustLevel = 1025` · `mods_loaded = 237/237` · `non_internal_constants = 5,874` · `user_declared_axioms = 0`
- **Flagship Theorems Directly Kernel-Queried (`collectAxioms`)**: **143 / 143** verified as compiled kernel constants
- **Milestone C Mathematical Honesty**: The full `3 × 3` magic square of 9 distinct positive squares (`¬ ∃ S : Square3x3, IsMagicSquareOfSquares S`) remains **OPEN** in full generality. All theorems below use the **exact, unmodified** `IsMagicSquareOfSquares` predicate shown verbatim in Section 2.

## 2. Verbatim Foundational Definitions (Zero Definitional Weakening Proof)

To enable standalone mathematical auditing without trusting summaries, the exact verbatim source of `MagicSquared/Core/Basic.lean` (lines `L1–L197`), `MagicSquared/Core/Lucas.lean` (`L20–L58`), `MagicSquared/Core/Primitive.lean` (`L20–L86`), and `MagicSquared/Certificates/CheckerSoundness.lean` (`L35–L64`) is reproduced directly from disk below.

### `MagicSquared/Core/Basic.lean` (`L1–L197`) — Core `Square3x3`, `IsMagicSum`, `AllDistinct`, `IsPosSquare`, and `IsMagicSquareOfSquares`

- **SHA-256**: `06bec451678025a7c03bafbd8734cc05bfe3d7411cd3430c027f67d1ed4e1562` · **Compiled `.olean`**: `913,984` bytes

```lean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Basic

/-!
# Core Foundations for the 3×3 Magic Square of Squares

This file defines the `3×3` integer grid (`Square3x3`), both the explicit and `Fin 3`-indexed
magic sum predicates (`IsMagicSum` and `IsMagicSumFin`) along with their equivalence,
distinctness and positive-square predicates, the main target predicate `IsMagicSquareOfSquares`,
the fundamental center identity `M = 3 * a11`, and the dihedral `D₄` symmetry operations
preserving `IsMagicSquareOfSquares`.
-/

/-- A 3×3 grid of integers. -/
structure Square3x3 where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
  deriving DecidableEq, Repr

namespace Square3x3

/-- Entry lookup indexed by `(i, j) : Fin 3 × Fin 3`. -/
def entry (S : Square3x3) (i j : Fin 3) : ℤ :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => S.a00
  | ⟨0, _⟩, ⟨1, _⟩ => S.a01
  | ⟨0, _⟩, ⟨2, _⟩ => S.a02
  | ⟨1, _⟩, ⟨0, _⟩ => S.a10
  | ⟨1, _⟩, ⟨1, _⟩ => S.a11
  | ⟨1, _⟩, ⟨2, _⟩ => S.a12
  | ⟨2, _⟩, ⟨0, _⟩ => S.a20
  | ⟨2, _⟩, ⟨1, _⟩ => S.a21
  | ⟨2, _⟩, ⟨2, _⟩ => S.a22

/-- Row-major list of the 9 entries of a `Square3x3`. -/
def toList (S : Square3x3) : List ℤ :=
  [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22]

/-- 90° clockwise rotation. -/
def rot90 (S : Square3x3) : Square3x3 where
  a00 := S.a20
  a01 := S.a10
  a02 := S.a00
  a10 := S.a21
  a11 := S.a11
  a12 := S.a01
  a20 := S.a22
  a21 := S.a12
  a22 := S.a02

/-- Horizontal reflection (reverses each row, `j ↦ 2 - j`). -/
def reflectH (S : Square3x3) : Square3x3 where
  a00 := S.a02
  a01 := S.a01
  a02 := S.a00
  a10 := S.a12
  a11 := S.a11
  a12 := S.a10
  a20 := S.a22
  a21 := S.a21
  a22 := S.a20

/-- Vertical reflection (reverses column order of rows, `i ↦ 2 - i`). -/
def reflectV (S : Square3x3) : Square3x3 where
  a00 := S.a20
  a01 := S.a21
  a02 := S.a22
  a10 := S.a10
  a11 := S.a11
  a12 := S.a12
  a20 := S.a00
  a21 := S.a01
  a22 := S.a02

/-- Matrix transpose (`(i, j) ↦ (j, i)`). -/
def transpose (S : Square3x3) : Square3x3 where
  a00 := S.a00
  a01 := S.a10
  a02 := S.a20
  a10 := S.a01
  a11 := S.a11
  a12 := S.a21
  a20 := S.a02
  a21 := S.a12
  a22 := S.a22

theorem rot90_eq_reflectH_transpose (S : Square3x3) :
    S.rot90 = S.transpose.reflectH := rfl

theorem reflectV_eq_rot90_rot90_reflectH (S : Square3x3) :
    S.reflectV = S.reflectH.rot90.rot90 := rfl

end Square3x3

export Square3x3 (rot90 reflectH reflectV transpose)

/-- Explicit magic sum predicate: all 3 rows, 3 columns, and 2 main diagonals sum to `M`. -/
def IsMagicSum (S : Square3x3) (M : ℤ) : Prop :=
  S.a00 + S.a01 + S.a02 = M ∧
  S.a10 + S.a11 + S.a12 = M ∧
  S.a20 + S.a21 + S.a22 = M ∧
  S.a00 + S.a10 + S.a20 = M ∧
  S.a01 + S.a11 + S.a21 = M ∧
  S.a02 + S.a12 + S.a22 = M ∧
  S.a00 + S.a11 + S.a22 = M ∧
  S.a02 + S.a11 + S.a20 = M

/-- Universal `Fin 3`-indexed magic sum predicate. -/
def IsMagicSumFin (S : Square3x3) (M : ℤ) : Prop :=
  (∀ i : Fin 3, ∑ j : Fin 3, S.entry i j = M) ∧
  (∀ j : Fin 3, ∑ i : Fin 3, S.entry i j = M) ∧
  (∑ i : Fin 3, S.entry i i = M) ∧
  (∑ i : Fin 3, S.entry i ⟨2 - i.1, by omega⟩ = M)

private theorem forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2

/-- The explicit and `Fin 3`-indexed definitions of magic sum are equivalent. -/
theorem isMagicSum_iff_isMagicSumFin (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ IsMagicSumFin S M := by
  unfold IsMagicSum IsMagicSumFin
  simp only [forall_fin_three, Fin.sum_univ_three, Square3x3.entry]
  tauto

/-- All 9 entries of `S` are pairwise distinct. -/
def AllDistinct (S : Square3x3) : Prop :=
  S.toList.Nodup

/-- An integer is a perfect square. -/
def IsSquareInt (n : ℤ) : Prop :=
  ∃ r : ℤ, n = r ^ 2

/-- An integer is a positive perfect square. -/
def IsPosSquare (n : ℤ) : Prop :=
  0 < n ∧ IsSquareInt n

/-- Characterization of `IsPosSquare` via existence of a positive integer square root. -/
theorem isPosSquare_iff_exists_pos_root (n : ℤ) :
    IsPosSquare n ↔ ∃ r : ℤ, 0 < r ∧ n = r ^ 2 := by
  constructor
  · rintro ⟨hn, r, rfl⟩
    by_cases hr : 0 < r
    · exact ⟨r, hr, rfl⟩
    · refine ⟨-r, ?_, by ring⟩
      have hne : r ≠ 0 := by
        intro h0
        subst h0
        norm_num at hn
      omega
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by positivity, r, rfl⟩

/-- All 9 entries of `S` are positive perfect squares. -/
def AllPositiveSquares (S : Square3x3) : Prop :=
  ∀ x ∈ S.toList, IsPosSquare x

/-- Equivalence between `AllPositiveSquares` and entry-wise `Fin 3` quantification. -/
theorem allPositiveSquares_iff_entry (S : Square3x3) :
    AllPositiveSquares S ↔ ∀ i j : Fin 3, IsPosSquare (S.entry i j) := by
  unfold AllPositiveSquares Square3x3.toList
  simp only [forall_fin_three, Square3x3.entry, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩,
           ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩,
           ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩⟩
  · rintro ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A 3×3 magic square of distinct positive squares. -/
def IsMagicSquareOfSquares (S : Square3x3) : Prop :=
  (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S

/-- The magic sum of any 3×3 magic square equals three times its center entry. -/
theorem magic_sum_eq_three_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    M = 3 * S.a11 := by
  rcases h with ⟨hr0, hr1, hr2, _hc0, hc1, _hc2, hd0, hd1⟩
  linarith
```

### `MagicSquared/Core/Lucas.lean` (`L20–L58`) — Lucas 3-Parameter Characterization `lucasSquare C u v` & `isMagic_iff_lucas`

- **SHA-256**: `80ec20e132afb46a249874e82519edb82bff755e45bb5498a773388d5e9d8fa8` · **Compiled `.olean`**: `2,392,376` bytes

```lean
- Distinctness of the four step magnitudes `|u|, |v|, |u + v|, |u - v|` (`lucas_four_steps_distinct`),
- The four 3-term arithmetic progressions through the center `C` (`lucas_arithmetic_progressions`),
- The explicit `D₄` symmetry action on `(u, v)` and normalization to `0 < v < u` with `u ≠ 2 * v`
  (`exists_normalized_lucas_of_magic`).
-/

/-- The Lucas parametrization of a 3×3 magic square with center `C` and parameters `u, v`. -/
def lucasSquare (C u v : ℤ) : Square3x3 where
  a00 := C - u
  a01 := C + u + v
  a02 := C - v
  a10 := C + u - v
  a11 := C
  a12 := C - u + v
  a20 := C + v
  a21 := C - u - v
  a22 := C + u

/-- Every Lucas square has magic sum `3 * C`. -/
theorem lucasSquare_isMagicSum (C u v : ℤ) :
    IsMagicSum (lucasSquare C u v) (3 * C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [lucasSquare] <;> ring

/-- A 3×3 grid has magic sum `M` if and only if `M = 3 * S.a11` and `S` is the Lucas square
with parameters `C = S.a11`, `u = S.a22 - S.a11`, and `v = S.a20 - S.a11`. -/
theorem isMagic_iff_lucas (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ M = 3 * S.a11 ∧ S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) := by
  constructor
  · intro h
    have hM : M = 3 * S.a11 := magic_sum_eq_three_center S M h
    refine ⟨hM, ?_⟩
    rcases h with ⟨hr0, hr1, hr2, hc0, hc1, hc2, hd0, hd1⟩
    cases S
    dsimp [lucasSquare] at *
    congr 1 <;> linarith
  · rintro ⟨rfl, hS⟩
    rw [hS]
    exact lucasSquare_isMagicSum S.a11 (S.a22 - S.a11) (S.a20 - S.a11)
```

### `MagicSquared/Core/Primitive.lean` (`L20–L86`) — Primitive Root Grid `RootSquare3x3`, `AllPos`, and `IsPrimitive`

- **SHA-256**: `2d1c25e7d6a9f41358c46661fe9893e7a7c01f447b528319633ba62ab8fd42a6` · **Compiled `.olean`**: `831,768` bytes

```lean
/-- A 3×3 grid of natural-number roots. -/
structure RootSquare3x3 where
  r00 : ℕ
  r01 : ℕ
  r02 : ℕ
  r10 : ℕ
  r11 : ℕ
  r12 : ℕ
  r20 : ℕ
  r21 : ℕ
  r22 : ℕ
  deriving DecidableEq, Repr

/-- Entry-wise scaling of a `Square3x3` by an integer `k`. -/
def Square3x3.scale (k : ℤ) (T : Square3x3) : Square3x3 where
  a00 := k * T.a00
  a01 := k * T.a01
  a02 := k * T.a02
  a10 := k * T.a10
  a11 := k * T.a11
  a12 := k * T.a12
  a20 := k * T.a20
  a21 := k * T.a21
  a22 := k * T.a22

namespace Square3x3

theorem scale_toList (k : ℤ) (T : Square3x3) :
    (T.scale k).toList = T.toList.map (fun x => k * x) := rfl

/-- If `k • T` is magic (with any sum) and `k ≠ 0`, then `T` is magic with sum `3 * T.a11`. -/
theorem isMagicSum_of_scale {k : ℤ} (hk : k ≠ 0) (T : Square3x3) (M : ℤ)
    (h : IsMagicSum (T.scale k) M) : IsMagicSum T (3 * T.a11) := by
  have hM := magic_sum_eq_three_center _ _ h
  subst hM
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [scale] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hk
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination h6
  · linear_combination h7
  · linear_combination h8

/-- Distinctness descends from `k • T` to `T`. -/
theorem allDistinct_of_scale (k : ℤ) (T : Square3x3) (h : AllDistinct (T.scale k)) :
    AllDistinct T := by
  unfold AllDistinct at *
  rw [scale_toList] at h
  exact List.Nodup.of_map _ h

end Square3x3

namespace RootSquare3x3

/-- The square of squares associated to a root grid. -/
def toSquare (R : RootSquare3x3) : Square3x3 where
  a00 := (R.r00 : ℤ) ^ 2
  a01 := (R.r01 : ℤ) ^ 2
  a02 := (R.r02 : ℤ) ^ 2
  a10 := (R.r10 : ℤ) ^ 2
  a11 := (R.r11 : ℤ) ^ 2
  a12 := (R.r12 : ℤ) ^ 2
  a20 := (R.r20 : ℤ) ^ 2
```

### `MagicSquared/Certificates/CheckerSoundness.lean` (`L35–L64`) — Computable Finite-Sieve Checker `pythagoreanAreas` & `checkCenterCandidate`

- **SHA-256**: `a4990d362a3d91ba52707d4b2524f0d071dab6a46b4bef9ebb89ae5542597195` · **Compiled `.olean`**: `883,488` bytes

```lean
pure-kernel `decide` (small `c`) and `native_decide` (`5000`-element shards) run fast. -/
def collectAreasLoop (cc p q : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | fuel + 1 =>
    if p < q then
      if p * p + q * q == cc then
        collectAreasLoop cc (p + 1) (q - 1) ((p * q) :: acc) fuel
      else if p * p + q * q < cc then
        collectAreasLoop cc (p + 1) q acc fuel
      else
        collectAreasLoop cc p (q - 1) acc fuel
    else
      acc

/-- Candidate half-steps `p * q` of Pythagorean pairs `(p, q)` with `0 < p < q` and
`p² + q² = c²`. -/
def pythagoreanAreas (c : ℕ) : List ℕ :=
  collectAreasLoop (c * c) 1 (c - 1) [] (2 * c)

/-- Unconditional computable checker testing whether `c` can be the center root `R.r11` of a
primitive `3×3` magic square of distinct positive squares. -/
def checkCenterCandidate (c : ℕ) : Bool :=
  if c % 4 != 1 || c % 3 == 0 || c % 7 == 0 || c % 11 == 0 || c % 19 == 0 || c % 23 == 0 then
    false
  else
    let areas := pythagoreanAreas c
    areas.any fun a1 =>
      areas.any fun a2 =>
        decide (a2 < a1) && areas.contains (a1 + a2) && areas.contains (a1 - a2)
```

## 3. Verbatim Flagship Theorems & Live Kernel `collectAxioms` Audit (Waves 1–5)

### Division 1: Core & Equivalences (`@lead-1`, 10 Flagship Declarations)

#### `magic_sum_eq_three_center`

- **Source**: `MagicSquared/Core/Basic.lean` (`L192–L194`) · **Module**: `MagicSquared.Core.Basic` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `06bec451678025a7…` (frozen) · **`.olean`**: `913,984` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- The magic sum of any 3×3 magic square equals three times its center entry. -/
theorem magic_sum_eq_three_center (S : Square3x3) (M : ℤ) (h : IsMagicSum S M) :
    M = 3 * S.a11 := by
```

#### `isMagicSum_iff_isMagicSumFin`

- **Source**: `MagicSquared/Core/Basic.lean` (`L136–L138`) · **Module**: `MagicSquared.Core.Basic` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `06bec451678025a7…` (frozen) · **`.olean`**: `913,984` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- The explicit and `Fin 3`-indexed definitions of magic sum are equivalent. -/
theorem isMagicSum_iff_isMagicSumFin (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ IsMagicSumFin S M := by
```

#### `isMagic_iff_lucas`

- **Source**: `MagicSquared/Core/Lucas.lean` (`L43–L46`) · **Module**: `MagicSquared.Core.Lucas` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `80ec20e132afb46a…` (frozen) · **`.olean`**: `2,392,376` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- A 3×3 grid has magic sum `M` if and only if `M = 3 * S.a11` and `S` is the Lucas square
with parameters `C = S.a11`, `u = S.a22 - S.a11`, and `v = S.a20 - S.a11`. -/
theorem isMagic_iff_lucas (S : Square3x3) (M : ℤ) :
    IsMagicSum S M ↔ M = 3 * S.a11 ∧ S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) := by
```

#### `distinct_lucas_iff`

- **Source**: `MagicSquared/Core/Lucas.lean` (`L59–L63`) · **Module**: `MagicSquared.Core.Lucas` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `80ec20e132afb46a…` (frozen) · **`.olean`**: `2,392,376` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Quot.sound`, `propext`]

```lean
/-- The 9 entries of `lucasSquare C u v` are pairwise distinct if and only if `u` and `v`
satisfy the 8 linear non-degeneracy conditions. -/
theorem distinct_lucas_iff (C u v : ℤ) :
    AllDistinct (lucasSquare C u v) ↔
      u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧ u ≠ 2 * v ∧ u ≠ -2 * v ∧ v ≠ 2 * u ∧ v ≠ -2 * u := by
```

#### `MagicSquared.Core.MagicCubesAndHigherPowers.no_magic_square_of_three_dvd_powers`

- **Source**: `MagicSquared/Core/MagicCubesAndHigherPowers.lean` (`L445–L449`) · **Module**: `MagicSquared.Core.MagicCubesAndHigherPowers` · **Owner**: `w4d12-2`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `1af567ebfb353521…` (frozen) · **`.olean`**: `1,857,208` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Impossibility of a `3 × 3` Magic Square of `m`-th Powers for Every `3 ∣ m`**
(`m = 0, 3, 6, 9, 12, 15, 18, ...`, including signed/zero integer powers). -/
theorem no_magic_square_of_three_dvd_powers {m : ℕ} (hdvd : 3 ∣ m) :
    ¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S := by
```

#### `exists_primitive_divisor_of_magic`

- **Source**: `MagicSquared/Core/Primitive.lean` (`L269–L272`) · **Module**: `MagicSquared.Core.Primitive` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `2d1c25e7d6a9f413…` (frozen) · **`.olean`**: `831,768` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Primitive reduction with the center relation `g ^ 2 * c'^2 = c^2`. -/
theorem exists_primitive_divisor_of_magic (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    ∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      ∃ g : ℕ, 0 < g ∧ (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 := by
```

#### `exists_primitive_of_exists`

- **Source**: `MagicSquared/Core/Primitive.lean` (`L277–L279`) · **Module**: `MagicSquared.Core.Primitive` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `2d1c25e7d6a9f413…` (frozen) · **`.olean`**: `831,768` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Root-grid form: existence of a magic square of squares implies a primitive one. -/
theorem exists_primitive_of_exists (h : ∃ S : Square3x3, IsMagicSquareOfSquares S) :
    ∃ R : RootSquare3x3, R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare := by
```

#### `MagicSquared.Core.PythagoreanEquiv.four_pythagorean_triangles_iff_exists_magic`

- **Source**: `MagicSquared/Core/PythagoreanEquiv.lean` (`L179–L195`) · **Module**: `MagicSquared.Core.PythagoreanEquiv` · **Owner**: `d1-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `cd31e0abd726cd97…` (frozen) · **`.olean`**: `897,872` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Full Equivalence (`four_pythagorean_triangles_iff_exists_magic`).**
For any `0 < c`, four Pythagorean triangles with hypotenuse `c`, pairwise distinct steps
`2 pᵢ qᵢ`, `p₂ q₂ < p₁ q₁`, `p₃ q₃ = p₁ q₁ + p₂ q₂`, and `p₄ q₄ = p₁ q₁ - p₂ q₂` exist if and
only if there exists a `3×3` magic square of distinct positive squares with center `c²`. -/
theorem four_pythagorean_triangles_iff_exists_magic (c : ℕ) (hc : 0 < c) :
    (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂) ↔
    (∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (c : ℤ) ^ 2) := by
```

#### `MagicSquared.Core.PythagoreanEquiv.exists_magic_iff_exists_center_four_pythagorean_triangles`

- **Source**: `MagicSquared/Core/PythagoreanEquiv.lean` (`L222–L238`) · **Module**: `MagicSquared.Core.PythagoreanEquiv` · **Owner**: `d1-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `cd31e0abd726cd97…` (frozen) · **`.olean`**: `897,872` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Global equivalence (quantifying over `c` as well): a `3×3` magic square of distinct positive
squares exists if and only if there exist `0 < c` and four equal-hypotenuse Pythagorean triangles
satisfying the area sum/difference equations. -/
theorem exists_magic_iff_exists_center_four_pythagorean_triangles :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
    (∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      0 < c ∧
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂) := by
```

#### `MagicSquared.Core.RationalMagicSquares.exists_rat_magic_iff_exists_int_magic`

- **Source**: `MagicSquared/Core/RationalMagicSquares.lean` (`L371–L374`) · **Module**: `MagicSquared.Core.RationalMagicSquares` · **Owner**: `w4d12-4`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `13faf2056fc5e4d6…` (frozen) · **`.olean`**: `1,289,680` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Clearing denominators equivalence: existence over `ℚ` iff existence over `ℤ`. -/
theorem exists_rat_magic_iff_exists_int_magic :
    (∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q) ↔
      (∃ S : Square3x3, IsMagicSquareOfSquares S) :=
```

### Division 2: Modular & p-adic Obstructions (`@lead-2`, 16 Flagship Declarations)

#### `MagicSquared.Modular.CenterDependentMasterDivisor.masterD3_dvd_center_root_mul_step_prod`

- **Source**: `MagicSquared/Modular/CenterDependentMasterDivisor.lean` (`L596–L604`) · **Module**: `MagicSquared.Modular.CenterDependentMasterDivisor` · **Owner**: `w4d12-9` · **Wave-5 `P017`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b579c96efde87680…` (frozen) · **`.olean`**: `2,355,376` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Unconditional `masterD3 * gcd(221, c) ∣ c * P.natAbs` Theorem**:
Upgrades `ExtendedMasterDivisor61.extendedCenterRootStepDivisor` (`7.733 × 10 ^ 30`) by a full
factor of `5` (and by an extra `gcd(221, c)` when `13 ∣ c` or `17 ∣ c`):
`38,666,138,636,691,624,532,032,599,040,000 * Nat.gcd 221 c ∣ c * (u * v * (u + v) * (u - v)).natAbs`. -/
theorem masterD3_dvd_center_root_mul_step_prod (c : ℕ) (u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    (masterD3 * Nat.gcd ramifiedGainModulus c) ∣ c * (u * v * (u + v) * (u - v)).natAbs ∧
      masterD3 ∣ c * (u * v * (u + v) * (u - v)).natAbs ∧
      (masterD3 : ℤ) ∣ (c : ℤ) * u * v * (u + v) * (u - v) := by
```

#### `MagicSquared.Modular.CenterDependentMasterDivisor.pure_modular_center_root_gt_4200`

- **Source**: `MagicSquared/Modular/CenterDependentMasterDivisor.lean` (`L667–L677`) · **Module**: `MagicSquared.Modular.CenterDependentMasterDivisor` · **Owner**: `w4d12-9` · **Wave-5 `P017`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b579c96efde87680…` (frozen) · **`.olean`**: `2,355,376` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Zero-Case-Split Pure-Modular Universal Bound (`4,200 < c`, `17,648,401 ≤ S.a11`, `52,945,203 ≤ M`)**:
Using **only** `masterD3 ∣ c * P.natAbs`, the octic sum-of-squares envelope `108 * P² < c¹⁶`, and
`PrimeMod4` (zero candidate enumeration, zero Gaussian / semiprime descent!), every `3 × 3` magic
square of 9 distinct positive squares satisfies `4,200 < c` (`4,201 ≤ c`), upgrading
`ExtendedMasterDivisor61` (`3,508 ≤ c`). -/
theorem pure_modular_center_root_gt_4200 :
    (∀ R : RootSquare3x3, R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
      4200 < R.r11) ∧
    (∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 4200 < c) ∧
    (∀ S : Square3x3, IsMagicSquareOfSquares S → 17648401 ≤ S.a11 ∧
      ∀ M : ℤ, IsMagicSum S M → 52945203 ≤ M) := by
```

#### `MagicSquared.Modular.ExtendedMasterDivisor61.extended_center_root_step_divisor`

- **Source**: `MagicSquared/Modular/ExtendedMasterDivisor61.lean` (`L212–L216`) · **Module**: `MagicSquared.Modular.ExtendedMasterDivisor61` · **Owner**: `w4d12-6` · **Frontier `P004`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `24e1954a69e850a7…` (frozen) · **`.olean`**: `1,499,392` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Extended Center-Root × Step-Product Universal Divisor (`7.7332 × 10³⁰`)**:
Whenever `C = c ^ 2`, `7,733,227,727,338,324,906,406,519,808,000 ∣ c * u * v * (u + v) * (u - v)`. -/
theorem extended_center_root_step_divisor (C u v c : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) (hc : C = c ^ 2) :
    extendedCenterRootStepDivisor ∣ c * u * v * (u + v) * (u - v) := by
```

#### `MagicSquared.Modular.LocalSolvabilityAndHasse.no_local_congruence_obstruction`

- **Source**: `MagicSquared/Modular/LocalSolvabilityAndHasse.lean` (`L573–L587`) · **Module**: `MagicSquared.Modular.LocalSolvabilityAndHasse` · **Owner**: `w4d12-8` · **Frontier `P016`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `4b4438662d23cb3e…` (frozen) · **`.olean`**: `4,148,360` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Absence of Local Congruence Obstructions**: for **every modulus `N ≥ 1`**, setting
`M = 128 * N ^ 3` (`N ∣ M`), there exists an explicit strictly positive integer magic square
`S : Square3x3` (`IsMagicSum S (3 * S.a11)`, `AllDistinct S`, `∀ x ∈ S.toList, 0 < x`) such that:
1. `Square3x3Mod.ofInt M S` is a magic square of **9 pairwise distinct unit squares in `ZMod M`**,
2. `Square3x3Mod.ofInt N S` is a magic square of **9 unit squares in `ZMod N`**. -/
theorem no_local_congruence_obstruction (N : ℕ) (hN : 1 ≤ N) :
    let M : ℕ := 128 * N ^ 3
    N ∣ M ∧
    ∃ S : Square3x3,
      IsMagicSum S (3 * S.a11) ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      IsMagicSquareOfUnitSquaresMod M (Square3x3Mod.ofInt M S) ∧
      (∃ M_N : ZMod N, IsMagicSumMod N (Square3x3Mod.ofInt N S) M_N) ∧
      AllUnitSquaresMod N (Square3x3Mod.ofInt N S) := by
```

#### `MagicSquared.Modular.MasterStepDivisor.master_step_prod_divisor`

- **Source**: `MagicSquared/Modular/MasterStepDivisor.lean` (`L471–L481`) · **Module**: `MagicSquared.Modular.MasterStepDivisor` · **Owner**: `w4d12-9`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `6d5bd47b891813d7…` (frozen) · **`.olean`**: `1,114,864` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Four-Step Product Divisor (`10,874,305,049,245,244,006,400 ∣ u * v * (u + v) * (u - v)`)**:
In every primitive `3 × 3` magic square of distinct positive squares `R`
(`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`) written in Lucas form
`R.toSquare = lucasSquare C u v`, the product of the four step sizes is divisible by
`2 ^ 13 * 3 ^ 5 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 43 * 47 * 67`
`= 10,874,305,049,245,244,006,400`. -/
theorem master_step_prod_divisor (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v) := by
```

#### `MagicSquared.Modular.MasterStepDivisor.master_step_prod_divisor_of_magic`

- **Source**: `MagicSquared/Modular/MasterStepDivisor.lean` (`L546–L551`) · **Module**: `MagicSquared.Modular.MasterStepDivisor` · **Owner**: `w4d12-9`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `6d5bd47b891813d7…` (frozen) · **`.olean`**: `1,114,864` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Unconditional extension of `master_step_prod_divisor` to EVERY `3 × 3` magic square of
distinct positive squares `S = lucasSquare C u v` via homogeneous `g ^ 8` scaling. -/
theorem master_step_prod_divisor_of_magic (S : Square3x3) (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares S)
    (hluc : S = lucasSquare C u v) :
    (10874305049245244006400 : ℤ) ∣ u * v * (u + v) * (u - v) := by
```

#### `twenty_four_dvd_steps`

- **Source**: `MagicSquared/Modular/Mod24.lean` (`L310–L316`) · **Module**: `MagicSquared.Modular.Mod24` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `a31931f05214fcf3…` (frozen) · **`.olean`**: `1,797,976` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- In any primitive 3×3 magic square of squares in Lucas form `lucasSquare C u v`,
all four Lucas steps `u`, `v`, `u + v`, and `u - v` are divisible by `24`. -/
theorem twenty_four_dvd_steps (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    (hluc : R.toSquare = lucasSquare C u v) :
    (24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v) := by
```

#### `MagicSquared.Modular.Mod59MinimalPrimeWitness.minimal_modulus_nodup_magic_square_of_squares`

- **Source**: `MagicSquared/Modular/Mod59MinimalPrimeWitness.lean` (`L355–L360`) · **Module**: `MagicSquared.Modular.Mod59MinimalPrimeWitness` · **Owner**: `w4d12-7` · **Frontier `P016`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `f2b388ad9ed45ccf…` (frozen) · **`.olean`**: `2,684,184` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **`n = 27` Minimal Modulus Theorem**: `27` is the unique smallest integer modulus `n ≥ 2`
admitting a `Nodup` `3 × 3` magic square of squares (and of unit squares) in `ZMod n`. -/
theorem minimal_modulus_nodup_magic_square_of_squares :
    (∃ T : Square3x3Mod 27, IsMagicSquareOfUnitSquaresMod 27 T) ∧
    (∃ T : Square3x3Mod 27, IsMagicSquareOfSquaresMod 27 T) ∧
    (∀ n : ℕ, 2 ≤ n → n < 27 → ¬ ∃ T : Square3x3Mod n, IsMagicSquareOfSquaresMod n T) :=
```

#### `MagicSquared.Modular.Mod59MinimalPrimeWitness.minimal_prime_nodup_magic_square_of_unit_squares`

- **Source**: `MagicSquared/Modular/Mod59MinimalPrimeWitness.lean` (`L923–L929`) · **Module**: `MagicSquared.Modular.Mod59MinimalPrimeWitness` · **Owner**: `w4d12-7` · **Frontier `P016`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `f2b388ad9ed45ccf…` (frozen) · **`.olean`**: `2,684,184` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **`p = 59` Minimal Prime Witness Theorem (Nonzero / Unit Squares)**:
`59` is the unique smallest prime admitting a `Nodup` `3 × 3` magic square of 9 nonzero (unit)
squares in `(ZMod p)ˣ`. -/
theorem minimal_prime_nodup_magic_square_of_unit_squares :
    Nat.Prime 59 ∧
    (∃ T : Square3x3Mod 59, IsMagicSquareOfUnitSquaresMod 59 T) ∧
    (∀ p : ℕ, Nat.Prime p → p < 59 → ¬ ∃ T : Square3x3Mod p, IsMagicSquareOfUnitSquaresMod p T) := by
```

#### `MagicSquared.Modular.Mod67.magicSquare_sixty_seven_dvd_step_prod`

- **Source**: `MagicSquared/Modular/Mod67.lean` (`L302–L304`) · **Module**: `MagicSquared.Modular.Mod67` · **Owner**: `w4d12-10` · **Wave-5 `P017`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `ee4fb548a9d0c026…` (frozen) · **`.olean`**: `1,108,760` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- In any `IsMagicSquareOfSquares S`, `67` divides the four-step product unconditionally. -/
theorem magicSquare_sixty_seven_dvd_step_prod (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (67 : ℤ) ∣ (S.a22 - S.a11) * (S.a20 - S.a11) * (S.a01 - S.a11) * (S.a10 - S.a11) := by
```

#### `MagicSquared.Modular.Mod67.not_sixty_seven_dvd_primitive_root`

- **Source**: `MagicSquared/Modular/Mod67.lean` (`L358–L364`) · **Module**: `MagicSquared.Modular.Mod67` · **Owner**: `w4d12-10` · **Wave-5 `P017`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `ee4fb548a9d0c026…` (frozen) · **`.olean`**: `1,108,760` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Because `-1` and `2` are non-squares mod `67`, `67` divides none of the 9 roots of any
primitive `RootSquare3x3` (in particular `Nat.Coprime 67 R.r11`). -/
theorem not_sixty_seven_dvd_primitive_root (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ¬ (67 ∣ R.r00 ∨ 67 ∣ R.r01 ∨ 67 ∣ R.r02 ∨ 67 ∣ R.r10 ∨ 67 ∣ R.r11 ∨
       67 ∣ R.r12 ∨ 67 ∣ R.r20 ∨ 67 ∣ R.r21 ∨ 67 ∣ R.r22) ∧
    Nat.Coprime 67 R.r11 := by
```

#### `primitive_center_primes_one_mod_four`

- **Source**: `MagicSquared/Modular/PrimeMod4.lean` (`L106–L110`) · **Module**: `MagicSquared.Modular.PrimeMod4` · **Owner**: `baseline`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `51b7b2bba618f60d…` (frozen) · **`.olean`**: `507,000` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- In a primitive positive magic square of squares, every prime dividing the center root is
`1 mod 4`, and hence the center root is `1 mod 4`. -/
theorem primitive_center_primes_one_mod_four (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hR : IsMagicSquareOfSquares R.toSquare) :
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧ R.r11 % 4 = 1 := by
```

#### `MagicSquared.Modular.RabernEntryDivisibility.rabern_primitive_edge_roots_mod_eight`

- **Source**: `MagicSquared/Modular/RabernEntryDivisibility.lean` (`L524–L530`) · **Module**: `MagicSquared.Modular.RabernEntryDivisibility` · **Owner**: `w4d12-8` · **Wave-5 `P022`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `6f9ffacbad7686fb…` (frozen) · **`.olean`**: `4,729,608` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Rabern (2003) Middle-Side Root Modulo-`8` Congruence**: Every middle-side (edge) root
`R.r01, R.r10, R.r12, R.r21` of a primitive magic square of squares is congruent to `±1 (mod 8)`
(`r % 8 = 1 ∨ r % 8 = 7`). -/
theorem rabern_primitive_edge_roots_mod_eight (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (R.r01 % 8 = 1 ∨ R.r01 % 8 = 7) ∧ (R.r10 % 8 = 1 ∨ R.r10 % 8 = 7) ∧
    (R.r12 % 8 = 1 ∨ R.r12 % 8 = 7) ∧ (R.r21 % 8 = 1 ∨ R.r21 % 8 = 7) := by
```

#### `MagicSquared.Modular.RabernEntryDivisibility.rabern_entry_divisibility_summary`

- **Source**: `MagicSquared/Modular/RabernEntryDivisibility.lean` (`L1152–L1174`) · **Module**: `MagicSquared.Modular.RabernEntryDivisibility` · **Owner**: `w4d12-8` · **Wave-5 `P022`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `6f9ffacbad7686fb…` (frozen) · **`.olean`**: `4,729,608` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Entry-Position Prime Divisibility & Line-Propagation Theorem (Rabern 2003 + Extensions)**:
On any primitive positive magic square of squares `R`:
1. All `9` roots are odd (`r % 2 = 1`), `R.r11 % 4 = 1`, and **all `4` middle-side (edge) roots
   satisfy `r % 8 = 1 ∨ r % 8 = 7`**.
2. Center primes satisfy `p % 4 = 1`; middle-side primes satisfy `p % 8 ∈ {1, 7}` (no `5 mod 8`
   prime ever divides an edge root); corner primes satisfy `p % 8 ∈ {1, 5, 7}`; and `3 mod 8`
   primes divide no root.
3. No prime `p` divides all `3` roots of an outer row or column; dividing `2` roots on an outer
   row or column requires `p % 24 = 1`; every prime divides at most `3` roots (`countDvd p R ≤ 3`);
   and every prime `p ≢ 1 (mod 24)` satisfies `countDvd p R ∈ {0, 1, 3}`. -/
theorem rabern_entry_divisibility_summary (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    R.r11 % 4 = 1 ∧
    ((R.r01 % 8 = 1 ∨ R.r01 % 8 = 7) ∧ (R.r10 % 8 = 1 ∨ R.r10 % 8 = 7) ∧
     (R.r12 % 8 = 1 ∨ R.r12 % 8 = 7) ∧ (R.r21 % 8 = 1 ∨ R.r21 % 8 = 7)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
    (∀ p : ℕ, Nat.Prime p → (p ∣ R.r01 ∨ p ∣ R.r10 ∨ p ∣ R.r12 ∨ p ∣ R.r21) →
      p % 8 = 1 ∨ p % 8 = 7) ∧
    (∀ p : ℕ, Nat.Prime p → (p ∣ R.r00 ∨ p ∣ R.r02 ∨ p ∣ R.r20 ∨ p ∣ R.r22) →
      p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7) ∧
    (∀ p : ℕ, Nat.Prime p → countDvd p R ≤ 3) ∧
    (∀ p : ℕ, Nat.Prime p → p % 24 ≠ 1 →
      countDvd p R = 0 ∨ countDvd p R = 1 ∨ countDvd p R = 3) := by
```

#### `MagicSquared.Modular.RamifiedStepValuationJump.upgraded_pure_algebraic_center_entry_ge_17598025`

- **Source**: `MagicSquared/Modular/RamifiedStepValuationJump.lean` (`L419–L420`) · **Module**: `MagicSquared.Modular.RamifiedStepValuationJump` · **Owner**: `w4d12-6` · **Wave-5 `P017`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `ecae57ebab4f6306…` (frozen) · **`.olean`**: `1,375,392` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
theorem upgraded_pure_algebraic_center_entry_ge_17598025 (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) : 17598025 ≤ S.a11 := by
```

#### `MagicSquared.Modular.RamifiedStepValuationJump.upgraded_pure_algebraic_magic_sum_ge_52794075`

- **Source**: `MagicSquared/Modular/RamifiedStepValuationJump.lean` (`L433–L434`) · **Module**: `MagicSquared.Modular.RamifiedStepValuationJump` · **Owner**: `w4d12-6` · **Wave-5 `P017`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `ecae57ebab4f6306…` (frozen) · **`.olean`**: `1,375,392` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
theorem upgraded_pure_algebraic_magic_sum_ge_52794075 (S : Square3x3) (M : ℤ)
    (hS : IsMagicSquareOfSquares S) (hM : IsMagicSum S M) : 52794075 ≤ M := by
```

### Division 3: Gaussian Integers & omega(c) Bounds (`@lead-3`, 14 Flagship Declarations)

#### `MagicSquared.Gaussian.Center325Impossibility.not_exists_magic_square_bremner_center`

- **Source**: `MagicSquared/Gaussian/Center325Impossibility.lean` (`L125–L127`) · **Module**: `MagicSquared.Gaussian.Center325Impossibility` · **Owner**: `w4gauss-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `23b63af8e6a82cc8…` (frozen) · **`.olean`**: `297,840` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Nonexistence of any `9`-of-`9` magic square of squares at Bremner's center `425² = 180625`. -/
theorem not_exists_magic_square_bremner_center :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (425 : ℤ) ^ 2 := by
```

#### `MagicSquared.Gaussian.Center325Impossibility.no_magic_square_p2q_centers`

- **Source**: `MagicSquared/Gaussian/Center325Impossibility.lean` (`L317–L322`) · **Module**: `MagicSquared.Gaussian.Center325Impossibility` · **Owner**: `w4gauss-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `23b63af8e6a82cc8…` (frozen) · **`.olean`**: `297,840` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Unified unconditional exclusion of all eight `p² * q` centers `≤ 1500`.**
No `3 × 3` magic square of `9` distinct positive squares (primitive or non-primitive) has center
`(c : ℤ) ^ 2` for any `c ∈ {325, 425, 725, 845, 925, 1025, 1325, 1445}`. -/
theorem no_magic_square_p2q_centers :
    ∀ c ∈ ([325, 425, 725, 845, 925, 1025, 1325, 1445] : List ℕ),
      ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
```

#### `MagicSquared.Gaussian.GeneralRepresentationCounts.orderedPythagoreanPairs_card_inert_mul_two_prime_pow`

- **Source**: `MagicSquared/Gaussian/GeneralRepresentationCounts.lean` (`L495–L502`) · **Module**: `MagicSquared.Gaussian.GeneralRepresentationCounts` · **Owner**: `w4gauss-6` · **Frontier `P015`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `aad50c87a5aeff45…` (frozen) · **`.olean`**: `1,362,112` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **General Closed-Form Formula on `m * (p ^ a * q ^ b)`**:
For any `0 < m` free of primes `≡ 1 (mod 4)` and distinct split primes `p ≠ q`,
`(orderedPythagoreanPairs (m * (p ^ a * q ^ b))).card = 2 * a * b + a + b`. -/
theorem orderedPythagoreanPairs_card_inert_mul_two_prime_pow {m p q : ℕ}
    (hm_pos : 0 < m) (hm_inert : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 ≠ 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp1 : p % 4 = 1) (hq1 : q % 4 = 1) (a b : ℕ) :
    (orderedPythagoreanPairs (m * (p ^ a * q ^ b))).card = 2 * a * b + a + b := by
```

#### `MagicSquared.Gaussian.P2QFourSubsetSyzygy.p2q_valid_four_subset_dichotomy`

- **Source**: `MagicSquared/Gaussian/P2QFourSubsetSyzygy.lean` (`L703–L723`) · **Module**: `MagicSquared.Gaussian.P2QFourSubsetSyzygy` · **Owner**: `w4gauss-2` · **Frontier `P003`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `330d926bea05879a…` (frozen) · **`.olean`**: `3,167,296` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Valid 4-Subset Dichotomy Theorem on `c = p ^ 2 * q` (`C(7, 4) = 35 → 2`)**:
In ANY primitive magic square `R` with `R.r11 = p ^ 2 * q` (`p ≠ q` primes), out of all `35`
four-subsets of `p2qSevenAreas`, `33` are algebraically impossible (`gcd = p * q` and `gcd = p ^ 2`
are both excluded, and `gcd x_p = p`, `gcd x_q = q` are forced), leaving **at most 2** candidate
area multisets: `[areaPrim₁, areaPrim₂, areaQMult, areaPMult₁]` and
`[areaPrim₁, areaPrim₂, areaQMult, areaPMult₂]`. -/
theorem p2q_valid_four_subset_dichotomy {p q a₁ b₁ a₂ b₂ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (h₁ : a₁ ^ 2 + b₁ ^ 2 = p ^ 2)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (h₂ : a₂ ^ 2 + b₂ ^ 2 = q ^ 2)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      let areasT : List ℤ :=
        [((p₁ * q₁ : ℕ) : ℤ), ((p₂ * q₂ : ℕ) : ℤ), ((p₃ * q₃ : ℕ) : ℤ), ((p₄ * q₄ : ℕ) : ℤ)]
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
      (areasT.Perm [areaPrim₁ a₁ b₁ a₂ b₂, areaPrim₂ a₁ b₁ a₂ b₂,
          areaQMult a₁ b₁ q, areaPMult₁ a₁ b₁ p a₂ b₂] ∨
       areasT.Perm [areaPrim₁ a₁ b₁ a₂ b₂, areaPrim₂ a₁ b₁ a₂ b₂,
          areaQMult a₁ b₁ q, areaPMult₂ a₁ b₁ p a₂ b₂]) := by
```

#### `MagicSquared.Gaussian.P2QValuationObstruction.vp_p_eq_two_of_gcd_eq_p`

- **Source**: `MagicSquared/Gaussian/P2QValuationObstruction.lean` (`L499–L506`) · **Module**: `MagicSquared.Gaussian.P2QValuationObstruction` · **Owner**: `w4gauss-2`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `82f33b78a1fe4612…` (frozen) · **`.olean`**: `3,391,456` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Exact `p`-adic Valuation `vp p d = 2` for Pure `p`-Multiple Triangles on `c = p^2 * q`**:
Because `p` still divides the reduced hypotenuse `p * q` after dividing out `Nat.gcd A B = p`,
neither reduced leg `A / p` nor `B / p` is divisible by `p`, locking `vp p d = 2`! -/
theorem vp_p_eq_two_of_gcd_eq_p {p q A B : ℕ} {d : ℤ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (_hA : 0 < A)
    (hpy : A ^ 2 + B ^ 2 = (p ^ 2 * q) ^ 2) (hgcd : Nat.gcd A B = p)
    (hd0 : d ≠ 0) (hs : 2 * (A : ℤ) * B = |d|) :
    vp p d = 2 := by
```

#### `MagicSquared.Gaussian.P2QValuationObstruction.p2q_step_divisibility_and_obstructions`

- **Source**: `MagicSquared/Gaussian/P2QValuationObstruction.lean` (`L628–L661`) · **Module**: `MagicSquared.Gaussian.P2QValuationObstruction` · **Owner**: `w4gauss-2`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `82f33b78a1fe4612…` (frozen) · **`.olean`**: `3,391,456` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Joint `(vp_p, vp_q)` Step Valuation & Obstruction Theorem on `c = p^2 * q`**:
For ANY primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`, `IsMagicSquareOfSquares R.toSquare`)
with center root `R.r11 = p ^ 2 * q` (`p ≠ q` primes) and `R.toSquare = lucasSquare C u v`,
let `steps := [u, v, u + v, u - v]`:
1. **Forbidden joint `p * q`-step**: `∀ d ∈ steps, ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d)` and
   `∀ d ∈ steps, ¬ ((p * q : ℕ) : ℤ) ∣ d`;
2. **Exact step divisibility counts & mutual exclusion**:
   `steps.countP (p ∣ ·) = 1`, `steps.countP (q ∣ ·) = 1`, and
   `steps.countP (¬ p ∣ · ∧ ¬ q ∣ ·) = 2`;
3. **Forbidden `p^3` / `p^4` step (`p^2`-multiple excluded)**:
   `∀ d ∈ steps, ¬ (p : ℤ) ^ 3 ∣ d` and `∀ d ∈ steps, ¬ (p : ℤ) ^ 4 ∣ d`;
4. **Exact joint `(vp_p, vp_q)` valuation multiset**:
   `∃ vq : ℕ, 2 ≤ vq ∧ [(vp p u, vp q u), (vp p v, vp q v), (vp p (u + v), vp q (u + v)),
     (vp p (u - v), vp q (u - v))].Perm [(0, 0), (0, 0), (2, 0), (0, vq)]`;
5. **Exact `p`-adic valuation multiset**:
   `[vp p u, vp p v, vp p (u + v), vp p (u - v)].Perm [0, 0, 0, 2]`. -/
theorem p2q_step_divisibility_and_obstructions {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    let steps : List ℤ := [u, v, u + v, u - v]
    (∀ d ∈ steps, ¬ ((p : ℤ) ∣ d ∧ (q : ℤ) ∣ d)) ∧
    (∀ d ∈ steps, ¬ ((p * q : ℕ) : ℤ) ∣ d) ∧
    steps.countP (fun d => decide ((p : ℤ) ∣ d)) = 1 ∧
    steps.countP (fun d => decide ((q : ℤ) ∣ d)) = 1 ∧
    steps.countP (fun d => decide (¬ (p : ℤ) ∣ d ∧ ¬ (q : ℤ) ∣ d)) = 2 ∧
    (∀ d ∈ steps, ¬ (p : ℤ) ^ 3 ∣ d) ∧
    (∀ d ∈ steps, ¬ (p : ℤ) ^ 4 ∣ d) ∧
    (∃ vq : ℕ, 2 ≤ vq ∧
      [(vp p u, vp q u), (vp p v, vp q v),
       (vp p (u + v), vp q (u + v)), (vp p (u - v), vp q (u - v))].Perm
        [(0, 0), (0, 0), (2, 0), (0, vq)]) ∧
    [vp p u, vp p v, vp p (u + v), vp p (u - v)].Perm [0, 0, 0, 2] := by
```

#### `MagicSquared.Gaussian.PrimePowerImpossibility.no_magic_square_prime_power_center`

- **Source**: `MagicSquared/Gaussian/PrimePowerImpossibility.lean` (`L445–L450`) · **Module**: `MagicSquared.Gaussian.PrimePowerImpossibility` · **Owner**: `d3a-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `eee84fce425d0954…` (frozen) · **`.olean`**: `1,837,464` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Milestone A (`no_magic_square_prime_power_center`).**
No `3×3` magic square of 9 distinct positive squares has center entry `((p ^ k : ℕ) : ℤ) ^ 2`
for any prime `p` and exponent `k : ℕ`. -/
theorem no_magic_square_prime_power_center (p k : ℕ) (hp : Nat.Prime p)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2 := by
```

#### `MagicSquared.Gaussian.SemiprimeCenterImpossibility.no_magic_square_semiprime_center`

- **Source**: `MagicSquared/Gaussian/SemiprimeCenterImpossibility.lean` (`L398–L403`) · **Module**: `MagicSquared.Gaussian.SemiprimeCenterImpossibility` · **Owner**: `d3a-9`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `e1796b45543c5756…` (frozen) · **`.olean`**: `1,332,184` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Semiprime center impossibility (Milestone B).**
For **any** two primes `p, q : ℕ` (equal or distinct, split, inert, or `2`), no `3 × 3` magic
square of 9 distinct positive squares has center entry `((p * q : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_semiprime_center (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 := by
```

#### `MagicSquared.Gaussian.SemiprimeCenterImpossibility.no_magic_square_two_pow_inert_semiprime_center`

- **Source**: `MagicSquared/Gaussian/SemiprimeCenterImpossibility.lean` (`L493–L500`) · **Module**: `MagicSquared.Gaussian.SemiprimeCenterImpossibility` · **Owner**: `d3a-9`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `e1796b45543c5756…` (frozen) · **`.olean`**: `1,332,184` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Infinite `2 ^ a * m * p * q` family impossibility (Milestone B).**
For any `a, m : ℕ` where every prime dividing `m` satisfies `r % 4 = 3` and any primes `p, q : ℕ`,
no `3 × 3` magic square of 9 distinct positive squares has center `((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2`. -/
theorem no_magic_square_two_pow_inert_semiprime_center (a m p q : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2 := by
```

#### `MagicSquared.Gaussian.SingleSplitPrimeImpossibility.no_magic_square_at_most_one_prime_one_mod_four`

- **Source**: `MagicSquared/Gaussian/SingleSplitPrimeImpossibility.lean` (`L151–L157`) · **Module**: `MagicSquared.Gaussian.SingleSplitPrimeImpossibility` · **Owner**: `d346b-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `10da773a63817a70…` (frozen) · **`.olean`**: `558,840` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Single split-prime center impossibility (`ω_{1 mod 4}(c) ≥ 2`).**
For any `3 × 3` magic square of 9 distinct positive squares `S` with center `S.a11 = (c : ℤ) ^ 2`
(`0 < c`), `c` is divisible by at least two distinct primes `p₁ ≠ p₂` congruent to `1 (mod 4)`. -/
theorem no_magic_square_at_most_one_prime_one_mod_four (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) (c : ℕ) (_hc : 0 < c) (hcen : S.a11 = (c : ℤ) ^ 2) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ c ∧ p₂ ∣ c ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ≠ p₂ := by
```

#### `MagicSquared.Gaussian.ThreePrimeMagicStratification.orderedPythagoreanPairs_card_three_split_primes`

- **Source**: `MagicSquared/Gaussian/ThreePrimeMagicStratification.lean` (`L749–L763`) · **Module**: `MagicSquared.Gaussian.ThreePrimeMagicStratification` · **Owner**: `w4gauss-8` · **Frontier `P015`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8d349b30e9fc66c6…` (frozen) · **`.olean`**: `13,986,416` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Exact 7-Stratum Decomposition and `13`-Triangle Catalog (`c = p * q * r`)**:
For pairwise distinct split primes `p, q, r` (`≡ 1 mod 4`), the `7` proper divisor GCD strata of
`orderedPythagoreanPairs (p * q * r)` have exact sizes `4, 2, 2, 2, 1, 1, 1`, summing to `13`. -/
theorem orderedPythagoreanPairs_card_three_split_primes {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1) :
    (gcdStratumPairs (p * q * r) 1).card = 4 ∧
    (gcdStratumPairs (p * q * r) p).card = 2 ∧
    (gcdStratumPairs (p * q * r) q).card = 2 ∧
    (gcdStratumPairs (p * q * r) r).card = 2 ∧
    (gcdStratumPairs (p * q * r) (p * q)).card = 1 ∧
    (gcdStratumPairs (p * q * r) (p * r)).card = 1 ∧
    (gcdStratumPairs (p * q * r) (q * r)).card = 1 ∧
    (orderedPythagoreanPairs (p * q * r)).card = 13 := by
```

#### `MagicSquared.Gaussian.ThreePrimeMagicStratification.primitive_three_prime_magic_triangles_stratification`

- **Source**: `MagicSquared/Gaussian/ThreePrimeMagicStratification.lean` (`L994–L1027`) · **Module**: `MagicSquared.Gaussian.ThreePrimeMagicStratification` · **Owner**: `w4gauss-8` · **Frontier `P015`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8d349b30e9fc66c6…` (frozen) · **`.olean`**: `13,986,416` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Theorem (`primitive_three_prime_magic_triangles_stratification`)**:
On ANY primitive `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
`IsMagicSquareOfSquares R.toSquare`) with `R.r11 = p * q * r` (`p, q, r` pairwise distinct split
primes `≡ 1 mod 4`), there exist `4` magic Pythagorean triangles
`(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)` (`0 < pᵢ < qᵢ`, `pᵢ² + qᵢ² = (p * q * r)²`, pairwise
distinct `2 * pᵢ * qᵢ`, `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, `p₄ * q₄ = |p₁ * q₁ - p₂ * q₂|`) whose
leg-GCDs `G = [g₁, g₂, g₃, g₄]` satisfy:
1. Every `gᵢ` is a proper divisor in `[1, p, q, r, p * q, p * r, q * r]`;
2. `G.Pairwise Nat.Coprime` and `g₁ * g₂ * g₃ * g₄ ∣ p * q * r`;
3. `G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ 1` (**at most `1`** two-prime multiple);
4. `1 + G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ G.count 1`, so if `1` two-prime
   multiple occurs then **at least `2`** magic triangles are completely primitive (`gcd = 1`). -/
theorem primitive_three_prime_magic_triangles_stratification {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (_hp4 : p % 4 = 1) (_hq4 : q % 4 = 1) (_hr4 : r % 4 = 1)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hr11 : R.r11 = p * q * r) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      let G : List ℕ := [Nat.gcd p₁ q₁, Nat.gcd p₂ q₂, Nat.gcd p₃ q₃, Nat.gcd p₄ q₄]
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p * q * r) ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p * q * r) ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p * q * r) ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = (p * q * r) ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧ 2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
      (∀ g ∈ G, g ∈ [1, p, q, r, p * q, p * r, q * r]) ∧
      G.Pairwise Nat.Coprime ∧
      Nat.gcd p₁ q₁ * Nat.gcd p₂ q₂ * Nat.gcd p₃ q₃ * Nat.gcd p₄ q₄ ∣ p * q * r ∧
      G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ 1 ∧
      1 + G.countP (fun g => decide (g ∈ [p * q, p * r, q * r])) ≤ G.count 1 ∧
      ((∃ g ∈ G, g ∈ [p * q, p * r, q * r]) → 2 ≤ G.count 1) := by
```

#### `MagicSquared.Gaussian.UniversalPureLowerBound5000.pure_no_magic_square_center_le_10024`

- **Source**: `MagicSquared/Gaussian/UniversalPureLowerBound5000.lean` (`L970–L972`) · **Module**: `MagicSquared.Gaussian.UniversalPureLowerBound5000` · **Owner**: `w4d12-9` · **Frontier `P001`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `84a05e8ac7175581…` (frozen) · **`.olean`**: `2,584,528` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Pure-Kernel Universal Center Root Lower Bound (`10,024 < c`, i.e. `10,025 ≤ c`)**. -/
theorem pure_no_magic_square_center_le_10024 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 10024 < c :=
```

#### `MagicSquared.Gaussian.UniversalPureLowerBound5000.pure_center_entry_ge_100500625`

- **Source**: `MagicSquared/Gaussian/UniversalPureLowerBound5000.lean` (`L1002–L1004`) · **Module**: `MagicSquared.Gaussian.UniversalPureLowerBound5000` · **Owner**: `w4d12-9` · **Frontier `P001`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `84a05e8ac7175581…` (frozen) · **`.olean`**: `2,584,528` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Sharp pure-kernel center entry lower bound `100,500,625 ≤ S.a11` (`10025² = 100,500,625`). -/
theorem pure_center_entry_ge_100500625 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 100500625 ≤ S.a11 := by
```

### Division 4: Congruent Numbers & Elliptic Curves (`@lead-4`, 16 Flagship Declarations)

#### `MagicSquared.Elliptic.BiellipticTripleQuotients.perimeter_squares_four_bielliptic_triples`

- **Source**: `MagicSquared/Elliptic/BiellipticTripleQuotients.lean` (`L268–L287`) · **Module**: `MagicSquared.Elliptic.BiellipticTripleQuotients` · **Owner**: `w4d456-4` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `daad149cdb78cb9c…` (frozen) · **`.olean`**: `2,943,504` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Simultaneous 4-triple coupled bielliptic `[2]`-lift theorem for EVERY 8-of-9 missing-center
magic square (`AllDistinct` + `AllPerimeterPositiveSquares`). -/
theorem perimeter_squares_four_bielliptic_triples (C u v : ℤ)
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v)) :
    ∃ A₁ A₂ A₃ A₄ : ℤ,
      0 < C ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < A₄ ∧
      [(u : ℚ) ^ 2, (v : ℚ) ^ 2, ((u + v : ℤ) : ℚ) ^ 2, ((u - v : ℤ) : ℚ) ^ 2].Nodup ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₃ : ℚ) (halvingWInt A₁ A₂ A₃ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₃) ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₄ : ℚ) (halvingWInt A₁ A₂ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₄) ∧
      cubicDup ((u : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₃ A₄ : ℚ) (halvingWInt A₁ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₃ * A₄) ∧
      cubicDup ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₂ A₃ A₄ : ℚ) (halvingWInt A₂ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₂ : ℚ) * A₃ * A₄) := by
```

#### `MagicSquared.Elliptic.BiellipticTripleQuotients.magicSquare_four_bielliptic_triples`

- **Source**: `MagicSquared/Elliptic/BiellipticTripleQuotients.lean` (`L326–L344`) · **Module**: `MagicSquared.Elliptic.BiellipticTripleQuotients` · **Owner**: `w4d456-4` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `daad149cdb78cb9c…` (frozen) · **`.olean`**: `2,943,504` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Full 9-of-9 specialization: every `IsMagicSquareOfSquares (lucasSquare C u v)` induces the
coupled 4-triple bielliptic `[2]`-lift system with shared abscissa `C^2 = c^4`. -/
theorem magicSquare_four_bielliptic_triples (C u v : ℤ)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ∃ A₁ A₂ A₃ A₄ : ℤ,
      0 < C ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < A₄ ∧
      [(u : ℚ) ^ 2, (v : ℚ) ^ 2, ((u + v : ℤ) : ℚ) ^ 2, ((u - v : ℤ) : ℚ) ^ 2].Nodup ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₃ : ℚ) (halvingWInt A₁ A₂ A₃ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₃) ∧
      cubicDup ((u : ℚ) ^ 2) ((v : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₂ A₄ : ℚ) (halvingWInt A₁ A₂ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₂ * A₄) ∧
      cubicDup ((u : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₁ A₃ A₄ : ℚ) (halvingWInt A₁ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₁ : ℚ) * A₃ * A₄) ∧
      cubicDup ((v : ℚ) ^ 2) (((u + v : ℤ) : ℚ) ^ 2) (((u - v : ℤ) : ℚ) ^ 2)
        (halvingXInt (C ^ 2) A₂ A₃ A₄ : ℚ) (halvingWInt A₂ A₃ A₄ : ℚ) =
        ((C : ℚ) ^ 2, (A₂ : ℚ) * A₃ * A₄) := by
```

#### `MagicSquared.Elliptic.CongruentCurve.magic_square_to_four_congruent_curves`

- **Source**: `MagicSquared/Elliptic/CongruentCurve.lean` (`L133–L145`) · **Module**: `MagicSquared.Elliptic.CongruentCurve` · **Owner**: `d4a-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `5d841630b5666baf…` (frozen) · **`.olean`**: `959,504` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Any magic square of squares in Lucas form `lucasSquare ((c : ℤ)^2) u v` (`0 < c`) yields
non-2-torsion integral points sharing the square abscissa `X = (c : ℤ)^2` on the four congruent
number curves `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`, with all four steps nonzero and pairwise
distinct in absolute value. -/
theorem magic_square_to_four_congruent_curves (c : ℕ) (hc : 0 < c) (u v : ℤ)
    (h : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    ∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
      IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
      IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
      IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄ ∧
      [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].Nodup ∧
      u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0 := by
```

#### `MagicSquared.Elliptic.FourTorsionAbsence.no_rational_four_torsion_on_congruent_curve`

- **Source**: `MagicSquared/Elliptic/FourTorsionAbsence.lean` (`L189–L195`) · **Module**: `MagicSquared.Elliptic.FourTorsionAbsence` · **Owner**: `w4d456-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `075a06cb867841bd…` (frozen) · **`.olean`**: `642,944` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Classical Absence of Rational 4-Torsion on Congruent Number Curves.**
For every nonzero `d : ℚ` (`d ≠ 0`) and every rational point `(X, Y)` on
`E_d : Y^2 = X^3 - d^2 * X` with `Y ≠ 0`, the doubled point `(X2 d X Y, Y2 d X Y)` avoids all
three 2-torsion abscissas (`X2 ≠ 0`, `X2 ≠ d`, `X2 ≠ -d`) and has nonzero ordinate `Y2 ≠ 0`. -/
theorem no_rational_four_torsion_on_congruent_curve (d X Y : ℚ)
    (hd : d ≠ 0) (hcurve : OnCongruentCurveRat d X Y) (hY : Y ≠ 0) :
    X2 d X Y ≠ 0 ∧ X2 d X Y ≠ d ∧ X2 d X Y ≠ -d ∧ Y2 d X Y ≠ 0 := by
```

#### `MagicSquared.Elliptic.FourTorsionAbsence.no_higher_two_power_torsion_on_congruent_curve`

- **Source**: `MagicSquared/Elliptic/FourTorsionAbsence.lean` (`L331–L337`) · **Module**: `MagicSquared.Elliptic.FourTorsionAbsence` · **Owner**: `w4d456-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `075a06cb867841bd…` (frozen) · **`.olean`**: `642,944` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **`E_d(ℚ)[2^∞] = E_d(ℚ)[2]` (Zero 2-Power Torsion Beyond 2-Torsion).**
For `d ≠ 0`, there is no `n ≥ 1` and no non-2-torsion rational point `(X, Y)` on `E_d` whose
`2^n`-multiple `[2^n](X, Y)` lands in the 2-torsion subgroup. -/
theorem no_higher_two_power_torsion_on_congruent_curve (d : ℚ) (hd : d ≠ 0) :
    ¬ ∃ (n : ℕ) (X Y : ℚ), 1 ≤ n ∧ OnCongruentCurveRat d X Y ∧ Y ≠ 0 ∧
      ((iterDup d n (X, Y)).1 = 0 ∨ (iterDup d n (X, Y)).1 = d ∨
       (iterDup d n (X, Y)).1 = -d ∨ (iterDup d n (X, Y)).2 = 0) := by
```

#### `MagicSquared.Elliptic.InfiniteOrderTwoAdic.magic_square_four_curves_infinite_order`

- **Source**: `MagicSquared/Elliptic/InfiniteOrderTwoAdic.lean` (`L288–L300`) · **Module**: `MagicSquared.Elliptic.InfiniteOrderTwoAdic` · **Owner**: `w4d456-3` · **Frontier `P009`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `1ceef5637c51d39e…` (frozen) · **`.olean`**: `1,605,952` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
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
```

#### `MagicSquared.Elliptic.MasterPencilEllipticCurve.master_pencil_birational_inverse`

- **Source**: `MagicSquared/Elliptic/MasterPencilEllipticCurve.lean` (`L291–L298`) · **Module**: `MagicSquared.Elliptic.MasterPencilEllipticCurve` · **Owner**: `w4d456-2` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `095a229703f1b544…` (frozen) · **`.olean`**: `3,119,536` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Two-sided birational inverse theorem between `𝒬_{u,v} \ {(u^2, 0)}` and `E_{u,v} \ {P_∞}`
whenever `pencilVInf u v ≠ 0` (`AllDistinct`). -/
theorem master_pencil_birational_inverse {u v X W U V : ℚ}
    (hVinf : pencilVInf u v ≠ 0) (hX : X ≠ u ^ 2) (hU : U ≠ pencilUInf u v) :
    (quarticToCubic u v X W).1 ≠ pencilUInf u v ∧
      cubicToQuartic u v (quarticToCubic u v X W).1 (quarticToCubic u v X W).2 = (X, W) ∧
      (cubicToQuartic u v U V).1 ≠ u ^ 2 ∧
      quarticToCubic u v (cubicToQuartic u v U V).1 (cubicToQuartic u v U V).2 = (U, V) := by
```

#### `MagicSquared.Elliptic.MasterPencilEllipticCurve.quarticToCubic_selmer_coset_alignment`

- **Source**: `MagicSquared/Elliptic/MasterPencilEllipticCurve.lean` (`L327–L339`) · **Module**: `MagicSquared.Elliptic.MasterPencilEllipticCurve` · **Owner**: `w4d456-2` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `095a229703f1b544…` (frozen) · **`.olean`**: `3,119,536` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **2-Selmer Coset Alignment Theorem**: whenever `X - u^2 = w₁^2`, `X - v^2 = w₂^2`,
`X - (u + v)^2 = w₃^2`, and `X - (u - v)^2 = w₄^2` (`w₁ ≠ 0`), the image `(U, V) =
quarticToCubic u v X (w₁*w₂*w₃*w₄)` on `E_{u,v}(ℚ)` has the **exact same 2-descent square-classes**
`(U, U + L₁, U + L₂)` as the universal basepoint `P_∞ = (pencilUInf u v, pencilVInf u v)`. -/
theorem quarticToCubic_selmer_coset_alignment {u v X w₁ w₂ w₃ w₄ : ℚ}
    (hw₁ : w₁ ≠ 0)
    (h1 : X - u ^ 2 = w₁ ^ 2) (h2 : X - v ^ 2 = w₂ ^ 2)
    (h3 : X - (u + v) ^ 2 = w₃ ^ 2) (h4 : X - (u - v) ^ 2 = w₄ ^ 2) :
    let P := quarticToCubic u v X (w₁ * w₂ * w₃ * w₄)
    OnMasterPencilCubic u v P.1 P.2 ∧
      P.1 = pencilUInf u v * (w₂ / w₁) ^ 2 ∧
      P.1 + pencilL1 u v = (pencilUInf u v + pencilL1 u v) * (w₃ / w₁) ^ 2 ∧
      P.1 + pencilL2 u v = (pencilUInf u v + pencilL2 u v) * (w₄ / w₁) ^ 2 := by
```

#### `MagicSquared.Elliptic.PairwiseQuarticQuotients.perimeter_twenty_step_ratio_rays_excluded`

- **Source**: `MagicSquared/Elliptic/PairwiseQuarticQuotients.lean` (`L558–L567`) · **Module**: `MagicSquared.Elliptic.PairwiseQuarticQuotients` · **Owner**: `w4d456-5` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `0b42547e07bfe2e4…` (frozen) · **`.olean`**: `6,028,568` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **20 Infinite-Family Projective Step-Ratio Exclusions**: for any `lucasSquare C u v` with 8
positive perimeter squares (`C` need **not** be a square and `AllDistinct` is **not** assumed!)
and `(u, v) ≠ (0, 0)`, all 20 rays `dᵢ² = 9 dⱼ²` (including `[u : v] = [3 : 1]`) are impossible. -/
theorem perimeter_twenty_step_ratio_rays_excluded {C u v : ℤ}
    (hp : AllPerimeterPositiveSquares (lucasSquare C u v)) (huv : u ≠ 0 ∨ v ≠ 0) :
    u ≠ 3 * v ∧ u ≠ -3 * v ∧ 3 * u ≠ v ∧ 3 * u ≠ -v ∧
      2 * u ≠ 3 * v ∧ 2 * u ≠ -3 * v ∧ 3 * u ≠ 2 * v ∧ 3 * u ≠ -2 * v ∧
      u ≠ 4 * v ∧ u ≠ -4 * v ∧ 4 * u ≠ v ∧ 4 * u ≠ -v ∧
      4 * u ≠ 3 * v ∧ 4 * u ≠ -3 * v ∧ 3 * u ≠ 4 * v ∧ 3 * u ≠ -4 * v ∧
      u ≠ 2 * v ∧ u ≠ -2 * v ∧ 2 * u ≠ v ∧ 2 * u ≠ -v := by
```

#### `MagicSquared.Elliptic.PairwiseQuarticQuotients.magicSquare_twenty_step_ratio_rays_excluded`

- **Source**: `MagicSquared/Elliptic/PairwiseQuarticQuotients.lean` (`L605–L613`) · **Module**: `MagicSquared.Elliptic.PairwiseQuarticQuotients` · **Owner**: `w4d456-5` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `0b42547e07bfe2e4…` (frozen) · **`.olean`**: `6,028,568` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Direct 9-of-9 magic-square corollary: all 20 projective step-ratio rays (including the Lo Shu
ratio `u = 3 * v` and all 16 non-degenerate rays `[±3:1], [±3:2], [±4:1], [±4:3]`) are excluded. -/
theorem magicSquare_twenty_step_ratio_rays_excluded {C u v : ℤ}
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    u ≠ 3 * v ∧ u ≠ -3 * v ∧ 3 * u ≠ v ∧ 3 * u ≠ -v ∧
      2 * u ≠ 3 * v ∧ 2 * u ≠ -3 * v ∧ 3 * u ≠ 2 * v ∧ 3 * u ≠ -2 * v ∧
      u ≠ 4 * v ∧ u ≠ -4 * v ∧ 4 * u ≠ v ∧ 4 * u ≠ -v ∧
      4 * u ≠ 3 * v ∧ 4 * u ≠ -3 * v ∧ 3 * u ≠ 4 * v ∧ 3 * u ≠ -4 * v ∧
      u ≠ 2 * v ∧ u ≠ -2 * v ∧ 2 * u ≠ v ∧ 2 * u ≠ -v :=
```

#### `MagicSquared.Elliptic.SharedAbscissaCrossSyzygy.normalized_shared_abscissa_step_bounds`

- **Source**: `MagicSquared/Elliptic/SharedAbscissaCrossSyzygy.lean` (`L256–L261`) · **Module**: `MagicSquared.Elliptic.SharedAbscissaCrossSyzygy` · **Owner**: `w4d456-5` · **Frontier `P002`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8c7f8461816327bd…` (frozen) · **`.olean`**: `2,805,952` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Universal Shared-Abscissa Step Lower Bound**: for EVERY normalized Lucas pair `0 < v < u`
admitting `IsMagicSquareOfSquares (lucasSquare C u v)`, pure polynomial SOS + `MasterStepDivisor`
forces `409981 ≤ u`, `579801 ≤ u + v`, and `579802 ≤ C`. -/
theorem normalized_shared_abscissa_step_bounds {C u v : ℤ} (hv : 0 < v) (hvu : v < u)
    (hmag : IsMagicSquareOfSquares (lucasSquare C u v)) :
    409981 ≤ u ∧ 579801 ≤ u + v ∧ 579802 ≤ C := by
```

#### `MagicSquared.Elliptic.SharedAbscissaCrossSyzygy.congruent_witnesses_no_shared_abscissa_and_scaling_blowup`

- **Source**: `MagicSquared/Elliptic/SharedAbscissaCrossSyzygy.lean` (`L302–L312`) · **Module**: `MagicSquared.Elliptic.SharedAbscissaCrossSyzygy` · **Owner**: `w4d456-5` · **Frontier `P002`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8c7f8461816327bd…` (frozen) · **`.olean`**: `2,805,952` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Congruent-Quadruple Shared-Abscissa Impossibility & `(2880, 2016)` Scaling Blowup**:
1. None of `FourCongruentStepsWitness`'s normalized four-congruent-step quadruples `(13, 7)`,
   `(20, 14)`, or `(2880, 2016)` admits any integer center `C` forming `IsMagicSquareOfSquares`;
2. Even under arbitrary quadratic scaling `(k^2 * 2880, k^2 * 2016)` (`k ≠ 0`), any hypothetical
   shared-abscissa magic square forces `9,180,964,938,145 ∣ k` (`|k| ≥ 9,180,964,938,145`). -/
theorem congruent_witnesses_no_shared_abscissa_and_scaling_blowup :
    (∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C 13 7)) ∧
      (∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C 20 14)) ∧
      (∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C 2880 2016)) ∧
      (∀ C k : ℤ, IsMagicSquareOfSquares (lucasSquare C (k ^ 2 * 2880) (k ^ 2 * 2016)) →
        (9180964938145 : ℤ) ∣ k) := by
```

#### `MagicSquared.Elliptic.SimultaneousDualIsogenyLift.primitive_rootSquare_eight_even_sq_dual_lifts`

- **Source**: `MagicSquared/Elliptic/SimultaneousDualIsogenyLift.lean` (`L405–L416`) · **Module**: `MagicSquared.Elliptic.SimultaneousDualIsogenyLift` · **Owner**: `w4d456-2` · **Frontier `P002`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `a5d6d72a2fe725e4…` (frozen) · **`.olean`**: `2,848,384` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- On any primitive root square `R`, all eight integral dual lift abscissas `(z_k ± x_k)^2` are
divisible by `4` (and hence by `dualLift_ordinates_dvd_eight`, all eight ordinates by `8`). -/
theorem primitive_rootSquare_eight_even_sq_dual_lifts (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    (4 : ℤ) ∣ dualLiftPosX (R.r00 : ℤ) (R.r22 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r00 : ℤ) (R.r22 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftPosX (R.r02 : ℤ) (R.r20 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r02 : ℤ) (R.r20 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftPosX (R.r21 : ℤ) (R.r01 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r21 : ℤ) (R.r01 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftPosX (R.r12 : ℤ) (R.r10 : ℤ) ∧
      (4 : ℤ) ∣ dualLiftNegX (R.r12 : ℤ) (R.r10 : ℤ) := by
```

#### `MagicSquared.Elliptic.SimultaneousDualIsogenyLift.uncoupled_four_dual_curves_witness_2880_2016`

- **Source**: `MagicSquared/Elliptic/SimultaneousDualIsogenyLift.lean` (`L433–L445`) · **Module**: `MagicSquared.Elliptic.SimultaneousDualIsogenyLift` · **Owner**: `w4d456-2` · **Frontier `P002`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `a5d6d72a2fe725e4…` (frozen) · **`.olean`**: `2,848,384` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Uncoupled integral dual-lift benchmark on `(u, v) = (2880, 2016)` (`FourCongruentStepsWitness`):
all four dual curves `E'_{2880}, E'_{2016}, E'_{4896}, E'_{864}` admit explicit non-2-torsion
integral square-abscissa points mapping via `φ̂` onto uncoupled square abscissas `[82², 65², 145², 30²]`. -/
theorem uncoupled_four_dual_curves_witness_2880_2016 :
    AllDistinct (lucasSquare 0 2880 2016) ∧
      IsNonTwoTorsionDualInt 2880 (dualLiftPosX 62 98) (dualLiftPosY 82 62 98) ∧
      IsNonTwoTorsionDualInt 2016 (dualLiftPosX 47 79) (dualLiftPosY 65 47 79) ∧
      IsNonTwoTorsionDualInt (2880 + 2016) (dualLiftPosX 127 161) (dualLiftPosY 145 127 161) ∧
      IsNonTwoTorsionDualInt (2880 - 2016) (dualLiftPosX 6 42) (dualLiftPosY 30 6 42) ∧
      [(dualPhi 2880 (dualLiftPosX 62 98) (dualLiftPosY 82 62 98)).1,
       (dualPhi 2016 (dualLiftPosX 47 79) (dualLiftPosY 65 47 79)).1,
       (dualPhi (2880 + 2016) (dualLiftPosX 127 161) (dualLiftPosY 145 127 161)).1,
       (dualPhi (2880 - 2016) (dualLiftPosX 6 42) (dualLiftPosY 30 6 42)).1].Nodup := by
```

#### `MagicSquared.Elliptic.TriplicationAndSixTorsion.no_rational_six_torsion_on_congruent_curve`

- **Source**: `MagicSquared/Elliptic/TriplicationAndSixTorsion.lean` (`L326–L329`) · **Module**: `MagicSquared.Elliptic.TriplicationAndSixTorsion` · **Owner**: `w4d456-4` · **Frontier `P009`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `25aa0a4eede8daf9…` (frozen) · **`.olean`**: `1,251,184` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Explicit coordinate form of absence of rational 6-torsion on `E_d(ℚ)` (`d ≠ 0`). -/
theorem no_rational_six_torsion_on_congruent_curve (d X Y : ℚ)
    (hd : d ≠ 0) (hP : IsNonTwoTorsionPointRat d X Y) :
    tripleX d X Y ≠ 0 ∧ tripleX d X Y ≠ d ∧ tripleX d X Y ≠ -d ∧ tripleY d X Y ≠ 0 := by
```

#### `MagicSquared.Elliptic.TriplicationAndSixTorsion.no_two_pow_mul_three_torsion_on_congruent_curve`

- **Source**: `MagicSquared/Elliptic/TriplicationAndSixTorsion.lean` (`L334–L341`) · **Module**: `MagicSquared.Elliptic.TriplicationAndSixTorsion` · **Owner**: `w4d456-4` · **Frontier `P009`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `25aa0a4eede8daf9…` (frozen) · **`.olean`**: `1,251,184` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Absence of All `2^n * 3`-Torsion (`E_d(ℚ)[2^n * 3] = E_d(ℚ)[2]`).**
For every `d ≠ 0`, `n : ℕ`, and non-2-torsion point `(X, Y)` on `E_d(ℚ)`, `[2^n]([3](X, Y))`
remains strictly non-2-torsion (eliminating torsion orders `3, 6, 12, 24, ...` alongside `4, 8, ...`). -/
theorem no_two_pow_mul_three_torsion_on_congruent_curve (d : ℚ) (hd : d ≠ 0) (n : ℕ)
    (X Y : ℚ) (hP : IsNonTwoTorsionPointRat d X Y) :
    IsNonTwoTorsionPointRat d
      (iterDup d n (triplePoint d X Y)).1 (iterDup d n (triplePoint d X Y)).2 ∧
    (iterDup d n (triplePoint d X Y)).1 ∉ [(0 : ℚ), d, -d] := by
```

### Division 5: Algebraic Geometry & Near-Misses (`@lead-5`, 14 Flagship Declarations)

#### `MagicSquared.Geometry.AdjugateAndMagicInverse.adj3_and_invRat_never_magic_of_squares`

- **Source**: `MagicSquared/Geometry/AdjugateAndMagicInverse.lean` (`L350–L355`) · **Module**: `MagicSquared.Geometry.AdjugateAndMagicInverse` · **Owner**: `w4d456-11` · **Frontier `P005`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b19e50704c8619ec…` (frozen) · **`.olean`**: `3,252,064` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Inverse Disjointness Theorem**: For every `IsMagicSquareOfSquares S`, no integer scalar
multiple `(adj3 S).scale k` is an `IsMagicSquareOfSquares`, and no rational scalar multiple
`(invRat S).scale q` is an `IsMagicSquareOfRatSquares`. -/
theorem adj3_and_invRat_never_magic_of_squares (S : Square3x3) (h : IsMagicSquareOfSquares S) :
    (∀ k : ℤ, ¬ IsMagicSquareOfSquares ((adj3 S).scale k)) ∧
    (∀ q : ℚ, ¬ IsMagicSquareOfRatSquares ((invRat S).scale q)) := by
```

#### `MagicSquared.Geometry.EigenvalueDeterminantRigidity.magic_integer_eigenvalue_rigidity_tfae`

- **Source**: `MagicSquared/Geometry/EigenvalueDeterminantRigidity.lean` (`L260–L273`) · **Module**: `MagicSquared.Geometry.EigenvalueDeterminantRigidity` · **Owner**: `w4d456-8` · **Frontier `P005`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `40bb5e7f1789ea49…` (frozen) · **`.olean`**: `2,276,080` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Integer-Eigenvalue ↔ Determinant-Square Rigidity Theorem**:
For any `IsMagicSquareOfSquares S` (`S = lucasSquare C u v`), the following are equivalent:
1. `S` has an integer eigenvalue `μ ≠ 3 * C`,
2. `charPoly S` splits over `ℤ` as `(X - 3 * C) * (X - μ) * (X + μ)` with `0 < μ`,
3. `∃ m : ℤ, m ≠ 0 ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2`,
4. `∃ K : ℤ, -det3 S = 3 * K ^ 2` (`-det3 S` is `3` times a perfect square). -/
theorem magic_integer_eigenvalue_rigidity_tfae (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v) :
    ((∃ μ : ℤ, μ ≠ 3 * C ∧ IsEigenvalueInt S μ) ↔
      (∃ μ : ℤ, 0 < μ ∧ ∀ X : ℤ, charPoly S X = (X - 3 * C) * (X - μ) * (X + μ))) ∧
    ((∃ μ : ℤ, 0 < μ ∧ ∀ X : ℤ, charPoly S X = (X - 3 * C) * (X - μ) * (X + μ)) ↔
      (∃ m : ℤ, m ≠ 0 ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2)) ∧
    ((∃ m : ℤ, m ≠ 0 ∧ u ^ 2 - v ^ 2 = 3 * m ^ 2) ↔
      (∃ K : ℤ, -det3 S = 3 * K ^ 2)) := by
```

#### `MagicSquared.Geometry.EigenvalueDeterminantRigidity.magic_integer_eigenvalue_consequences`

- **Source**: `MagicSquared/Geometry/EigenvalueDeterminantRigidity.lean` (`L393–L406`) · **Module**: `MagicSquared.Geometry.EigenvalueDeterminantRigidity` · **Owner**: `w4d456-8` · **Frontier `P005`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `40bb5e7f1789ea49…` (frozen) · **`.olean`**: `2,276,080` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Arithmetic & `squarefreeCore = 3` Consequences of Integer Eigenvalues**:
Whenever `IsMagicSquareOfSquares S` (`S = lucasSquare C u v`) has a non-magic integer eigenvalue
`μ ≠ 3 * C`, one necessarily has `det3 S < 0`, `(72 : ℤ) ∣ μ`, `144 ≤ |μ|`, `|μ| < 2 * C`,
`(20736 : ℤ) ∣ lucasQuadDiscriminant u v`, and
`squarefreeCore ((u + v).natAbs * (u - v).natAbs) = 3`. -/
theorem magic_integer_eigenvalue_consequences (S : Square3x3) (C u v μ : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (hne : μ ≠ 3 * C) (heig : IsEigenvalueInt S μ) :
    det3 S < 0 ∧
    (72 : ℤ) ∣ μ ∧
    144 ≤ |μ| ∧
    |μ| < 2 * C ∧
    (20736 : ℤ) ∣ lucasQuadDiscriminant u v ∧
    squarefreeCore ((u + v).natAbs * (u - v).natAbs) = 3 := by
```

#### `MagicSquared.Geometry.FourByFourEulerMagicSquares.exists_4x4_magic_square_of_16_distinct_pos_squares`

- **Source**: `MagicSquared/Geometry/FourByFourEulerMagicSquares.lean` (`L423–L426`) · **Module**: `MagicSquared.Geometry.FourByFourEulerMagicSquares` · **Owner**: `w4d456-9`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `cb7bbfd49c72ea90…` (frozen) · **`.olean`**: `5,368,752` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Headline Theorem**: There exists a `4 × 4` magic square of 16 strictly distinct positive
squares (`M = 8515`). -/
theorem exists_4x4_magic_square_of_16_distinct_pos_squares :
    ∃ S : Square4x4, IsMagic4x4OfSquares S :=
```

#### `MagicSquared.Geometry.HigherMultimagic3x3.no_distinct_3x3_one_three_magic_square`

- **Source**: `MagicSquared/Geometry/HigherMultimagic3x3.lean` (`L145–L149`) · **Module**: `MagicSquared.Geometry.HigherMultimagic3x3` · **Owner**: `w4d456-10`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `721312d26d831d48…` (frozen) · **`.olean`**: `2,660,320` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **No Distinct 3×3 `(1, 3)`-Magic Square**: there does not exist a `3×3` integer square with
pairwise distinct entries whose 8 lines simultaneously have constant linear sum `M` and constant
cube sum `M3`. -/
theorem no_distinct_3x3_one_three_magic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M3 : ℤ, IsOneThreeMagicSum S M M3 := by
```

#### `MagicSquared.Geometry.HigherMultimagic3x3.no_distinct_3x3_trimagic_square`

- **Source**: `MagicSquared/Geometry/HigherMultimagic3x3.lean` (`L186–L189`) · **Module**: `MagicSquared.Geometry.HigherMultimagic3x3` · **Owner**: `w4d456-10`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `721312d26d831d48…` (frozen) · **`.olean`**: `2,660,320` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **No Distinct 3×3 Trimagic Square**: there does not exist a `3×3` integer square with pairwise
distinct entries that is trimagic (`IsTrimagicSum S M M2 M3`). -/
theorem no_distinct_3x3_trimagic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 M3 : ℤ, IsTrimagicSum S M M2 M3 := by
```

#### `MagicSquared.Geometry.LinkedGenusFiveQuotients.smooth_octic_ray_obstructed_of_square_or_double_step`

- **Source**: `MagicSquared/Geometry/LinkedGenusFiveQuotients.lean` (`L518–L529`) · **Module**: `MagicSquared.Geometry.LinkedGenusFiveQuotients` · **Owner**: `w4d456-8` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `1254663c52e77204…` (frozen) · **`.olean`**: `6,894,096` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Smooth Projective Step-Ray Obstruction Theorem**: for any non-degenerate base step pair
`(u₀, v₀)` (`AllDistinct (lucasSquare 0 u₀ v₀)`) where at least one of
`[u₀, v₀, u₀ + v₀, u₀ - v₀]` equals `± m ^ 2` or `± 2 * m ^ 2`, every quadratic-scaled fiber
`(u, v) = (u₀ * k ^ 2, v₀ * k ^ 2)` (`k ≠ 0`) defines a smooth genus-3 octic curve
(`0 < discSqProd (octicRoots u v)`) yet admits **zero** `IsMagicSquareOfSquares` solutions. -/
theorem smooth_octic_ray_obstructed_of_square_or_double_step (u₀ v₀ : ℤ)
    (hd₀ : AllDistinct (lucasSquare 0 u₀ v₀))
    (hobs : ∃ s₀ ∈ [u₀, v₀, u₀ + v₀, u₀ - v₀], ∃ m : ℤ,
      s₀ = m ^ 2 ∨ s₀ = -(m ^ 2) ∨ s₀ = 2 * m ^ 2 ∨ s₀ = -(2 * m ^ 2))
    (k : ℤ) (hk : k ≠ 0) :
    0 < discSqProd (octicRoots (u₀ * k ^ 2) (v₀ * k ^ 2)) ∧
    ∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C (u₀ * k ^ 2) (v₀ * k ^ 2)) := by
```

#### `MagicSquared.Geometry.LinkedGenusFiveQuotients.loShu_ray_smooth_yet_impossible`

- **Source**: `MagicSquared/Geometry/LinkedGenusFiveQuotients.lean` (`L562–L567`) · **Module**: `MagicSquared.Geometry.LinkedGenusFiveQuotients` · **Owner**: `w4d456-8` · **Wave-5 `P020`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `1254663c52e77204…` (frozen) · **`.olean`**: `6,894,096` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Lo Shu Projective Ray Corollary**: for every `k ≠ 0`, the Lo Shu step ray
`(u, v) = (3 * k ^ 2, k ^ 2)` has smooth genus-3 octic fiber (`0 < discSqProd (octicRoots u v)`)
yet admits **no** `IsMagicSquareOfSquares` for any `C : ℤ`. -/
theorem loShu_ray_smooth_yet_impossible (k : ℤ) (hk : k ≠ 0) :
    0 < discSqProd (octicRoots (3 * k ^ 2) (k ^ 2)) ∧
    ∀ C : ℤ, ¬ IsMagicSquareOfSquares (lucasSquare C (3 * k ^ 2) (k ^ 2)) := by
```

#### `MagicSquared.Geometry.MissingCenterCongruentBridge.kummer_phi_lift_iff_nine_of_nine`

- **Source**: `MagicSquared/Geometry/MissingCenterCongruentBridge.lean` (`L447–L460`) · **Module**: `MagicSquared.Geometry.MissingCenterCongruentBridge` · **Owner**: `w4d12-10` · **Frontier `P006`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `ecc646c1cfbaf703…` (frozen) · **`.olean`**: `3,436,904` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Exact 2-Isogeny Kummer Separation (`8-of-9` vs `9-of-9`)**: Given a distinct 8-of-9
missing-center grid `lucasSquare C u v` and ANY antipodal pair `C - d = s^2`, `C + d = r^2`
(`d ≠ 0`, `0 < r`, `0 < s`), the dual preimage `Q = (C * (r + s)^2, 2 * C^2 * (r + s)^2)` lifts
further under `phi : E_{C * d} → E'_{C * d}` **iff `IsPosSquare C`, iff `lucasSquare C u v` is a
full 9-of-9 `IsMagicSquareOfSquares`**! -/
theorem kummer_phi_lift_iff_nine_of_nine {C u v d r s : ℤ}
    (hdist : AllDistinct (lucasSquare C u v))
    (hperim : AllPerimeterPositiveSquares (lucasSquare C u v))
    (hd : d ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hm : C - d = s ^ 2) (hp : C + d = r ^ 2) :
    let d_tw : ℚ := (C * d : ℤ)
    let Q : ℚ × ℚ := ((C : ℚ) * ((r : ℚ) + s) ^ 2, 2 * (C : ℚ) ^ 2 * ((r : ℚ) + s) ^ 2)
    ((∃ X Y : ℚ, OnCongruentCurveRat d_tw X Y ∧ X ≠ 0 ∧ phi d_tw X Y = Q) ↔ IsPosSquare C) ∧
    (IsPosSquare C ↔ IsMagicSquareOfSquares (lucasSquare C u v)) := by
```

#### `MagicSquared.Geometry.MissingCenterEightSquares.allPerimeterPositiveSquares_lucas_iff_four_center_two_squares`

- **Source**: `MagicSquared/Geometry/MissingCenterEightSquares.lean` (`L357–L375`) · **Module**: `MagicSquared.Geometry.MissingCenterEightSquares` · **Owner**: `w4d456-12`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `9fa5e86036ca5846…` (frozen) · **`.olean`**: `4,462,728` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Gaussian Norm / Two-Square Reduction**: `AllPerimeterPositiveSquares (lucasSquare C u v)` holds
if and only if `C` itself admits 4 sum-of-two-squares decompositions `C = p_k ^ 2 + q_k ^ 2` with
`0 < q_k + p_k`, `0 < q_k - p_k`, `u = 2 * p₁ * q₁`, `v = 2 * p₂ * q₂`,
`p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂`. -/
theorem allPerimeterPositiveSquares_lucas_iff_four_center_two_squares (C u v : ℤ) :
    AllPerimeterPositiveSquares (lucasSquare C u v) ↔
      ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℤ,
        0 < q₁ + p₁ ∧ 0 < q₁ - p₁ ∧
        0 < q₂ + p₂ ∧ 0 < q₂ - p₂ ∧
        0 < q₃ + p₃ ∧ 0 < q₃ - p₃ ∧
        0 < q₄ + p₄ ∧ 0 < q₄ - p₄ ∧
        p₁ ^ 2 + q₁ ^ 2 = C ∧
        p₂ ^ 2 + q₂ ^ 2 = C ∧
        p₃ ^ 2 + q₃ ^ 2 = C ∧
        p₄ ^ 2 + q₄ ^ 2 = C ∧
        u = 2 * p₁ * q₁ ∧
        v = 2 * p₂ * q₂ ∧
        p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
        p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
```

#### `MagicSquared.Geometry.MissingCenterEightSquares.exists_primitive_six_of_nine_nonSquare_center`

- **Source**: `MagicSquared/Geometry/MissingCenterEightSquares.lean` (`L624–L636`) · **Module**: `MagicSquared.Geometry.MissingCenterEightSquares` · **Owner**: `w4d456-12`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `9fa5e86036ca5846…` (frozen) · **`.olean`**: `4,462,728` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Existence of a primitive `3×3` magic square of 9 distinct positive integers with non-square
center (`¬ IsSquareInt S.a11`) and 6 positive-square perimeter entries (`missingCenter1105`). -/
theorem exists_primitive_six_of_nine_nonSquare_center :
    ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      IsPrimitiveIntSquare S ∧
      ¬ IsSquareInt S.a11 ∧
      IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧
      IsPosSquare S.a10 ∧ IsPosSquare S.a12 ∧
      IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧
      ¬ IsSquareInt S.a00 ∧ ¬ IsSquareInt S.a22 := by
```

#### `MagicSquared.Geometry.NoBimagic3x3.no_distinct_3x3_bimagic_square`

- **Source**: `MagicSquared/Geometry/NoBimagic3x3.lean` (`L159–L162`) · **Module**: `MagicSquared.Geometry.NoBimagic3x3` · **Owner**: `d5-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `3df51f08d695624d…` (frozen) · **`.olean`**: `996,800` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **No Distinct 3×3 Bimagic Square**: there does not exist a `3×3` integer square with pairwise
distinct entries that is simultaneously magic on entries (`M`) and magic on squared entries (`M2`). -/
theorem no_distinct_3x3_bimagic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2 := by
```

#### `MagicSquared.Geometry.NonSquareCenterNearMissGeometry.nonSquareSixFamily_ratio_strictMono`

- **Source**: `MagicSquared/Geometry/NonSquareCenterNearMissGeometry.lean` (`L570–L574`) · **Module**: `MagicSquared.Geometry.NonSquareCenterNearMissGeometry` · **Owner**: `w4d456-12` · **Wave-5 `P021`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8156423dbeb429ae…` (frozen) · **`.olean`**: `4,280,824` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Strict Step-to-Center Ratio Monotonicity**: for `t₁ < t₂`,
`u(t₁) * C(t₂) < u(t₂) * C(t₁)` by exact three-stage polynomial cross-multiplication. -/
theorem nonSquareSixFamily_ratio_strictMono {t₁ t₂ : ℕ} (hlt : t₁ < t₂) :
    polyStepUM (familyParam t₁) * polyCenterM (familyParam t₂) <
      polyStepUM (familyParam t₂) * polyCenterM (familyParam t₁) :=
```

#### `MagicSquared.Geometry.NonSquareCenterNearMissGeometry.nonSquareSixFamily_not_proportional`

- **Source**: `MagicSquared/Geometry/NonSquareCenterNearMissGeometry.lean` (`L588–L594`) · **Module**: `MagicSquared.Geometry.NonSquareCenterNearMissGeometry` · **Owner**: `w4d456-12` · **Wave-5 `P021`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8156423dbeb429ae…` (frozen) · **`.olean`**: `4,280,824` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Pairwise Scaling / Projective Inequivalence Across the Infinite Family**:
no two distinct members `nonSquareSixFamily t₁` and `nonSquareSixFamily t₂` (`t₁ ≠ t₂`) share a
nonzero integer scaling `α * a11(t₁) = β * a11(t₂)` and `α * a22(t₁) = β * a22(t₂)`. -/
theorem nonSquareSixFamily_not_proportional {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂)
    (α β : ℤ) (hα : α ≠ 0)
    (hc : α * (nonSquareSixFamily t₁).a11 = β * (nonSquareSixFamily t₂).a11)
    (hd : α * (nonSquareSixFamily t₁).a22 = β * (nonSquareSixFamily t₂).a22) : False := by
```

### Division 6: Infinite Descent & Subfamilies (`@lead-6`, 17 Flagship Declarations)

#### `MagicSquared.Descent.AlgebraicEnvelopeLowerBound.algebraic_center_root_ge_5125`

- **Source**: `MagicSquared/Descent/AlgebraicEnvelopeLowerBound.lean` (`L535–L538`) · **Module**: `MagicSquared.Descent.AlgebraicEnvelopeLowerBound` · **Owner**: `w4d456-18` · **Frontier `P012`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `0a0e7702f4a08c1b…` (frozen) · **`.olean`**: `2,745,600` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Zero-Search Universal Center Root Lower Bound (`5,125 ≤ c`).** -/
theorem algebraic_center_root_ge_5125 (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) :
    5125 ≤ c := by
```

#### `MagicSquared.Descent.BarningPellTreeAndDescent.perimeterRootProd_sq_eq_octic_product`

- **Source**: `MagicSquared/Descent/BarningPellTreeAndDescent.lean` (`L425–L432`) · **Module**: `MagicSquared.Descent.BarningPellTreeAndDescent` · **Owner**: `w4d456-18` · **Wave-5 `P019`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `1de8ed7cd822deef…` (frozen) · **`.olean`**: `5,209,296` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Quot.sound`, `propext`]

```lean
/-- **Genus-3 Octic Hyperelliptic Curve Realization.**
On any `RootSquare3x3` with `R.toSquare = lucasSquare C u v`, the perimeter root product
`Y = perimeterRootProd R` satisfies `Y ^ 2 = ∏_{k=1}^4 (C ^ 2 - d_k ^ 2)`. -/
theorem perimeterRootProd_sq_eq_octic_product (R : RootSquare3x3) (C u v : ℤ)
    (hluc : R.toSquare = lucasSquare C u v) :
    (perimeterRootProd R : ℤ) ^ 2 =
      (C ^ 2 - u ^ 2) * (C ^ 2 - v ^ 2) *
        (C ^ 2 - (u + v) ^ 2) * (C ^ 2 - (u - v) ^ 2) := by
```

#### `MagicSquared.Descent.BarningPellTreeAndDescent.entryProd_strict_height_bounds`

- **Source**: `MagicSquared/Descent/BarningPellTreeAndDescent.lean` (`L519–L523`) · **Module**: `MagicSquared.Descent.BarningPellTreeAndDescent` · **Owner**: `w4d456-18` · **Wave-5 `P019`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `1de8ed7cd822deef…` (frozen) · **`.olean`**: `5,209,296` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Sharp Two-Sided Multiplicative Height Bounds (`C * (2C - 1) ^ 4 < entryProd S < C ^ 9`).**
For every `3 × 3` magic square of distinct positive squares `S`, its 9-entry product strictly
satisfies `S.a11 * (2 * S.a11 - 1) ^ 4 < entryProd S` and `entryProd S < S.a11 ^ 9`. -/
theorem entryProd_strict_height_bounds (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 * (2 * S.a11 - 1) ^ 4 < entryProd S ∧ entryProd S < S.a11 ^ 9 := by
```

#### `MagicSquared.Descent.EdgeMissingEightOfNineObstructions.pure_edgeMissing_center_root_gt_1524`

- **Source**: `MagicSquared/Descent/EdgeMissingEightOfNineObstructions.lean` (`L808–L815`) · **Module**: `MagicSquared.Descent.EdgeMissingEightOfNineObstructions` · **Owner**: `w4d456-17` · **Frontier `P010`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `56cba1df12c58457…` (frozen) · **`.olean`**: `5,702,128` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Pure-kernel universal lower bound `1524 < c` (`S.a11 ≥ 2,325,625`, `M ≥ 6,976,875`)** for
every Edge-Missing 8-of-9 magic square (`p₀ ∈ edgeOrbit`)! -/
theorem pure_edgeMissing_center_root_gt_1524
    {S : Square3x3} {p₀ : CellPos} (hp₀ : p₀ ∈ edgeOrbit)
    (hS : IsEightOfNineMissingAt S p₀) :
    (∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1524 < c) ∧
    2325625 ≤ S.a11 ∧
    (∀ M : ℤ, IsMagicSum S M → 6976875 ≤ M) := by
```

#### `MagicSquared.Descent.EdgeMissingEightOfNineObstructions.oppEdgeMissing_seven_squares_obstructions`

- **Source**: `MagicSquared/Descent/EdgeMissingEightOfNineObstructions.lean` (`L833–L841`) · **Module**: `MagicSquared.Descent.EdgeMissingEightOfNineObstructions` · **Owner**: `w4d456-17` · **Frontier `P010`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `56cba1df12c58457…` (frozen) · **`.olean`**: `5,702,128` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Same universal obstructions and `1524 < c` bound on `IsOppEdgeMissingSevenSquares`. -/
theorem oppEdgeMissing_seven_squares_obstructions (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hopp : IsOppEdgeMissingSevenSquares S) :
    (∀ a m p k : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p →
      S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2) ∧
    (∀ a m p q : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p → Nat.Prime q →
      S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2) ∧
    (∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1524 < c) ∧
    2325625 ≤ S.a11 := by
```

#### `MagicSquared.Descent.EulerCubicThreeAP.euler_no_nontrivial_three_ap_cubes`

- **Source**: `MagicSquared/Descent/EulerCubicThreeAP.lean` (`L698–L701`) · **Module**: `MagicSquared.Descent.EulerCubicThreeAP` · **Owner**: `w4d78-9` · **Frontier `P007`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `7385ac81e7100a04…` (frozen) · **`.olean`**: `4,353,984` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Euler's Cubic 3-AP Theorem (1770)**: no three integers `x, y, z` with `y ≠ 0` and `x ≠ z`
satisfy `x ^ 3 + z ^ 3 = 2 * y ^ 3`. -/
theorem euler_no_nontrivial_three_ap_cubes (x y z : ℤ) (hy : y ≠ 0) (hxz : x ≠ z) :
    x ^ 3 + z ^ 3 ≠ 2 * y ^ 3 := by
```

#### `MagicSquared.Descent.FermatDiffFourth.not_fermat_diff_42`

- **Source**: `MagicSquared/Descent/FermatDiffFourth.lean` (`L234–L237`) · **Module**: `MagicSquared.Descent.FermatDiffFourth` · **Owner**: `d6a-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `a319fb33e1e7d65c…` (frozen) · **`.olean`**: `613,648` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Fermat's theorem on the difference of two fourth powers: for nonzero integers
`a`, `b`, `c`, `a ^ 4 - b ^ 4 ≠ c ^ 2`. -/
theorem not_fermat_diff_42 (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 := by
```

#### `MagicSquared.Descent.FourthPowerSubpatternBounds.four_mul_power_entries_length_le_four`

- **Source**: `MagicSquared/Descent/FourthPowerSubpatternBounds.lean` (`L306–L310`) · **Module**: `MagicSquared.Descent.FourthPowerSubpatternBounds` · **Owner**: `w4d456-15` · **Frontier `P007`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `48ae28978908e30e…` (frozen) · **`.olean`**: `1,507,280` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- `(4 * k)`-th power generalization (`1 ≤ k`): any `Nodup` list of positive `(4 * k)`-th power
entries of `S` has length **at most `4`**. -/
theorem four_mul_power_entries_length_le_four (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (k : ℕ) (_hk : 1 ≤ k) (L : List ℤ) (hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ S.toList)
    (hpow : ∀ x ∈ L, IsPosPower (4 * k) x) : L.length ≤ 4 := by
```

#### `MagicSquared.Descent.FourthPowerSubpatternBounds.fourth_power_filter_and_complement_bounds`

- **Source**: `MagicSquared/Descent/FourthPowerSubpatternBounds.lean` (`L322–L326`) · **Module**: `MagicSquared.Descent.FourthPowerSubpatternBounds` · **Owner**: `w4d456-15` · **Frontier `P007`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `48ae28978908e30e…` (frozen) · **`.olean`**: `1,507,280` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **At Least `5` of the `9` Entries Are Non-Fourth-Powers.**
In any `IsMagicSquareOfSquares S`, filtering `S.toList` leaves at most `4` positive fourth powers
and at least `5` strictly non-fourth-power positive squares. -/
theorem fourth_power_filter_and_complement_bounds (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    letI := Classical.decPred IsPosFourthPower
```

#### `MagicSquared.Descent.GlobalDescentInvariants.no_shared_square_preimage_abscissa`

- **Source**: `MagicSquared/Descent/GlobalDescentInvariants.lean` (`L445–L452`) · **Module**: `MagicSquared.Descent.GlobalDescentInvariants` · **Owner**: `w4d456-17` · **Wave-5 `P019`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `a673c194a81f44c9…` (frozen) · **`.olean`**: `3,523,824` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Universal `[4]`-Level Shared-Square-Abscissa Obstruction**: Across *all* rational `[2]`-preimages
(positive or negative, covering all `4 ^ 4 = 256` Klein-four branch choices), no two curves `E_{d₁}`,
`E_{d₂}` (`d₁ ^ 2 ≠ d₂ ^ 2`) can have `[2]`-preimages of `c ^ 2` sharing a rational square abscissa `r ^ 2`! -/
theorem no_shared_square_preimage_abscissa {d₁ d₂ r Y₁ Y₂ c : ℚ}
    (hd_ne : d₁ ^ 2 ≠ d₂ ^ 2)
    (hc₁ : OnCongruentCurveRat d₁ (r ^ 2) Y₁) (hY₁ : Y₁ ≠ 0)
    (hc₂ : OnCongruentCurveRat d₂ (r ^ 2) Y₂) (hY₂ : Y₂ ≠ 0)
    (hdub₁ : X2 d₁ (r ^ 2) Y₁ = c ^ 2) (hdub₂ : X2 d₂ (r ^ 2) Y₂ = c ^ 2) : False := by
```

#### `MagicSquared.Descent.GlobalDescentInvariants.abscissa_splitting_obstruction`

- **Source**: `MagicSquared/Descent/GlobalDescentInvariants.lean` (`L753–L790`) · **Module**: `MagicSquared.Descent.GlobalDescentInvariants` · **Owner**: `w4d456-17` · **Wave-5 `P019`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `a673c194a81f44c9…` (frozen) · **`.olean`**: `3,523,824` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **The Abscissa-Splitting Obstruction Theorem (`abscissa_splitting_obstruction`)**:
For any normalized `R : RootSquare3x3` (`R.AllPos`, `R.toSquare = lucasSquare C u v`, `0 < v < u`,
`u ≠ 2 * v`) with `c = R.r11`:
1. **Exact Leg & Cross-Difference Formulas**: `canonHalfX_k R = 2 * legQ_k R * (c + legQ_k R)`,
   `compHalfX_k R = 2 * legP_k R * (c + legP_k R)`, and `X_i - X_j = 2 * (q_i - q_j) * (c + q_i + q_j)`;
2. **Strict Anti-Monotone Ordering of `canonHalfX_k` in `d_k` & Dual Monotone Ordering of `compHalfX_k`**:
   `2 * c ^ 2 < X₃ < X₁ < X₂ < 4 * c ^ 2`, `2 * c ^ 2 < X₃ < X₁ < X₄ < 4 * c ^ 2`,
   `(2 * v < u → X₄ < X₂)`, `(u < 2 * v → X₂ < X₄)`, `4 * c < X₂ - X₃`, and
   `0 < X'₂ < X'₁ < X'₃`, `0 < X'₄ < X'₁ < X'₃`;
3. **Complete 8-Element Positive `[2]`-Preimage Distinctness**:
   all eight positive integral `[2]`-preimage abscissas
   `[canonHalfX1 R, canonHalfX2 R, canonHalfX3 R, canonHalfX4 R,
     compHalfX1 R, compHalfX2 R, compHalfX3 R, compHalfX4 R]` are strictly pairwise distinct (`Nodup`). -/
theorem abscissa_splitting_obstruction (R : RootSquare3x3) (C u v : ℤ)
    (hpos : R.AllPos) (hluc : R.toSquare = lucasSquare C u v)
    (hv : 0 < v) (hvu : v < u) (hu2v : u ≠ 2 * v) :
    (canonHalfX1 R = 2 * (legQ1 R : ℤ) * ((R.r11 : ℤ) + legQ1 R) ∧
     canonHalfX2 R = 2 * (legQ2 R : ℤ) * ((R.r11 : ℤ) + legQ2 R) ∧
     canonHalfX3 R = 2 * (legQ3 R : ℤ) * ((R.r11 : ℤ) + legQ3 R) ∧
     canonHalfX4 R = 2 * (legQ4 R : ℤ) * ((R.r11 : ℤ) + legQ4 R) ∧
     compHalfX1 R = 2 * (legP1 R : ℤ) * ((R.r11 : ℤ) + legP1 R) ∧
     compHalfX2 R = 2 * (legP2 R : ℤ) * ((R.r11 : ℤ) + legP2 R) ∧
     compHalfX3 R = 2 * (legP3 R : ℤ) * ((R.r11 : ℤ) + legP3 R) ∧
     compHalfX4 R = 2 * (legP4 R : ℤ) * ((R.r11 : ℤ) + legP4 R)) ∧
    (canonHalfX1 R - canonHalfX2 R = 2 * ((legQ1 R : ℤ) - legQ2 R) * ((R.r11 : ℤ) + legQ1 R + legQ2 R) ∧
     canonHalfX1 R - canonHalfX3 R = 2 * ((legQ1 R : ℤ) - legQ3 R) * ((R.r11 : ℤ) + legQ1 R + legQ3 R) ∧
     canonHalfX2 R - canonHalfX3 R = 2 * ((legQ2 R : ℤ) - legQ3 R) * ((R.r11 : ℤ) + legQ2 R + legQ3 R) ∧
     canonHalfX4 R - canonHalfX1 R = 2 * ((legQ4 R : ℤ) - legQ1 R) * ((R.r11 : ℤ) + legQ4 R + legQ1 R)) ∧
    (2 * (R.r11 : ℤ) ^ 2 < canonHalfX3 R ∧ canonHalfX3 R < canonHalfX1 R ∧
     canonHalfX1 R < canonHalfX2 R ∧ canonHalfX2 R < 4 * (R.r11 : ℤ) ^ 2 ∧
     canonHalfX1 R < canonHalfX4 R ∧ canonHalfX4 R < 4 * (R.r11 : ℤ) ^ 2 ∧
     (2 * v < u → canonHalfX4 R < canonHalfX2 R) ∧
     (u < 2 * v → canonHalfX2 R < canonHalfX4 R) ∧
     4 * (R.r11 : ℤ) < canonHalfX2 R - canonHalfX3 R) ∧
    (0 < compHalfX2 R ∧ compHalfX2 R < compHalfX1 R ∧ compHalfX1 R < compHalfX3 R ∧
     0 < compHalfX4 R ∧ compHalfX4 R < compHalfX1 R) ∧
    [canonHalfX1 R, canonHalfX2 R, canonHalfX3 R, canonHalfX4 R,
     compHalfX1 R, compHalfX2 R, compHalfX3 R, compHalfX4 R].Nodup := by
```

#### `MagicSquared.Descent.MagicSquareOfFourthPowersImpossible.no_magic_square_of_fourth_powers`

- **Source**: `MagicSquared/Descent/MagicSquareOfFourthPowersImpossible.lean` (`L148–L151`) · **Module**: `MagicSquared.Descent.MagicSquareOfFourthPowersImpossible` · **Owner**: `d346b-6`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `5be8c6e22050e944…` (frozen) · **`.olean`**: `275,144` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Impossibility of a 3×3 Magic Square of Fourth Powers.**
There does not exist a `3 × 3` magic square of 9 pairwise distinct positive fourth powers. -/
theorem no_magic_square_of_fourth_powers :
    ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveFourthPowers S := by
```

#### `MagicSquared.Descent.NoDoubleSquareStep.no_step_is_double_square`

- **Source**: `MagicSquared/Descent/NoDoubleSquareStep.lean` (`L161–L168`) · **Module**: `MagicSquared.Descent.NoDoubleSquareStep` · **Owner**: `d6a-2`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `4f4710b719781291…` (frozen) · **`.olean`**: `526,856` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **No Double-Square Step Theorem.**
In any `3×3` magic square of distinct positive squares `S = lucasSquare C u v`,
none of the four step magnitudes `u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs`
can equal `2 * w²` for any `w : ℕ`. -/
theorem no_step_is_double_square (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ 2 * w ^ 2 := by
```

#### `MagicSquared.Descent.NoEqualStepSquarefreeCores.no_twist_pattern_AABB_rat`

- **Source**: `MagicSquared/Descent/NoEqualStepSquarefreeCores.lean` (`L388–L394`) · **Module**: `MagicSquared.Descent.NoEqualStepSquarefreeCores` · **Owner**: `w4d456-14`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `e4f11b73d5509329…` (frozen) · **`.olean`**: `784,160` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Signed `ℚ^*/(ℚ^*)^2` Twist-Class `(A, A, B, B)` Impossibility Theorem.**
The four steps `(u, v, u + v, u - v)` cannot lie in one (`A = B`) or two (`A ≠ B`)
`ℚ^*/(ℚ^*)^2` twist classes of pattern `(A, A, B, B)`. -/
theorem no_twist_pattern_AABB_rat (C u v : ℤ)
    (hS : IsMagicSquareOfSquares (lucasSquare C u v)) :
    ¬ ∃ A B : ℚ, SameTwistClassRat A (u : ℚ) ∧ SameTwistClassRat A (v : ℚ) ∧
        SameTwistClassRat B ((u : ℚ) + (v : ℚ)) ∧ SameTwistClassRat B ((u : ℚ) - (v : ℚ)) := by
```

#### `MagicSquared.Descent.NoSquareStep.no_step_is_square`

- **Source**: `MagicSquared/Descent/NoSquareStep.lean` (`L137–L144`) · **Module**: `MagicSquared.Descent.NoSquareStep` · **Owner**: `d346b-4`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `c0ff3e3f6b8d5288…` (frozen) · **`.olean`**: `452,656` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **No Square Step Theorem.**
In any `3 × 3` magic square of distinct positive squares `S = lucasSquare C u v`,
none of the four step magnitudes `u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs`
can equal `w ^ 2` for any `w : ℕ`. -/
theorem no_step_is_square (S : Square3x3) (C u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hL : S = lucasSquare C u v)
    (d : ℕ) (hd : d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]) (w : ℕ) :
    d ≠ w ^ 2 := by
```

#### `MagicSquared.Descent.ReducedPellAndDuplicationHeight.two_prime_power_antipodal_gcds_perm_and_height`

- **Source**: `MagicSquared/Descent/ReducedPellAndDuplicationHeight.lean` (`L725–L747`) · **Module**: `MagicSquared.Descent.ReducedPellAndDuplicationHeight` · **Owner**: `w4d456-16` · **Wave-5 `P019`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `f70a73c066397450…` (frozen) · **`.olean`**: `5,896,696` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Universal Two-Prime-Power `[1, 1, p ^ i, q ^ j]` Permutation & Weil Height Theorem (`∀ a, b ≥ 1`)**:
In any primitive magic square of squares `R` with `R.r11 = p ^ a * q ^ b` (`p ≠ q` primes,
`1 ≤ a`, `1 ≤ b`), there exist `1 ≤ i ≤ a` and `1 ≤ j ≤ b` with `¬ (i = a ∧ j = b)` such that:
1. `(antipodalGCDList R).Perm [1, 1, p ^ i, q ^ j]`;
2. `(antipodalGCDList R).prod = p ^ i * q ^ j` and `(antipodalGCDList R).sum = p ^ i + q ^ j + 2`;
3. `4096 * p ^ (2 * i) * q ^ (2 * j) ∣ (u * v * (u + v) * (u - v)).natAbs`;
4. `(p ^ (a - i) * q ^ (b - j)) ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R` and
   `5 ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R`. -/
theorem two_prime_power_antipodal_gcds_perm_and_height {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b) :
    let u := R.toSquare.a22 - R.toSquare.a11
    let v := R.toSquare.a20 - R.toSquare.a11
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ a ∧ 1 ≤ j ∧ j ≤ b ∧ ¬ (i = a ∧ j = b) ∧
      (antipodalGCDList R).Perm [1, 1, p ^ i, q ^ j] ∧
      (antipodalGCDList R).prod = p ^ i * q ^ j ∧
      (antipodalGCDList R).sum = p ^ i + q ^ j + 2 ∧
      ((antipodalGCDList R).map (R.r11 / ·)).Perm
        [p ^ a * q ^ b, p ^ a * q ^ b, p ^ (a - i) * q ^ b, p ^ a * q ^ (b - j)] ∧
      4096 * p ^ (2 * i) * q ^ (2 * j) ∣ (u * v * (u + v) * (u - v)).natAbs ∧
      (p ^ (a - i) * q ^ (b - j)) ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R ∧
      5 ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R := by
```

#### `MagicSquared.Descent.ReducedPellAndDuplicationHeight.p_sq_q_reduced_pell_and_height`

- **Source**: `MagicSquared/Descent/ReducedPellAndDuplicationHeight.lean` (`L835–L846`) · **Module**: `MagicSquared.Descent.ReducedPellAndDuplicationHeight` · **Owner**: `w4d456-16` · **Wave-5 `P019`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `f70a73c066397450…` (frozen) · **`.olean`**: `5,896,696` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Sharpened `c = p ^ 2 * q` specialization: reduced Pell centers permute `[p^2*q, p^2*q, p*q, p^2]`,
`4096 * p ^ 2 * q ^ 2 ∣ (u * v * (u + v) * (u - v)).natAbs`, and `p ^ 56 * q ^ 24 < reducedDupHeightProd R`. -/
theorem p_sq_q_reduced_pell_and_height {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ 2 * q) :
    let u := R.toSquare.a22 - R.toSquare.a11
    let v := R.toSquare.a20 - R.toSquare.a11
    ((antipodalGCDList R).map (R.r11 / ·)).Perm [p ^ 2 * q, p ^ 2 * q, p * q, p ^ 2] ∧
    4096 * p ^ 2 * q ^ 2 ∣ (u * v * (u + v) * (u - v)).natAbs ∧
    p ^ 8 * R.r11 ^ 24 < reducedDupHeightProd R ∧
    p ^ 56 * q ^ 24 < reducedDupHeightProd R := by
```

### Division 7: Computational Sieves & Lean Certificates (`@lead-7`, 7 Flagship Declarations)

#### `MagicSquared.Certificates.no_magic_square_center_root_le_150000`

- **Source**: `MagicSquared/Certificates/BoundedImpossibility150k.lean` (`L132–L135`) · **Module**: `MagicSquared.Certificates.BoundedImpossibility150k` · **Owner**: `w4d78-1`
- **Gate**: `CERTIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `0e83494451af7f89…` (frozen) · **`.olean`**: `532,424` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`, `propext`]

```lean
/-- **Unconditional Certified Center Root Bound (`150,000`).** Every `3×3` magic square of distinct
positive squares (primitive or scaled) with center `S.a11 = c²` satisfies `150000 < c`. -/
theorem no_magic_square_center_root_le_150000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 150000 < c := by
```

#### `MagicSquared.Certificates.center_entry_gt_22500000000`

- **Source**: `MagicSquared/Certificates/BoundedImpossibility150k.lean` (`L139–L142`) · **Module**: `MagicSquared.Certificates.BoundedImpossibility150k` · **Owner**: `w4d78-1`
- **Gate**: `CERTIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `0e83494451af7f89…` (frozen) · **`.olean`**: `532,424` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`, `propext`]

```lean
/-- **Unconditional Certified Center Entry Bound (`22,500,000,000`).** Every `3×3` magic square of
distinct positive squares has center entry strictly greater than `150000² = 22,500,000,000`. -/
theorem center_entry_gt_22500000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 22500000000 < S.a11 := by
```

#### `MagicSquared.Certificates.magic_sum_gt_67500000000`

- **Source**: `MagicSquared/Certificates/BoundedImpossibility150k.lean` (`L158–L161`) · **Module**: `MagicSquared.Certificates.BoundedImpossibility150k` · **Owner**: `w4d78-1`
- **Gate**: `CERTIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `0e83494451af7f89…` (frozen) · **`.olean`**: `532,424` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`, `propext`]

```lean
/-- **Unconditional Certified Magic Sum Bound (`67,500,000,000`).** Every `3×3` magic square of
distinct positive squares has magic sum strictly greater than `3 × 150000² = 67,500,000,000`. -/
theorem magic_sum_gt_67500000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 67500000000 < M := by
```

#### `MagicSquared.Certificates.checkCenterCandidate_sound`

- **Source**: `MagicSquared/Certificates/CheckerSoundness.lean` (`L165–L169`) · **Module**: `MagicSquared.Certificates.CheckerSoundness` · **Owner**: `d6a-8`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `a4990d362a3d91ba…` (frozen) · **`.olean`**: `883,488` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Unconditional Checker Soundness.** Every primitive positive `3×3` magic square of squares
`R` satisfies `checkCenterCandidate R.r11 = true`. -/
theorem checkCenterCandidate_sound (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    checkCenterCandidate R.r11 = true := by
```

#### `MagicSquared.Certificates.center_gt_of_check_range_false`

- **Source**: `MagicSquared/Certificates/CheckerSoundness.lean` (`L233–L238`) · **Module**: `MagicSquared.Certificates.CheckerSoundness` · **Owner**: `d6a-8`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `a4990d362a3d91ba…` (frozen) · **`.olean`**: `883,488` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Bounded sieve lifting: if `checkCenterCandidate k = false` for all `1 ≤ k ≤ B`, then every
`3×3` magic square of squares (primitive or scaled) has center root `c > B`. -/
theorem center_gt_of_check_range_false (B : ℕ)
    (hB : ∀ k : ℕ, 1 ≤ k → k ≤ B → checkCenterCandidate k = false)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) :
    B < c := by
```

#### `MagicSquared.Certificates.PureBoundedImpossibility10000.pure_no_magic_square_center_root_le_10000`

- **Source**: `MagicSquared/Certificates/PureBoundedImpossibility10000.lean` (`L879–L882`) · **Module**: `MagicSquared.Certificates.PureBoundedImpossibility10000` · **Owner**: `d6a-8` · **Frontier `P008`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `a4675c2148158de2…` (frozen) · **`.olean`**: `3,530,752` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Pure-Kernel Universal Center Root Lower Bound (`10,000 < c`)** — pure `VERIFIED` replacement of
`Shard01` and `Shard02` across all primitive and non-primitive `3×3` magic squares of squares. -/
theorem pure_no_magic_square_center_root_le_10000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 10000 < c := by
```

#### `MagicSquared.Certificates.PureBoundedImpossibility10000.pure_center_entry_gt_100000000`

- **Source**: `MagicSquared/Certificates/PureBoundedImpossibility10000.lean` (`L886–L888`) · **Module**: `MagicSquared.Certificates.PureBoundedImpossibility10000` · **Owner**: `d6a-8` · **Frontier `P008`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `a4675c2148158de2…` (frozen) · **`.olean`**: `3,530,752` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Pure-Kernel Universal Center Entry Bound (`100,000,000 < S.a11`)** (`10,000² = 100,000,000`). -/
theorem pure_center_entry_gt_100000000 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → 100000000 < S.a11 := by
```

### Division 8: Literature & Benchmark Formalization (`@lead-8`, 14 Flagship Declarations)

#### `MagicSquared.Literature.BoyerMagicOfSquares5x5.exists_5x5_magic_square_of_25_distinct_pos_squares`

- **Source**: `MagicSquared/Literature/BoyerMagicOfSquares5x5.lean` (`L393–L396`) · **Module**: `MagicSquared.Literature.BoyerMagicOfSquares5x5` · **Owner**: `w4d78-7`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `80ee8a47c814ae25…` (frozen) · **`.olean`**: `1,446,128` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Headline Theorem**: There exists a `5 × 5` magic square of 25 strictly distinct positive
squares (`M = 1375`). -/
theorem exists_5x5_magic_square_of_25_distinct_pos_squares :
    ∃ S : Square5x5, IsMagic5x5OfSquares S :=
```

#### `MagicSquared.Literature.BremnerSevenSquares.exists_seven_of_nine_squares_magic`

- **Source**: `MagicSquared/Literature/BremnerSevenSquares.lean` (`L214–L226`) · **Module**: `MagicSquared.Literature.BremnerSevenSquares` · **Owner**: `d8-5`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `f13a3bdcfb019c15…` (frozen) · **`.olean`**: `489,320` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Existence of a `3×3` magic square (magic sum `541875`) of nine distinct positive integers in
which seven entries are positive squares and the remaining two entries (`a01` and `a20`) are
non-squares, witnessed by `bremnerSevenSquares`. -/
theorem exists_seven_of_nine_squares_magic :
    ∃ S : Square3x3,
      IsMagicSum S 541875 ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧
      ¬ IsSquareInt S.a20 :=
```

#### `MagicSquared.Literature.ClassicalAttributionAudit.audit_def_IsMagic4x4OfSquares`

- **Source**: `MagicSquared/Literature/ClassicalAttributionAudit.lean` (`L73–L77`) · **Module**: `MagicSquared.Literature.ClassicalAttributionAudit` · **Owner**: `w4d910-11` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b0c8cfa7979f5b27…` (frozen) · **`.olean`**: `107,416` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`propext`]

```lean
/-- Definitional check: `IsMagic4x4OfSquares` requires all 10 lines (4 rows, 4 cols, 2 main
diagonals) equal, all 16 entries pairwise `Nodup`, and all 16 entries `IsPosSquare`. -/
theorem audit_def_IsMagic4x4OfSquares (S : Square4x4) :
    IsMagic4x4OfSquares S = ((∃ M : ℤ, IsMagicSum4x4 S M) ∧
      S.toList.Nodup ∧ (∀ x ∈ S.toList, IsPosSquare x)) := rfl
```

#### `MagicSquared.Literature.ClassicalAttributionAudit.audit_def_IsMagic5x5OfSquares`

- **Source**: `MagicSquared/Literature/ClassicalAttributionAudit.lean` (`L79–L83`) · **Module**: `MagicSquared.Literature.ClassicalAttributionAudit` · **Owner**: `w4d910-11` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b0c8cfa7979f5b27…` (frozen) · **`.olean`**: `107,416` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`propext`]

```lean
/-- Definitional check: `IsMagic5x5OfSquares` requires all 12 lines (5 rows, 5 cols, 2 main
diagonals) equal, all 25 entries pairwise `Nodup`, and all 25 entries `IsPosSquare`. -/
theorem audit_def_IsMagic5x5OfSquares (S : Square5x5) :
    IsMagic5x5OfSquares S = ((∃ M : ℤ, IsMagicSum5x5 S M) ∧
      S.toList.Nodup ∧ (∀ x ∈ S.toList, IsPosSquare x)) := rfl
```

#### `MagicSquared.Literature.ClassicalAttributionAudit.audit_near_miss_square_vs_nonsquare_center_scope`

- **Source**: `MagicSquared/Literature/ClassicalAttributionAudit.lean` (`L189–L209`) · **Module**: `MagicSquared.Literature.ClassicalAttributionAudit` · **Owner**: `w4d910-11` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b0c8cfa7979f5b27…` (frozen) · **`.olean`**: `107,416` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Explicit Square-Center vs Non-Square-Center Near-Miss Scope Audit (`Labrunie 1996 / Bremner 1999`)**:
Every member of the 8-element `bremnerD4Orbit` has **square center** (`IsPosSquare S.a11`), whereas
removing the square-center hypothesis (`¬ IsSquareInt S.a11`) admits primitive all-positive `6-of-9`
magic squares even below `65²` (`C = 1105 < 65²`, `M = 3315`; and `C = 145`, `M = 435`). -/
theorem audit_near_miss_square_vs_nonsquare_center_scope :
    (MagicSquared.Literature.LabrunieSevenOfNine.bremnerD4Orbit.length = 8 ∧
      MagicSquared.Literature.LabrunieSevenOfNine.bremnerD4Orbit.Nodup ∧
      ∀ S ∈ MagicSquared.Literature.LabrunieSevenOfNine.bremnerD4Orbit, IsPosSquare S.a11 ∧
        ∃ e c : Fin 3 × Fin 3,
          MagicSquared.Literature.LabrunieSevenOfNine.IsEdgeCell e ∧
          MagicSquared.Literature.LabrunieSevenOfNine.IsCornerCell c ∧
          MagicSquared.Literature.LabrunieSevenOfNine.IsPrimitiveSevenOfNineWithMissingPair S 541875 e c) ∧
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ (∀ x ∈ S.toList, 0 < x) ∧
      MagicSquared.Geometry.MissingCenterEightSquares.IsPrimitiveIntSquare S ∧
      ¬ IsSquareInt S.a11 ∧
      IsPosSquare S.a01 ∧ IsPosSquare S.a02 ∧ IsPosSquare S.a10 ∧
      IsPosSquare S.a12 ∧ IsPosSquare S.a20 ∧ IsPosSquare S.a21 ∧
      ¬ IsSquareInt S.a00 ∧ ¬ IsSquareInt S.a22) :=
  ⟨MagicSquared.Literature.LabrunieSevenOfNine.square_vs_nonSquare_center_near_miss_contrast.1,
   MagicSquared.Geometry.MissingCenterEightSquares.exists_primitive_six_of_nine_nonSquare_center⟩
```

#### `MagicSquared.Literature.EulerSemiMagic.exists_semi_magic_not_magic_nine_distinct_pos_squares`

- **Source**: `MagicSquared/Literature/EulerSemiMagic.lean` (`L336–L340`) · **Module**: `MagicSquared.Literature.EulerSemiMagic` · **Owner**: `d8-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `424dd2bd3674887a…` (frozen) · **`.olean`**: `1,783,440` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Strengthened sharpness witness: primitive 9-distinct-positive-square semi-magic square with
square semi-magic sum `57² = 3249` and no 8-line magic sum. -/
theorem exists_semi_magic_not_magic_nine_distinct_pos_squares :
    ∃ S : Square3x3, IsSemiMagicSum S (57 ^ 2) ∧ AllDistinct S ∧
      AllPositiveSquares S ∧ ¬ ∃ M : ℤ, IsMagicSum S M :=
```

#### `MagicSquared.Literature.HourglassSemiprimeImpossibility.no_hourglass_seven_squares_two_pow_inert_semiprime_center`

- **Source**: `MagicSquared/Literature/HourglassSemiprimeImpossibility.lean` (`L780–L785`) · **Module**: `MagicSquared.Literature.HourglassSemiprimeImpossibility` · **Owner**: `d8-7` · **Frontier `P010`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `a1abc11964fbad12…` (frozen) · **`.olean`**: `6,028,360` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Infinite `2 ^ a * m * p * q` Semiprime Family Impossibility for Boyer's Magic Hourglass.** -/
theorem no_hourglass_seven_squares_two_pow_inert_semiprime_center (a m p q : ℕ)
    (hm : ∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (S : Square3x3) (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S)
    (hhg : IsHourglassSevenSquares S) :
    S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2 := by
```

#### `MagicSquared.Literature.HourglassSemiprimeImpossibility.hourglass_center_root_ge_325`

- **Source**: `MagicSquared/Literature/HourglassSemiprimeImpossibility.lean` (`L799–L804`) · **Module**: `MagicSquared.Literature.HourglassSemiprimeImpossibility` · **Owner**: `d8-7` · **Frontier `P010`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `a1abc11964fbad12…` (frozen) · **`.olean`**: `6,028,360` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Unconditional `325 ≤ c` Lower Bound on Boyer's Magic Hourglass Center Root.**
Every hourglass `7-of-9` magic square with `AllDistinct` and center `c²` satisfies `325 ≤ c`
(`Ω_{1 mod 4}(c) ≥ 3`, with minimal surviving root `5² × 13 = 325`). -/
theorem hourglass_center_root_ge_325 (S : Square3x3)
    (hM : ∃ M : ℤ, IsMagicSum S M) (hd : AllDistinct S) (hhg : IsHourglassSevenSquares S)
    (c : ℕ) (hcen : S.a11 = (c : ℤ) ^ 2) : 325 ≤ c := by
```

#### `MagicSquared.Literature.LabrunieSevenOfNine.square_vs_nonSquare_center_near_miss_contrast`

- **Source**: `MagicSquared/Literature/LabrunieSevenOfNine.lean` (`L411–L427`) · **Module**: `MagicSquared.Literature.LabrunieSevenOfNine` · **Owner**: `w4d78-8`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `7ee2508ed3f569d6…` (frozen) · **`.olean`**: `1,369,040` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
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
```

#### `MagicSquared.Literature.MorgensternBremnerParam.bremnerParamSquare_seven_squares`

- **Source**: `MagicSquared/Literature/MorgensternBremnerParam.lean` (`L461–L469`) · **Module**: `MagicSquared.Literature.MorgensternBremnerParam` · **Owner**: `d8-7`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `051cffcc2bc702b4…` (frozen) · **`.olean`**: `3,192,584` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Any `(a, b, c, d, w)` on Bremner's quadric-conic locus yields 7 explicit square entries. -/
theorem bremnerParamSquare_seven_squares (a b c d w : ℤ)
    (hq : (a * b - 2 * c * d) ^ 2 + (2 * a * c + b * d) ^ 2 = 2 * (b * c + 2 * a * d) ^ 2)
    (hw : (a * b - 2 * c * d) ^ 2 - 8 * a * b * c * d = w ^ 2) :
    let S := bremnerParamSquare a b c d
    IsMagicSum S (3 * (b * c + 2 * a * d) ^ 2) ∧
    S.a00 = (a * b - 2 * c * d) ^ 2 ∧ S.a02 = (b * c - 2 * a * d) ^ 2 ∧
    S.a10 = (2 * a * c - b * d) ^ 2 ∧ S.a11 = (b * c + 2 * a * d) ^ 2 ∧
    S.a12 = (a * b + 2 * c * d) ^ 2 ∧ S.a21 = w ^ 2 ∧ S.a22 = (2 * a * c + b * d) ^ 2 := by
```

#### `MagicSquared.Literature.MorgensternBremnerParam.morgensternSixHourglassSquare_spec`

- **Source**: `MagicSquared/Literature/MorgensternBremnerParam.lean` (`L532–L545`) · **Module**: `MagicSquared.Literature.MorgensternBremnerParam` · **Owner**: `d8-7`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `051cffcc2bc702b4…` (frozen) · **`.olean`**: `3,192,584` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
theorem morgensternSixHourglassSquare_spec :
    IsMagicSum morgensternSixHourglassSquare 2142075 ∧
    AllDistinct morgensternSixHourglassSquare ∧
    IsEntryPrimitive morgensternSixHourglassSquare ∧
    (∀ x ∈ morgensternSixHourglassSquare.toList, 0 < x) ∧
    (IsPosSquare morgensternSixHourglassSquare.a00 ∧
     IsPosSquare morgensternSixHourglassSquare.a01 ∧
     IsPosSquare morgensternSixHourglassSquare.a02 ∧
     IsPosSquare morgensternSixHourglassSquare.a11 ∧
     IsPosSquare morgensternSixHourglassSquare.a20 ∧
     IsPosSquare morgensternSixHourglassSquare.a22) ∧
    ¬ IsSquareInt morgensternSixHourglassSquare.a10 ∧
    ¬ IsSquareInt morgensternSixHourglassSquare.a12 ∧
    ¬ IsSquareInt morgensternSixHourglassSquare.a21 := by
```

#### `MagicSquared.Literature.SallowsSevenLines.exists_seven_of_eight_lines_magic_squares`

- **Source**: `MagicSquared/Literature/SallowsSevenLines.lean` (`L241–L256`) · **Module**: `MagicSquared.Literature.SallowsSevenLines` · **Owner**: `d8-4`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `675791dcbc1129fb…` (frozen) · **`.olean`**: `283,888` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Existence of a `3×3` square of nine pairwise distinct positive squares whose 3 rows, 3 columns,
and main diagonal all sum to `21609` (7 of 8 magic lines), while its anti-diagonal sums to
`10092 ≠ 21609`, witnessed by `sevenOfEightLinesSquare`. -/
theorem exists_seven_of_eight_lines_magic_squares :
    ∃ S : Square3x3,
      AllDistinct S ∧
      AllPositiveSquares S ∧
      S.a00 + S.a01 + S.a02 = 21609 ∧
      S.a10 + S.a11 + S.a12 = 21609 ∧
      S.a20 + S.a21 + S.a22 = 21609 ∧
      S.a00 + S.a10 + S.a20 = 21609 ∧
      S.a01 + S.a11 + S.a21 = 21609 ∧
      S.a02 + S.a12 + S.a22 = 21609 ∧
      S.a00 + S.a11 + S.a22 = 21609 ∧
      S.a02 + S.a11 + S.a20 = 10092 ∧
      S.a02 + S.a11 + S.a20 ≠ 21609 :=
```

#### `MagicSquared.Literature.TunnellCriterionExamples.congruent_classification_1_to_10`

- **Source**: `MagicSquared/Literature/TunnellCriterionExamples.lean` (`L1233–L1240`) · **Module**: `MagicSquared.Literature.TunnellCriterionExamples` · **Owner**: `w4d78-6`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `9ed9eecf0da22fc2…` (frozen) · **`.olean`**: `6,819,288` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Complete Unconditional `1 ≤ d ≤ 10` Congruent-Number & Tunnell Equivalence Theorem**:
On the entire range `1 ≤ d ≤ 10` (with zero gaps and without assuming BSD),
`IsCongruentNumber d ↔ (∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y) ↔ d ∈ [5, 6, 7] ↔
tunnellCandidate d.toNat = true`. -/
theorem congruent_classification_1_to_10 (d : ℤ) (h1 : 1 ≤ d) (h10 : d ≤ 10) :
    (IsCongruentNumber d ↔ d ∈ ([5, 6, 7] : List ℤ)) ∧
    ((∃ X Y : ℚ, IsNonTwoTorsionPointRat (d : ℚ) X Y) ↔ d ∈ ([5, 6, 7] : List ℤ)) ∧
    (IsCongruentNumber d ↔ tunnellCandidate d.toNat = true) := by
```

#### `MagicSquared.Literature.TwoByTwoImpossibility.no_2x2_magic_square_of_distinct_pos_squares`

- **Source**: `MagicSquared/Literature/TwoByTwoImpossibility.lean` (`L322–L325`) · **Module**: `MagicSquared.Literature.TwoByTwoImpossibility` · **Owner**: `w4d78-6`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `ESTABLISHED_LITERATURE` · **SHA-256**: `11512e0e04aacb75…` (frozen) · **`.olean`**: `839,920` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Order-2 Magic Square of Squares Impossibility**: No `2 × 2` magic square of 4 distinct
positive squares exists. -/
theorem no_2x2_magic_square_of_distinct_pos_squares :
    ¬ ∃ S : Square2x2, IsMagic2x2OfSquares S := by
```

### Division 9: Synthesis, Cross-Pollination & Review (`@lead-9`, 24 Flagship Declarations)

#### `MagicSquared.Synthesis.AlgebraicOcticEnvelopeBound.pure_magic_sum_ge_211932075`

- **Source**: `MagicSquared/Synthesis/AlgebraicOcticEnvelopeBound.lean` (`L1192–L1194`) · **Module**: `MagicSquared.Synthesis.AlgebraicOcticEnvelopeBound` · **Owner**: `w4gauss-3` · **Frontier `P013`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8c05b558221c92cf…` (frozen) · **`.olean`**: `5,372,440` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Pure-Kernel Universal Magic Sum Lower Bound (`211,932,075 ≤ M`).** -/
theorem pure_magic_sum_ge_211932075 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 211932075 ≤ M := by
```

#### `MagicSquared.Synthesis.AlgebraicOcticEnvelopeBound.pure_magic_sum_gt_192000000`

- **Source**: `MagicSquared/Synthesis/AlgebraicOcticEnvelopeBound.lean` (`L1200–L1202`) · **Module**: `MagicSquared.Synthesis.AlgebraicOcticEnvelopeBound` · **Owner**: `w4gauss-3` · **Frontier `P013`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `8c05b558221c92cf…` (frozen) · **`.olean`**: `5,372,440` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Pure-Kernel Universal Magic Sum Lower Bound (`192,000,000 < M`).** -/
theorem pure_magic_sum_gt_192000000 :
    ∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 192000000 < M := by
```

#### `MagicSquared.Synthesis.CompletePowerExponentLandscape.higher_even_exponent_isolation`

- **Source**: `MagicSquared/Synthesis/CompletePowerExponentLandscape.lean` (`L255–L265`) · **Module**: `MagicSquared.Synthesis.CompletePowerExponentLandscape` · **Owner**: `w4d910-4` · **Frontier `P007`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b994b5eef7a27685…` (frozen) · **`.olean`**: `781,392` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Isolation of `m = 2` Among Even Exponents**: for any even exponent `m` strictly greater than
`2` (`2 ∣ m`, `2 < m`), if a `3 × 3` magic square of 9 distinct `m`-th powers exists at all, then
`m % 12 ∈ [2, 10]`, `10 ≤ m`, `IsMagicSquareOfSquares S` holds, `S.a11 ≥ 65 ^ 10 =
1,346,274,334,462,890,625`, and `M ≥ 4,038,823,003,388,671,875`. -/
theorem higher_even_exponent_isolation {m : ℕ} (heven : 2 ∣ m) (hgt2 : 2 < m) (S : Square3x3)
    (hS : (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S) :
    m % 12 ∈ ([2, 10] : List ℕ) ∧
    10 ≤ m ∧
    IsMagicSquareOfSquares S ∧
    1346274334462890625 ≤ S.a11 ∧
    (∀ M : ℤ, IsMagicSum S M → 4038823003388671875 ≤ M) := by
```

#### `MagicSquared.Synthesis.CompletePowerExponentLandscape.complete_power_exponent_landscape`

- **Source**: `MagicSquared/Synthesis/CompletePowerExponentLandscape.lean` (`L288–L319`) · **Module**: `MagicSquared.Synthesis.CompletePowerExponentLandscape` · **Owner**: `w4d910-4` · **Frontier `P007`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b994b5eef7a27685…` (frozen) · **`.olean`**: `781,392` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Complete Power Exponent Landscape (`complete_power_exponent_landscape`)**:
places `m = 0` (impossible), `m = 1` (`lucasSquare 5 1 3`), `m = 2` (`IsMagicSquareOfSquares`,
sign/zero-invariant, `≤ 4` fourth-power entries), `m = 3, 4, 6` & all `3 ∣ m ∨ 4 ∣ m` (impossible
over both positive and signed/zero integer powers), and surviving `m % 12 ∈ [1, 2, 5, 7, 10, 11]`
(`10 ≤ m` and `S.a11 ≥ 65 ^ 10` on even `m > 2`) on one unified exponent scale. -/
theorem complete_power_exponent_landscape :
    (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 0 S) ∧
    (∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 1 S) ∧
    ((∀ S : Square3x3,
        (IsMagicSquareOfSquares S ↔
          (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers 2 S) ∧
        (IsMagicSquareOfSquares S ↔
          (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 2 S)) ∧
      (∀ S : Square3x3, IsMagicSquareOfSquares S →
        ∀ L : List ℤ, L.Nodup → (∀ x ∈ L, x ∈ S.toList) → (∀ x ∈ L, ∃ r : ℤ, x = r ^ 4) →
        L.length ≤ 4)) ∧
    ((¬ ∃ S : Square3x3, IsMagicSquareOfCubes S) ∧
      (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 3 S) ∧
      (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 4 S) ∧
      (¬ ∃ S : Square3x3, IsMagicSquareOfSixthPowers S) ∧
      (¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers 6 S)) ∧
    ((∀ m : ℕ, 3 ∣ m ∨ 4 ∣ m →
        ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositivePowers m S) ∧
      (∀ m : ℕ, 3 ∣ m ∨ 4 ∣ m →
        ¬ ∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S)) ∧
    ((∀ m : ℕ,
        (∃ S : Square3x3, (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S) →
        m % 12 ∈ ([1, 2, 5, 7, 10, 11] : List ℕ)) ∧
      (∀ m : ℕ, 2 ∣ m → 2 < m → ∀ S : Square3x3,
        ((∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllIntPowers m S) →
        m % 12 ∈ ([2, 10] : List ℕ) ∧ 10 ≤ m ∧ IsMagicSquareOfSquares S ∧
        1346274334462890625 ≤ S.a11 ∧ (∀ M : ℤ, IsMagicSum S M → 4038823003388671875 ≤ M))) :=
```

#### `MagicSquared.Synthesis.DimensionalLandscape.magic_squares_of_squares_dimensional_landscape`

- **Source**: `MagicSquared/Synthesis/DimensionalLandscape.lean` (`L377–L399`) · **Module**: `MagicSquared.Synthesis.DimensionalLandscape` · **Owner**: `w4d910-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b6c819c20ae0bd11…` (frozen) · **`.olean`**: `1,421,280` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Dimensional Landscape (`magic_squares_of_squares_dimensional_landscape`)**:
for `n × n` grids of `n^2` pairwise distinct positive squares:
- `n = 1` constructively **EXISTS** (`unitSquare1x1 = [[1]]`);
- `n = 2` is unconditionally **IMPOSSIBLE** (even semi-magic or over `ℤ`);
- `n = 3` reduces equivalently to `OpenFrontierWitness` and `OpenFrontierWitnessOmega3`, with
  `Ω_{1 mod 4}(c) ≥ 3` (`3 ≤ omegaOneModFour c`) on every solution;
- `n = 4` constructively **EXISTS** (Euler 1770, `M = 8515`); and
- `n = 5` constructively **EXISTS** (Boyer 2004, `M = 1375`). -/
theorem magic_squares_of_squares_dimensional_landscape :
    (IsMagic1x1OfSquares unitSquare1x1 ∧ ∃ G : GridNxN 1, IsMagicGridOfSquares 1 G) ∧
    ((¬ ∃ S : Square2x2, (∃ M : ℤ, IsSemiMagicSum2x2 S M) ∧ AllDistinct2x2 S) ∧
     (¬ ∃ S : Square2x2, IsMagic2x2OfSquares S) ∧
     (¬ ∃ G : GridNxN 2, IsMagicGridOfSquares 2 G)) ∧
    (((∃ G : GridNxN 3, IsMagicGridOfSquares 3 G) ↔
       (∃ S : Square3x3, IsMagicSquareOfSquares S)) ∧
     ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ OpenFrontierWitness) ∧
     (OpenFrontierWitness ↔ OpenFrontierWitnessOmega3) ∧
     (∀ S : Square3x3, IsMagicSquareOfSquares S →
       ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 3 ≤ omegaOneModFour c)) ∧
    ((∃ S : Square4x4, IsMagic4x4OfSquares S) ∧
     (∃ G : GridNxN 4, IsMagicGridOfSquares 4 G)) ∧
    ((∃ S : Square5x5, IsMagic5x5OfSquares S) ∧
     (∃ G : GridNxN 5, IsMagicGridOfSquares 5 G)) :=
```

#### `MagicSquared.Synthesis.DimensionalLandscape.uniform_grid_dimensional_landscape`

- **Source**: `MagicSquared/Synthesis/DimensionalLandscape.lean` (`L409–L416`) · **Module**: `MagicSquared.Synthesis.DimensionalLandscape` · **Owner**: `w4d910-1`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b6c819c20ae0bd11…` (frozen) · **`.olean`**: `1,421,280` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Uniform `GridNxN n` corollary across orders `n = 1, 2, 3, 4, 5`. -/
theorem uniform_grid_dimensional_landscape :
    (∃ G : GridNxN 1, IsMagicGridOfSquares 1 G) ∧
    (¬ ∃ G : GridNxN 2, IsMagicGridOfSquares 2 G) ∧
    (((∃ G : GridNxN 3, IsMagicGridOfSquares 3 G) ↔ OpenFrontierWitnessOmega3) ∧
     ((∃ G : GridNxN 3, IsMagicGridOfSquares 3 G) ↔ OpenFrontierWitness)) ∧
    (∃ G : GridNxN 4, IsMagicGridOfSquares 4 G) ∧
    (∃ G : GridNxN 5, IsMagicGridOfSquares 5 G) :=
```

#### `MagicSquared.Synthesis.EllipticObstructionIsolation.no_magic_square_iff_no_shared_doubled_abscissa`

- **Source**: `MagicSquared/Synthesis/EllipticObstructionIsolation.lean` (`L286–L288`) · **Module**: `MagicSquared.Synthesis.EllipticObstructionIsolation` · **Owner**: `w4d910-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `d87dfd082d4390b8…` (frozen) · **`.olean`**: `1,417,760` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Negated form isolating the conjecture directly as absence of a shared doubled abscissa `X`. -/
theorem no_magic_square_iff_no_shared_doubled_abscissa :
    (¬ ∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ ¬ SharedDoubledAbscissaRat :=
```

#### `MagicSquared.Synthesis.EllipticObstructionIsolation.elliptic_obstruction_isolation_theorem`

- **Source**: `MagicSquared/Synthesis/EllipticObstructionIsolation.lean` (`L293–L340`) · **Module**: `MagicSquared.Synthesis.EllipticObstructionIsolation` · **Owner**: `w4d910-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `d87dfd082d4390b8…` (frozen) · **`.olean`**: `1,417,760` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Elliptic Obstruction Isolation Theorem (`elliptic_obstruction_isolation_theorem`)**:
(a) `(u, v, u+v, u-v)` can all 4 be congruent numbers with non-2-torsion square-abscissa rational
points (and doubled points `[2]Q_k`) at distinct abscissas;
(b) none of the 4 curves can be `E_{k^2}` or `E_{2*k^2}` (`k ≠ 0`), nor share twist pattern
`(A, A, B, B)`;
(c) `E_d(ℚ)[2^∞] = E_d(ℚ)[2]` (no rational 4-torsion or higher 2-power torsion);
(d) `IsMagicSquareOfSquares` is obstructed specifically by requiring a **single shared abscissa
`X = c^2`** across all 4 curves (`↔ SharedTwoCoverAbscissaInt ↔ SharedDoubledAbscissaRat`). -/
theorem elliptic_obstruction_isolation_theorem :
    -- (a) Uncoupled 4-curve congruent existence at distinct square abscissas
    ((∃ (u v : ℤ) (α₁ Y₁ α₂ Y₂ α₃ Y₃ α₄ Y₄ : ℚ),
        0 < v ∧ v < u ∧ u ≠ 2 * v ∧
        (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
        [α₁ ^ 2, α₂ ^ 2, α₃ ^ 2, α₄ ^ 2].Nodup ∧
        IsNonTwoTorsionPointRat (u : ℚ) (α₁ ^ 2) Y₁ ∧
        IsNonTwoTorsionPointRat (v : ℚ) (α₂ ^ 2) Y₂ ∧
        IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) (α₃ ^ 2) Y₃ ∧
        IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) (α₄ ^ 2) Y₄) ∧
      UncoupledDoubledAbscissaRat) ∧
    -- (b) E_{k^2}, E_{2*k^2}, and (A, A, B, B) twist-class obstructions
    ((∀ k : ℚ, k ≠ 0 →
        (¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (k ^ 2) X Y) ∧
        (¬ ∃ X Y : ℚ, IsNonTwoTorsionPointRat (2 * k ^ 2) X Y)) ∧
      (∀ C u v : ℤ, IsMagicSquareOfSquares (lucasSquare C u v) →
        (∀ s ∈ [u, v, u + v, u - v], ∀ k : ℚ,
          (s : ℚ) ≠ k ^ 2 ∧ (s : ℚ) ≠ -(k ^ 2) ∧
          (s : ℚ) ≠ 2 * k ^ 2 ∧ (s : ℚ) ≠ -(2 * k ^ 2)) ∧
        ¬ (∃ A B : ℚ, CurveScalingIsoRat A (u : ℚ) ∧ CurveScalingIsoRat A (v : ℚ) ∧
            CurveScalingIsoRat B ((u : ℚ) + (v : ℚ)) ∧ CurveScalingIsoRat B ((u : ℚ) - (v : ℚ))) ∧
        ¬ (∃ A B : ℚ, SameTwistClassRat A (u : ℚ) ∧ SameTwistClassRat A (v : ℚ) ∧
            SameTwistClassRat B ((u : ℚ) + (v : ℚ)) ∧ SameTwistClassRat B ((u : ℚ) - (v : ℚ))))) ∧
    -- (c) E_d(ℚ)[2^∞] = E_d(ℚ)[2] (absence of rational 4-torsion and higher 2-power torsion)
    (∀ d : ℚ, d ≠ 0 →
      (∀ X Y : ℚ, OnCongruentCurveRat d X Y → Y ≠ 0 →
        X2 d X Y ≠ 0 ∧ X2 d X Y ≠ d ∧ X2 d X Y ≠ -d ∧ Y2 d X Y ≠ 0) ∧
      ¬ ∃ (n : ℕ) (X Y : ℚ), 1 ≤ n ∧ OnCongruentCurveRat d X Y ∧ Y ≠ 0 ∧
        ((iterDup d n (X, Y)).1 = 0 ∨ (iterDup d n (X, Y)).1 = d ∨
         (iterDup d n (X, Y)).1 = -d ∨ (iterDup d n (X, Y)).2 = 0)) ∧
    -- (d) Shared-abscissa X = c^2 isolation vs uncoupled solvability
    ((∀ S : Square3x3, IsMagicSquareOfSquares S →
        ∃ (c : ℕ) (u v Y₁ Y₂ Y₃ Y₄ : ℤ),
          0 < c ∧ 0 < v ∧ v < u ∧ u ≠ 2 * v ∧
          IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
          IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
          IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
          IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄) ∧
      ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedTwoCoverAbscissaInt) ∧
      ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedDoubledAbscissaRat)) := by
```

#### `MagicSquared.Synthesis.GrandObstructions.grand_magic_square_obstructions`

- **Source**: `MagicSquared/Synthesis/GrandObstructions.lean` (`L200–L252`) · **Module**: `MagicSquared.Synthesis.GrandObstructions` · **Owner**: `d9b-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `9c67ce7d5cfed741…` (frozen) · **`.olean`**: `616,744` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Unconditional Obstructions Theorem (`grand_magic_square_obstructions`).**
For any `3 × 3` magic square of 9 distinct positive squares `S : Square3x3`:
- `S.a11` is never a prime-power square `((p ^ k : ℕ) : ℤ) ^ 2` (`PrimePowerImpossibility`),
- no antipodal entry pair of `S` is a pair of fourth powers `(r ^ 4, s ^ 4)` (`NoOppositeFourthPowers`),
- `S` admits a `D₄`-normalized primitive divisor `R : RootSquare3x3` (`c = R.r11`, scale `g > 0`,
  `(g : ℤ) ^ 2 * R.toSquare.a11 = S.a11`) satisfying:
  * `65 ≤ R.r11`, `R.r11 % 4 = 1`, every prime dividing `R.r11` is `≡ 1 (mod 4)`, `R.r11` is not a
    prime power, and at least two distinct primes `p₁ ≠ p₂` with `p₁ % 4 = 1` and `p₂ % 4 = 1`
    divide `R.r11` (`PrimeMod4`, `SingleSplitPrimeImpossibility`),
  * normalized Lucas parametrization `R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v`
    (`0 < v < u`, `u ≠ 2 * v`) with `(24 : ℤ) ∣ u`, `(24 : ℤ) ∣ v`, `(24 : ℤ) ∣ (u + v)`,
    `(24 : ℤ) ∣ (u - v)` (`Mod24`),
  * `(3317760 : ℤ) ∣ u * v * (u + v) * (u - v)` (`StepProductDivisor`),
  * no step magnitude `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` equals `w ^ 2`
    or `2 * w ^ 2` (`NoSquareStep`, `NoDoubleSquareStep`),
  * no antipodal entry pair of `R.toSquare` equals `(r ^ 4, s ^ 4)` (`NoOppositeFourthPowers`), and
  * four non-2-torsion integral points sharing abscissa `X = (R.r11 : ℤ) ^ 2` on the congruent
    number elliptic curves `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}` (`CongruentCurve`). -/
theorem grand_magic_square_obstructions (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (∀ p k : ℕ, Nat.Prime p → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2) ∧
    (∀ r s : ℤ,
      (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
      (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
      (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
      (S.a10, S.a12) ≠ (r ^ 4, s ^ 4)) ∧
    ∃ (R : RootSquare3x3) (g : ℕ) (u v : ℤ),
      R.AllPos ∧
      R.IsPrimitive ∧
      IsMagicSquareOfSquares R.toSquare ∧
      0 < g ∧
      (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 ∧
      65 ≤ R.r11 ∧
      R.r11 % 4 = 1 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
      (∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k) ∧
      (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧
        p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ∣ R.r11 ∧ p₂ ∣ R.r11) ∧
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v ∧
      ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
      (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
      (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
        ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
      (∀ r s : ℤ,
        (R.toSquare.a00, R.toSquare.a22) ≠ (r ^ 4, s ^ 4) ∧
        (R.toSquare.a01, R.toSquare.a21) ≠ (r ^ 4, s ^ 4) ∧
        (R.toSquare.a02, R.toSquare.a20) ≠ (r ^ 4, s ^ 4) ∧
        (R.toSquare.a10, R.toSquare.a12) ≠ (r ^ 4, s ^ 4)) ∧
      (∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
        IsNonTwoTorsionPoint u ((R.r11 : ℤ) ^ 2) Y₁ ∧
        IsNonTwoTorsionPoint v ((R.r11 : ℤ) ^ 2) Y₂ ∧
        IsNonTwoTorsionPoint (u + v) ((R.r11 : ℤ) ^ 2) Y₃ ∧
        IsNonTwoTorsionPoint (u - v) ((R.r11 : ℤ) ^ 2) Y₄) := by
```

#### `MagicSquared.Synthesis.GrandObstructions.primitive_magic_square_obstructions`

- **Source**: `MagicSquared/Synthesis/GrandObstructions.lean` (`L294–L322`) · **Module**: `MagicSquared.Synthesis.GrandObstructions` · **Owner**: `d9b-3`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `9c67ce7d5cfed741…` (frozen) · **`.olean`**: `616,744` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Specialized primitive obstruction package: for any primitive root grid `R`, its center root
satisfies `85 ≤ R.r11`, `R.r11 % 4 = 1`, at least two distinct primes `≡ 1 (mod 4)` divide `R.r11`,
and its canonical Lucas steps `u = a22 - a11`, `v = a20 - a11` satisfy all divisibility, descent,
and elliptic curve laws simultaneously. -/
theorem primitive_magic_square_obstructions (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    let C : ℤ := (R.r11 : ℤ) ^ 2
    let u : ℤ := R.toSquare.a22 - R.toSquare.a11
    let v : ℤ := R.toSquare.a20 - R.toSquare.a11
    85 ≤ R.r11 ∧
    R.r11 % 4 = 1 ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
    (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ∣ R.r11 ∧ p₂ ∣ R.r11) ∧
    R.toSquare = lucasSquare C u v ∧
    ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
    (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (∀ r s : ℤ,
      (R.toSquare.a00, R.toSquare.a22) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a01, R.toSquare.a21) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a02, R.toSquare.a20) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a10, R.toSquare.a12) ≠ (r ^ 4, s ^ 4)) ∧
    (∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u C Y₁ ∧
      IsNonTwoTorsionPoint v C Y₂ ∧
      IsNonTwoTorsionPoint (u + v) C Y₃ ∧
      IsNonTwoTorsionPoint (u - v) C Y₄) := by
```

#### `MagicSquared.Synthesis.MultimagicComplete.no_multimagic_12_or_13_of_magicSquareOfSquares`

- **Source**: `MagicSquared/Synthesis/MultimagicComplete.lean` (`L250–L259`) · **Module**: `MagicSquared.Synthesis.MultimagicComplete` · **Owner**: `w4d910-4`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `196a183ecebf9ba7…` (frozen) · **`.olean`**: `1,085,392` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Specialization to `IsMagicSquareOfSquares`: any `3 × 3` magic square of 9 distinct positive
squares can neither equalize the 8 line sums of squared entries (i.e., 4th powers of roots) nor
equalize the 8 line sums of cubed entries (i.e., 6th powers of roots). -/
theorem no_multimagic_12_or_13_of_magicSquareOfSquares
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (∀ M2 : ℤ, ¬ HasPowerLineSum 2 S M2) ∧
    (∀ M3 : ℤ, ¬ HasPowerLineSum 3 S M3) ∧
    (∀ M M2 : ℤ, ¬ IsBimagicSum S M M2) ∧
    (∀ M M3 : ℤ, ¬ IsOneThreeMagicSum S M M3) ∧
    (∀ M M2 M3 : ℤ, ¬ IsTrimagicSum S M M2 M3) := by
```

#### `MagicSquared.Synthesis.MultimagicComplete.multimagic_3x3_complete_landscape`

- **Source**: `MagicSquared/Synthesis/MultimagicComplete.lean` (`L275–L311`) · **Module**: `MagicSquared.Synthesis.MultimagicComplete` · **Owner**: `w4d910-4`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `196a183ecebf9ba7…` (frozen) · **`.olean`**: `1,085,392` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Complete `3 × 3` Multimagic Landscape (`multimagic_3x3_complete_landscape`)**:
synthesizes the full `k = 1`, `(1, 2)`, `(1, 3)`, and `(1, 2, 3)` hierarchy on `3 × 3` integer grids:
- **(1) `k = 1` (`IsMagicSum`)**: solvable with 9 distinct positive entries (`loShu`);
- **(2) `(1, 2)` (`IsBimagicSum`)**: collapses every integer grid to constant `lucasSquare S.a11 0 0`
  and admits no distinct solution;
- **(3) `(1, 3)` (`IsOneThreeMagicSum`)**: strictly broader than constant grids via zero-center skew
  solutions (`lucasSquare 0 1 0`), completely classified on Lucas squares, yet admits no distinct
  solution;
- **(4) `(1, 2, 3)` (`IsTrimagicSum`)**: collapses back to constant `lucasSquare S.a11 0 0` and
  admits no distinct solution;
- **(5) Unified `(1, 2) ∨ (1, 3)` distinctness obstruction**: equalizing either the 8 quadratic line
  sums or the 8 cubic line sums on any `IsMagicSum S M` kills `AllDistinct S`. -/
theorem multimagic_3x3_complete_landscape :
    -- (1) Pure (1)-magic squares with 9 distinct positive entries exist
    (∃ S : Square3x3, ∃ M : ℤ, IsMagicSum S M ∧ AllDistinct S) ∧
    -- (2) (1, 2)-bimagic squares are strictly constant and never distinct
    ((∀ S : Square3x3, ∀ M M2 : ℤ,
        IsBimagicSum S M M2 ↔
          M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ S = lucasSquare S.a11 0 0) ∧
      (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2)) ∧
    -- (3) (1, 3)-magic squares admit non-constant zero-center skew grids, yet never distinct ones
    ((∃ S : Square3x3, S ≠ lucasSquare S.a11 0 0 ∧ IsOneThreeMagicSum S 0 0 ∧
        ¬ ∃ M M2 : ℤ, IsBimagicSum S M M2) ∧
      (∀ C u v M M3 : ℤ,
        IsOneThreeMagicSum (lucasSquare C u v) M M3 ↔
          M = 3 * C ∧ M3 = 3 * C ^ 3 ∧ ((u = 0 ∧ v = 0) ∨ (C = 0 ∧ (u = 0 ∨ v = 0)))) ∧
      (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M3 : ℤ, IsOneThreeMagicSum S M M3)) ∧
    -- (4) (1, 2, 3)-trimagic squares collapse back to constant grids and are never distinct
    ((∀ S : Square3x3, ∀ M M2 M3 : ℤ,
        IsTrimagicSum S M M2 M3 ↔
          M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ M3 = 3 * S.a11 ^ 3 ∧
          S = lucasSquare S.a11 0 0) ∧
      (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 M3 : ℤ, IsTrimagicSum S M M2 M3)) ∧
    -- (5) Unified (1, 2) or (1, 3) exclusion on any 3×3 magic square
    (∀ S : Square3x3, ∀ M : ℤ, IsMagicSum S M →
      ((∃ M2 : ℤ, HasPowerLineSum 2 S M2) ∨ (∃ M3 : ℤ, HasPowerLineSum 3 S M3)) →
      ¬ AllDistinct S) :=
```

#### `MagicSquared.Synthesis.PowerAndVariantTable.variant_h_bremner_seven_squares_exists`

- **Source**: `MagicSquared/Synthesis/PowerAndVariantTable.lean` (`L189–L200`) · **Module**: `MagicSquared.Synthesis.PowerAndVariantTable` · **Owner**: `d9b-5`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `2260e8b81e9c85c5…` (frozen) · **`.olean`**: `82,504` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **(h)** Bremner's 7-of-9-square full 8-line magic square of 9 distinct positive integers (with
7 positive squares and 2 non-squares) exists. -/
theorem variant_h_bremner_seven_squares_exists :
    ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧
      AllDistinct S ∧
      (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧
      ¬ IsSquareInt S.a20 :=
```

#### `MagicSquared.Synthesis.PowerAndVariantTable.magic_square_variant_landscape`

- **Source**: `MagicSquared/Synthesis/PowerAndVariantTable.lean` (`L211–L254`) · **Module**: `MagicSquared.Synthesis.PowerAndVariantTable` · **Owner**: `d9b-5`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `2260e8b81e9c85c5…` (frozen) · **`.olean`**: `82,504` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Power and Variant Landscape (`magic_square_variant_landscape`)**:
simultaneously establishes
- **(a)** no `3 × 3` magic square of 9 distinct positive fourth powers exists;
- **(b)** magic squares of distinct non-negative squares are equivalent to positive squares
  (`IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S`) because `0` cannot occur;
- **(c)** no `3 × 3` bimagic square of 9 distinct integers exists;
while all five benchmark relaxations and multiplicative/near-miss variants DO exist:
- **(d)** a `3 × 3` multiplicative magic square of 9 distinct positive squares;
- **(e)** a `3 × 3` full 8-line magic square of repeated positive squares (`¬ AllDistinct S`);
- **(f)** an Euler `3 × 3` semi-magic square (6 of 8 lines) of 9 distinct positive squares;
- **(g)** a Sallows `3 × 3` 7-of-8-line square of 9 distinct positive squares; and
- **(h)** Bremner's `3 × 3` full 8-line magic square of 9 distinct positive integers containing
  7 positive squares and 2 non-squares. -/
theorem magic_square_variant_landscape :
    -- (a) No 3×3 magic square of 9 distinct positive 4th powers exists
    (¬ ∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveFourthPowers S) ∧
    -- (b) Non-negative squares ↔ positive squares (0 impossible)
    ((∀ S : Square3x3, IsMagicSquareOfNonNegSquares S ↔ IsMagicSquareOfSquares S) ∧
      (¬ ∃ S : Square3x3, IsMagicSquareOfNonNegSquares S ∧ (0 : ℤ) ∈ S.toList)) ∧
    -- (c) No 3×3 distinct bimagic square exists
    (¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2) ∧
    -- (d) Multiplicative 9-distinct-positive-square magic square exists
    (∃ S : Square3x3,
      (∃ P : ℤ, 0 < P ∧ IsMultMagicProduct S P) ∧ AllDistinct S ∧ AllPositiveSquares S) ∧
    -- (e) Repeated-entry 8-line positive-square magic square exists
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllPositiveSquares S ∧ ¬ AllDistinct S) ∧
    -- (f) Euler semi-magic 9-distinct-positive-square square exists
    (∃ S : Square3x3,
      (∃ M : ℤ, IsSemiMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S ∧
      ¬ ∃ M : ℤ, IsMagicSum S M) ∧
    -- (g) Sallows 7-of-8-line 9-distinct-positive-square square exists
    (∃ S : Square3x3, ∃ M : ℤ,
      AllDistinct S ∧ AllPositiveSquares S ∧
      S.lineSums.countP (fun x => x = M) = 7 ∧
      ¬ IsMagicSum S M ∧ ¬ ∃ M' : ℤ, IsMagicSum S M') ∧
    -- (h) Bremner 7-of-9-square 8-line distinct positive magic square exists
    (∃ S : Square3x3,
      (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ (∀ x ∈ S.toList, 0 < x) ∧
      (IsPosSquare S.a00 ∧ IsPosSquare S.a02 ∧
       IsPosSquare S.a10 ∧ IsPosSquare S.a11 ∧ IsPosSquare S.a12 ∧
       IsPosSquare S.a21 ∧ IsPosSquare S.a22) ∧
      ¬ IsSquareInt S.a01 ∧ ¬ IsSquareInt S.a20) :=
```

#### `MagicSquared.Synthesis.PureAlgebraicBound8000.pure_not_exists_magic_square_center_le_64000000`

- **Source**: `MagicSquared/Synthesis/PureAlgebraicBound8000.lean` (`L998–L1001`) · **Module**: `MagicSquared.Synthesis.PureAlgebraicBound8000` · **Owner**: `w4d12-1` · **Frontier `P014`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `941fe931d9e2e29b…` (frozen) · **`.olean`**: `5,099,024` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has
`S.a11 ≤ 64,000,000` (`8,000²`), proved with standard Lean axioms only. -/
theorem pure_not_exists_magic_square_center_le_64000000 :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 ≤ 64000000 := by
```

#### `MagicSquared.Synthesis.PureAlgebraicBound8000.pure_not_exists_magic_square_sum_le_192000000`

- **Source**: `MagicSquared/Synthesis/PureAlgebraicBound8000.lean` (`L1006–L1009`) · **Module**: `MagicSquared.Synthesis.PureAlgebraicBound8000` · **Owner**: `w4d12-1` · **Frontier `P014`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `941fe931d9e2e29b…` (frozen) · **`.olean`**: `5,099,024` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Negated existential form: no `3×3` magic square of 9 distinct positive squares has magic sum
`M ≤ 192,000,000` (`3 × 8,000²`), proved with standard Lean axioms only. -/
theorem pure_not_exists_magic_square_sum_le_192000000 :
    ¬ ∃ S : Square3x3, ∃ M : ℤ, IsMagicSquareOfSquares S ∧ IsMagicSum S M ∧ M ≤ 192000000 := by
```

#### `MagicSquared.Synthesis.ReducedConjectureEquivalence.exists_magic_square_iff_open_frontier`

- **Source**: `MagicSquared/Synthesis/ReducedConjectureEquivalence.lean` (`L351–L354`) · **Module**: `MagicSquared.Synthesis.ReducedConjectureEquivalence` · **Owner**: `d9b-4`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `136575fd635dabf9…` (frozen) · **`.olean`**: `1,519,496` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Positive equivalence between existence of a `3 × 3` magic square of distinct positive squares
and `OpenFrontierWitness`. -/
theorem exists_magic_square_iff_open_frontier :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ OpenFrontierWitness :=
```

#### `MagicSquared.Synthesis.ReducedConjectureEquivalence.no_magic_square_iff_no_open_frontier`

- **Source**: `MagicSquared/Synthesis/ReducedConjectureEquivalence.lean` (`L357–L361`) · **Module**: `MagicSquared.Synthesis.ReducedConjectureEquivalence` · **Owner**: `d9b-4`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `136575fd635dabf9…` (frozen) · **`.olean`**: `1,519,496` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Main Synthesis Equivalence (`no_magic_square_iff_no_open_frontier`).**
No `3 × 3` magic square of 9 distinct positive squares exists if and only if no
`OpenFrontierWitness` exists. -/
theorem no_magic_square_iff_no_open_frontier :
    (¬ ∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ ¬ OpenFrontierWitness :=
```

#### `MagicSquared.Synthesis.TwoPrimeCompleteFrontier.primitive_two_prime_complete_frontier`

- **Source**: `MagicSquared/Synthesis/TwoPrimeCompleteFrontier.lean` (`L178–L222`) · **Module**: `MagicSquared.Synthesis.TwoPrimeCompleteFrontier` · **Owner**: `w4d910-2`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b77852da5f0deea1…` (frozen) · **`.olean`**: `801,488` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Complete Primitive Two-Prime Frontier Theorem (`c = p ^ a * q ^ b`).**
For any primitive magic square of squares `R : RootSquare3x3` whose center root has two-prime
factorization `R.r11 = p ^ a * q ^ b` (`p, q` primes, `a, b : ℕ` — with **no** extra hypotheses on
distinctness, residue mod 4, or positivity of `a, b`):
1. `p ≠ q`, `p % 4 = 1`, `q % 4 = 1`, `1 ≤ a`, `1 ≤ b`, **`a + b ≥ 3`**, and `1524 < R.r11`;
2. In every Lucas presentation `R.toSquare = lucasSquare C u v`, both `p` and `q` have minimum step
   valuation `0` and at least `3` zero valuations among `[u, v, u + v, u - v]`;
3. `p ^ a * q ^ b` admits **exact two** distinct completely primitive ordered Pythagorean pairs
   `(X₁, Y₁) ≠ (X₂, Y₂)`, and the `4` magic Pythagorean triangles
   `T = [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]` contain **both** `(X₁, Y₁)` and `(X₂, Y₂)`
   (`countP Nat.Coprime = 2`), **exact 1** pure `p`-multiple, **exact 1** pure `q`-multiple, and
   **zero** joint `p * q`-multiples. -/
theorem primitive_two_prime_complete_frontier {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmag : IsMagicSquareOfSquares R.toSquare) (hcen : R.r11 = p ^ a * q ^ b) :
    (p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≥ 3 ∧ 1524 < R.r11) ∧
    (∀ C u v : ℤ, R.toSquare = lucasSquare C u v →
      min (vp p u) (vp p v) = 0 ∧
      [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 ∧
      min (vp q u) (vp q v) = 0 ∧
      [vp q u, vp q v, vp q (u + v), vp q (u - v)].count 0 ≥ 3) ∧
    (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      let T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧ 2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
      T.Nodup ∧
      (∃ X₁ Y₁ X₂ Y₂ : ℕ,
        (0 < X₁ ∧ X₁ < Y₁ ∧ X₁ ^ 2 + Y₁ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₁ Y₁) ∧
        (0 < X₂ ∧ X₂ < Y₂ ∧ X₂ ^ 2 + Y₂ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₂ Y₂) ∧
        (X₁, Y₁) ≠ (X₂, Y₂) ∧ (X₁, Y₁) ∈ T ∧ (X₂, Y₂) ∈ T) ∧
      T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
      (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
        (A, B) ∈ T) ∧
      T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
      (∃! x, x ∈ T ∧ p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) ∧
      T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
      (∃! x, x ∈ T ∧ q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) ∧
      (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2))) := by
```

#### `MagicSquared.Synthesis.TwoPrimeCompleteFrontier.two_prime_and_pure_bound_synthesis`

- **Source**: `MagicSquared/Synthesis/TwoPrimeCompleteFrontier.lean` (`L250–L321`) · **Module**: `MagicSquared.Synthesis.TwoPrimeCompleteFrontier` · **Owner**: `w4d910-2`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `b77852da5f0deea1…` (frozen) · **`.olean`**: `801,488` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Two-Prime & Pure-Kernel Bound Synthesis (`two_prime_and_pure_bound_synthesis`).**
Established purely in the Lean kernel with standard axioms only (`VERIFIED`, zero `native_decide`):
1. **Family Impossibilities (`≤ 1` split prime & squarefree split semiprime)**:
   - Every prime-power center `c = p ^ k`, every `0`-split-prime center `c = 2 ^ a * m`, and every
     `≤ 1`-split-prime center `c = 2 ^ a * m * p ^ k` (primes dividing `m` congruent to `3 mod 4`)
     is impossible;
   - Every semiprime center `c = p * q` and every squarefree-split-semiprime center
     `c = 2 ^ a * m * p * q` (primes dividing `m` congruent to `3 mod 4`) is impossible.
2. **Pure-Kernel Universal Lower Bounds**:
   - Every magic square of squares `S` satisfies `1500 < c` (when `S.a11 = c²`),
     `2,250,000 < S.a11`, and `6,750,000 < M` (when `IsMagicSum S M`).
3. **Primitive Valuation-Zero & General Two-Prime Structure (`c = p ^ a * q ^ b`)**:
   - Every prime `r ∣ R.r11` on any primitive `R` satisfies `min (vp r u) (vp r v) = 0` and has at
     least `3` zero step valuations among `[u, v, u + v, u - v]`;
   - Any primitive `R` with `R.r11 = p ^ a * q ^ b` (`p, q` primes) must satisfy `p ≠ q`,
     `p % 4 = 1`, `q % 4 = 1`, `1 ≤ a`, `1 ≤ b`, **`a + b ≥ 3`**, `1524 < R.r11`, and use **both**
     distinct completely primitive triangles `(X₁, Y₁) ≠ (X₂, Y₂)` of `p ^ a * q ^ b` +
     **exact 1** pure `p`-multiple + **exact 1** pure `q`-multiple (with **zero** `p * q`-multiples)! -/
theorem two_prime_and_pure_bound_synthesis :
    -- (1) ≤ 1 split-prime & squarefree split-semiprime center families are impossible
    ((∀ p k : ℕ, Nat.Prime p → ∀ S : Square3x3,
        IsMagicSquareOfSquares S → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2) ∧
     (∀ a m : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
        ∀ S : Square3x3, IsMagicSquareOfSquares S →
          S.a11 ≠ ((2 ^ a * m : ℕ) : ℤ) ^ 2) ∧
     (∀ a m p k : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p →
        ∀ S : Square3x3, IsMagicSquareOfSquares S →
          S.a11 ≠ ((2 ^ a * m * p ^ k : ℕ) : ℤ) ^ 2) ∧
     (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → ∀ S : Square3x3,
        IsMagicSquareOfSquares S → S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2) ∧
     (∀ a m p q : ℕ, (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) → Nat.Prime p → Nat.Prime q →
        ∀ S : Square3x3, IsMagicSquareOfSquares S →
          S.a11 ≠ ((2 ^ a * m * p * q : ℕ) : ℤ) ^ 2)) ∧
    -- (2) Pure-kernel universal lower bounds 1500 < c, 2,250,000 < S.a11, 6,750,000 < M
    ((∀ S : Square3x3, IsMagicSquareOfSquares S → ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 1500 < c) ∧
     (∀ S : Square3x3, IsMagicSquareOfSquares S → 2250000 < S.a11) ∧
     (∀ S : Square3x3, ∀ M : ℤ, IsMagicSquareOfSquares S → IsMagicSum S M → 6750000 < M)) ∧
    -- (3) Universal primitive valuation-zero & general two-prime frontier c = p^a * q^b
    ((∀ (R : RootSquare3x3) (C u v : ℤ) (r : ℕ),
        R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
        R.toSquare = lucasSquare C u v → Nat.Prime r → r ∣ R.r11 →
        min (vp r u) (vp r v) = 0 ∧
        [vp r u, vp r v, vp r (u + v), vp r (u - v)].count 0 ≥ 3) ∧
     (∀ (p q a b : ℕ) (R : RootSquare3x3),
        Nat.Prime p → Nat.Prime q →
        R.AllPos → R.IsPrimitive → IsMagicSquareOfSquares R.toSquare →
        R.r11 = p ^ a * q ^ b →
        (p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≥ 3 ∧ 1524 < R.r11) ∧
        (∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
          let T : List (ℕ × ℕ) := [(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)]
          (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = (p ^ a * q ^ b) ^ 2) ∧
          (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧
            2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧ 2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧
            2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧ 2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
          p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
          (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
          T.Nodup ∧
          (∃ X₁ Y₁ X₂ Y₂ : ℕ,
            (0 < X₁ ∧ X₁ < Y₁ ∧ X₁ ^ 2 + Y₁ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₁ Y₁) ∧
            (0 < X₂ ∧ X₂ < Y₂ ∧ X₂ ^ 2 + Y₂ ^ 2 = (p ^ a * q ^ b) ^ 2 ∧ Nat.Coprime X₂ Y₂) ∧
            (X₁, Y₁) ≠ (X₂, Y₂) ∧ (X₁, Y₁) ∈ T ∧ (X₂, Y₂) ∈ T) ∧
          T.countP (fun x => decide (Nat.Coprime x.1 x.2)) = 2 ∧
          (∀ A B : ℕ, 0 < A → A < B → A ^ 2 + B ^ 2 = (p ^ a * q ^ b) ^ 2 → Nat.Coprime A B →
            (A, B) ∈ T) ∧
          T.countP (fun x => decide (p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2)) = 1 ∧
          (∃! x, x ∈ T ∧ p ∣ Nat.gcd x.1 x.2 ∧ ¬ q ∣ Nat.gcd x.1 x.2) ∧
          T.countP (fun x => decide (q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2)) = 1 ∧
          (∃! x, x ∈ T ∧ q ∣ Nat.gcd x.1 x.2 ∧ ¬ p ∣ Nat.gcd x.1 x.2) ∧
          (∀ x ∈ T, ¬ (p ∣ Nat.gcd x.1 x.2 ∧ q ∣ Nat.gcd x.1 x.2))))) := by
```

#### `MagicSquared.Synthesis.UltimateObstructions150k.ultimate_primitive_magic_square_obstructions`

- **Source**: `MagicSquared/Synthesis/UltimateObstructions150k.lean` (`L224–L255`) · **Module**: `MagicSquared.Synthesis.UltimateObstructions150k` · **Owner**: `w4d910-5`
- **Gate**: `CERTIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `e05c16a869f1de5a…` (frozen) · **`.olean`**: `876,200` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`, `propext`]

```lean
/-- Specialized certified obstruction package on any primitive root grid `R : RootSquare3x3`,
upgrading `primitive_magic_square_obstructions` with `150,000 < R.r11`, semiprime exclusion
`R.r11 ≠ p * q`, `59,430,571,200 ∣ u * v`, and `D_master ∣ u * v * (u + v) * (u - v)`. -/
theorem ultimate_primitive_magic_square_obstructions (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    let C : ℤ := (R.r11 : ℤ) ^ 2
    let u : ℤ := R.toSquare.a22 - R.toSquare.a11
    let v : ℤ := R.toSquare.a20 - R.toSquare.a11
    150000 < R.r11 ∧
    22500000000 < R.toSquare.a11 ∧
    R.r11 % 4 = 1 ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 → p % 4 = 1) ∧
    (∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → R.r11 ≠ p * q) ∧
    (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ∣ R.r11 ∧ p₂ ∣ R.r11) ∧
    R.toSquare = lucasSquare C u v ∧
    ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
    masterUVDivisor ∣ u * v ∧
    D_master ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (∀ r s : ℤ,
      (R.toSquare.a00, R.toSquare.a22) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a01, R.toSquare.a21) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a02, R.toSquare.a20) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a10, R.toSquare.a12) ≠ (r ^ 4, s ^ 4)) ∧
    (∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u C Y₁ ∧
      IsNonTwoTorsionPoint v C Y₂ ∧
      IsNonTwoTorsionPoint (u + v) C Y₃ ∧
      IsNonTwoTorsionPoint (u - v) C Y₄) := by
```

#### `MagicSquared.Synthesis.UltimateObstructions150k.ultimate_lucas_magic_square_obstructions`

- **Source**: `MagicSquared/Synthesis/UltimateObstructions150k.lean` (`L281–L307`) · **Module**: `MagicSquared.Synthesis.UltimateObstructions150k` · **Owner**: `w4d910-5`
- **Gate**: `CERTIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `e05c16a869f1de5a…` (frozen) · **`.olean`**: `876,200` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`, `propext`]

```lean
/-- Direct Lucas-form certified obstructions on any (not necessarily primitive) magic square of
squares `S = lucasSquare ((c : ℤ) ^ 2) u v`. -/
theorem ultimate_lucas_magic_square_obstructions (S : Square3x3) (c : ℕ) (u v : ℤ)
    (hS : IsMagicSquareOfSquares S) (hluc : S = lucasSquare ((c : ℤ) ^ 2) u v) :
    150000 < c ∧
    22500000000 < S.a11 ∧
    (∀ M : ℤ, IsMagicSum S M → 67500000000 < M) ∧
    (∀ a m p k : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → c ≠ 2 ^ a * m * p ^ k) ∧
    (∀ a m p q : ℕ,
      (∀ r : ℕ, Nat.Prime r → r ∣ m → r % 4 = 3) →
      Nat.Prime p → Nat.Prime q → c ≠ 2 ^ a * m * p * q) ∧
    masterUVDivisor ∣ u * v ∧
    D_master ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (∀ r s : ℤ,
      (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
      (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
      (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
      (S.a10, S.a12) ≠ (r ^ 4, s ^ 4)) ∧
    (∃ Y₁ Y₂ Y₃ Y₄ : ℤ,
      IsNonTwoTorsionPoint u ((c : ℤ) ^ 2) Y₁ ∧
      IsNonTwoTorsionPoint v ((c : ℤ) ^ 2) Y₂ ∧
      IsNonTwoTorsionPoint (u + v) ((c : ℤ) ^ 2) Y₃ ∧
      IsNonTwoTorsionPoint (u - v) ((c : ℤ) ^ 2) Y₄) := by
```

#### `MagicSquared.Synthesis.UnifiedConjectureEquivalences.exists_magic_iff_six_quadrics`

- **Source**: `MagicSquared/Synthesis/UnifiedConjectureEquivalences.lean` (`L255–L258`) · **Module**: `MagicSquared.Synthesis.UnifiedConjectureEquivalences` · **Owner**: `w4d910-3` · **Frontier `P002`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `102ad3605b1cfed2…` (frozen) · **`.olean`**: `813,120` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- Six-quadrics existential equivalence (`P₁ ↔ P₅`). -/
theorem exists_magic_iff_six_quadrics :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ R : RootSquare3x3, SixQuadricsSystem R ∧ AllDistinct R.toSquare ∧ R.AllPos) := by
```

#### `MagicSquared.Synthesis.UnifiedConjectureEquivalences.ten_way_magic_square_conjecture_equivalences`

- **Source**: `MagicSquared/Synthesis/UnifiedConjectureEquivalences.lean` (`L266–L306`) · **Module**: `MagicSquared.Synthesis.UnifiedConjectureEquivalences` · **Owner**: `w4d910-3` · **Frontier `P002`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_STRUCTURAL_SYNTHESIS` · **SHA-256**: `102ad3605b1cfed2…` (frozen) · **`.olean`**: `813,120` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **Master Ten-Way Conjecture Equivalence Theorem (`ten_way_magic_square_conjecture_equivalences`)**:
proves the pairwise equivalence of `∃ S : Square3x3, IsMagicSquareOfSquares S` across all 10
formulations spanning integer grids, non-negative squares, rational grids, taxonomic deficits,
projective 6-quadric geometry, Pythagorean triangles, the Wave-4 primitive Diophantine frontier,
linked genus-5 systems, Bachet–Fermat doubled abscissas, and dual 2-isogeny Kummer lifts. -/
theorem ten_way_magic_square_conjecture_equivalences :
    -- (1 ↔ 2) Non-negative squares (0 automatically impossible)
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ S : Square3x3, IsMagicSquareOfNonNegSquares S)) ∧
    -- (1 ↔ 3) Rational 3×3 magic squares of squares over ℚ
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ Q : Square3x3Rat, IsMagicSquareOfRatSquares Q)) ∧
    -- (1 ↔ 4) Computable taxonomic (8, 9, 9) zero-deficit grids
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ S : Square3x3, taxonomyDeficit S = 0)) ∧
    -- (1 ↔ 5) Six-quadrics variety in ℙ⁸
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ R : RootSquare3x3, SixQuadricsSystem R ∧ AllDistinct R.toSquare ∧ R.AllPos)) ∧
    -- (1 ↔ 6) Four equal-hypotenuse Pythagorean triangles
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
        0 < c ∧
        (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
        (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
        (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
        (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
        (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
          2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
          2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
        p₂ * q₂ < p₁ * q₁ ∧ p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧ p₄ * q₄ = p₁ * q₁ - p₂ * q₂)) ∧
    -- (1 ↔ 7) Strengthened Wave-4 Open Frontier Witness (1525 ≤ R.r11, Ω ≥ 3, D_master)
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ Wave4OpenFrontierWitness) ∧
    -- (1 ↔ 8) Linked genus-5 curve system
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ L : LinkedCurveSystem, L.AllPos ∧ L.NonDegenerate)) ∧
    -- (1 ↔ 9) Shared Bachet–Fermat doubled abscissa [2]Q_k over ℚ
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedDoubledAbscissaRat) ∧
    -- (1 ↔ 10) Shared dual 2-isogeny Kummer abscissa on E'_u, E'_v, E'_{u+v}, E'_{u-v}
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ SharedDualKummerAbscissaRat) ∧
    -- Uncoupled dual-Kummer solvability contrast (dropping shared abscissa X₁ = X₂ = X₃ = X₄)
    UncoupledDualKummerAbscissaRat :=
```

### Division 10: Verification, Integration & Telemetry (`@lead-10`, 11 Flagship Declarations)

#### `MagicSquared.Audit.audit_def_IsMagicSquareOfSquares_raw`

- **Source**: `MagicSquared/Audit.lean` (`L67–L81`) · **Module**: `MagicSquared.Audit` · **Owner**: `d9b-6`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `874f8511b9833ca9…` (frozen) · **`.olean`**: `123,248` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`propext`]

```lean
/-- Complete raw-primitive definitional unfolding of `IsMagicSquareOfSquares`. -/
theorem audit_def_IsMagicSquareOfSquares_raw (S : Square3x3) :
    IsMagicSquareOfSquares S = (
      (∃ M : ℤ,
        S.a00 + S.a01 + S.a02 = M ∧
        S.a10 + S.a11 + S.a12 = M ∧
        S.a20 + S.a21 + S.a22 = M ∧
        S.a00 + S.a10 + S.a20 = M ∧
        S.a01 + S.a11 + S.a21 = M ∧
        S.a02 + S.a12 + S.a22 = M ∧
        S.a00 + S.a11 + S.a22 = M ∧
        S.a02 + S.a11 + S.a20 = M) ∧
      [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
      (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
        0 < x ∧ ∃ r : ℤ, x = r ^ 2)) := rfl
```

#### `MagicSquared.Audit.audit_exists_magic_iff_exists_center_four_pythagorean_triangles`

- **Source**: `MagicSquared/Audit.lean` (`L320–L337`) · **Module**: `MagicSquared.Audit` · **Owner**: `d9b-6`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `874f8511b9833ca9…` (frozen) · **`.olean`**: `123,248` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **9c. Global Four-Pythagorean-Triangle Equivalence (`PythagoreanEquiv`)**: -/
theorem audit_exists_magic_iff_exists_center_four_pythagorean_triangles :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
    (∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      0 < c ∧
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂) :=
  MagicSquared.Core.PythagoreanEquiv.exists_magic_iff_exists_center_four_pythagorean_triangles

end MagicSquared.Audit
```

#### `MagicSquared.AuditComplete.audit_complete_def_IsMagicSquareOfSquares_raw`

- **Source**: `MagicSquared/AuditComplete.lean` (`L56–L65`) · **Module**: `MagicSquared.AuditComplete` · **Owner**: `w4d910-8` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b036c779d9932abd…` (frozen) · **`.olean`**: `127,400` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`propext`]

```lean
theorem audit_complete_def_IsMagicSquareOfSquares_raw (S : Square3x3) :
    IsMagicSquareOfSquares S = (
      (∃ M : ℤ,
        S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧
        S.a20 + S.a21 + S.a22 = M ∧ S.a00 + S.a10 + S.a20 = M ∧
        S.a01 + S.a11 + S.a21 = M ∧ S.a02 + S.a12 + S.a22 = M ∧
        S.a00 + S.a11 + S.a22 = M ∧ S.a02 + S.a11 + S.a20 = M) ∧
      [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
      (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
        0 < x ∧ ∃ r : ℤ, x = r ^ 2)) := rfl
```

#### `MagicSquared.AuditComplete.audit_raw_no_magic_square_semiprime_center`

- **Source**: `MagicSquared/AuditComplete.lean` (`L104–L115`) · **Module**: `MagicSquared.AuditComplete` · **Owner**: `w4d910-8` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b036c779d9932abd…` (frozen) · **`.olean`**: `127,400` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
theorem audit_raw_no_magic_square_semiprime_center :
    ∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → ∀ S : Square3x3,
      ((∃ M : ℤ,
          S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧
          S.a20 + S.a21 + S.a22 = M ∧ S.a00 + S.a10 + S.a20 = M ∧
          S.a01 + S.a11 + S.a21 = M ∧ S.a02 + S.a12 + S.a22 = M ∧
          S.a00 + S.a11 + S.a22 = M ∧ S.a02 + S.a11 + S.a20 = M) ∧
       [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
       (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
          0 < x ∧ ∃ r : ℤ, x = r ^ 2)) →
      S.a11 ≠ ((p * q : ℕ) : ℤ) ^ 2 :=
  MagicSquared.Gaussian.SemiprimeCenterImpossibility.no_magic_square_semiprime_center
```

#### `MagicSquared.AuditComplete.audit_raw_pure_no_magic_square_center_le_10024`

- **Source**: `MagicSquared/AuditComplete.lean` (`L117–L128`) · **Module**: `MagicSquared.AuditComplete` · **Owner**: `w4d910-8` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b036c779d9932abd…` (frozen) · **`.olean`**: `127,400` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
theorem audit_raw_pure_no_magic_square_center_le_10024 :
    ∀ S : Square3x3,
      ((∃ M : ℤ,
          S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧
          S.a20 + S.a21 + S.a22 = M ∧ S.a00 + S.a10 + S.a20 = M ∧
          S.a01 + S.a11 + S.a21 = M ∧ S.a02 + S.a12 + S.a22 = M ∧
          S.a00 + S.a11 + S.a22 = M ∧ S.a02 + S.a11 + S.a20 = M) ∧
       [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
       (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
          0 < x ∧ ∃ r : ℤ, x = r ^ 2)) →
      ∀ c : ℕ, S.a11 = (c : ℤ) ^ 2 → 10024 < c :=
  MagicSquared.Gaussian.UniversalPureLowerBound5000.pure_no_magic_square_center_le_10024
```

#### `MagicSquared.AuditComplete.audit_raw_no_magic_square_of_int_powers_three_or_four_dvd`

- **Source**: `MagicSquared/AuditComplete.lean` (`L130–L141`) · **Module**: `MagicSquared.AuditComplete` · **Owner**: `w4d910-8` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b036c779d9932abd…` (frozen) · **`.olean`**: `127,400` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
theorem audit_raw_no_magic_square_of_int_powers_three_or_four_dvd :
    ∀ {m : ℕ}, 3 ∣ m ∨ 4 ∣ m →
      ¬ ∃ S : Square3x3,
        (∃ M : ℤ,
          S.a00 + S.a01 + S.a02 = M ∧ S.a10 + S.a11 + S.a12 = M ∧
          S.a20 + S.a21 + S.a22 = M ∧ S.a00 + S.a10 + S.a20 = M ∧
          S.a01 + S.a11 + S.a21 = M ∧ S.a02 + S.a12 + S.a22 = M ∧
          S.a00 + S.a11 + S.a22 = M ∧ S.a02 + S.a11 + S.a20 = M) ∧
        [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
        (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
          ∃ r : ℤ, x = r ^ m) :=
  MagicSquared.Synthesis.CompletePowerExponentLandscape.no_magic_square_of_int_powers_of_three_or_four_dvd
```

#### `MagicSquared.AuditComplete.audit_complete_ten_way_conjecture_equivalences`

- **Source**: `MagicSquared/AuditComplete.lean` (`L303–L335`) · **Module**: `MagicSquared.AuditComplete` · **Owner**: `w4d910-8` · **Wave-5 `P023`**
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `b036c779d9932abd…` (frozen) · **`.olean`**: `127,400` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
theorem audit_complete_ten_way_conjecture_equivalences :
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ S : Square3x3,
        MagicSquared.Descent.NonNegativeSquaresPrimePower.IsMagicSquareOfNonNegSquares S)) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ Q : MagicSquared.Core.RationalMagicSquares.Square3x3Rat,
        MagicSquared.Core.RationalMagicSquares.IsMagicSquareOfRatSquares Q)) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ S : Square3x3, MagicSquared.Literature.NearMissTaxonomicTable.taxonomyDeficit S = 0)) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ R : RootSquare3x3,
        MagicSquared.Geometry.SixQuadricsVariety.SixQuadricsSystem R ∧
        AllDistinct R.toSquare ∧ R.AllPos)) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ c p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
        0 < c ∧
        (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
        (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
        (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
        (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
        (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
          2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
          2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
        p₂ * q₂ < p₁ * q₁ ∧ p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧ p₄ * q₄ = p₁ * q₁ - p₂ * q₂)) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ Wave4OpenFrontierWitness) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      (∃ L : MagicSquared.Elliptic.LinkedGenusFiveSystem.LinkedCurveSystem,
        L.AllPos ∧ L.NonDegenerate)) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      MagicSquared.Synthesis.EllipticObstructionIsolation.SharedDoubledAbscissaRat) ∧
    ((∃ S : Square3x3, IsMagicSquareOfSquares S) ↔
      MagicSquared.Synthesis.SharedDualKummerAbscissaRat) ∧
    MagicSquared.Synthesis.UncoupledDualKummerAbscissaRat :=
```

#### `MagicSquared.AuditWave4.audit_w4_exists_normalized_four_congruent_steps_quadruple`

- **Source**: `MagicSquared/AuditWave4.lean` (`L301–L311`) · **Module**: `MagicSquared.AuditWave4` · **Owner**: `w4d910-8`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `f3cfda050189a8f7…` (frozen) · **`.olean`**: `151,744` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **9a. Simultaneous Four-Congruent-Step Rational Quadruple (`FourCongruentStepsWitness`)**: -/
theorem audit_w4_exists_normalized_four_congruent_steps_quadruple :
    ∃ (u v : ℤ) (α₁ Y₁ α₂ Y₂ α₃ Y₃ α₄ Y₄ : ℚ),
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
      0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < α₄ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat (u : ℚ) (α₁ ^ 2) Y₁ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat (v : ℚ) (α₂ ^ 2) Y₂ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat ((u + v : ℤ) : ℚ) (α₃ ^ 2) Y₃ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPointRat ((u - v : ℤ) : ℚ) (α₄ ^ 2) Y₄ :=
  MagicSquared.Literature.FourCongruentStepsWitness.exists_normalized_four_congruent_steps_quadruple
```

#### `MagicSquared.AuditWave4.audit_w4_exists_normalized_four_congruent_steps_quadruple_int`

- **Source**: `MagicSquared/AuditWave4.lean` (`L313–L326`) · **Module**: `MagicSquared.AuditWave4` · **Owner**: `w4d910-8`
- **Gate**: `VERIFIED` · **Epistemic Tier**: `NOVEL_LEAN_FORMALIZATION` · **SHA-256**: `f3cfda050189a8f7…` (frozen) · **`.olean`**: `151,744` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Quot.sound`, `propext`]

```lean
/-- **9b. Integral Uncoupled Four-Congruent-Step Quadruple (`FourCongruentStepsWitness`)**: -/
theorem audit_w4_exists_normalized_four_congruent_steps_quadruple_int :
    ∃ (u v c₁ Y₁ c₂ Y₂ c₃ Y₃ c₄ Y₄ : ℤ),
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      (∀ C : ℤ, AllDistinct (lucasSquare C u v)) ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      [c₁ ^ 2, c₂ ^ 2, c₃ ^ 2, c₄ ^ 2].Nodup ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint u (c₁ ^ 2) Y₁ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint v (c₂ ^ 2) Y₂ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint (u + v) (c₃ ^ 2) Y₃ ∧
      MagicSquared.Elliptic.IsNonTwoTorsionPoint (u - v) (c₄ ^ 2) Y₄ :=
  MagicSquared.Literature.FourCongruentStepsWitness.exists_normalized_four_congruent_steps_quadruple_int

end MagicSquared.AuditWave4
```

#### `MagicSquared.CertifiedAudit.audit_raw_center_entry_gt_22500000000`

- **Source**: `MagicSquared/CertifiedAudit.lean` (`L267–L284`) · **Module**: `MagicSquared.CertifiedAudit` · **Owner**: `w4d910-9`
- **Gate**: `CERTIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `d893ecca8522090d…` (frozen) · **`.olean`**: `126,992` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`, `propext`]

```lean
/-- Direct kernel definitional match of `center_entry_gt_22500000000` against the fully unfolded
raw-primitive `Square3x3` equations. -/
theorem audit_raw_center_entry_gt_22500000000 :
    ∀ (S : Square3x3),
      ((∃ M : ℤ,
          S.a00 + S.a01 + S.a02 = M ∧
          S.a10 + S.a11 + S.a12 = M ∧
          S.a20 + S.a21 + S.a22 = M ∧
          S.a00 + S.a10 + S.a20 = M ∧
          S.a01 + S.a11 + S.a21 = M ∧
          S.a02 + S.a12 + S.a22 = M ∧
          S.a00 + S.a11 + S.a22 = M ∧
          S.a02 + S.a11 + S.a20 = M) ∧
        [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
        (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
          0 < x ∧ ∃ r : ℤ, x = r ^ 2)) →
      22500000000 < S.a11 :=
  MagicSquared.Certificates.center_entry_gt_22500000000
```

#### `MagicSquared.CertifiedAudit.audit_raw_magic_sum_gt_67500000000`

- **Source**: `MagicSquared/CertifiedAudit.lean` (`L286–L310`) · **Module**: `MagicSquared.CertifiedAudit` · **Owner**: `w4d910-9`
- **Gate**: `CERTIFIED` · **Epistemic Tier**: `FORMALLY_CERTIFIED_COMPUTATION` · **SHA-256**: `d893ecca8522090d…` (frozen) · **`.olean`**: `126,992` bytes
- **Kernel Constant**: `thmInfo` · **Live `collectAxioms`**: [`Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`, `propext`]

```lean
/-- Direct kernel definitional match of `magic_sum_gt_67500000000` against the fully unfolded
raw-primitive `Square3x3` equations for both `IsMagicSquareOfSquares` and `IsMagicSum`. -/
theorem audit_raw_magic_sum_gt_67500000000 :
    ∀ (S : Square3x3) (M : ℤ),
      ((∃ M₀ : ℤ,
          S.a00 + S.a01 + S.a02 = M₀ ∧
          S.a10 + S.a11 + S.a12 = M₀ ∧
          S.a20 + S.a21 + S.a22 = M₀ ∧
          S.a00 + S.a10 + S.a20 = M₀ ∧
          S.a01 + S.a11 + S.a21 = M₀ ∧
          S.a02 + S.a12 + S.a22 = M₀ ∧
          S.a00 + S.a11 + S.a22 = M₀ ∧
          S.a02 + S.a11 + S.a20 = M₀) ∧
        [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22].Nodup ∧
        (∀ x ∈ [S.a00, S.a01, S.a02, S.a10, S.a11, S.a12, S.a20, S.a21, S.a22],
          0 < x ∧ ∃ r : ℤ, x = r ^ 2)) →
      (S.a00 + S.a01 + S.a02 = M ∧
        S.a10 + S.a11 + S.a12 = M ∧
        S.a20 + S.a21 + S.a22 = M ∧
        S.a00 + S.a10 + S.a20 = M ∧
        S.a01 + S.a11 + S.a21 = M ∧
        S.a02 + S.a12 + S.a22 = M ∧
        S.a00 + S.a11 + S.a22 = M ∧
        S.a02 + S.a11 + S.a20 = M) →
      67500000000 < M :=
```
