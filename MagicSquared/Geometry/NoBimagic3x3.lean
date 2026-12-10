import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Impossibility of Non-Trivial 3×3 Bimagic Squares (Benson–Jacoby)

A `3×3` integer grid `S` is **bimagic** with magic sum `M` and second-moment sum `M2`
(`IsBimagicSum S M M2`) if all 3 rows, 3 columns, and 2 main diagonals sum to `M`, and the squares
of the entries along all 3 rows, 3 columns, and 2 main diagonals sum to `M2`.

Using the Lucas parametrization `S = lucasSquare C u v` (`isMagic_iff_lucas`), we compute all eight
second-moment line sums explicitly:
- Main diagonal: `3 * C^2 + 2 * u^2`
- Anti-diagonal: `3 * C^2 + 2 * v^2`
- Middle row: `3 * C^2 + 2 * (u - v)^2`
- Middle column: `3 * C^2 + 2 * (u + v)^2`
- Outer rows: `3 * C^2 + 2 * (u^2 + u * v + v^2)`
- Outer columns: `3 * C^2 + 2 * (u^2 - u * v + v^2)`

Comparing Row 0 and Col 0 forces `4 * u * v = 0` (already contradicting `AllDistinct` via
`distinct_lucas_iff`), while comparing the two diagonals forces `2 * u^2 = 2 * v^2` (or by the
parallelogram identity on the four central lines directly, `M2 = 3 * C^2` and `u = v = 0`). Thus:
1. Every `3×3` integer bimagic square is completely constant (`S = lucasSquare S.a11 0 0`), and
2. No `3×3` bimagic square can have pairwise distinct entries (`no_distinct_3x3_bimagic_square`).
-/

namespace MagicSquared.Geometry.NoBimagic3x3

/-- A `3×3` integer grid `S` has bimagic sums `(M, M2)` if it has first-moment magic sum `M`
across all 8 lines and second-moment sum `M2` across all 3 rows, 3 columns, and 2 diagonals. -/
def IsBimagicSum (S : Square3x3) (M M2 : ℤ) : Prop :=
  IsMagicSum S M ∧
  S.a00 ^ 2 + S.a01 ^ 2 + S.a02 ^ 2 = M2 ∧
  S.a10 ^ 2 + S.a11 ^ 2 + S.a12 ^ 2 = M2 ∧
  S.a20 ^ 2 + S.a21 ^ 2 + S.a22 ^ 2 = M2 ∧
  S.a00 ^ 2 + S.a10 ^ 2 + S.a20 ^ 2 = M2 ∧
  S.a01 ^ 2 + S.a11 ^ 2 + S.a21 ^ 2 = M2 ∧
  S.a02 ^ 2 + S.a12 ^ 2 + S.a22 ^ 2 = M2 ∧
  S.a00 ^ 2 + S.a11 ^ 2 + S.a22 ^ 2 = M2 ∧
  S.a02 ^ 2 + S.a11 ^ 2 + S.a20 ^ 2 = M2

/-- Closed-form expressions for all 8 second-moment line sums of `lucasSquare C u v`. -/
theorem lucas_second_moment_lines (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + u * v + v ^ 2) ∧
    (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a12 ^ 2 =
      3 * C ^ 2 + 2 * (u - v) ^ 2 ∧
    (lucasSquare C u v).a20 ^ 2 + (lucasSquare C u v).a21 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 + u * v + v ^ 2) ∧
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a20 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 - u * v + v ^ 2) ∧
    (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a21 ^ 2 =
      3 * C ^ 2 + 2 * (u + v) ^ 2 ∧
    (lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a12 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * (u ^ 2 - u * v + v ^ 2) ∧
    (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a22 ^ 2 =
      3 * C ^ 2 + 2 * u ^ 2 ∧
    (lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a20 ^ 2 =
      3 * C ^ 2 + 2 * v ^ 2 := by
  dsimp [lucasSquare]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Difference between Row 0 and Col 0 second moments in `lucasSquare C u v` equals `4 * u * v`. -/
theorem lucas_row0_sub_col0_sq (C u v : ℤ) :
    ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2) -
    ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a20 ^ 2) =
      4 * u * v := by
  dsimp [lucasSquare]
  ring

/-- Difference between main diagonal and anti-diagonal second moments equals `2 * (u^2 - v^2)`. -/
theorem lucas_diag_sq_diff (C u v : ℤ) :
    ((lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a22 ^ 2) -
    ((lucasSquare C u v).a02 ^ 2 + (lucasSquare C u v).a11 ^ 2 + (lucasSquare C u v).a20 ^ 2) =
      2 * (u ^ 2 - v ^ 2) := by
  dsimp [lucasSquare]
  ring

private theorem eq_zero_of_two_mul_sq_eq_zero {x : ℤ} (hx : 2 * x ^ 2 = 0) : x = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

/-- A Lucas square `lucasSquare C u v` has bimagic sums `(M, M2)` if and only if `M = 3 * C`,
`M2 = 3 * C^2`, and both step parameters vanish (`u = 0` and `v = 0`). -/
theorem isBimagicSum_lucas_iff (C u v M M2 : ℤ) :
    IsBimagicSum (lucasSquare C u v) M M2 ↔
      M = 3 * C ∧ M2 = 3 * C ^ 2 ∧ u = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨hmag, _hrow0, hrow1, _hrow2, _hcol0, hcol1, _hcol2, hdiag0, hdiag1⟩
    have hM : M = 3 * C := by
      have hm := magic_sum_eq_three_center (lucasSquare C u v) M hmag
      simpa [lucasSquare] using hm
    have hmoms := lucas_second_moment_lines C u v
    rcases hmoms with ⟨_mr0, mr1, _mr2, _mc0, mc1, _mc2, md0, md1⟩
    -- Compare Row 0 and Col 0 second moments: `4 * u * v = 0`, while comparing
    -- the 4 central lines `(u - v)^2, (u + v)^2, u^2, v^2` gives `M2 = 3 * C^2` and `u = v = 0`.
    have hpar :
        2 * (3 * C ^ 2 + 2 * u ^ 2) + 2 * (3 * C ^ 2 + 2 * v ^ 2) -
        (3 * C ^ 2 + 2 * (u - v) ^ 2) - (3 * C ^ 2 + 2 * (u + v) ^ 2) = 6 * C ^ 2 := by
      ring
    have hM2 : M2 = 3 * C ^ 2 := by
      linarith [hrow1, hcol1, hdiag0, hdiag1, mr1, mc1, md0, md1, hpar]
    have hu2 : 2 * u ^ 2 = 0 := by
      linarith [hdiag0, md0, hM2]
    have hv2 : 2 * v ^ 2 = 0 := by
      linarith [hdiag1, md1, hM2]
    exact ⟨hM, hM2, eq_zero_of_two_mul_sq_eq_zero hu2, eq_zero_of_two_mul_sq_eq_zero hv2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨lucasSquare_isMagicSum C 0 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp [lucasSquare] <;> ring

/-- **Benson–Jacoby Rigidity for 3×3 Bimagic Squares**: every `3×3` integer bimagic square is
constant, equal to `lucasSquare S.a11 0 0` with `M = 3 * S.a11` and `M2 = 3 * S.a11^2`. -/
theorem isBimagicSum_iff_constant (S : Square3x3) (M M2 : ℤ) :
    IsBimagicSum S M M2 ↔
      M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ S = lucasSquare S.a11 0 0 := by
  constructor
  · intro hbi
    have ⟨hM, hS⟩ := (isMagic_iff_lucas S M).mp hbi.1
    have hbi_lucas : IsBimagicSum (lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)) M M2 := by
      rwa [← hS]
    rcases (isBimagicSum_lucas_iff S.a11 (S.a22 - S.a11) (S.a20 - S.a11) M M2).mp hbi_lucas with
      ⟨_, hM2, hu0, hv0⟩
    refine ⟨hM, hM2, ?_⟩
    rw [hS, hu0, hv0]
    rfl
  · rintro ⟨rfl, rfl, hS⟩
    rw [hS]
    exact (isBimagicSum_lucas_iff S.a11 0 0 (3 * S.a11) (3 * S.a11 ^ 2)).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Even requiring only `IsMagicSum S M` together with equal second moments on Row 0 and Col 0
already forces `(S.a22 - S.a11) * (S.a20 - S.a11) = 0`, contradicting `AllDistinct S`. -/
theorem no_distinct_3x3_magic_row0_col0_sq_eq :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ (∃ M : ℤ, IsMagicSum S M) ∧
        S.a00 ^ 2 + S.a01 ^ 2 + S.a02 ^ 2 = S.a00 ^ 2 + S.a10 ^ 2 + S.a20 ^ 2 := by
  rintro ⟨S, hdist, ⟨M, hmag⟩, hrc⟩
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hmag
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hdist_lucas : AllDistinct (lucasSquare C u v) := by
    rwa [← hS]
  rcases (distinct_lucas_iff C u v).mp hdist_lucas with ⟨hu, hv, _⟩
  have hrc_lucas :
      (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a01 ^ 2 + (lucasSquare C u v).a02 ^ 2 =
      (lucasSquare C u v).a00 ^ 2 + (lucasSquare C u v).a10 ^ 2 + (lucasSquare C u v).a20 ^ 2 := by
    rw [← hS]
    exact hrc
  have huv4 : 4 * u * v = 0 := by
    have hd := lucas_row0_sub_col0_sq C u v
    linarith
  have huv0 : u * v = 0 := by linarith
  rcases mul_eq_zero.mp huv0 with hu0 | hv0
  · exact hu hu0
  · exact hv hv0

/-- **No Distinct 3×3 Bimagic Square**: there does not exist a `3×3` integer square with pairwise
distinct entries that is simultaneously magic on entries (`M`) and magic on squared entries (`M2`). -/
theorem no_distinct_3x3_bimagic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 : ℤ, IsBimagicSum S M M2 := by
  rintro ⟨S, hdist, M, M2, hbi⟩
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hbi.1
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hdist_lucas : AllDistinct (lucasSquare C u v) := by
    rwa [← hS]
  have hbi_lucas : IsBimagicSum (lucasSquare C u v) M M2 := by
    rwa [← hS]
  rcases (isBimagicSum_lucas_iff C u v M M2).mp hbi_lucas with ⟨_, _, hu0, _⟩
  exact ((distinct_lucas_iff C u v).mp hdist_lucas).1 hu0

/-- In particular, no `3×3` magic square of 9 distinct positive squares can be bimagic. -/
theorem no_bimagic_magicSquareOfSquares (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (M M2 : ℤ) : ¬ IsBimagicSum S M M2 := by
  intro hbi
  exact no_distinct_3x3_bimagic_square ⟨S, hS.2.1, M, M2, hbi⟩

end MagicSquared.Geometry.NoBimagic3x3

export MagicSquared.Geometry.NoBimagic3x3 (IsBimagicSum no_distinct_3x3_bimagic_square)
