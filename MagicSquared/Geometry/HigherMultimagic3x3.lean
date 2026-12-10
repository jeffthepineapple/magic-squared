import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Geometry.NoBimagic3x3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Impossibility of Distinct 3×3 (1, 3)-Magic and Trimagic Squares

A `3×3` integer grid `S` is **`(1, 3)`-magic** with linear magic sum `M` and cubic sum `M3`
(`IsOneThreeMagicSum S M M3`) if all 3 rows, 3 columns, and 2 main diagonals sum to `M`, and the
cubes of the entries along all 3 rows, 3 columns, and 2 main diagonals sum to `M3`. It is
**trimagic** (`IsTrimagicSum S M M2 M3`) if it is simultaneously bimagic (`IsBimagicSum S M M2`)
and has cubic line sum `M3` on all 8 lines.

Unlike `IsBimagicSum`—which forces every `3×3` integer grid to be constant (`NoBimagic3x3`)—the
`(1, 3)`-magic condition admits non-constant degenerate integer solutions when the center vanishes,
such as `lucasSquare 0 u 0` (`u ≠ 0`), because odd powers cancel across `(-u, 0, u)`.

Nevertheless, in the Lucas parametrization `S = lucasSquare C u v`:
- Row 0 cube sum minus Row 2 cube sum equals `6 * u * v * (u + v)`, and
- Col 0 cube sum minus Col 2 cube sum equals `6 * u * v * (v - u)`.

Vanishing of these cubic skew differences forces `u = 0 ∨ v = 0 ∨ u + v = 0` (indeed `u = 0 ∨ v = 0`
when both outer pairs match), contradicting `distinct_lucas_iff`. Consequently:
1. No `3×3` `(1, 3)`-magic square has pairwise distinct entries (`no_distinct_3x3_one_three_magic_square`),
2. No `3×3` trimagic square has pairwise distinct entries (`no_distinct_3x3_trimagic_square`), and
3. We obtain the exact algebraic classification of all `3×3` integer `(1, 3)`-magic and trimagic
   squares (`isOneThreeMagicSum_lucas_iff`, `isTrimagicSum_iff_constant`).
-/

namespace MagicSquared.Geometry.HigherMultimagic3x3

/-- A `3×3` integer grid `S` has `(1, 3)`-magic sums `(M, M3)` if all 8 lines (3 rows, 3 columns,
and 2 main diagonals) have linear sum `M` and third-power (cube) sum `M3`. -/
def IsOneThreeMagicSum (S : Square3x3) (M M3 : ℤ) : Prop :=
  IsMagicSum S M ∧
  S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 = M3 ∧
  S.a10 ^ 3 + S.a11 ^ 3 + S.a12 ^ 3 = M3 ∧
  S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3 = M3 ∧
  S.a00 ^ 3 + S.a10 ^ 3 + S.a20 ^ 3 = M3 ∧
  S.a01 ^ 3 + S.a11 ^ 3 + S.a21 ^ 3 = M3 ∧
  S.a02 ^ 3 + S.a12 ^ 3 + S.a22 ^ 3 = M3 ∧
  S.a00 ^ 3 + S.a11 ^ 3 + S.a22 ^ 3 = M3 ∧
  S.a02 ^ 3 + S.a11 ^ 3 + S.a20 ^ 3 = M3

/-- A `3×3` integer grid `S` has trimagic sums `(M, M2, M3)` if it has bimagic sums `(M, M2)`
and third-power (cube) sum `M3` across all 3 rows, 3 columns, and 2 main diagonals. -/
def IsTrimagicSum (S : Square3x3) (M M2 M3 : ℤ) : Prop :=
  IsBimagicSum S M M2 ∧
  S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 = M3 ∧
  S.a10 ^ 3 + S.a11 ^ 3 + S.a12 ^ 3 = M3 ∧
  S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3 = M3 ∧
  S.a00 ^ 3 + S.a10 ^ 3 + S.a20 ^ 3 = M3 ∧
  S.a01 ^ 3 + S.a11 ^ 3 + S.a21 ^ 3 = M3 ∧
  S.a02 ^ 3 + S.a12 ^ 3 + S.a22 ^ 3 = M3 ∧
  S.a00 ^ 3 + S.a11 ^ 3 + S.a22 ^ 3 = M3 ∧
  S.a02 ^ 3 + S.a11 ^ 3 + S.a20 ^ 3 = M3

/-- Every trimagic square is bimagic. -/
theorem IsTrimagicSum.toIsBimagicSum {S : Square3x3} {M M2 M3 : ℤ}
    (h : IsTrimagicSum S M M2 M3) : IsBimagicSum S M M2 :=
  h.1

/-- Every trimagic square is `(1, 3)`-magic. -/
theorem IsTrimagicSum.toIsOneThreeMagicSum {S : Square3x3} {M M2 M3 : ℤ}
    (h : IsTrimagicSum S M M2 M3) : IsOneThreeMagicSum S M M3 :=
  ⟨h.1.1, h.2⟩

/-- `IsTrimagicSum` is equivalent to the conjunction of `IsBimagicSum` and `IsOneThreeMagicSum`. -/
theorem isTrimagicSum_iff_bimagic_and_oneThree (S : Square3x3) (M M2 M3 : ℤ) :
    IsTrimagicSum S M M2 M3 ↔ IsBimagicSum S M M2 ∧ IsOneThreeMagicSum S M M3 :=
  ⟨fun h => ⟨h.toIsBimagicSum, h.toIsOneThreeMagicSum⟩, fun ⟨hbi, _, hc⟩ => ⟨hbi, hc⟩⟩

/-- Closed-form expressions for all 8 third-moment (cube) line sums of `lucasSquare C u v`. -/
theorem lucas_third_moment_lines (C u v : ℤ) :
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + u * v + v ^ 2) + 3 * u * v * (u + v) ∧
    (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a12 ^ 3 =
      3 * C ^ 3 + 6 * C * (u - v) ^ 2 ∧
    (lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 + u * v + v ^ 2) - 3 * u * v * (u + v) ∧
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 - u * v + v ^ 2) + 3 * u * v * (v - u) ∧
    (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a21 ^ 3 =
      3 * C ^ 3 + 6 * C * (u + v) ^ 2 ∧
    (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a12 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * (u ^ 2 - u * v + v ^ 2) - 3 * u * v * (v - u) ∧
    (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a22 ^ 3 =
      3 * C ^ 3 + 6 * C * u ^ 2 ∧
    (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a11 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      3 * C ^ 3 + 6 * C * v ^ 2 := by
  dsimp [lucasSquare]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- On `lucasSquare C u v`, Row 0 cube sum minus Row 2 cube sum equals `6 * u * v * (u + v)`. -/
theorem lucas_row0_sub_row2_cube (C u v : ℤ) :
    ((lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3) -
    ((lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3) =
      6 * u * v * (u + v) := by
  dsimp [lucasSquare]
  ring

/-- On `lucasSquare C u v`, Col 0 cube sum minus Col 2 cube sum equals `6 * u * v * (v - u)`. -/
theorem lucas_col0_sub_col2_cube (C u v : ℤ) :
    ((lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a20 ^ 3) -
    ((lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a12 ^ 3 + (lucasSquare C u v).a22 ^ 3) =
      6 * u * v * (v - u) := by
  dsimp [lucasSquare]
  ring

/-- Even requiring only `IsMagicSum S M` together with equal cube sums on Row 0 and Row 2
already forces `u = 0 ∨ v = 0 ∨ u + v = 0`, contradicting `AllDistinct S`. -/
theorem no_distinct_3x3_magic_row0_row2_cube_eq :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ (∃ M : ℤ, IsMagicSum S M) ∧
        S.a00 ^ 3 + S.a01 ^ 3 + S.a02 ^ 3 = S.a20 ^ 3 + S.a21 ^ 3 + S.a22 ^ 3 := by
  rintro ⟨S, hdist, ⟨M, hmag⟩, hrr⟩
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hmag
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hdist_lucas : AllDistinct (lucasSquare C u v) := by
    rwa [← hS]
  rcases (distinct_lucas_iff C u v).mp hdist_lucas with ⟨hu, hv, _, hunv, _⟩
  have hrr_lucas :
      (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3 =
      (lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3 := by
    rw [← hS]
    exact hrr
  have hskew6 : 6 * u * v * (u + v) = 0 := by
    have hd := lucas_row0_sub_row2_cube C u v
    linarith
  have hprod : (u * v) * (u + v) = 0 := by
    have h6 : 6 * ((u * v) * (u + v)) = 0 := by
      have hid : 6 * ((u * v) * (u + v)) = 6 * u * v * (u + v) := by ring
      linarith
    linarith
  rcases mul_eq_zero.mp hprod with huv0 | hsum0
  · rcases mul_eq_zero.mp huv0 with hu0 | hv0
    · exact hu hu0
    · exact hv hv0
  · apply hunv
    linarith

/-- **No Distinct 3×3 `(1, 3)`-Magic Square**: there does not exist a `3×3` integer square with
pairwise distinct entries whose 8 lines simultaneously have constant linear sum `M` and constant
cube sum `M3`. -/
theorem no_distinct_3x3_one_three_magic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M3 : ℤ, IsOneThreeMagicSum S M M3 := by
  rintro ⟨S, hdist, M, M3, hmag, hrow0, _hrow1, hrow2, hcol0, _hcol1, hcol2, _hdiag0, _hdiag1⟩
  have ⟨_, hS⟩ := (isMagic_iff_lucas S M).mp hmag
  set C : ℤ := S.a11
  set u : ℤ := S.a22 - S.a11
  set v : ℤ := S.a20 - S.a11
  have hdist_lucas : AllDistinct (lucasSquare C u v) := by
    rwa [← hS]
  rcases (distinct_lucas_iff C u v).mp hdist_lucas with ⟨hu, hv, _, hunv, _⟩
  have hrr :
      (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a01 ^ 3 + (lucasSquare C u v).a02 ^ 3 =
      (lucasSquare C u v).a20 ^ 3 + (lucasSquare C u v).a21 ^ 3 + (lucasSquare C u v).a22 ^ 3 := by
    rw [← hS]
    linarith
  have hcc :
      (lucasSquare C u v).a00 ^ 3 + (lucasSquare C u v).a10 ^ 3 + (lucasSquare C u v).a20 ^ 3 =
      (lucasSquare C u v).a02 ^ 3 + (lucasSquare C u v).a12 ^ 3 + (lucasSquare C u v).a22 ^ 3 := by
    rw [← hS]
    linarith
  have hrow_diff : 6 * u * v * (u + v) = 0 := by
    have hd := lucas_row0_sub_row2_cube C u v
    linarith
  have _hcol_diff : 6 * u * v * (v - u) = 0 := by
    have hd := lucas_col0_sub_col2_cube C u v
    linarith
  have hprod : (u * v) * (u + v) = 0 := by
    have h6 : 6 * ((u * v) * (u + v)) = 0 := by
      have : 6 * ((u * v) * (u + v)) = 6 * u * v * (u + v) := by ring
      linarith
    linarith
  rcases mul_eq_zero.mp hprod with huv0 | hsum0
  · rcases mul_eq_zero.mp huv0 with hu0 | hv0
    · exact hu hu0
    · exact hv hv0
  · apply hunv
    linarith

/-- **No Distinct 3×3 Trimagic Square**: there does not exist a `3×3` integer square with pairwise
distinct entries that is trimagic (`IsTrimagicSum S M M2 M3`). -/
theorem no_distinct_3x3_trimagic_square :
    ¬ ∃ S : Square3x3, AllDistinct S ∧ ∃ M M2 M3 : ℤ, IsTrimagicSum S M M2 M3 := by
  rintro ⟨S, hdist, M, M2, M3, htri⟩
  exact no_distinct_3x3_one_three_magic_square ⟨S, hdist, M, M3, htri.toIsOneThreeMagicSum⟩

/-- Complete classification of `(1, 3)`-magic Lucas squares: `lucasSquare C u v` has `(1, 3)`-magic
sums `(M, M3)` if and only if `M = 3 * C`, `M3 = 3 * C ^ 3`, and either `u = v = 0` (constant)
or `C = 0 ∧ (u = 0 ∨ v = 0)` (skew-symmetric zero-center family). -/
theorem isOneThreeMagicSum_lucas_iff (C u v M M3 : ℤ) :
    IsOneThreeMagicSum (lucasSquare C u v) M M3 ↔
      M = 3 * C ∧ M3 = 3 * C ^ 3 ∧ ((u = 0 ∧ v = 0) ∨ (C = 0 ∧ (u = 0 ∨ v = 0))) := by
  constructor
  · rintro ⟨hmag, hrow0, hrow1, hrow2, hcol0, hcol1, hcol2, hdiag0, hdiag1⟩
    have hM : M = 3 * C := by
      have hm := magic_sum_eq_three_center (lucasSquare C u v) M hmag
      simpa [lucasSquare] using hm
    rcases lucas_third_moment_lines C u v with ⟨mr0, mr1, mr2, mc0, mc1, mc2, md0, md1⟩
    have hpar :
        2 * (3 * C ^ 3 + 6 * C * u ^ 2) + 2 * (3 * C ^ 3 + 6 * C * v ^ 2) -
        (3 * C ^ 3 + 6 * C * (u - v) ^ 2) - (3 * C ^ 3 + 6 * C * (u + v) ^ 2) = 6 * C ^ 3 := by
      ring
    have hM3 : M3 = 3 * C ^ 3 := by
      linarith [hrow1, hcol1, hdiag0, hdiag1, mr1, mc1, md0, md1, hpar]
    have hrow_diff : 6 * u * v * (u + v) = 0 := by linarith [hrow0, hrow2, mr0, mr2]
    have hcol_diff : 6 * u * v * (v - u) = 0 := by linarith [hcol0, hcol2, mc0, mc2]
    have huv_sq : 12 * (u * v) * v = 0 := by
      have hid : 12 * (u * v) * v = 6 * u * v * (u + v) + 6 * u * v * (v - u) := by ring
      linarith
    have huvv : (u * v) * v = 0 := by linarith
    have huv0 : u = 0 ∨ v = 0 := by
      rcases mul_eq_zero.mp huvv with huv | hv0
      · exact mul_eq_zero.mp huv
      · exact Or.inr hv0
    refine ⟨hM, hM3, ?_⟩
    by_cases hC : C = 0
    · exact Or.inr ⟨hC, huv0⟩
    · left
      have hCu2 : C * u ^ 2 = 0 := by
        have h6 : 6 * (C * u ^ 2) = 0 := by
          have : 6 * (C * u ^ 2) = 6 * C * u ^ 2 := by ring
          linarith [hdiag0, md0, hM3]
        linarith
      have hCv2 : C * v ^ 2 = 0 := by
        have h6 : 6 * (C * v ^ 2) = 0 := by
          have : 6 * (C * v ^ 2) = 6 * C * v ^ 2 := by ring
          linarith [hdiag1, md1, hM3]
        linarith
      have hu2 : u * u = 0 := by
        rcases mul_eq_zero.mp hCu2 with hc | hu2
        · exact absurd hc hC
        · simpa [sq] using hu2
      have hv2 : v * v = 0 := by
        rcases mul_eq_zero.mp hCv2 with hc | hv2
        · exact absurd hc hC
        · simpa [sq] using hv2
      exact ⟨(mul_eq_zero.mp hu2).elim id id, (mul_eq_zero.mp hv2).elim id id⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
    · refine ⟨lucasSquare_isMagicSum C 0 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        dsimp [lucasSquare] <;> ring
    · refine ⟨by simpa using lucasSquare_isMagicSum 0 0 v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        dsimp [lucasSquare] <;> ring
    · refine ⟨by simpa using lucasSquare_isMagicSum 0 u 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        dsimp [lucasSquare] <;> ring

/-- Non-constant `(1, 3)`-magic integer squares exist (`lucasSquare 0 1 0`), separating
`IsOneThreeMagicSum` from `IsBimagicSum` once `AllDistinct` is dropped. -/
theorem exists_nonconstant_one_three_magic_square :
    ∃ S : Square3x3, S ≠ lucasSquare S.a11 0 0 ∧ IsOneThreeMagicSum S 0 0 ∧
      ¬ ∃ M M2 : ℤ, IsBimagicSum S M M2 := by
  refine ⟨lucasSquare 0 1 0, ?_, ?_, ?_⟩
  · intro h
    have h01 : (lucasSquare 0 1 0).a01 = (lucasSquare 0 0 0).a01 :=
      congrArg Square3x3.a01 h
    dsimp [lucasSquare] at h01
    omega
  · exact (isOneThreeMagicSum_lucas_iff 0 1 0 0 0).mpr ⟨by ring, by ring, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  · rintro ⟨M, M2, hbi⟩
    rcases (NoBimagic3x3.isBimagicSum_lucas_iff 0 1 0 M M2).mp hbi with ⟨_, _, hu0, _⟩
    omega

/-- Every `3×3` integer trimagic square is constant, equal to `lucasSquare S.a11 0 0` with
`M = 3 * S.a11`, `M2 = 3 * S.a11 ^ 2`, and `M3 = 3 * S.a11 ^ 3`. -/
theorem isTrimagicSum_iff_constant (S : Square3x3) (M M2 M3 : ℤ) :
    IsTrimagicSum S M M2 M3 ↔
      M = 3 * S.a11 ∧ M2 = 3 * S.a11 ^ 2 ∧ M3 = 3 * S.a11 ^ 3 ∧ S = lucasSquare S.a11 0 0 := by
  rw [isTrimagicSum_iff_bimagic_and_oneThree]
  constructor
  · rintro ⟨hbi, hone⟩
    rcases (NoBimagic3x3.isBimagicSum_iff_constant S M M2).mp hbi with ⟨hM, hM2, hS⟩
    have hone_const : IsOneThreeMagicSum (lucasSquare S.a11 0 0) M M3 := by
      rwa [← hS]
    rcases (isOneThreeMagicSum_lucas_iff S.a11 0 0 M M3).mp hone_const with ⟨_, hM3, _⟩
    exact ⟨hM, hM2, hM3, hS⟩
  · rintro ⟨rfl, rfl, rfl, hS⟩
    refine ⟨(NoBimagic3x3.isBimagicSum_iff_constant S (3 * S.a11) (3 * S.a11 ^ 2)).mpr
        ⟨rfl, rfl, hS⟩, ?_⟩
    conv =>
      arg 1
      rw [hS]
    exact (isOneThreeMagicSum_lucas_iff S.a11 0 0 (3 * S.a11) (3 * S.a11 ^ 3)).mpr
      ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- No `3×3` magic square of 9 distinct positive squares can be `(1, 3)`-magic. -/
theorem no_one_three_magic_magicSquareOfSquares (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (M M3 : ℤ) : ¬ IsOneThreeMagicSum S M M3 := by
  intro hone
  exact no_distinct_3x3_one_three_magic_square ⟨S, hS.2.1, M, M3, hone⟩

/-- No `3×3` magic square of 9 distinct positive squares can be trimagic. -/
theorem no_trimagic_magicSquareOfSquares (S : Square3x3) (hS : IsMagicSquareOfSquares S)
    (M M2 M3 : ℤ) : ¬ IsTrimagicSum S M M2 M3 := by
  intro htri
  exact no_distinct_3x3_trimagic_square ⟨S, hS.2.1, M, M2, M3, htri⟩

end MagicSquared.Geometry.HigherMultimagic3x3

export MagicSquared.Geometry.HigherMultimagic3x3
  (IsOneThreeMagicSum IsTrimagicSum
   no_distinct_3x3_one_three_magic_square no_distinct_3x3_trimagic_square)
