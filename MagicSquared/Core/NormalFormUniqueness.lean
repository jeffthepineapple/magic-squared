import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.AffineInvariance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dihedral Orbit & Normal Form Uniqueness for 3×3 Magic Squares of Squares

Every `3×3` magic square of distinct positive squares admits a normalized Lucas parametrization
`lucasSquare C u v` with `0 < v < u` and `u ≠ 2 * v` (`exists_normalized_lucas_of_magic` in
`MagicSquared.Core.Lucas`). This module establishes the exact dihedral `D₄` orbit structure and
proves uniqueness of this normal form within each `D₄` orbit:

1. `d4Orbit S`: the 8-element dihedral orbit list consisting of the 4 rotations
   `S, S.rot90, S.rot90.rot90, S.rot90.rot90.rot90` and the 4 reflections
   `S.reflectH, S.reflectV, S.transpose, S.rot90.rot90.transpose` (note that under clockwise
   `rot90`, `S.rot90.transpose = S.reflectV`, while `S.rot90.rot90.transpose` is the distinct
   anti-diagonal reflection `(i, j) ↦ (2 - j, 2 - i)`).
2. Group-orbit closure (`mem_d4Orbit_symm`, `mem_d4Orbit_trans`) and preservation of center `a11`,
   entry multiset (`Perm`), `IsMagicSum`, `AllDistinct`, `AllPositiveSquares`, and
   `IsMagicSquareOfSquares`.
3. Explicit computation of `d4Orbit (lucasSquare C u v)` as the 8 signed-permutation Lucas squares
   `(±u, ±v)` and `(±v, ±u)` (`d4Orbit_lucasSquare`), together with `Nodup` characterization
   (`d4Orbit_lucasSquare_nodup_iff`, `d4Orbit_lucasSquare_nodup`).
4. Canonical normal-form uniqueness (`normalized_lucas_unique_in_orbit`) and existence-uniqueness
   of the normalized Lucas representative in `d4Orbit S` for any `IsMagicSquareOfSquares S`
   (`existsUnique_normalized_lucas_in_d4Orbit`).
-/

namespace MagicSquared.Core.NormalFormUniqueness

/-! ### 1. The 8-element dihedral orbit `d4Orbit` and group-orbit properties -/

/-- Under clockwise `rot90`, `S.rot90.transpose` coincides definitionally with `S.reflectV`. -/
theorem rot90_transpose_eq_reflectV (S : Square3x3) :
    S.rot90.transpose = S.reflectV := rfl

/-- The fourth reflection of `Square3x3` (anti-diagonal reflection `(i, j) ↦ (2 - j, 2 - i)`)
is `S.rot90.rot90.transpose`, equivalently `S.reflectH.rot90` or `S.reflectH.transpose.reflectH`. -/
theorem rot180_transpose_eq_reflectH_rot90 (S : Square3x3) :
    S.rot90.rot90.transpose = S.reflectH.rot90 := rfl

theorem rot180_transpose_eq_conjugate_transpose (S : Square3x3) :
    S.rot90.rot90.transpose = S.reflectH.transpose.reflectH := rfl

/-- The 8-element dihedral `D₄` symmetry orbit of a `3×3` square `S`, listing the four rotations
(`0°`, `90°`, `180°`, `270°`) followed by the four reflections (horizontal, vertical, main
diagonal, and anti-diagonal). -/
def d4Orbit (S : Square3x3) : List Square3x3 :=
  [S, S.rot90, S.rot90.rot90, S.rot90.rot90.rot90,
   S.reflectH, S.reflectV, S.transpose, S.rot90.rot90.transpose]

/-- `d4Orbit S` always has length `8`. -/
theorem d4Orbit_length (S : Square3x3) : (d4Orbit S).length = 8 := rfl

/-- Every square lies in its own `D₄` orbit. -/
theorem self_mem_d4Orbit (S : Square3x3) : S ∈ d4Orbit S := by
  simp [d4Orbit]

/-- Symmetry of the `D₄` orbit relation: if `T ∈ d4Orbit S`, then `S ∈ d4Orbit T`. -/
theorem mem_d4Orbit_symm {S T : Square3x3} (hT : T ∈ d4Orbit S) : S ∈ d4Orbit T := by
  simp only [d4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hT ⊢
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Transitivity of the `D₄` orbit relation: if `T ∈ d4Orbit S` and `U ∈ d4Orbit T`,
then `U ∈ d4Orbit S`. -/
theorem mem_d4Orbit_trans {S T U : Square3x3} (hT : T ∈ d4Orbit S) (hU : U ∈ d4Orbit T) :
    U ∈ d4Orbit S := by
  simp only [d4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hT hU ⊢
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Two elements in the same `D₄` orbit have identical `D₄` orbit membership sets. -/
theorem mem_d4Orbit_iff_of_mem {S T : Square3x3} (hT : T ∈ d4Orbit S) (U : Square3x3) :
    U ∈ d4Orbit T ↔ U ∈ d4Orbit S :=
  ⟨mem_d4Orbit_trans hT, mem_d4Orbit_trans (mem_d4Orbit_symm hT)⟩

/-! ### 2. Invariance of center, entries, and `IsMagicSquareOfSquares` across `d4Orbit` -/

/-- Every element `T ∈ d4Orbit S` preserves the center entry `a11`. -/
theorem d4Orbit_a11_eq {S T : Square3x3} (hT : T ∈ d4Orbit S) : T.a11 = S.a11 := by
  simp only [d4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem rot90_toList_perm (S : Square3x3) : S.rot90.toList.Perm S.toList := by
  rw [Square3x3.rot90_eq_reflectH_transpose]
  exact (reflectH_toList_perm S.transpose).trans (transpose_toList_perm S)

/-- Every element `T ∈ d4Orbit S` is an entry-wise permutation of `S`. -/
theorem d4Orbit_toList_perm {S T : Square3x3} (hT : T ∈ d4Orbit S) :
    T.toList.Perm S.toList := by
  simp only [d4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.Perm.refl _
  · exact rot90_toList_perm S
  · exact (rot90_toList_perm S.rot90).trans (rot90_toList_perm S)
  · exact (rot90_toList_perm S.rot90.rot90).trans
      ((rot90_toList_perm S.rot90).trans (rot90_toList_perm S))
  · exact reflectH_toList_perm S
  · rw [Square3x3.reflectV_eq_rot90_rot90_reflectH]
    exact (rot90_toList_perm S.reflectH.rot90).trans
      ((rot90_toList_perm S.reflectH).trans (reflectH_toList_perm S))
  · exact transpose_toList_perm S
  · exact (transpose_toList_perm S.rot90.rot90).trans
      ((rot90_toList_perm S.rot90).trans (rot90_toList_perm S))

private theorem rot90_preserves_magicSum (S : Square3x3) (M : ℤ) (hM : IsMagicSum S M) :
    IsMagicSum S.rot90 M := by
  rw [Square3x3.rot90_eq_reflectH_transpose]
  exact reflectH_preserves_magicSum _ M (transpose_preserves_magicSum S M hM)

/-- Every element `T ∈ d4Orbit S` preserves `IsMagicSum · M`. -/
theorem d4Orbit_preserves_magicSum {S T : Square3x3} {M : ℤ}
    (hM : IsMagicSum S M) (hT : T ∈ d4Orbit S) : IsMagicSum T M := by
  simp only [d4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hM
  · exact rot90_preserves_magicSum S M hM
  · exact rot90_preserves_magicSum _ M (rot90_preserves_magicSum S M hM)
  · exact rot90_preserves_magicSum _ M
      (rot90_preserves_magicSum _ M (rot90_preserves_magicSum S M hM))
  · exact reflectH_preserves_magicSum S M hM
  · rw [Square3x3.reflectV_eq_rot90_rot90_reflectH]
    exact rot90_preserves_magicSum _ M
      (rot90_preserves_magicSum _ M (reflectH_preserves_magicSum S M hM))
  · exact transpose_preserves_magicSum S M hM
  · exact transpose_preserves_magicSum _ M
      (rot90_preserves_magicSum _ M (rot90_preserves_magicSum S M hM))

/-- Every element `T ∈ d4Orbit S` preserves `AllDistinct`. -/
theorem d4Orbit_preserves_allDistinct {S T : Square3x3}
    (hd : AllDistinct S) (hT : T ∈ d4Orbit S) : AllDistinct T :=
  (d4Orbit_toList_perm hT).nodup_iff.mpr hd

/-- Every element `T ∈ d4Orbit S` preserves `AllPositiveSquares`. -/
theorem d4Orbit_preserves_allPositiveSquares {S T : Square3x3}
    (hp : AllPositiveSquares S) (hT : T ∈ d4Orbit S) : AllPositiveSquares T :=
  fun x hx => hp x ((d4Orbit_toList_perm hT).subset hx)

/-- Every element `T ∈ d4Orbit S` preserves `IsMagicSquareOfSquares`. -/
theorem d4Orbit_preserves_magic {S T : Square3x3}
    (hS : IsMagicSquareOfSquares S) (hT : T ∈ d4Orbit S) :
    IsMagicSquareOfSquares T := by
  simp only [d4Orbit, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hS
  · exact rot90_preserves_magic S hS
  · exact rot90_preserves_magic _ (rot90_preserves_magic S hS)
  · exact rot90_preserves_magic _ (rot90_preserves_magic _ (rot90_preserves_magic S hS))
  · exact reflectH_preserves_magic S hS
  · exact reflectV_preserves_magic S hS
  · exact transpose_preserves_magic S hS
  · exact transpose_preserves_magic _ (rot90_preserves_magic _ (rot90_preserves_magic S hS))

/-- `IsMagicSquareOfSquares` is invariant across the `D₄` orbit. -/
theorem d4Orbit_magic_iff {S T : Square3x3} (hT : T ∈ d4Orbit S) :
    IsMagicSquareOfSquares T ↔ IsMagicSquareOfSquares S :=
  ⟨fun h => d4Orbit_preserves_magic h (mem_d4Orbit_symm hT),
   fun h => d4Orbit_preserves_magic h hT⟩

/-! ### 3. Explicit `D₄` orbit of `lucasSquare C u v` and `Nodup` -/

/-- Injectivity of `lucasSquare`: two Lucas squares are equal iff their center and both step
parameters match. -/
theorem lucasSquare_inj {C₁ u₁ v₁ C₂ u₂ v₂ : ℤ} :
    lucasSquare C₁ u₁ v₁ = lucasSquare C₂ u₂ v₂ ↔ C₁ = C₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have h11 : (lucasSquare C₁ u₁ v₁).a11 = (lucasSquare C₂ u₂ v₂).a11 := by rw [h]
    have h22 : (lucasSquare C₁ u₁ v₁).a22 = (lucasSquare C₂ u₂ v₂).a22 := by rw [h]
    have h20 : (lucasSquare C₁ u₁ v₁).a20 = (lucasSquare C₂ u₂ v₂).a20 := by rw [h]
    dsimp [lucasSquare] at h11 h22 h20
    exact ⟨h11, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- 270° clockwise rotation maps `lucasSquare C u v` to `lucasSquare C v (-u)`. -/
theorem lucas_rot270 (C u v : ℤ) :
    (lucasSquare C u v).rot90.rot90.rot90 = lucasSquare C v (-u) := by
  rw [lucas_sign_flip_uv, rot90_lucasSquare, neg_neg]

/-- Anti-diagonal reflection (`rot90.rot90.transpose`) maps `lucasSquare C u v` to
`lucasSquare C (-u) v`. -/
theorem lucas_reflectAntiDiag (C u v : ℤ) :
    (lucasSquare C u v).rot90.rot90.transpose = lucasSquare C (-u) v := by
  rw [lucas_sign_flip_uv, transpose_lucasSquare, neg_neg]

/-- Explicit computation of `d4Orbit (lucasSquare C u v)` as the 8 `(±u, ±v)` and `(±v, ±u)`
Lucas squares. -/
theorem d4Orbit_lucasSquare (C u v : ℤ) :
    d4Orbit (lucasSquare C u v) =
      [lucasSquare C u v,
       lucasSquare C (-v) u,
       lucasSquare C (-u) (-v),
       lucasSquare C v (-u),
       lucasSquare C v u,
       lucasSquare C (-v) (-u),
       lucasSquare C u (-v),
       lucasSquare C (-u) v] := by
  unfold d4Orbit
  simp only [lucas_rot90, lucas_sign_flip_uv, lucas_rot270, lucas_swap_uv,
    lucas_reflectV, lucas_sign_flip_v, lucas_reflectAntiDiag, neg_neg]

/-- Characterization of membership of a Lucas square in `d4Orbit (lucasSquare C₂ u₂ v₂)`. -/
theorem lucasSquare_mem_d4Orbit_lucasSquare_iff (C₁ u₁ v₁ C₂ u₂ v₂ : ℤ) :
    lucasSquare C₁ u₁ v₁ ∈ d4Orbit (lucasSquare C₂ u₂ v₂) ↔
      C₁ = C₂ ∧
      ((u₁ = u₂ ∧ v₁ = v₂) ∨
       (u₁ = -v₂ ∧ v₁ = u₂) ∨
       (u₁ = -u₂ ∧ v₁ = -v₂) ∨
       (u₁ = v₂ ∧ v₁ = -u₂) ∨
       (u₁ = v₂ ∧ v₁ = u₂) ∨
       (u₁ = -v₂ ∧ v₁ = -u₂) ∨
       (u₁ = u₂ ∧ v₁ = -v₂) ∨
       (u₁ = -u₂ ∧ v₁ = v₂)) := by
  rw [d4Orbit_lucasSquare]
  simp only [List.mem_cons, List.not_mem_nil, or_false, lucasSquare_inj]
  tauto

private theorem not_lucasSquare_eq_iff (C u₁ v₁ u₂ v₂ : ℤ) :
    ¬ (lucasSquare C u₁ v₁ = lucasSquare C u₂ v₂) ↔ (u₁ = u₂ → v₁ ≠ v₂) := by
  rw [lucasSquare_inj]
  tauto

/-- `d4Orbit (lucasSquare C u v)` has no duplicate elements if and only if `(u, v)` avoids all
four reflection axes `u = 0`, `v = 0`, `u = v`, and `u = -v`. -/
theorem d4Orbit_lucasSquare_nodup_iff (C u v : ℤ) :
    (d4Orbit (lucasSquare C u v)).Nodup ↔
      u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v := by
  rw [d4Orbit_lucasSquare]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true, not_lucasSquare_eq_iff]
  constructor
  · rintro ⟨⟨_, _, _, h04, h05, h06, h07⟩, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hu; exact h07 (by omega) rfl
    · intro hv; exact h06 trivial (by omega)
    · intro huv; exact h04 huv huv.symm
    · intro hunv; exact h05 hunv (by omega)
  · rintro ⟨hu, hv, huv, hunv⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_⟩,
      ?_⟩ <;> omega

/-- Whenever `lucasSquare C u v` has all 9 entries pairwise distinct, its 8-element dihedral
orbit `d4Orbit (lucasSquare C u v)` is duplicate-free (`Nodup`). -/
theorem d4Orbit_lucasSquare_nodup (C u v : ℤ)
    (hd : AllDistinct (lucasSquare C u v)) :
    (d4Orbit (lucasSquare C u v)).Nodup := by
  rcases (distinct_lucas_iff C u v).mp hd with ⟨hu, hv, huv, hunv, _⟩
  exact (d4Orbit_lucasSquare_nodup_iff C u v).mpr ⟨hu, hv, huv, hunv⟩

/-- The `D₄` orbit of any `3×3` magic square of distinct positive squares consists of 8 pairwise
distinct squares. -/
theorem d4Orbit_nodup_of_magic (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    (d4Orbit S).Nodup := by
  rcases hS with ⟨⟨M, hM⟩, hd, _⟩
  have hL : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  rw [hL] at hd ⊢
  exact d4Orbit_lucasSquare_nodup S.a11 (S.a22 - S.a11) (S.a20 - S.a11) hd

/-! ### 4. Uniqueness and existence-uniqueness of the normalized Lucas normal form -/

/-- Uniqueness of normalized Lucas parameters in a `D₄` orbit (general center version):
if `0 < v₁ < u₁`, `0 < v₂ < u₂`, and `lucasSquare C₁ u₁ v₁ ∈ d4Orbit (lucasSquare C₂ u₂ v₂)`,
then `C₁ = C₂`, `u₁ = u₂`, and `v₁ = v₂`. -/
theorem normalized_lucas_unique_in_orbit' {C₁ u₁ v₁ C₂ u₂ v₂ : ℤ}
    (hv₁ : 0 < v₁) (hvu₁ : v₁ < u₁)
    (hv₂ : 0 < v₂) (hvu₂ : v₂ < u₂)
    (hmem : lucasSquare C₁ u₁ v₁ ∈ d4Orbit (lucasSquare C₂ u₂ v₂)) :
    C₁ = C₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  rw [lucasSquare_mem_d4Orbit_lucasSquare_iff] at hmem
  rcases hmem with ⟨rfl, hcases⟩
  refine ⟨rfl, ?_⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ |
    ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨rfl, rfl⟩
  all_goals omega

/-- Uniqueness of normalized Lucas parameters in a `D₄` orbit:
if `0 < v₁ < u₁`, `0 < v₂ < u₂`, and `lucasSquare C u₁ v₁ ∈ d4Orbit (lucasSquare C u₂ v₂)`,
then `u₁ = u₂ ∧ v₁ = v₂`. -/
theorem normalized_lucas_unique_in_orbit {C u₁ v₁ u₂ v₂ : ℤ}
    (hv₁ : 0 < v₁) (hvu₁ : v₁ < u₁)
    (hv₂ : 0 < v₂) (hvu₂ : v₂ < u₂)
    (hmem : lucasSquare C u₁ v₁ ∈ d4Orbit (lucasSquare C u₂ v₂)) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  (normalized_lucas_unique_in_orbit' hv₁ hvu₁ hv₂ hvu₂ hmem).2

/-- Two normalized Lucas squares belonging to the same `d4Orbit S` are identical. -/
theorem normalized_lucas_unique_of_mem_d4Orbit {S : Square3x3} {C₁ u₁ v₁ C₂ u₂ v₂ : ℤ}
    (hv₁ : 0 < v₁) (hvu₁ : v₁ < u₁)
    (hv₂ : 0 < v₂) (hvu₂ : v₂ < u₂)
    (h₁ : lucasSquare C₁ u₁ v₁ ∈ d4Orbit S)
    (h₂ : lucasSquare C₂ u₂ v₂ ∈ d4Orbit S) :
    C₁ = C₂ ∧ u₁ = u₂ ∧ v₁ = v₂ :=
  normalized_lucas_unique_in_orbit' hv₁ hvu₁ hv₂ hvu₂
    ((mem_d4Orbit_iff_of_mem h₂ (lucasSquare C₁ u₁ v₁)).mpr h₁)

/-- Every `3×3` magic square of distinct positive squares `S` has a normalized Lucas square in
its `D₄` orbit `d4Orbit S` with `0 < v < u` and `u ≠ 2 * v`. -/
theorem exists_mem_d4Orbit_normalized_lucas (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    ∃ u v : ℤ, 0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      lucasSquare S.a11 u v ∈ d4Orbit S ∧
      IsMagicSquareOfSquares (lucasSquare S.a11 u v) := by
  rcases hS with ⟨⟨M, hM⟩, hdist, hpos⟩
  have hL : S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11) :=
    ((isMagic_iff_lucas S M).mp hM).2
  set C : ℤ := S.a11
  set u0 : ℤ := S.a22 - S.a11
  set v0 : ℤ := S.a20 - S.a11
  have h0_mem : lucasSquare C u0 v0 ∈ d4Orbit S := by
    rw [← hL]
    exact self_mem_d4Orbit S
  have h0_magic : IsMagicSquareOfSquares (lucasSquare C u0 v0) := by
    rw [← hL]
    exact ⟨⟨M, hM⟩, hdist, hpos⟩
  rcases (distinct_lucas_iff C u0 v0).mp h0_magic.2.1 with
    ⟨hu0, hv0, huv0, hunv0, hu2v0, hun2v0, hv2u0, hvn2u0⟩
  -- Normalize signs first to `(u1, v1)` with `0 < u1` and `0 < v1` inside `d4Orbit (lucasSquare C u0 v0)`.
  have h1 : ∃ u1 v1 : ℤ, 0 < u1 ∧ 0 < v1 ∧
      lucasSquare C u1 v1 ∈ d4Orbit (lucasSquare C u0 v0) := by
    by_cases hu_pos : 0 < u0
    · by_cases hv_pos : 0 < v0
      · exact ⟨u0, v0, hu_pos, hv_pos, self_mem_d4Orbit _⟩
      · refine ⟨u0, -v0, hu_pos, by omega, ?_⟩
        rw [d4Orbit_lucasSquare]
        simp
    · by_cases hv_pos : 0 < v0
      · refine ⟨-u0, v0, by omega, hv_pos, ?_⟩
        rw [d4Orbit_lucasSquare]
        simp
      · refine ⟨-u0, -v0, by omega, by omega, ?_⟩
        rw [d4Orbit_lucasSquare]
        simp
  rcases h1 with ⟨u1, v1, hu1, hv1, h1_mem0⟩
  have h1_memS : lucasSquare C u1 v1 ∈ d4Orbit S :=
    mem_d4Orbit_trans h0_mem h1_mem0
  have h1_magic : IsMagicSquareOfSquares (lucasSquare C u1 v1) :=
    d4Orbit_preserves_magic h0_magic h1_mem0
  have huv1 : u1 ≠ v1 := ((distinct_lucas_iff C u1 v1).mp h1_magic.2.1).2.2.1
  by_cases hlt : v1 < u1
  · have hu2v1 : u1 ≠ 2 * v1 := ((distinct_lucas_iff C u1 v1).mp h1_magic.2.1).2.2.2.2.1
    exact ⟨u1, v1, hv1, hlt, hu2v1, h1_memS, h1_magic⟩
  · have hswap_mem1 : lucasSquare C v1 u1 ∈ d4Orbit (lucasSquare C u1 v1) := by
      rw [d4Orbit_lucasSquare]
      simp
    have hswap_memS : lucasSquare C v1 u1 ∈ d4Orbit S :=
      mem_d4Orbit_trans h1_memS hswap_mem1
    have hswap_magic : IsMagicSquareOfSquares (lucasSquare C v1 u1) :=
      d4Orbit_preserves_magic h1_magic hswap_mem1
    have hv2u1 : v1 ≠ 2 * u1 := ((distinct_lucas_iff C v1 u1).mp hswap_magic.2.1).2.2.2.2.1
    exact ⟨v1, u1, hu1, by omega, hv2u1, hswap_memS, hswap_magic⟩

/-- Existence and uniqueness of the canonical normalized Lucas parameter pair `(u, v)` (`0 < v < u`)
in `d4Orbit S` for any `3×3` magic square of distinct positive squares `S`. -/
theorem existsUnique_normalized_lucas_in_d4Orbit (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    ∃! p : ℤ × ℤ, 0 < p.2 ∧ p.2 < p.1 ∧ lucasSquare S.a11 p.1 p.2 ∈ d4Orbit S := by
  rcases exists_mem_d4Orbit_normalized_lucas S hS with ⟨u, v, hv, hvu, _, hmem, _⟩
  refine ⟨(u, v), ⟨hv, hvu, hmem⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hv', hvu', hmem'⟩
  have heq := normalized_lucas_unique_of_mem_d4Orbit hv' hvu' hv hvu hmem' hmem
  exact Prod.ext heq.2.1 heq.2.2

end MagicSquared.Core.NormalFormUniqueness

export MagicSquared.Core.NormalFormUniqueness (
  d4Orbit
  d4Orbit_length
  self_mem_d4Orbit
  d4Orbit_a11_eq
  d4Orbit_preserves_magic
  d4Orbit_magic_iff
  d4Orbit_lucasSquare
  d4Orbit_lucasSquare_nodup_iff
  d4Orbit_lucasSquare_nodup
  d4Orbit_nodup_of_magic
  normalized_lucas_unique_in_orbit
  exists_mem_d4Orbit_normalized_lucas
  existsUnique_normalized_lucas_in_d4Orbit
)
