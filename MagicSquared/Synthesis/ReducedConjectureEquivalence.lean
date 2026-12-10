import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Core.PythagoreanEquiv
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.SingleSplitPrimeImpossibility
import MagicSquared.Gaussian.StepProductDivisor
import MagicSquared.Descent.NoSquareStep
import MagicSquared.Descent.NoDoubleSquareStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Equivalence of the Magic Square of Squares Conjecture and the Open Frontier

This module synthesizes the core Diophantine, modular, Gaussian-integer, and infinite-descent
obstructions established across Divisions 1, 2, 3, and 6 into a single reduced frontier predicate
`OpenFrontierWitness : Prop`, and proves that the full `3 × 3` magic square of distinct positive
squares conjecture (`¬ ∃ S : Square3x3, IsMagicSquareOfSquares S`) is logically equivalent to
`¬ OpenFrontierWitness` (`no_magic_square_iff_no_open_frontier`).

## Design & Mathematical Honesty

Crucially, `OpenFrontierWitness` **does not** bundle `IsMagicSquareOfSquares` (nor `IsMagicSum`,
`AllDistinct`, or `AllPositiveSquares`) as a hypothesis:

- **Forward direction (`open_frontier_of_exists_magic`)**: Any `S` with `IsMagicSquareOfSquares S`
  reduces to a `D₄`-normalized primitive root grid `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
  `0 < v < u`, `u ≠ 2 * v`, `R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v`) satisfying:
  1. `R.r11 ≥ 65`, `R.r11 % 4 = 1`, and two distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`)
     dividing `R.r11` (`SingleSplitPrimeImpossibility`, `PrimeMod4`);
  2. `24 ∣ u, v, u + v, u - v` (`Mod24`) and `3317760 ∣ u * v * (u + v) * (u - v)`
     (`StepProductDivisor`);
  3. Every step magnitude in `[u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` avoids both
     squares `w ^ 2` (`NoSquareStep`) and double-squares `2 * w ^ 2` (`NoDoubleSquareStep`);
  4. Four equal-hypotenuse Pythagorean triangles `(pᵢ, qᵢ, R.r11)` (`0 < pᵢ < qᵢ`,
     `pᵢ ^ 2 + qᵢ ^ 2 = R.r11 ^ 2`) with pairwise distinct steps `2 * pᵢ * qᵢ`,
     `u = 2 * p₁ * q₁`, `v = 2 * p₂ * q₂`, `p₂ * q₂ < p₁ * q₁`, `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`,
     and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂`.
- **Converse direction (`exists_magic_of_open_frontier`)**: Reconstructs `IsMagicSquareOfSquares R.toSquare`
  genuinely from the four equal-hypotenuse Pythagorean triangles via
  `MagicSquared.Core.PythagoreanEquiv.magic_of_four_pythagorean_triangles`.
-/

namespace MagicSquared.Synthesis.ReducedConjectureEquivalence

open MagicSquared.Core.PythagoreanEquiv
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility
open MagicSquared.Gaussian.StepProductDivisor
open MagicSquared.Descent.NoSquareStep
open MagicSquared.Descent.NoDoubleSquareStep

/-! ## `D₄` Normalization on Primitive Root Grids -/

/-- Horizontal reflection on `RootSquare3x3`, matching `Square3x3.reflectH`. -/
private def rootReflectH (R : RootSquare3x3) : RootSquare3x3 where
  r00 := R.r02
  r01 := R.r01
  r02 := R.r00
  r10 := R.r12
  r11 := R.r11
  r12 := R.r10
  r20 := R.r22
  r21 := R.r21
  r22 := R.r20

/-- Matrix transpose on `RootSquare3x3`, matching `Square3x3.transpose`. -/
private def rootTranspose (R : RootSquare3x3) : RootSquare3x3 where
  r00 := R.r00
  r01 := R.r10
  r02 := R.r20
  r10 := R.r01
  r11 := R.r11
  r12 := R.r21
  r20 := R.r02
  r21 := R.r12
  r22 := R.r22

private theorem rootReflectH_toSquare (R : RootSquare3x3) :
    (rootReflectH R).toSquare = R.toSquare.reflectH := rfl

private theorem rootTranspose_toSquare (R : RootSquare3x3) :
    (rootTranspose R).toSquare = R.toSquare.transpose := rfl

private theorem rootReflectH_allPos {R : RootSquare3x3} (h : R.AllPos) :
    (rootReflectH R).AllPos := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  exact ⟨h02, h01, h00, h12, h11, h10, h22, h21, h20⟩

private theorem rootTranspose_allPos {R : RootSquare3x3} (h : R.AllPos) :
    (rootTranspose R).AllPos := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  exact ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩

private theorem rootReflectH_isPrimitive {R : RootSquare3x3} (h : R.IsPrimitive) :
    (rootReflectH R).IsPrimitive := by
  intro p hp hd
  rcases hd with ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  exact h p hp ⟨d02, d01, d00, d12, d11, d10, d22, d21, d20⟩

private theorem rootTranspose_isPrimitive {R : RootSquare3x3} (h : R.IsPrimitive) :
    (rootTranspose R).IsPrimitive := by
  intro p hp hd
  rcases hd with ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  exact h p hp ⟨d00, d10, d20, d01, d11, d21, d02, d12, d22⟩

/-- Every primitive `3 × 3` magic square of squares can be normalized via `D₄` root symmetries
(preserving `AllPos`, `IsPrimitive`, and center root `r11`) so that
`R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v` with `0 < v < u` and `u ≠ 2 * v`. -/
theorem exists_normalized_primitive_lucas {R₀ : RootSquare3x3}
    (hpos₀ : R₀.AllPos) (hprim₀ : R₀.IsPrimitive)
    (hmag₀ : IsMagicSquareOfSquares R₀.toSquare) :
    ∃ (R : RootSquare3x3) (u v : ℤ),
      R.AllPos ∧ R.IsPrimitive ∧ R.r11 = R₀.r11 ∧
      IsMagicSquareOfSquares R.toSquare ∧
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v := by
  rcases hmag₀.1 with ⟨M, hM⟩
  set C : ℤ := (R₀.r11 : ℤ) ^ 2
  set u₀ : ℤ := R₀.toSquare.a22 - R₀.toSquare.a11
  set v₀ : ℤ := R₀.toSquare.a20 - R₀.toSquare.a11
  have hluc₀ : R₀.toSquare = lucasSquare C u₀ v₀ :=
    ((isMagic_iff_lucas R₀.toSquare M).mp hM).2
  have hmag_luc₀ : IsMagicSquareOfSquares (lucasSquare C u₀ v₀) := hluc₀ ▸ hmag₀
  -- Step 1: normalize `u > 0`
  have hstep1 : ∃ (R₁ : RootSquare3x3) (u₁ : ℤ),
      R₁.AllPos ∧ R₁.IsPrimitive ∧ R₁.r11 = R₀.r11 ∧
      IsMagicSquareOfSquares R₁.toSquare ∧ 0 < u₁ ∧
      R₁.toSquare = lucasSquare C u₁ v₀ := by
    have hu₀_ne : u₀ ≠ 0 := ((distinct_lucas_iff C u₀ v₀).mp hmag_luc₀.2.1).1
    by_cases hu_pos : 0 < u₀
    · exact ⟨R₀, u₀, hpos₀, hprim₀, rfl, hmag₀, hu_pos, hluc₀⟩
    · refine ⟨rootReflectH (rootTranspose (rootReflectH R₀)), -u₀,
        rootReflectH_allPos (rootTranspose_allPos (rootReflectH_allPos hpos₀)),
        rootReflectH_isPrimitive (rootTranspose_isPrimitive (rootReflectH_isPrimitive hprim₀)),
        rfl, ?_, by omega, ?_⟩
      · rw [rootReflectH_toSquare, rootTranspose_toSquare, rootReflectH_toSquare]
        exact reflectH_preserves_magic _ (transpose_preserves_magic _
          (reflectH_preserves_magic _ hmag₀))
      · rw [rootReflectH_toSquare, rootTranspose_toSquare, rootReflectH_toSquare,
          hluc₀, negate_u_lucasSquare]
  rcases hstep1 with ⟨R₁, u₁, hpos₁, hprim₁, hr₁, hmag₁, hu₁_pos, hluc₁⟩
  have hmag_luc₁ : IsMagicSquareOfSquares (lucasSquare C u₁ v₀) := hluc₁ ▸ hmag₁
  -- Step 2: normalize `v > 0`
  have hstep2 : ∃ (R₂ : RootSquare3x3) (v₁ : ℤ),
      R₂.AllPos ∧ R₂.IsPrimitive ∧ R₂.r11 = R₀.r11 ∧
      IsMagicSquareOfSquares R₂.toSquare ∧ 0 < v₁ ∧
      R₂.toSquare = lucasSquare C u₁ v₁ := by
    have hv₀_ne : v₀ ≠ 0 := ((distinct_lucas_iff C u₁ v₀).mp hmag_luc₁.2.1).2.1
    by_cases hv_pos : 0 < v₀
    · exact ⟨R₁, v₀, hpos₁, hprim₁, hr₁, hmag₁, hv_pos, hluc₁⟩
    · refine ⟨rootTranspose R₁, -v₀,
        rootTranspose_allPos hpos₁, rootTranspose_isPrimitive hprim₁, hr₁, ?_, by omega, ?_⟩
      · rw [rootTranspose_toSquare]
        exact transpose_preserves_magic _ hmag₁
      · rw [rootTranspose_toSquare, hluc₁, transpose_lucasSquare]
  rcases hstep2 with ⟨R₂, v₁, hpos₂, hprim₂, hr₂, hmag₂, hv₁_pos, hluc₂⟩
  have hmag_luc₂ : IsMagicSquareOfSquares (lucasSquare C u₁ v₁) := hluc₂ ▸ hmag₂
  -- Step 3: order `0 < v < u`
  have huv_ne : u₁ ≠ v₁ := ((distinct_lucas_iff C u₁ v₁).mp hmag_luc₂.2.1).2.2.1
  by_cases hlt : v₁ < u₁
  · have hu2v : u₁ ≠ 2 * v₁ := ((distinct_lucas_iff C u₁ v₁).mp hmag_luc₂.2.1).2.2.2.2.1
    refine ⟨R₂, u₁, v₁, hpos₂, hprim₂, hr₂, hmag₂, hv₁_pos, hlt, hu2v, ?_⟩
    rw [hr₂]
    exact hluc₂
  · have hswap_mag : IsMagicSquareOfSquares (rootReflectH R₂).toSquare := by
      rw [rootReflectH_toSquare]
      exact reflectH_preserves_magic _ hmag₂
    have hswap_luc : (rootReflectH R₂).toSquare = lucasSquare C v₁ u₁ := by
      rw [rootReflectH_toSquare, hluc₂, reflectH_lucasSquare]
    have hmag_luc₃ : IsMagicSquareOfSquares (lucasSquare C v₁ u₁) := hswap_luc ▸ hswap_mag
    have hv2u : v₁ ≠ 2 * u₁ := ((distinct_lucas_iff C v₁ u₁).mp hmag_luc₃.2.1).2.2.2.2.1
    refine ⟨rootReflectH R₂, v₁, u₁,
      rootReflectH_allPos hpos₂, rootReflectH_isPrimitive hprim₂, hr₂,
      hswap_mag, hu₁_pos, by omega, hv2u, ?_⟩
    change (rootReflectH R₂).toSquare = lucasSquare ((R₂.r11 : ℤ) ^ 2) v₁ u₁
    rw [hr₂]
    exact hswap_luc

/-- From a normalized Lucas magic square `lucasSquare ((c : ℤ) ^ 2) u v` (`0 < c`, `0 < v < u`,
`u ≠ 2 * v`), extract the four equal-hypotenuse Pythagorean triangles matched directly to the
four ordered steps `u = 2 * p₁ * q₁`, `v = 2 * p₂ * q₂`, `u + v = 2 * p₃ * q₃`, and
`u - v = 2 * p₄ * q₄`. -/
theorem pythagorean_triangles_of_normalized_lucas (c : ℕ) (u v : ℤ)
    (hc : 0 < c) (hv : 0 < v) (hvu : v < u) (hu2v : u ≠ 2 * v)
    (hmag : IsMagicSquareOfSquares (lucasSquare ((c : ℤ) ^ 2) u v)) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = c ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = c ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = c ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = c ^ 2) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      u = 2 * (p₁ : ℤ) * (q₁ : ℤ) ∧
      v = 2 * (p₂ : ℤ) * (q₂ : ℤ) ∧
      p₂ * q₂ < p₁ * q₁ ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
  set C : ℤ := (c : ℤ) ^ 2
  have hpos : AllPositiveSquares (lucasSquare C u v) := hmag.2.2
  have P00 : IsPosSquare (C - u) := hpos (C - u) (by simp [Square3x3.toList, lucasSquare])
  have P22 : IsPosSquare (C + u) := hpos (C + u) (by simp [Square3x3.toList, lucasSquare])
  have P02 : IsPosSquare (C - v) := hpos (C - v) (by simp [Square3x3.toList, lucasSquare])
  have P20 : IsPosSquare (C + v) := hpos (C + v) (by simp [Square3x3.toList, lucasSquare])
  have P21 : IsPosSquare (C - u - v) := hpos (C - u - v) (by simp [Square3x3.toList, lucasSquare])
  have P01 : IsPosSquare (C + u + v) := hpos (C + u + v) (by simp [Square3x3.toList, lucasSquare])
  have P12 : IsPosSquare (C - u + v) := hpos (C - u + v) (by simp [Square3x3.toList, lucasSquare])
  have P10 : IsPosSquare (C + u - v) := hpos (C + u - v) (by simp [Square3x3.toList, lucasSquare])
  obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s⟩ :=
    pythagorean_of_pair_lt c hc (C - u) (C + u) (by dsimp [C]; ring) P00 P22 (by omega)
  obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s⟩ :=
    pythagorean_of_pair_lt c hc (C - v) (C + v) (by dsimp [C]; ring) P02 P20 (by omega)
  obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s⟩ :=
    pythagorean_of_pair_lt c hc (C - u - v) (C + u + v) (by dsimp [C]; ring) P21 P01 (by omega)
  obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s⟩ :=
    pythagorean_of_pair_lt c hc (C - u + v) (C + u - v) (by dsimp [C]; ring) P12 P10 (by omega)
  have hu_eq : u = 2 * (p₁ : ℤ) * (q₁ : ℤ) := by dsimp [C] at h1s; linarith
  have hv_eq : v = 2 * (p₂ : ℤ) * (q₂ : ℤ) := by dsimp [C] at h2s; linarith
  have hsum_z : 2 * (p₃ : ℤ) * (q₃ : ℤ) = 2 * (p₁ : ℤ) * (q₁ : ℤ) + 2 * (p₂ : ℤ) * (q₂ : ℤ) := by
    dsimp [C] at h3s; linarith
  have hdiff_z : 2 * (p₄ : ℤ) * (q₄ : ℤ) + 2 * (p₂ : ℤ) * (q₂ : ℤ) = 2 * (p₁ : ℤ) * (q₁ : ℤ) := by
    dsimp [C] at h4s; linarith
  have hlt_z : (p₂ : ℤ) * (q₂ : ℤ) < (p₁ : ℤ) * (q₁ : ℤ) := by linarith
  have hlt : p₂ * q₂ < p₁ * q₁ := by
    have hz : ((p₂ * q₂ : ℕ) : ℤ) < ((p₁ * q₁ : ℕ) : ℤ) := by push_cast; exact hlt_z
    exact_mod_cast hz
  have hsum_2 : 2 * (p₃ * q₃) = 2 * (p₁ * q₁ + p₂ * q₂) := by
    have hz : ((2 * (p₃ * q₃) : ℕ) : ℤ) = ((2 * (p₁ * q₁ + p₂ * q₂) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hz
  have hsum : p₃ * q₃ = p₁ * q₁ + p₂ * q₂ := by omega
  have hdiff_2 : 2 * (p₄ * q₄ + p₂ * q₂) = 2 * (p₁ * q₁) := by
    have hz : ((2 * (p₄ * q₄ + p₂ * q₂) : ℕ) : ℤ) = ((2 * (p₁ * q₁) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hz
  have hdiff : p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by omega
  have hp₂q₂_pos : 0 < p₂ * q₂ := Nat.mul_pos h2p (lt_trans h2p h2q)
  have hne_2v : p₁ * q₁ ≠ 2 * (p₂ * q₂) := by
    intro heq
    apply hu2v
    have hz : (p₁ : ℤ) * (q₁ : ℤ) = 2 * ((p₂ : ℤ) * (q₂ : ℤ)) := by exact_mod_cast heq
    linarith
  have hsteps :
      2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
      2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
      2 * p₃ * q₃ ≠ 2 * p₄ * q₄ := by
    have dbl_ne : ∀ x y : ℕ, x ≠ y → 2 * x ≠ 2 * y := by omega
    have a1 : p₁ * q₁ ≠ p₂ * q₂ := by omega
    have a2 : p₁ * q₁ ≠ p₃ * q₃ := by omega
    have a3 : p₁ * q₁ ≠ p₄ * q₄ := by omega
    have a4 : p₂ * q₂ ≠ p₃ * q₃ := by omega
    have a5 : p₂ * q₂ ≠ p₄ * q₄ := by omega
    have a6 : p₃ * q₃ ≠ p₄ * q₄ := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mul_assoc] using dbl_ne _ _ a1
    · simpa only [mul_assoc] using dbl_ne _ _ a2
    · simpa only [mul_assoc] using dbl_ne _ _ a3
    · simpa only [mul_assoc] using dbl_ne _ _ a4
    · simpa only [mul_assoc] using dbl_ne _ _ a5
    · simpa only [mul_assoc] using dbl_ne _ _ a6
  exact ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
    hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩

/-! ## Open Frontier Witness & Conjecture Equivalence -/

/-- The reduced open-frontier witness for the `3 × 3` magic square of squares problem:
a primitive positive root grid `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`) with center root
`R.r11 ≥ 65`, `R.r11 % 4 = 1`, and at least two distinct prime divisors `p ≠ q` congruent to
`1 (mod 4)`, together with normalized Lucas parameters `0 < v < u` (`u ≠ 2 * v`) such that:
- `R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v`;
- `24 ∣ u`, `24 ∣ v`, `24 ∣ (u + v)`, `24 ∣ (u - v)`, and `3317760 ∣ u * v * (u + v) * (u - v)`;
- none of `[u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]` equals `w ^ 2` or `2 * w ^ 2`;
- four equal-hypotenuse Pythagorean triangles `(pᵢ, qᵢ, R.r11)` (`0 < pᵢ < qᵢ`,
  `pᵢ ^ 2 + qᵢ ^ 2 = R.r11 ^ 2`) have pairwise distinct steps `2 * pᵢ * qᵢ`,
  `u = 2 * p₁ * q₁`, `v = 2 * p₂ * q₂`, `p₂ * q₂ < p₁ * q₁`, `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`,
  and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂`. -/
def OpenFrontierWitness : Prop :=
  ∃ (R : RootSquare3x3) (u v : ℤ) (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ),
    R.AllPos ∧
    R.IsPrimitive ∧
    R.r11 ≥ 65 ∧
    R.r11 % 4 = 1 ∧
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
      p % 4 = 1 ∧ q % 4 = 1 ∧ p ∣ R.r11 ∧ q ∣ R.r11) ∧
    0 < v ∧ v < u ∧ u ≠ 2 * v ∧
    R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v ∧
    ((24 : ℤ) ∣ u ∧ (24 : ℤ) ∣ v ∧ (24 : ℤ) ∣ (u + v) ∧ (24 : ℤ) ∣ (u - v)) ∧
    (3317760 : ℤ) ∣ u * v * (u + v) * (u - v) ∧
    (∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2) ∧
    (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2) ∧
    (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2) ∧
    (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
      2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
      2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
    u = 2 * (p₁ : ℤ) * (q₁ : ℤ) ∧
    v = 2 * (p₂ : ℤ) * (q₂ : ℤ) ∧
    p₂ * q₂ < p₁ * q₁ ∧
    p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
    p₄ * q₄ = p₁ * q₁ - p₂ * q₂

/-- **Forward Reduction (`open_frontier_of_exists_magic`).**
Any `3 × 3` magic square of distinct positive squares yields an `OpenFrontierWitness`. -/
theorem open_frontier_of_exists_magic
    (hex : ∃ S : Square3x3, IsMagicSquareOfSquares S) :
    OpenFrontierWitness := by
  obtain ⟨R₀, hpos₀, hprim₀, hmag₀⟩ := exists_primitive_of_exists hex
  obtain ⟨R, u, v, hpos, hprim, _hr, hmag, hv, hvu, hu2v, hluc⟩ :=
    exists_normalized_primitive_lucas hpos₀ hprim₀ hmag₀
  have hc : 0 < R.r11 := hpos.2.2.2.2.1
  have hcen : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  have h65 : R.r11 ≥ 65 := center_root_ge_65 R.toSquare hmag R.r11 hc hcen
  have hmod4 : R.r11 % 4 = 1 := (primitive_center_primes_one_mod_four R hpos hprim hmag).2
  have hprimes := exists_two_primes_one_mod_four_dvd_center R.toSquare hmag R.r11 hc hcen
  have h24 := twenty_four_dvd_steps R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  have hprod := step_prod_divisible_by_3317760 R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  have hsteps_nosq :
      ∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
        ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 := by
    intro d hd w
    exact ⟨no_step_is_square R.toSquare ((R.r11 : ℤ) ^ 2) u v hmag hluc d hd w,
      no_step_is_double_square R.toSquare ((R.r11 : ℤ) ^ 2) u v hmag hluc d hd w⟩
  have hmag_luc : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc ▸ hmag
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄, h1, h2, h3, h4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩ :=
    pythagorean_triangles_of_normalized_lucas R.r11 u v hc hv hvu hu2v hmag_luc
  exact ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    hpos, hprim, h65, hmod4, hprimes, hv, hvu, hu2v, hluc, h24, hprod, hsteps_nosq,
    h1, h2, h3, h4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩

/-- **Converse Reconstruction (`exists_magic_of_open_frontier`).**
Any `OpenFrontierWitness` yields a primitive `3 × 3` magic square of distinct positive squares
(`R.toSquare`) via `magic_of_four_pythagorean_triangles`. -/
theorem exists_magic_of_open_frontier (hw : OpenFrontierWitness) :
    ∃ S : Square3x3, IsMagicSquareOfSquares S := by
  rcases hw with ⟨R, u, v, p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    hpos, _hprim, _h65, _hmod4, _hprimes, _hv, _hvu, _hu2v, hluc,
    _h24, _h3317760, _hnosq, h1, h2, h3, h4, hsteps, hu_eq, hv_eq, hlt, hsum, hdiff⟩
  have hc : 0 < R.r11 := hpos.2.2.2.2.1
  have hmag := magic_of_four_pythagorean_triangles
    R.r11 p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ hc h1 h2 h3 h4 hsteps hlt hsum hdiff
  refine ⟨R.toSquare, ?_⟩
  rw [hluc, hu_eq, hv_eq]
  exact hmag

/-- Positive equivalence between existence of a `3 × 3` magic square of distinct positive squares
and `OpenFrontierWitness`. -/
theorem exists_magic_square_iff_open_frontier :
    (∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ OpenFrontierWitness :=
  ⟨open_frontier_of_exists_magic, exists_magic_of_open_frontier⟩

/-- **Main Synthesis Equivalence (`no_magic_square_iff_no_open_frontier`).**
No `3 × 3` magic square of 9 distinct positive squares exists if and only if no
`OpenFrontierWitness` exists. -/
theorem no_magic_square_iff_no_open_frontier :
    (¬ ∃ S : Square3x3, IsMagicSquareOfSquares S) ↔ ¬ OpenFrontierWitness :=
  not_congr exists_magic_square_iff_open_frontier

end MagicSquared.Synthesis.ReducedConjectureEquivalence
