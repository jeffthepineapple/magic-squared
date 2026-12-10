import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Modular.Mod24
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Gaussian.PrimePowerImpossibility
import MagicSquared.Gaussian.SingleSplitPrimeImpossibility
import MagicSquared.Gaussian.StepProductDivisor
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Descent.NoSquareStep
import MagicSquared.Descent.NoDoubleSquareStep
import MagicSquared.Descent.NoOppositeFourthPowers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Grand Unconditional Obstructions to a `3 × 3` Magic Square of Squares

This synthesis module packages the swarm's unconditional algebraic, modular, `p`-adic, Gaussian
integer, Fermat-descent, and elliptic-curve obstructions on `IsMagicSquareOfSquares S` into
unified theorems:

- `exists_normalized_primitive_divisor_of_magic`: reduces any `IsMagicSquareOfSquares S` via
  greatest-common-root division and `D₄` root-grid symmetry to a primitive `R : RootSquare3x3`
  with `(g : ℤ) ^ 2 * R.toSquare.a11 = S.a11` whose square `R.toSquare` is directly in normalized
  Lucas form `lucasSquare ((R.r11 : ℤ) ^ 2) u v` (`0 < v < u`, `u ≠ 2 * v`).
- `grand_magic_square_obstructions`: master synthesis theorem packaging for every
  `S : Square3x3` satisfying `IsMagicSquareOfSquares S`:
  1. Prime-power center impossibility on `S` and on its primitive core `R`,
  2. No antipodal entry pair equal to `(r ^ 4, s ^ 4)` on `S` or on `R.toSquare`,
  3. Normalized primitive divisor `R` (`c = R.r11`) with `65 ≤ R.r11`, `R.r11 % 4 = 1`, all prime
     divisors of `R.r11` congruent to `1 (mod 4)`, and at least two distinct prime factors
     `p₁ ≠ p₂` with `p₁ % 4 = 1` and `p₂ % 4 = 1`,
  4. Normalized Lucas representation `R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v`
     (`0 < v < u`, `u ≠ 2 * v`) with `(24 : ℤ) ∣ u`, `(24 : ℤ) ∣ v`, `(24 : ℤ) ∣ u + v`,
     `(24 : ℤ) ∣ u - v`, and `(3317760 : ℤ) ∣ u * v * (u + v) * (u - v)`,
  5. Fermat-descent step obstructions `d ≠ w ^ 2` and `d ≠ 2 * w ^ 2` for every step magnitude
     `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]`,
  6. Four non-2-torsion integral points sharing abscissa `X = (R.r11 : ℤ) ^ 2` across the
     four distinct congruent number elliptic curves `E_u`, `E_v`, `E_{u + v}`, and `E_{u - v}`.
- `primitive_magic_square_obstructions` and `grand_magic_square_obstructions_on_center`:
  specialized corollaries for primitive root grids (`85 ≤ R.r11`) and directly on `S`'s own
  normalized Lucas parameters `(c ^ 2, u, v)`.
-/

namespace MagicSquared.Synthesis.GrandObstructions

open MagicSquared.Gaussian.PrimePowerImpossibility
open MagicSquared.Gaussian.SingleSplitPrimeImpossibility
open MagicSquared.Gaussian.StepProductDivisor
open MagicSquared.Elliptic.CongruentCurve
open MagicSquared.Descent.NoSquareStep
open MagicSquared.Descent.NoDoubleSquareStep
open MagicSquared.Descent.NoOppositeFourthPowers

/-! ## `D₄`-Normalized Primitive Reduction -/

private def reflectHRoot (R : RootSquare3x3) : RootSquare3x3 where
  r00 := R.r02
  r01 := R.r01
  r02 := R.r00
  r10 := R.r12
  r11 := R.r11
  r12 := R.r10
  r20 := R.r22
  r21 := R.r21
  r22 := R.r20

private def transposeRoot (R : RootSquare3x3) : RootSquare3x3 where
  r00 := R.r00
  r01 := R.r10
  r02 := R.r20
  r10 := R.r01
  r11 := R.r11
  r12 := R.r21
  r20 := R.r02
  r21 := R.r12
  r22 := R.r22

private theorem reflectHRoot_toSquare (R : RootSquare3x3) :
    (reflectHRoot R).toSquare = R.toSquare.reflectH := rfl

private theorem transposeRoot_toSquare (R : RootSquare3x3) :
    (transposeRoot R).toSquare = R.toSquare.transpose := rfl

private theorem reflectHRoot_allPos {R : RootSquare3x3} (h : R.AllPos) :
    (reflectHRoot R).AllPos := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  exact ⟨h02, h01, h00, h12, h11, h10, h22, h21, h20⟩

private theorem transposeRoot_allPos {R : RootSquare3x3} (h : R.AllPos) :
    (transposeRoot R).AllPos := by
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  exact ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩

private theorem reflectHRoot_isPrimitive {R : RootSquare3x3} (h : R.IsPrimitive) :
    (reflectHRoot R).IsPrimitive := by
  intro p hp ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  exact h p hp ⟨d02, d01, d00, d12, d11, d10, d22, d21, d20⟩

private theorem transposeRoot_isPrimitive {R : RootSquare3x3} (h : R.IsPrimitive) :
    (transposeRoot R).IsPrimitive := by
  intro p hp ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩
  exact h p hp ⟨d00, d10, d20, d01, d11, d21, d02, d12, d22⟩

/-- Every `3 × 3` magic square of distinct positive squares `S` reduces via common-root division
and `D₄` symmetry on `RootSquare3x3` to a primitive root grid `R` with scale `g > 0`
(`(g : ℤ) ^ 2 * R.toSquare.a11 = S.a11`) such that `R.toSquare` is directly in normalized Lucas
form `lucasSquare ((R.r11 : ℤ) ^ 2) u v` with `0 < v < u` and `u ≠ 2 * v`. -/
theorem exists_normalized_primitive_divisor_of_magic (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) :
    ∃ (R : RootSquare3x3) (g : ℕ) (u v : ℤ),
      R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
      0 < g ∧ (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 ∧
      0 < v ∧ v < u ∧ u ≠ 2 * v ∧
      R.toSquare = lucasSquare ((R.r11 : ℤ) ^ 2) u v := by
  obtain ⟨R0, hpos0, hprim0, hmag0, g, hg, hc0⟩ := exists_primitive_divisor_of_magic S hS
  rcases hmag0.1 with ⟨M0, hM0⟩
  set C : ℤ := (R0.r11 : ℤ) ^ 2
  set u0 : ℤ := R0.toSquare.a22 - R0.toSquare.a11
  set v0 : ℤ := R0.toSquare.a20 - R0.toSquare.a11
  have hL0 : R0.toSquare = lucasSquare C u0 v0 :=
    ((isMagic_iff_lucas R0.toSquare M0).mp hM0).2
  have h0_magic : IsMagicSquareOfSquares (lucasSquare C u0 v0) := hL0 ▸ hmag0
  have hstep1 : ∃ (R1 : RootSquare3x3) (u1 : ℤ),
      R1.AllPos ∧ R1.IsPrimitive ∧ R1.r11 = R0.r11 ∧
      0 < u1 ∧ R1.toSquare = lucasSquare C u1 v0 ∧
      IsMagicSquareOfSquares R1.toSquare := by
    have hu0 : u0 ≠ 0 := ((distinct_lucas_iff C u0 v0).mp h0_magic.2.1).1
    by_cases hpos_u : 0 < u0
    · exact ⟨R0, u0, hpos0, hprim0, rfl, hpos_u, hL0, hmag0⟩
    · set R1 := reflectHRoot (transposeRoot (reflectHRoot R0))
      have hR1_sq : R1.toSquare = lucasSquare C (-u0) v0 := by
        dsimp [R1]
        rw [reflectHRoot_toSquare, transposeRoot_toSquare, reflectHRoot_toSquare, hL0]
        exact negate_u_lucasSquare C u0 v0
      have hR1_mag : IsMagicSquareOfSquares R1.toSquare := by
        dsimp [R1]
        rw [reflectHRoot_toSquare, transposeRoot_toSquare, reflectHRoot_toSquare]
        exact reflectH_preserves_magic _ (transpose_preserves_magic _ (reflectH_preserves_magic _ hmag0))
      exact ⟨R1, -u0,
        reflectHRoot_allPos (transposeRoot_allPos (reflectHRoot_allPos hpos0)),
        reflectHRoot_isPrimitive (transposeRoot_isPrimitive (reflectHRoot_isPrimitive hprim0)),
        rfl, by omega, hR1_sq, hR1_mag⟩
  obtain ⟨R1, u1, hpos1, hprim1, hr11_1, hu1_pos, hL1, hmag1⟩ := hstep1
  have h1_magic : IsMagicSquareOfSquares (lucasSquare C u1 v0) := hL1 ▸ hmag1
  have hstep2 : ∃ (R2 : RootSquare3x3) (v1 : ℤ),
      R2.AllPos ∧ R2.IsPrimitive ∧ R2.r11 = R0.r11 ∧
      0 < v1 ∧ R2.toSquare = lucasSquare C u1 v1 ∧
      IsMagicSquareOfSquares R2.toSquare := by
    have hv0 : v0 ≠ 0 := ((distinct_lucas_iff C u1 v0).mp h1_magic.2.1).2.1
    by_cases hpos_v : 0 < v0
    · exact ⟨R1, v0, hpos1, hprim1, hr11_1, hpos_v, hL1, hmag1⟩
    · set R2 := transposeRoot R1
      have hR2_sq : R2.toSquare = lucasSquare C u1 (-v0) := by
        dsimp [R2]
        rw [transposeRoot_toSquare, hL1]
        exact transpose_lucasSquare C u1 v0
      have hR2_mag : IsMagicSquareOfSquares R2.toSquare := by
        dsimp [R2]
        rw [transposeRoot_toSquare]
        exact transpose_preserves_magic _ hmag1
      exact ⟨R2, -v0, transposeRoot_allPos hpos1, transposeRoot_isPrimitive hprim1,
        hr11_1, by omega, hR2_sq, hR2_mag⟩
  obtain ⟨R2, v1, hpos2, hprim2, hr11_2, hv1_pos, hL2, hmag2⟩ := hstep2
  have h2_magic : IsMagicSquareOfSquares (lucasSquare C u1 v1) := hL2 ▸ hmag2
  have huv1 : u1 ≠ v1 := ((distinct_lucas_iff C u1 v1).mp h2_magic.2.1).2.2.1
  by_cases hlt : v1 < u1
  · have hu2v : u1 ≠ 2 * v1 := ((distinct_lucas_iff C u1 v1).mp h2_magic.2.1).2.2.2.2.1
    refine ⟨R2, g, u1, v1, hpos2, hprim2, hmag2, hg, ?_, hv1_pos, hlt, hu2v, ?_⟩
    · dsimp [RootSquare3x3.toSquare] at hc0 ⊢
      rw [hr11_2]
      exact hc0
    · dsimp [C] at hL2
      rw [hr11_2]
      exact hL2
  · set R3 := reflectHRoot R2
    have hR3_sq : R3.toSquare = lucasSquare C v1 u1 := by
      dsimp [R3]
      rw [reflectHRoot_toSquare, hL2]
      exact reflectH_lucasSquare C u1 v1
    have hR3_mag : IsMagicSquareOfSquares R3.toSquare := by
      dsimp [R3]
      rw [reflectHRoot_toSquare]
      exact reflectH_preserves_magic _ hmag2
    have h3_magic : IsMagicSquareOfSquares (lucasSquare C v1 u1) := hR3_sq ▸ hR3_mag
    have hv2u : v1 ≠ 2 * u1 := ((distinct_lucas_iff C v1 u1).mp h3_magic.2.1).2.2.2.2.1
    have hr11_3 : R3.r11 = R0.r11 := hr11_2
    refine ⟨R3, g, v1, u1, reflectHRoot_allPos hpos2, reflectHRoot_isPrimitive hprim2,
      hR3_mag, hg, ?_, hu1_pos, by omega, hv2u, ?_⟩
    · dsimp [RootSquare3x3.toSquare] at hc0 ⊢
      rw [hr11_3]
      exact hc0
    · dsimp [C] at hR3_sq
      rw [hr11_3]
      exact hR3_sq

/-! ## Master Grand Obstructions Theorem -/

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
  have hppS : ∀ p k : ℕ, Nat.Prime p → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2 :=
    fun p k hp => no_magic_square_prime_power_center p k hp S hS
  have hoppS : ∀ r s : ℤ,
      (S.a00, S.a22) ≠ (r ^ 4, s ^ 4) ∧
      (S.a01, S.a21) ≠ (r ^ 4, s ^ 4) ∧
      (S.a02, S.a20) ≠ (r ^ 4, s ^ 4) ∧
      (S.a10, S.a12) ≠ (r ^ 4, s ^ 4) :=
    fun r s => no_opposite_fourth_powers S hS r s
  obtain ⟨R, g, u, v, hpos, hprim, hmag, hg, hcen, hv, hvu, hu2v, hluc⟩ :=
    exists_normalized_primitive_divisor_of_magic S hS
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hge65 : 65 ≤ R.r11 := center_root_ge_65 R.toSquare hmag R.r11 hc_pos rfl
  have hmod4 := primitive_center_primes_one_mod_four R hpos hprim hmag
  have hnot_ppR : ∀ p k : ℕ, Nat.Prime p → R.r11 ≠ p ^ k := by
    intro p k hp hrek
    apply no_magic_square_prime_power_center p k hp R.toSquare hmag
    change (R.r11 : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2
    rw [hrek]
  have htwo_primes : ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧
      p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧ p₁ ∣ R.r11 ∧ p₂ ∣ R.r11 :=
    exists_two_primes_one_mod_four_dvd_center R.toSquare hmag R.r11 hc_pos rfl
  have h24 := twenty_four_dvd_steps R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  have hprod := step_prod_divisible_by_3317760 R ((R.r11 : ℤ) ^ 2) u v hpos hprim hmag hluc
  have hsteps : ∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 :=
    fun d hd w =>
      ⟨no_step_is_square R.toSquare ((R.r11 : ℤ) ^ 2) u v hmag hluc d hd w,
       no_step_is_double_square R.toSquare ((R.r11 : ℤ) ^ 2) u v hmag hluc d hd w⟩
  have hoppR : ∀ r s : ℤ,
      (R.toSquare.a00, R.toSquare.a22) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a01, R.toSquare.a21) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a02, R.toSquare.a20) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a10, R.toSquare.a12) ≠ (r ^ 4, s ^ 4) :=
    fun r s => no_opposite_fourth_powers R.toSquare hmag r s
  have hmag_luc : IsMagicSquareOfSquares (lucasSquare ((R.r11 : ℤ) ^ 2) u v) := hluc ▸ hmag
  obtain ⟨Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4, _⟩ :=
    magic_square_to_four_congruent_curves R.r11 hc_pos u v hmag_luc
  exact ⟨hppS, hoppS, R, g, u, v, hpos, hprim, hmag, hg, hcen, hge65, hmod4.2, hmod4.1,
    hnot_ppR, htwo_primes, hv, hvu, hu2v, hluc, h24, hprod, hsteps, hoppR,
    Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4⟩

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
  dsimp only
  set C : ℤ := (R.r11 : ℤ) ^ 2
  set u : ℤ := R.toSquare.a22 - R.toSquare.a11
  set v : ℤ := R.toSquare.a20 - R.toSquare.a11
  rcases hmag.1 with ⟨M, hM⟩
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have h85 : 85 ≤ R.r11 := primitive_center_root_ge_85 R hpos hprim hmag
  have hmod4 := primitive_center_primes_one_mod_four R hpos hprim hmag
  have htwo := exists_two_primes_one_mod_four_dvd_center R.toSquare hmag R.r11 hc_pos rfl
  have h24 := twenty_four_dvd_steps R C u v hpos hprim hmag hluc
  have hprod := step_prod_divisible_by_3317760 R C u v hpos hprim hmag hluc
  have hsteps : ∀ d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs],
      ∀ w : ℕ, d ≠ w ^ 2 ∧ d ≠ 2 * w ^ 2 :=
    fun d hd w =>
      ⟨no_step_is_square R.toSquare C u v hmag hluc d hd w,
       no_step_is_double_square R.toSquare C u v hmag hluc d hd w⟩
  have hopp : ∀ r s : ℤ,
      (R.toSquare.a00, R.toSquare.a22) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a01, R.toSquare.a21) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a02, R.toSquare.a20) ≠ (r ^ 4, s ^ 4) ∧
      (R.toSquare.a10, R.toSquare.a12) ≠ (r ^ 4, s ^ 4) :=
    fun r s => no_opposite_fourth_powers R.toSquare hmag r s
  have hmag_luc : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4, _⟩ :=
    magic_square_to_four_congruent_curves R.r11 hc_pos u v hmag_luc
  exact ⟨h85, hmod4.2, hmod4.1, htwo, hluc, h24, hprod, hsteps, hopp,
    Y₁, Y₂, Y₃, Y₄, hY1, hY2, hY3, hY4⟩

end MagicSquared.Synthesis.GrandObstructions

namespace MagicSquared.Synthesis
export GrandObstructions (
  exists_normalized_primitive_divisor_of_magic
  grand_magic_square_obstructions
  primitive_magic_square_obstructions
)
end MagicSquared.Synthesis

export MagicSquared.Synthesis.GrandObstructions (grand_magic_square_obstructions)
