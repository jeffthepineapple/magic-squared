import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.NormalFormUniqueness
import MagicSquared.Descent.PythagoreanLegGapBounds
import MagicSquared.Elliptic.CongruentCurve
import MagicSquared.Elliptic.HomogeneousTwoCover
import MagicSquared.Elliptic.DuplicationFormula
import MagicSquared.Elliptic.SimultaneousSelmerConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Global Infinite Descent Invariants and the Abscissa-Splitting Obstruction Theorem (`P019`)

This module develops the general infinite-descent meta-theory for `3×3` magic squares of distinct
positive squares and isolates the exact algebraic-geometric obstruction preventing curve-wise
Bachet–Fermat `[2]`-halving from descending along the shared-abscissa locus:

1. **Global Infinite-Descent Meta-Theorems, Minimal Criminal Reduction & Projective Ray Rigidity**:
   - Every `IsMagicSquareOfSquares S` reduces via `gcd9` scaling and `D₄` symmetry to a canonical
     normalized primitive root grid `IsNormalizedPrimitiveMagicRoot R` (`R.r11 ^ 2 ≤ S.a11`).
   - **Minimal Criminal Principle (`exists_minimal_normalized_primitive_criminal`)**: if any magic
     square of squares exists, there exists a normalized primitive `R₀` globally minimizing both
     `R.r11` across all positive root magic squares and `S.a11` across all `IsMagicSquareOfSquares`.
   - **General Measure & Center Descent (`no_magic_square_of_center_descent`,
     `no_magic_square_of_measure_descent`, `no_magic_square_of_root_center_descent`)**: strict
     decrease of `S.a11`, of any `μ : RootSquare3x3 → ℕ` on normalized primitives, or of `R.r11`
     into *any* (even unnormalized/imprimitive) positive root magic square implies impossibility.
   - **Projective Lucas Ray Rigidity (`primitive_ray_minimal_center`)**: any primitive magic square
     already strictly minimizes `r11` along its projective ray `[C : u : v]`, so any hypothetical
     center-decreasing endomorphism must jump across projective Lucas rays.

2. **Complete Klein-Four `[2]`-Preimage Leg Dictionary, Vieta Invariants & Height Anti-Descent**:
   - In terms of Pythagorean legs `(p, q)` (`0 < p < q`, `p ^ 2 + q ^ 2 = c ^ 2`, `x = q - p`,
     `z = q + p`, `2 * p * q = d`), the four integral `[2]`-preimages of `(c ^ 2, c * x * z)` on
     `E_d(ℤ)` have exact factored abscissas `2 * q * (c + q)`, `2 * p * (c + p)`,
     `-2 * p * (c - p)`, `-2 * q * (c - q)`, step-independent total trace `4 * c ^ 2`, and universal
     strict total order `-2 * p * (c - p) < -2 * q * (c - q) < 0 < 2 * p * (c + p) < 2 * q * (c + q)`
     with `2 * c ^ 2 < 2 * q * (c + q) < 4 * c ^ 2` (height expansion rather than descent).

3. **The Abscissa-Splitting Obstruction Theorem Across `(E_u, E_v, E_{u+v}, E_{u-v})`**:
   - **Universal Cross-Curve Quartic Identity (`shared_double_abscissa_diff_identity`)**: if
     `(X, Y₁) ∈ E_{d₁}(ℚ)` and `(X, Y₂) ∈ E_{d₂}(ℚ)` (`Y₁, Y₂ ≠ 0`) share abscissa `X` and doubled
     abscissa `X_P`, then `(d₁ ^ 2 - d₂ ^ 2) * (2 * X ^ 2 + 4 * X_P * X + d₁ ^ 2 + d₂ ^ 2) = 0`.
   - **Complete `[4]`-Level Shared-Square-Abscissa Impossibility (`no_shared_pos_preimage_abscissa`,
     `no_shared_square_preimage_abscissa`)**: no two curves with `d₁ ^ 2 ≠ d₂ ^ 2` ever share a
     positive `[2]`-preimage abscissa (or *any* non-zero rational square `[2]`-preimage abscissa
     across all `4 ^ 4 = 256` Klein-four branch combinations).
   - **Abscissa-Splitting Theorem (`abscissa_splitting_obstruction`)**: for normalized `0 < v < u`
     (`u ≠ 2 * v`), the canonical `[2]`-preimage abscissas `X_k = (c + x_k) * (c + z_k)` satisfy
     `X_i - X_j = 2 * (q_i - q_j) * (c + q_i + q_j)`, obey strict anti-monotone ordering in `d_k`
     (`2 * c ^ 2 < X₃ < X₁ < X₂ < 4 * c ^ 2` and `2 * c ^ 2 < X₃ < X₁ < X₄ < 4 * c ^ 2`, with spread
     `4 * c < X₂ - X₃`), and all **eight** positive integral `[2]`-preimage abscissas
     `[X₁, X₂, X₃, X₄, X'₁, X'₂, X'₃, X'₄]` across the four curves are pairwise strictly distinct.
-/

namespace MagicSquared.Descent.GlobalDescentInvariants

open RootSquare3x3
open MagicSquared.Core.NormalFormUniqueness
open MagicSquared.Descent.PythagoreanLegGapBounds
open MagicSquared.Elliptic.CongruentCurve (OnCongruentCurveRat)
open MagicSquared.Elliptic.HomogeneousTwoCover (TwoCoverInt)
open MagicSquared.Elliptic.DuplicationFormula (X2)
open MagicSquared.Elliptic.SimultaneousSelmerConditions
  (halfPointX halfPointY halfPointInt_doubles)

/-! ### Section 1: Global Infinite-Descent Meta-Theorems & Projective Ray Rigidity -/

/-- Canonical normalized primitive root grid predicate: `R` has positive primitive roots, forms a
magic square of distinct positive squares, and lies in `D₄`-canonical Lucas form `0 < v < u`, `u ≠ 2 * v`. -/
def IsNormalizedPrimitiveMagicRoot (R : RootSquare3x3) : Prop :=
  R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare ∧
  ∃ C u v : ℤ, 0 < v ∧ v < u ∧ u ≠ 2 * v ∧ R.toSquare = lucasSquare C u v

private theorem nat_eq_of_int_sq_eq {a b : ℕ} (h : (a : ℤ) ^ 2 = (b : ℤ) ^ 2) : a = b := by
  have hN : a ^ 2 = b ^ 2 := by exact_mod_cast h
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hN (Nat.pow_lt_pow_left hlt two_ne_zero).ne
  · rfl
  · exact absurd hN (Nat.pow_lt_pow_left hgt two_ne_zero).ne'

/-- Every `IsMagicSquareOfSquares S` has strictly positive center `0 < S.a11`. -/
theorem magic_center_pos {S : Square3x3} (hS : IsMagicSquareOfSquares S) : 0 < S.a11 :=
  (hS.2.2 S.a11 (by simp [Square3x3.toList])).1

/-- `D₄` normalization of a primitive positive root magic square preserves `AllPos`, `IsPrimitive`,
`IsMagicSquareOfSquares`, and the exact center root `r11`. -/
theorem exists_d4_normalized_of_primitive_root (R : RootSquare3x3)
    (_hpos : R.AllPos) (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ∃ R' : RootSquare3x3, R'.r11 = R.r11 ∧ IsNormalizedPrimitiveMagicRoot R' := by
  obtain ⟨u, v, hv, hvu, hu2v, hmem, hmagL⟩ :=
    exists_mem_d4Orbit_normalized_lucas R.toSquare hmag
  obtain ⟨R', hpos', htoSq, _⟩ := exists_roots_of_magic (lucasSquare R.toSquare.a11 u v) hmagL
  have hr11 : R'.r11 = R.r11 := by
    apply nat_eq_of_int_sq_eq
    calc (R'.r11 : ℤ) ^ 2 = R'.toSquare.a11 := rfl
      _ = (lucasSquare R.toSquare.a11 u v).a11 := by rw [htoSq]
      _ = R.toSquare.a11 := rfl
      _ = (R.r11 : ℤ) ^ 2 := rfl
  have hperm : R'.toSquare.toList.Perm R.toSquare.toList := by
    rw [htoSq]
    exact MagicSquared.Core.NormalFormUniqueness.d4Orbit_toList_perm hmem
  have hprim' : R'.IsPrimitive := by
    intro p hp hall'
    obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := hall'
    have hall_sq' : ∀ x ∈ R'.toSquare.toList, ((p : ℤ) ^ 2) ∣ x := by
      intro x hx
      simp only [RootSquare3x3.toSquare, Square3x3.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d00) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d01) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d02) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d10) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d11) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d12) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d20) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d21) 2
      · exact pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr d22) 2
    have dvd_root : ∀ {r : ℕ}, (r : ℤ) ^ 2 ∈ R.toSquare.toList → p ∣ r := by
      intro r hrmem
      have hZ : ((p : ℤ) ^ 2) ∣ (r : ℤ) ^ 2 := hall_sq' _ (hperm.symm.subset hrmem)
      have hN : p ^ 2 ∣ r ^ 2 := by exact_mod_cast hZ
      exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hN
    exact hprim p hp
      ⟨dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList]),
       dvd_root (by simp [RootSquare3x3.toSquare, Square3x3.toList])⟩
  exact ⟨R', hr11, hpos', hprim', htoSq ▸ hmagL, R.toSquare.a11, u, v, hv, hvu, hu2v, htoSq⟩

/-- Every `IsMagicSquareOfSquares S` reduces via `gcd9` scaling and `D₄` normalization to some
`R : RootSquare3x3` satisfying `IsNormalizedPrimitiveMagicRoot R` with `S.a11 = g ^ 2 * R.toSquare.a11`
and `R.toSquare.a11 ≤ S.a11`. -/
theorem exists_normalized_primitive_of_magic (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    ∃ R : RootSquare3x3, ∃ g : ℕ,
      0 < g ∧ IsNormalizedPrimitiveMagicRoot R ∧
      (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 ∧ R.toSquare.a11 ≤ S.a11 := by
  obtain ⟨R₁, hpos₁, hprim₁, hmag₁, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  obtain ⟨R, hr11, hnorm⟩ := exists_d4_normalized_of_primitive_root R₁ hpos₁ hprim₁ hmag₁
  have ha11_eq : R.toSquare.a11 = R₁.toSquare.a11 := by
    dsimp [RootSquare3x3.toSquare]; rw [hr11]
  have hscale' : (g : ℤ) ^ 2 * R.toSquare.a11 = S.a11 := by rw [ha11_eq, hscale]
  have hle : R.toSquare.a11 ≤ S.a11 := by
    rw [← hscale']
    have hg1 : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
      nlinarith
    have ha_pos : 0 < R.toSquare.a11 := magic_center_pos hnorm.2.2.1
    nlinarith
  exact ⟨R, g, hg, hnorm, hscale', hle⟩

/-- **Relativized Center-Descent Meta-Theorem**: If every `IsMagicSquareOfSquares S` satisfying `P S`
admits `S'` with `IsMagicSquareOfSquares S'`, `P S'`, and `S'.a11 < S.a11`, then no magic square of
squares satisfies `P`. -/
theorem no_magic_square_with_prop_of_center_descent (P : Square3x3 → Prop)
    (hdesc : ∀ S : Square3x3, IsMagicSquareOfSquares S → P S →
      ∃ S' : Square3x3, IsMagicSquareOfSquares S' ∧ P S' ∧ S'.a11 < S.a11) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → ¬ P S := by
  have key : ∀ n : ℕ, ∀ S : Square3x3, S.a11.toNat = n → IsMagicSquareOfSquares S → ¬ P S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hn hS hP
      obtain ⟨S', hS', hP', hlt⟩ := hdesc S hS hP
      have hpos : 0 < S.a11 := magic_center_pos hS
      have hpos' : 0 < S'.a11 := magic_center_pos hS'
      have hltN : S'.a11.toNat < n := by omega
      exact ih S'.a11.toNat hltN S' rfl hS' hP'
  exact fun S hS => key S.a11.toNat S rfl hS

/-- **Global Center-Descent Meta-Theorem**: If every `IsMagicSquareOfSquares S` admits another
`IsMagicSquareOfSquares S'` with `S'.a11 < S.a11`, then `¬ ∃ S, IsMagicSquareOfSquares S`. -/
theorem no_magic_square_of_center_descent
    (hdesc : ∀ S : Square3x3, IsMagicSquareOfSquares S →
      ∃ S' : Square3x3, IsMagicSquareOfSquares S' ∧ S'.a11 < S.a11) :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S := by
  rintro ⟨S, hS⟩
  exact no_magic_square_with_prop_of_center_descent (fun _ => True)
    (fun T hT _ => by obtain ⟨T', hT', hlt⟩ := hdesc T hT; exact ⟨T', hT', trivial, hlt⟩)
    S hS trivial

/-- **General Arithmetic-Measure Infinite-Descent Meta-Theorem**: For *any* measure
`μ : RootSquare3x3 → ℕ` (such as `R.r11`, perimeter product, step product, or `Ω(R.r11)`), if every
`IsNormalizedPrimitiveMagicRoot R` admits `R'` with `IsNormalizedPrimitiveMagicRoot R'` and
`μ R' < μ R`, then `¬ ∃ S, IsMagicSquareOfSquares S`. -/
theorem no_magic_square_of_measure_descent (μ : RootSquare3x3 → ℕ)
    (hdesc : ∀ R : RootSquare3x3, IsNormalizedPrimitiveMagicRoot R →
      ∃ R' : RootSquare3x3, IsNormalizedPrimitiveMagicRoot R' ∧ μ R' < μ R) :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S := by
  have key : ∀ n : ℕ, ∀ R : RootSquare3x3, μ R = n → ¬ IsNormalizedPrimitiveMagicRoot R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hn hR
      obtain ⟨R', hR', hlt⟩ := hdesc R hR
      rw [hn] at hlt
      exact ih (μ R') hlt R' rfl hR'
  rintro ⟨S, hS⟩
  obtain ⟨R, _, _, hR, _, _⟩ := exists_normalized_primitive_of_magic S hS
  exact key (μ R) R rfl hR

/-- **Unnormalized Root-Center Descent Meta-Theorem**: To refute `∃ S, IsMagicSquareOfSquares S`, it
suffices to map every `IsNormalizedPrimitiveMagicRoot R` to *any* positive root magic square `R'`
(not required to be primitive or normalized!) with `R'.r11 < R.r11`. -/
theorem no_magic_square_of_root_center_descent
    (hdesc : ∀ R : RootSquare3x3, IsNormalizedPrimitiveMagicRoot R →
      ∃ R' : RootSquare3x3, R'.AllPos ∧ IsMagicSquareOfSquares R'.toSquare ∧ R'.r11 < R.r11) :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S := by
  refine no_magic_square_of_measure_descent RootSquare3x3.r11 fun R hR => ?_
  obtain ⟨R', hpos', hmag', hlt⟩ := hdesc R hR
  obtain ⟨R'', g, _, hnorm'', hscale, _⟩ := exists_normalized_primitive_of_magic R'.toSquare hmag'
  dsimp only [RootSquare3x3.toSquare] at hscale
  have hN : g ^ 2 * R''.r11 ^ 2 = R'.r11 ^ 2 := by exact_mod_cast hscale
  have hdvd : R''.r11 ∣ R'.r11 := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨g ^ 2, by linarith⟩
  have hle : R''.r11 ≤ R'.r11 := Nat.le_of_dvd hpos'.2.2.2.2.1 hdvd
  exact ⟨R'', hnorm'', lt_of_le_of_lt hle hlt⟩

/-- **Minimal Criminal Principle**: If `∃ S, IsMagicSquareOfSquares S`, there exists a normalized
primitive root magic square `R₀` that globally minimizes both `R.r11` over all positive root magic
squares and `S.a11` over all `IsMagicSquareOfSquares S`. -/
theorem exists_minimal_normalized_primitive_criminal
    (hex : ∃ S : Square3x3, IsMagicSquareOfSquares S) :
    ∃ R₀ : RootSquare3x3, IsNormalizedPrimitiveMagicRoot R₀ ∧
      (∀ R : RootSquare3x3, R.AllPos → IsMagicSquareOfSquares R.toSquare → R₀.r11 ≤ R.r11) ∧
      (∀ S : Square3x3, IsMagicSquareOfSquares S → R₀.toSquare.a11 ≤ S.a11) := by
  by_contra hno
  push_neg at hno
  refine no_magic_square_of_measure_descent RootSquare3x3.r11 (fun R hR => ?_) hex
  by_cases hA : ∀ R_1 : RootSquare3x3, R_1.AllPos → IsMagicSquareOfSquares R_1.toSquare → R.r11 ≤ R_1.r11
  · obtain ⟨S', hS', hltS⟩ := hno R hR hA
    obtain ⟨R'', _, _, hnorm'', _, hleS⟩ := exists_normalized_primitive_of_magic S' hS'
    have hlt_sq : (R''.r11 : ℤ) ^ 2 < (R.r11 : ℤ) ^ 2 := lt_of_le_of_lt hleS hltS
    have hlt_r : R''.r11 < R.r11 := by
      by_contra hge
      have hZ : (R.r11 : ℤ) ≤ (R''.r11 : ℤ) := by exact_mod_cast Nat.le_of_not_lt hge
      nlinarith [show (0 : ℤ) ≤ R.r11 by positivity]
    exact ⟨R'', hnorm'', hlt_r⟩
  · push_neg at hA
    obtain ⟨R', hpos', hmag', hlt'⟩ := hA
    obtain ⟨R'', g, _, hnorm'', hscale, _⟩ := exists_normalized_primitive_of_magic R'.toSquare hmag'
    dsimp only [RootSquare3x3.toSquare] at hscale
    have hN : g ^ 2 * R''.r11 ^ 2 = R'.r11 ^ 2 := by exact_mod_cast hscale
    have hdvd : R''.r11 ∣ R'.r11 := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨g ^ 2, by linarith⟩
    have hle : R''.r11 ≤ R'.r11 := Nat.le_of_dvd hpos'.2.2.2.2.1 hdvd
    exact ⟨R'', hnorm'', lt_of_le_of_lt hle hlt'⟩

/-- **Projective Lucas Ray Rigidity (`primitive_ray_minimal_center`)**: Every primitive positive
root magic square `R` (`R.toSquare = lucasSquare C u v`, `u ≠ 0`) already minimizes `r11` across
all positive root magic squares `R'` lying on the same projective Lucas ray `[C : u : v]`
(`C' * u = C * u'` and `v' * u = v * u'`): `R.r11 ∣ R'.r11` and `R.r11 ≤ R'.r11`. Consequently,
strict center descent is impossible along any fixed projective Lucas ray! -/
theorem primitive_ray_minimal_center {R R' : RootSquare3x3} {C u v C' u' v' : ℤ}
    (_hpos : R.AllPos) (hprim : R.IsPrimitive) (hluc : R.toSquare = lucasSquare C u v) (hu : u ≠ 0)
    (hpos' : R'.AllPos) (hluc' : R'.toSquare = lucasSquare C' u' v')
    (hCu : C' * u = C * u') (hvu : v' * u = v * u') :
    R.r11 ∣ R'.r11 ∧ R.r11 ≤ R'.r11 := by
  have prop_entry : ∀ {r r' : ℕ} {e e' : ℤ},
      (r : ℤ) ^ 2 = e → (r' : ℤ) ^ 2 = e' → e' * u = e * u' →
      u.natAbs * r' ^ 2 = u'.natAbs * r ^ 2 := by
    intro r r' e e' hr hr' heq
    have hZ : u * (r' : ℤ) ^ 2 = u' * (r : ℤ) ^ 2 := by rw [hr, hr']; linarith only [heq]
    have hAbs := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hAbs
  obtain ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩ :
      (R.r00 : ℤ) ^ 2 = C - u ∧ (R.r01 : ℤ) ^ 2 = C + u + v ∧ (R.r02 : ℤ) ^ 2 = C - v ∧
      (R.r10 : ℤ) ^ 2 = C + u - v ∧ (R.r11 : ℤ) ^ 2 = C ∧ (R.r12 : ℤ) ^ 2 = C - u + v ∧
      (R.r20 : ℤ) ^ 2 = C + v ∧ (R.r21 : ℤ) ^ 2 = C - u - v ∧ (R.r22 : ℤ) ^ 2 = C + u :=
    ⟨congrArg Square3x3.a00 hluc, congrArg Square3x3.a01 hluc, congrArg Square3x3.a02 hluc,
     congrArg Square3x3.a10 hluc, congrArg Square3x3.a11 hluc, congrArg Square3x3.a12 hluc,
     congrArg Square3x3.a20 hluc, congrArg Square3x3.a21 hluc, congrArg Square3x3.a22 hluc⟩
  obtain ⟨f00, f01, f02, f10, f11, f12, f20, f21, f22⟩ :
      (R'.r00 : ℤ) ^ 2 = C' - u' ∧ (R'.r01 : ℤ) ^ 2 = C' + u' + v' ∧ (R'.r02 : ℤ) ^ 2 = C' - v' ∧
      (R'.r10 : ℤ) ^ 2 = C' + u' - v' ∧ (R'.r11 : ℤ) ^ 2 = C' ∧ (R'.r12 : ℤ) ^ 2 = C' - u' + v' ∧
      (R'.r20 : ℤ) ^ 2 = C' + v' ∧ (R'.r21 : ℤ) ^ 2 = C' - u' - v' ∧ (R'.r22 : ℤ) ^ 2 = C' + u' :=
    ⟨congrArg Square3x3.a00 hluc', congrArg Square3x3.a01 hluc', congrArg Square3x3.a02 hluc',
     congrArg Square3x3.a10 hluc', congrArg Square3x3.a11 hluc', congrArg Square3x3.a12 hluc',
     congrArg Square3x3.a20 hluc', congrArg Square3x3.a21 hluc', congrArg Square3x3.a22 hluc'⟩
  set A := u.natAbs
  set B := u'.natAbs
  have hA_pos : 0 < A := Int.natAbs_pos.mpr hu
  set d := Nat.gcd A B
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B hA_pos
  set a := A / d
  set b := B / d
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
  have ha_mul : a * d = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have hb_mul : b * d = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have cancel_d : ∀ {r r' : ℕ}, A * r' ^ 2 = B * r ^ 2 → a * r' ^ 2 = b * r ^ 2 := by
    intro r r' hAB
    apply Nat.eq_of_mul_eq_mul_right hd_pos
    calc a * r' ^ 2 * d = (a * d) * r' ^ 2 := by ring
      _ = A * r' ^ 2 := by rw [ha_mul]
      _ = B * r ^ 2 := hAB
      _ = (b * d) * r ^ 2 := by rw [hb_mul]
      _ = b * r ^ 2 * d := by ring
  have m00 := cancel_d (prop_entry e00 f00 (by linear_combination hCu))
  have m01 := cancel_d (prop_entry e01 f01 (by linear_combination hCu + hvu))
  have m02 := cancel_d (prop_entry e02 f02 (by linear_combination hCu - hvu))
  have m10 := cancel_d (prop_entry e10 f10 (by linear_combination hCu - hvu))
  have m11 := cancel_d (prop_entry e11 f11 hCu)
  have m12 := cancel_d (prop_entry e12 f12 (by linear_combination hCu + hvu))
  have m20 := cancel_d (prop_entry e20 f20 (by linear_combination hCu + hvu))
  have m21 := cancel_d (prop_entry e21 f21 (by linear_combination hCu - hvu))
  have m22 := cancel_d (prop_entry e22 f22 (by linear_combination hCu))
  have ha_eq_one : a = 1 := by
    by_contra ha1
    have hp : Nat.Prime a.minFac := Nat.minFac_prime ha1
    have hpa : a.minFac ∣ a := Nat.minFac_dvd a
    have hnpb : ¬ (a.minFac ∣ b) := fun hpb =>
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have dvd_of_eq : ∀ {r r' : ℕ}, a * r' ^ 2 = b * r ^ 2 → a.minFac ∣ r := by
      intro r r' hm
      have hdvd_br : a.minFac ∣ b * r ^ 2 := hm ▸ dvd_mul_of_dvd_left hpa (r' ^ 2)
      exact hp.dvd_of_dvd_pow ((hp.coprime_iff_not_dvd.mpr hnpb).dvd_of_dvd_mul_left hdvd_br)
    exact hprim a.minFac hp ⟨dvd_of_eq m00, dvd_of_eq m01, dvd_of_eq m02, dvd_of_eq m10,
      dvd_of_eq m11, dvd_of_eq m12, dvd_of_eq m20, dvd_of_eq m21, dvd_of_eq m22⟩
  rw [ha_eq_one, one_mul] at m11
  have hdvd11 : R.r11 ∣ R'.r11 := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨b, by linarith⟩
  exact ⟨hdvd11, Nat.le_of_dvd hpos'.2.2.2.2.1 hdvd11⟩

/-! ### Section 2: Complete Klein-Four `[2]`-Preimage Leg Dictionary & Strict Total Order -/

/-- Exact Pythagorean-leg formulas for all four integral `[2]`-preimage abscissas of
`(c ^ 2, c * x * z)` (`x = q - p`, `z = q + p`, `p ^ 2 + q ^ 2 = c ^ 2`) on `E_d(ℤ)`:
`X_{q,+} = 2 * q * (c + q)`, `X_{p,+} = 2 * p * (c + p)`,
`X_{p,-} = -2 * p * (c - p)`, and `X_{q,-} = -2 * q * (c - q)`. -/
theorem halfPoint_kleinFour_leg_formulas {c p q : ℤ} (hpy : p ^ 2 + q ^ 2 = c ^ 2) :
    halfPointX c (q - p) (q + p) = 2 * q * (c + q) ∧
    halfPointX (-c) (q - p) (-(q + p)) = 2 * p * (c + p) ∧
    halfPointX (-c) (-(q - p)) (q + p) = -2 * p * (c - p) ∧
    halfPointX c (-(q - p)) (-(q + p)) = -2 * q * (c - q) := by
  unfold halfPointX
  exact ⟨by linear_combination -hpy, by linear_combination -hpy,
    by linear_combination -hpy, by linear_combination -hpy⟩

/-- Vieta sum, product, and **step-independent total trace `4 * c ^ 2`** across the four integral
`[2]`-preimage abscissas on `E_d(ℤ)` (`d = 2 * p * q`, `p ^ 2 + q ^ 2 = c ^ 2`). -/
theorem halfPoint_kleinFour_vieta_invariants {c p q d : ℤ}
    (hpy : p ^ 2 + q ^ 2 = c ^ 2) (hd : 2 * p * q = d) :
    let Xqp := halfPointX c (q - p) (q + p)
    let Xpp := halfPointX (-c) (q - p) (-(q + p))
    let Xpm := halfPointX (-c) (-(q - p)) (q + p)
    let Xqm := halfPointX c (-(q - p)) (-(q + p))
    Xqp + Xqm = 4 * q ^ 2 ∧
    Xpp + Xpm = 4 * p ^ 2 ∧
    Xqp * Xqm = -d ^ 2 ∧
    Xpp * Xpm = -d ^ 2 ∧
    Xqp + Xqm + Xpp + Xpm = 4 * c ^ 2 ∧
    Xqp - Xpp = 2 * (q - p) * (c + p + q) := by
  dsimp only
  obtain ⟨e1, e2, e3, e4⟩ := halfPoint_kleinFour_leg_formulas hpy
  rw [e1, e2, e3, e4]
  refine ⟨by ring, by ring, ?_, ?_, by linear_combination 4 * hpy, by ring⟩
  · calc (2 * q * (c + q)) * (-2 * q * (c - q))
        = -4 * q ^ 2 * (c ^ 2 - q ^ 2) := by ring
      _ = -4 * q ^ 2 * p ^ 2 := by rw [show c ^ 2 - q ^ 2 = p ^ 2 by linarith]
      _ = -(2 * p * q) ^ 2 := by ring
      _ = -d ^ 2 := by rw [hd]
  · calc (2 * p * (c + p)) * (-2 * p * (c - p))
        = -4 * p ^ 2 * (c ^ 2 - p ^ 2) := by ring
      _ = -4 * p ^ 2 * q ^ 2 := by rw [show c ^ 2 - p ^ 2 = q ^ 2 by linarith]
      _ = -(2 * p * q) ^ 2 := by ring
      _ = -d ^ 2 := by rw [hd]

/-- **Universal Strict Total Order & Height Anti-Descent of Klein-Four `[2]`-Preimages**:
For any ordered Pythagorean triple `0 < p < q`, `0 < c`, `p ^ 2 + q ^ 2 = c ^ 2`, the four integral
`[2]`-preimage abscissas obey `X_{p,-} < X_{q,-} < 0 < X_{p,+} < X_{q,+}` and
`2 * c ^ 2 < X_{q,+} < 4 * c ^ 2` (so canonical `[2]`-halving strictly *expands* the integer abscissa). -/
theorem halfPoint_kleinFour_strict_total_order {c p q : ℤ}
    (hp : 0 < p) (hpq : p < q) (hc : 0 < c) (hpy : p ^ 2 + q ^ 2 = c ^ 2) :
    let Xqp := halfPointX c (q - p) (q + p)
    let Xpp := halfPointX (-c) (q - p) (-(q + p))
    let Xpm := halfPointX (-c) (-(q - p)) (q + p)
    let Xqm := halfPointX c (-(q - p)) (-(q + p))
    Xpm < Xqm ∧ Xqm < 0 ∧ 0 < Xpp ∧ Xpp < Xqp ∧ 2 * c ^ 2 < Xqp ∧ Xqp < 4 * c ^ 2 := by
  dsimp only
  obtain ⟨e1, e2, e3, e4⟩ := halfPoint_kleinFour_leg_formulas hpy
  rw [e1, e2, e3, e4]
  have hq : 0 < q := lt_trans hp hpq
  have hqc : q < c := by
    by_contra hge; nlinarith [sq_pos_of_pos hp]
  have hpc : p < c := lt_trans hpq hqc
  have hpq_gt_c : c < p + q := by
    by_contra hle; nlinarith [mul_pos hp hq]
  have hc_lt_2q : c < 2 * q := by
    by_contra hle; nlinarith
  refine ⟨?_, ?_, by positivity, ?_, ?_, ?_⟩
  · have hdiff : (-2 * q * (c - q)) - (-2 * p * (c - p)) = 2 * (q - p) * (p + q - c) := by ring
    have hpos : 0 < 2 * (q - p) * (p + q - c) := mul_pos (by linarith) (by linarith)
    linarith
  · nlinarith
  · have hdiff : 2 * q * (c + q) - 2 * p * (c + p) = 2 * (q - p) * (c + p + q) := by ring
    have hpos : 0 < 2 * (q - p) * (c + p + q) := mul_pos (by linarith) (by linarith)
    linarith
  · have h2q2 : c ^ 2 < 2 * q ^ 2 := by nlinarith
    have hcq : c ^ 2 < 2 * c * q := by nlinarith
    linarith
  · nlinarith

/-! ### Section 3: The Abscissa-Splitting Obstruction Theorem Across `(E_u, E_v, E_{u+v}, E_{u-v})` -/

/-- **Cross-Curve Shared-Preimage Quartic Difference Identity**: Over `ℚ`, if `(X, Y₁) ∈ E_{d₁}(ℚ)`
(`Y₁ ≠ 0`) and `(X, Y₂) ∈ E_{d₂}(ℚ)` (`Y₂ ≠ 0`) share the same preimage abscissa `X` AND the same
doubled abscissa `X2 d₁ X Y₁ = X_P = X2 d₂ X Y₂`, then
`(d₁ ^ 2 - d₂ ^ 2) * (2 * X ^ 2 + 4 * X_P * X + d₁ ^ 2 + d₂ ^ 2) = 0`. -/
theorem shared_double_abscissa_diff_identity {d₁ d₂ X Y₁ Y₂ X_P : ℚ}
    (hc₁ : OnCongruentCurveRat d₁ X Y₁) (hY₁ : Y₁ ≠ 0)
    (hc₂ : OnCongruentCurveRat d₂ X Y₂) (hY₂ : Y₂ ≠ 0)
    (hdub₁ : X2 d₁ X Y₁ = X_P) (hdub₂ : X2 d₂ X Y₂ = X_P) :
    (d₁ ^ 2 - d₂ ^ 2) * (2 * X ^ 2 + 4 * X_P * X + d₁ ^ 2 + d₂ ^ 2) = 0 := by
  unfold OnCongruentCurveRat at hc₁ hc₂
  unfold X2 at hdub₁ hdub₂
  have h4Y₁ : 4 * Y₁ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hY₁)
  have h4Y₂ : 4 * Y₂ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hY₂)
  have eq₁ : (X ^ 2 + d₁ ^ 2) ^ 2 = X_P * (4 * (X ^ 3 - d₁ ^ 2 * X)) := by
    have := (div_eq_iff h4Y₁).mp hdub₁; rw [hc₁] at this; exact this
  have eq₂ : (X ^ 2 + d₂ ^ 2) ^ 2 = X_P * (4 * (X ^ 3 - d₂ ^ 2 * X)) := by
    have := (div_eq_iff h4Y₂).mp hdub₂; rw [hc₂] at this; exact this
  linear_combination eq₁ - eq₂

/-- **No Shared Positive `[2]`-Preimage Abscissa Theorem**: Whenever `d₁ ^ 2 ≠ d₂ ^ 2` and `0 ≤ X_P`,
no two rational non-2-torsion points `(X₁, Y₁) ∈ E_{d₁}(ℚ)` and `(X₂, Y₂) ∈ E_{d₂}(ℚ)` doubling to
abscissa `X_P` can share a positive abscissa `0 < X₁ = X₂`. -/
theorem no_shared_pos_preimage_abscissa {d₁ d₂ X Y₁ Y₂ X_P : ℚ}
    (hd_ne : d₁ ^ 2 ≠ d₂ ^ 2) (hXP : 0 ≤ X_P) (hX : 0 < X)
    (hc₁ : OnCongruentCurveRat d₁ X Y₁) (hY₁ : Y₁ ≠ 0)
    (hc₂ : OnCongruentCurveRat d₂ X Y₂) (hY₂ : Y₂ ≠ 0)
    (hdub₁ : X2 d₁ X Y₁ = X_P) (hdub₂ : X2 d₂ X Y₂ = X_P) : False := by
  have hid := shared_double_abscissa_diff_identity hc₁ hY₁ hc₂ hY₂ hdub₁ hdub₂
  have hpos_quad : 0 < 2 * X ^ 2 + 4 * X_P * X + d₁ ^ 2 + d₂ ^ 2 := by
    have : 0 ≤ X_P * X := mul_nonneg hXP hX.le
    have : 0 ≤ d₁ ^ 2 := sq_nonneg d₁
    have : 0 ≤ d₂ ^ 2 := sq_nonneg d₂
    nlinarith [sq_pos_of_pos hX]
  exact hd_ne (sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right hpos_quad.ne'))

/-- **Universal `[4]`-Level Shared-Square-Abscissa Obstruction**: Across *all* rational `[2]`-preimages
(positive or negative, covering all `4 ^ 4 = 256` Klein-four branch choices), no two curves `E_{d₁}`,
`E_{d₂}` (`d₁ ^ 2 ≠ d₂ ^ 2`) can have `[2]`-preimages of `c ^ 2` sharing a rational square abscissa `r ^ 2`! -/
theorem no_shared_square_preimage_abscissa {d₁ d₂ r Y₁ Y₂ c : ℚ}
    (hd_ne : d₁ ^ 2 ≠ d₂ ^ 2)
    (hc₁ : OnCongruentCurveRat d₁ (r ^ 2) Y₁) (hY₁ : Y₁ ≠ 0)
    (hc₂ : OnCongruentCurveRat d₂ (r ^ 2) Y₂) (hY₂ : Y₂ ≠ 0)
    (hdub₁ : X2 d₁ (r ^ 2) Y₁ = c ^ 2) (hdub₂ : X2 d₂ (r ^ 2) Y₂ = c ^ 2) : False := by
  have hr_ne : r ≠ 0 := by
    intro hr0; subst hr0
    unfold OnCongruentCurveRat at hc₁; norm_num at hc₁
    exact hY₁ hc₁
  exact no_shared_pos_preimage_abscissa hd_ne (sq_nonneg c) (sq_pos_of_ne_zero hr_ne)
    hc₁ hY₁ hc₂ hY₂ hdub₁ hdub₂

/-- Canonical positive `[2]`-preimage abscissas `X_k = (c + x_k) * (c + z_k)` across the 4 lines of `R`. -/
def canonHalfX1 (R : RootSquare3x3) : ℤ := halfPointX R.r11 R.r00 R.r22
def canonHalfX2 (R : RootSquare3x3) : ℤ := halfPointX R.r11 R.r02 R.r20
def canonHalfX3 (R : RootSquare3x3) : ℤ := halfPointX R.r11 R.r21 R.r01
def canonHalfX4 (R : RootSquare3x3) : ℤ := halfPointX R.r11 R.r12 R.r10

/-- Companion positive `[2]`-preimage abscissas `X'_k = (c - x_k) * (c + z_k)` across the 4 lines of `R`. -/
def compHalfX1 (R : RootSquare3x3) : ℤ := halfPointX (-(R.r11 : ℤ)) R.r00 (-(R.r22 : ℤ))
def compHalfX2 (R : RootSquare3x3) : ℤ := halfPointX (-(R.r11 : ℤ)) R.r02 (-(R.r20 : ℤ))
def compHalfX3 (R : RootSquare3x3) : ℤ := halfPointX (-(R.r11 : ℤ)) R.r21 (-(R.r01 : ℤ))
def compHalfX4 (R : RootSquare3x3) : ℤ := halfPointX (-(R.r11 : ℤ)) R.r12 (-(R.r10 : ℤ))

private theorem curve_prop_pos_halfPoints {d c x z X : ℤ} (hd : d ≠ 0) (htc : TwoCoverInt d c x z)
    (hXmem : X = halfPointX c x z ∨ X = halfPointX (-c) x (-z)) :
    ∃ Y : ℚ, OnCongruentCurveRat (d : ℚ) (X : ℚ) Y ∧ Y ≠ 0 ∧
      X2 (d : ℚ) (X : ℚ) Y = (c : ℚ) ^ 2 := by
  rcases hXmem with rfl | rfl
  · obtain ⟨⟨hcur, hYne⟩, hX2, _⟩ := halfPointInt_doubles c x z htc hd
    unfold MagicSquared.Elliptic.CongruentCurve.OnCongruentCurve at hcur
    refine ⟨Int.cast (halfPointY c x z), ?_, Int.cast_ne_zero.mpr hYne, hX2⟩
    unfold OnCongruentCurveRat
    exact_mod_cast hcur
  · have htc' : TwoCoverInt d (-c) x (-z) :=
      ⟨by rw [neg_sq]; exact htc.1, by rw [neg_sq, neg_sq]; exact htc.2⟩
    obtain ⟨⟨hcur, hYne⟩, hX2, _⟩ := halfPointInt_doubles (-c) x (-z) htc' hd
    unfold MagicSquared.Elliptic.CongruentCurve.OnCongruentCurve at hcur
    refine ⟨Int.cast (halfPointY (-c) x (-z)), ?_, Int.cast_ne_zero.mpr hYne, ?_⟩
    · unfold OnCongruentCurveRat
      exact_mod_cast hcur
    · rw [hX2]; push_cast; ring

private theorem cross_ne_pos_halfPoint {c d₁ x₁ z₁ d₂ x₂ z₂ X_a X_b : ℤ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdne : d₁ ≠ d₂)
    (htc₁ : TwoCoverInt d₁ c x₁ z₁) (htc₂ : TwoCoverInt d₂ c x₂ z₂)
    (hXa_pos : 0 < X_a)
    (hma : X_a = halfPointX c x₁ z₁ ∨ X_a = halfPointX (-c) x₁ (-z₁))
    (hmb : X_b = halfPointX c x₂ z₂ ∨ X_b = halfPointX (-c) x₂ (-z₂)) :
    X_a ≠ X_b := by
  intro heq; subst heq
  obtain ⟨Y₁, hc₁, hY₁, hdub₁⟩ := curve_prop_pos_halfPoints hd₁.ne' htc₁ hma
  obtain ⟨Y₂, hc₂, hY₂, hdub₂⟩ := curve_prop_pos_halfPoints hd₂.ne' htc₂ hmb
  have hd_sq_ne : (d₁ : ℚ) ^ 2 ≠ (d₂ : ℚ) ^ 2 := by
    intro hsq
    have hZ : d₁ ^ 2 = d₂ ^ 2 := by exact_mod_cast hsq
    exact hdne (by nlinarith)
  exact no_shared_pos_preimage_abscissa hd_sq_ne (sq_nonneg _) (Int.cast_pos.mpr hXa_pos)
    hc₁ hY₁ hc₂ hY₂ hdub₁ hdub₂

private theorem sq_sum_int_of_nat {p q c : ℕ} (h : p ^ 2 + q ^ 2 = c ^ 2) :
    (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast h

private theorem step_lt_nat_of_int {p₁ q₁ p₂ q₂ : ℕ}
    (h : 2 * (p₁ : ℤ) * (q₁ : ℤ) < 2 * (p₂ : ℤ) * (q₂ : ℤ)) :
    2 * p₁ * q₁ < 2 * p₂ * q₂ := by exact_mod_cast h

private theorem sub_cast_of_eq {p q r : ℕ} (hpq : p < q) (hd : q - p = r) :
    (r : ℤ) = (q : ℤ) - (p : ℤ) := by omega

private theorem add_cast_of_eq {p q r : ℕ} (ha : q + p = r) :
    (r : ℤ) = (q : ℤ) + (p : ℤ) := by omega

private theorem gap_ge_two_of_lt_lt {a b c : ℕ} (h1 : a < b) (h2 : b < c) :
    (2 : ℤ) ≤ (c : ℤ) - (a : ℤ) := by omega

private theorem abscissa_splitting_of_legs (R : RootSquare3x3) (C u v : ℤ)
    (p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ)
    (hpos : R.AllPos) (hluc : R.toSquare = lucasSquare C u v)
    (hv : 0 < v) (hvu : v < u) (hu2v : u ≠ 2 * v)
    (h1 : 0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2)
    (h2 : 0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2)
    (h3 : 0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2)
    (h4 : 0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2)
    (hs1 : 2 * (p₁ : ℤ) * (q₁ : ℤ) = u)
    (hs2 : 2 * (p₂ : ℤ) * (q₂ : ℤ) = v)
    (hs3 : 2 * (p₃ : ℤ) * (q₃ : ℤ) = u + v)
    (hs4 : 2 * (p₄ : ℤ) * (q₄ : ℤ) = u - v)
    (hr1 : q₁ - p₁ = R.r00 ∧ q₁ + p₁ = R.r22)
    (hr2 : q₂ - p₂ = R.r02 ∧ q₂ + p₂ = R.r20)
    (hr3 : q₃ - p₃ = R.r21 ∧ q₃ + p₃ = R.r01)
    (hr4 : q₄ - p₄ = R.r12 ∧ q₄ + p₄ = R.r10) :
    (canonHalfX1 R = 2 * (q₁ : ℤ) * ((R.r11 : ℤ) + q₁) ∧
     canonHalfX2 R = 2 * (q₂ : ℤ) * ((R.r11 : ℤ) + q₂) ∧
     canonHalfX3 R = 2 * (q₃ : ℤ) * ((R.r11 : ℤ) + q₃) ∧
     canonHalfX4 R = 2 * (q₄ : ℤ) * ((R.r11 : ℤ) + q₄) ∧
     compHalfX1 R = 2 * (p₁ : ℤ) * ((R.r11 : ℤ) + p₁) ∧
     compHalfX2 R = 2 * (p₂ : ℤ) * ((R.r11 : ℤ) + p₂) ∧
     compHalfX3 R = 2 * (p₃ : ℤ) * ((R.r11 : ℤ) + p₃) ∧
     compHalfX4 R = 2 * (p₄ : ℤ) * ((R.r11 : ℤ) + p₄)) ∧
    (canonHalfX1 R - canonHalfX2 R = 2 * ((q₁ : ℤ) - q₂) * ((R.r11 : ℤ) + q₁ + q₂) ∧
     canonHalfX1 R - canonHalfX3 R = 2 * ((q₁ : ℤ) - q₃) * ((R.r11 : ℤ) + q₁ + q₃) ∧
     canonHalfX2 R - canonHalfX3 R = 2 * ((q₂ : ℤ) - q₃) * ((R.r11 : ℤ) + q₂ + q₃) ∧
     canonHalfX4 R - canonHalfX1 R = 2 * ((q₄ : ℤ) - q₁) * ((R.r11 : ℤ) + q₄ + q₁)) ∧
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
  rcases h1 with ⟨hp1N, hpq1N, hpy1N⟩
  rcases h2 with ⟨hp2N, hpq2N, hpy2N⟩
  rcases h3 with ⟨hp3N, hpq3N, hpy3N⟩
  rcases h4 with ⟨hp4N, hpq4N, hpy4N⟩
  rcases hr1 with ⟨hd1, ha1⟩; rcases hr2 with ⟨hd2, ha2⟩
  rcases hr3 with ⟨hd3, ha3⟩; rcases hr4 with ⟨hd4, ha4⟩
  have hc_pos : (0 : ℤ) < (R.r11 : ℤ) := Int.natCast_pos.mpr hpos.2.2.2.2.1
  have hu : 0 < u := lt_trans hv hvu
  have hpy1 : (p₁ : ℤ) ^ 2 + (q₁ : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 := sq_sum_int_of_nat hpy1N
  have hpy2 : (p₂ : ℤ) ^ 2 + (q₂ : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 := sq_sum_int_of_nat hpy2N
  have hpy3 : (p₃ : ℤ) ^ 2 + (q₃ : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 := sq_sum_int_of_nat hpy3N
  have hpy4 : (p₄ : ℤ) ^ 2 + (q₄ : ℤ) ^ 2 = (R.r11 : ℤ) ^ 2 := sq_sum_int_of_nat hpy4N
  have r00Z : (R.r00 : ℤ) = (q₁ : ℤ) - (p₁ : ℤ) := sub_cast_of_eq hpq1N hd1
  have r22Z : (R.r22 : ℤ) = (q₁ : ℤ) + (p₁ : ℤ) := add_cast_of_eq ha1
  have r02Z : (R.r02 : ℤ) = (q₂ : ℤ) - (p₂ : ℤ) := sub_cast_of_eq hpq2N hd2
  have r20Z : (R.r20 : ℤ) = (q₂ : ℤ) + (p₂ : ℤ) := add_cast_of_eq ha2
  have r21Z : (R.r21 : ℤ) = (q₃ : ℤ) - (p₃ : ℤ) := sub_cast_of_eq hpq3N hd3
  have r01Z : (R.r01 : ℤ) = (q₃ : ℤ) + (p₃ : ℤ) := add_cast_of_eq ha3
  have r12Z : (R.r12 : ℤ) = (q₄ : ℤ) - (p₄ : ℤ) := sub_cast_of_eq hpq4N hd4
  have r10Z : (R.r10 : ℤ) = (q₄ : ℤ) + (p₄ : ℤ) := add_cast_of_eq ha4
  have f1 : canonHalfX1 R = 2 * (q₁ : ℤ) * ((R.r11 : ℤ) + q₁) ∧
      compHalfX1 R = 2 * (p₁ : ℤ) * ((R.r11 : ℤ) + p₁) := by
    unfold canonHalfX1 compHalfX1; rw [r00Z, r22Z]
    exact ⟨(halfPoint_kleinFour_leg_formulas hpy1).1, (halfPoint_kleinFour_leg_formulas hpy1).2.1⟩
  have f2 : canonHalfX2 R = 2 * (q₂ : ℤ) * ((R.r11 : ℤ) + q₂) ∧
      compHalfX2 R = 2 * (p₂ : ℤ) * ((R.r11 : ℤ) + p₂) := by
    unfold canonHalfX2 compHalfX2; rw [r02Z, r20Z]
    exact ⟨(halfPoint_kleinFour_leg_formulas hpy2).1, (halfPoint_kleinFour_leg_formulas hpy2).2.1⟩
  have f3 : canonHalfX3 R = 2 * (q₃ : ℤ) * ((R.r11 : ℤ) + q₃) ∧
      compHalfX3 R = 2 * (p₃ : ℤ) * ((R.r11 : ℤ) + p₃) := by
    unfold canonHalfX3 compHalfX3; rw [r21Z, r01Z]
    exact ⟨(halfPoint_kleinFour_leg_formulas hpy3).1, (halfPoint_kleinFour_leg_formulas hpy3).2.1⟩
  have f4 : canonHalfX4 R = 2 * (q₄ : ℤ) * ((R.r11 : ℤ) + q₄) ∧
      compHalfX4 R = 2 * (p₄ : ℤ) * ((R.r11 : ℤ) + p₄) := by
    unfold canonHalfX4 compHalfX4; rw [r12Z, r10Z]
    exact ⟨(halfPoint_kleinFour_leg_formulas hpy4).1, (halfPoint_kleinFour_leg_formulas hpy4).2.1⟩
  have s21 : 2 * p₂ * q₂ < 2 * p₁ * q₁ := step_lt_nat_of_int (by linarith only [hs1, hs2, hvu])
  have s13 : 2 * p₁ * q₁ < 2 * p₃ * q₃ := step_lt_nat_of_int (by linarith only [hs1, hs3, hv])
  have s41 : 2 * p₄ * q₄ < 2 * p₁ * q₁ := step_lt_nat_of_int (by linarith only [hs1, hs4, hv])
  obtain ⟨_, _, hp21, hq12⟩ := pythagorean_step_lt_monotone hp2N hpq2N hp1N hpq1N hpy2N hpy1N s21
  obtain ⟨_, _, hp13, hq31⟩ := pythagorean_step_lt_monotone hp1N hpq1N hp3N hpq3N hpy1N hpy3N s13
  obtain ⟨_, _, hp41, hq14⟩ := pythagorean_step_lt_monotone hp4N hpq4N hp1N hpq1N hpy4N hpy1N s41
  obtain ⟨_, _, ht1_pp, ht1_lt, ht1_gt2, ht1_lt4⟩ := halfPoint_kleinFour_strict_total_order
    (Int.natCast_pos.mpr hp1N) (Nat.cast_lt.mpr hpq1N) hc_pos hpy1
  obtain ⟨_, _, ht2_pp, ht2_lt, ht2_gt2, ht2_lt4⟩ := halfPoint_kleinFour_strict_total_order
    (Int.natCast_pos.mpr hp2N) (Nat.cast_lt.mpr hpq2N) hc_pos hpy2
  obtain ⟨_, _, ht3_pp, ht3_lt, ht3_gt2, ht3_lt4⟩ := halfPoint_kleinFour_strict_total_order
    (Int.natCast_pos.mpr hp3N) (Nat.cast_lt.mpr hpq3N) hc_pos hpy3
  obtain ⟨_, _, ht4_pp, ht4_lt, ht4_gt2, ht4_lt4⟩ := halfPoint_kleinFour_strict_total_order
    (Int.natCast_pos.mpr hp4N) (Nat.cast_lt.mpr hpq4N) hc_pos hpy4
  have mono_quad : ∀ {a b : ℕ}, a < b →
      2 * (a : ℤ) * ((R.r11 : ℤ) + a) < 2 * (b : ℤ) * ((R.r11 : ℤ) + b) := by
    intro a b hab
    have habZ : (a : ℤ) < (b : ℤ) := Nat.cast_lt.mpr hab
    have hd : 2 * (b : ℤ) * ((R.r11 : ℤ) + b) - 2 * (a : ℤ) * ((R.r11 : ℤ) + a) =
        2 * ((b : ℤ) - a) * ((R.r11 : ℤ) + a + b) := by ring
    have hpos_d : 0 < 2 * ((b : ℤ) - a) * ((R.r11 : ℤ) + a + b) :=
      mul_pos (by linarith only [habZ]) (by positivity)
    linarith only [hd, hpos_d]
  have hX31 : canonHalfX3 R < canonHalfX1 R := by rw [f3.1, f1.1]; exact mono_quad hq31
  have hX12 : canonHalfX1 R < canonHalfX2 R := by rw [f1.1, f2.1]; exact mono_quad hq12
  have hX14 : canonHalfX1 R < canonHalfX4 R := by rw [f1.1, f4.1]; exact mono_quad hq14
  have hXp21 : compHalfX2 R < compHalfX1 R := by rw [f2.2, f1.2]; exact mono_quad hp21
  have hXp13 : compHalfX1 R < compHalfX3 R := by rw [f1.2, f3.2]; exact mono_quad hp13
  have hXp41 : compHalfX4 R < compHalfX1 R := by rw [f4.2, f1.2]; exact mono_quad hp41
  have hspread : 4 * (R.r11 : ℤ) < canonHalfX2 R - canonHalfX3 R := by
    rw [f2.1, f3.1]
    have hq_gapZ : (2 : ℤ) ≤ (q₂ : ℤ) - (q₃ : ℤ) := gap_ge_two_of_lt_lt hq31 hq12
    have hq_posZ : (0 : ℤ) < (q₂ : ℤ) + (q₃ : ℤ) := by
      have : 0 < q₃ := lt_trans hp3N hpq3N; positivity
    have hfac : 2 * (q₂ : ℤ) * ((R.r11 : ℤ) + q₂) - 2 * (q₃ : ℤ) * ((R.r11 : ℤ) + q₃) =
        2 * ((q₂ : ℤ) - q₃) * ((R.r11 : ℤ) + q₂ + q₃) := by ring
    rw [hfac]; nlinarith only [hq_gapZ, hq_posZ, hc_pos]
  have h24_gt : 2 * v < u → canonHalfX4 R < canonHalfX2 R := by
    intro h2vu
    have s24 : 2 * p₂ * q₂ < 2 * p₄ * q₄ := step_lt_nat_of_int (by linarith only [hs2, hs4, h2vu])
    obtain ⟨_, _, _, hq42⟩ := pythagorean_step_lt_monotone hp2N hpq2N hp4N hpq4N hpy2N hpy4N s24
    rw [f4.1, f2.1]; exact mono_quad hq42
  have h24_lt : u < 2 * v → canonHalfX2 R < canonHalfX4 R := by
    intro hu2v_lt
    have s42 : 2 * p₄ * q₄ < 2 * p₂ * q₂ := step_lt_nat_of_int (by linarith only [hs2, hs4, hu2v_lt])
    obtain ⟨_, _, _, hq24⟩ := pythagorean_step_lt_monotone hp4N hpq4N hp2N hpq2N hpy4N hpy2N s42
    rw [f2.1, f4.1]; exact mono_quad hq24
  have e00 : (R.r00 : ℤ) ^ 2 = C - u := congrArg Square3x3.a00 hluc
  have e01 : (R.r01 : ℤ) ^ 2 = C + u + v := congrArg Square3x3.a01 hluc
  have e02 : (R.r02 : ℤ) ^ 2 = C - v := congrArg Square3x3.a02 hluc
  have e10 : (R.r10 : ℤ) ^ 2 = C + u - v := congrArg Square3x3.a10 hluc
  have e11 : (R.r11 : ℤ) ^ 2 = C := congrArg Square3x3.a11 hluc
  have e12 : (R.r12 : ℤ) ^ 2 = C - u + v := congrArg Square3x3.a12 hluc
  have e20 : (R.r20 : ℤ) ^ 2 = C + v := congrArg Square3x3.a20 hluc
  have e21 : (R.r21 : ℤ) ^ 2 = C - u - v := congrArg Square3x3.a21 hluc
  have e22 : (R.r22 : ℤ) ^ 2 = C + u := congrArg Square3x3.a22 hluc
  have tc1 : TwoCoverInt u (R.r11 : ℤ) (R.r00 : ℤ) (R.r22 : ℤ) :=
    ⟨by linarith only [e11, e00], by linarith only [e11, e22]⟩
  have tc2 : TwoCoverInt v (R.r11 : ℤ) (R.r02 : ℤ) (R.r20 : ℤ) :=
    ⟨by linarith only [e11, e02], by linarith only [e11, e20]⟩
  have tc3 : TwoCoverInt (u + v) (R.r11 : ℤ) (R.r21 : ℤ) (R.r01 : ℤ) :=
    ⟨by linarith only [e11, e21], by linarith only [e11, e01]⟩
  have tc4 : TwoCoverInt (u - v) (R.r11 : ℤ) (R.r12 : ℤ) (R.r10 : ℤ) :=
    ⟨by linarith only [e11, e12], by linarith only [e11, e10]⟩
  have pX3_gt2 : 2 * (R.r11 : ℤ) ^ 2 < canonHalfX3 R := by unfold canonHalfX3; rw [r21Z, r01Z]; exact ht3_gt2
  have pX1_gt2 : 2 * (R.r11 : ℤ) ^ 2 < canonHalfX1 R := by unfold canonHalfX1; rw [r00Z, r22Z]; exact ht1_gt2
  have pX1_pos : 0 < canonHalfX1 R := by nlinarith only [pX1_gt2, sq_pos_of_pos hc_pos]
  have pX2_pos : 0 < canonHalfX2 R := lt_trans pX1_pos hX12
  have pX3_pos : 0 < canonHalfX3 R := by nlinarith only [pX3_gt2, sq_pos_of_pos hc_pos]
  have pX4_pos : 0 < canonHalfX4 R := lt_trans pX1_pos hX14
  have pXp2_pos : 0 < compHalfX2 R := by unfold compHalfX2; rw [r02Z, r20Z]; exact ht2_pp
  have pXp1_pos : 0 < compHalfX1 R := lt_trans pXp2_pos hXp21
  have pXp3_pos : 0 < compHalfX3 R := lt_trans pXp1_pos hXp13
  have pXp4_pos : 0 < compHalfX4 R := by unfold compHalfX4; rw [r12Z, r10Z]; exact ht4_pp
  have self1_ne : canonHalfX1 R ≠ compHalfX1 R :=
    (show compHalfX1 R < canonHalfX1 R by unfold compHalfX1 canonHalfX1; rw [r00Z, r22Z]; exact ht1_lt).ne'
  have self2_ne : canonHalfX2 R ≠ compHalfX2 R :=
    (show compHalfX2 R < canonHalfX2 R by unfold compHalfX2 canonHalfX2; rw [r02Z, r20Z]; exact ht2_lt).ne'
  have self3_ne : canonHalfX3 R ≠ compHalfX3 R :=
    (show compHalfX3 R < canonHalfX3 R by unfold compHalfX3 canonHalfX3; rw [r21Z, r01Z]; exact ht3_lt).ne'
  have self4_ne : canonHalfX4 R ≠ compHalfX4 R :=
    (show compHalfX4 R < canonHalfX4 R by unfold compHalfX4 canonHalfX4; rw [r12Z, r10Z]; exact ht4_lt).ne'
  have m1c : canonHalfX1 R = halfPointX (R.r11 : ℤ) R.r00 R.r22 ∨
      canonHalfX1 R = halfPointX (-(R.r11 : ℤ)) R.r00 (-R.r22) := Or.inl rfl
  have m1p : compHalfX1 R = halfPointX (R.r11 : ℤ) R.r00 R.r22 ∨
      compHalfX1 R = halfPointX (-(R.r11 : ℤ)) R.r00 (-R.r22) := Or.inr rfl
  have m2c : canonHalfX2 R = halfPointX (R.r11 : ℤ) R.r02 R.r20 ∨
      canonHalfX2 R = halfPointX (-(R.r11 : ℤ)) R.r02 (-R.r20) := Or.inl rfl
  have m2p : compHalfX2 R = halfPointX (R.r11 : ℤ) R.r02 R.r20 ∨
      compHalfX2 R = halfPointX (-(R.r11 : ℤ)) R.r02 (-R.r20) := Or.inr rfl
  have m3c : canonHalfX3 R = halfPointX (R.r11 : ℤ) R.r21 R.r01 ∨
      canonHalfX3 R = halfPointX (-(R.r11 : ℤ)) R.r21 (-R.r01) := Or.inl rfl
  have m3p : compHalfX3 R = halfPointX (R.r11 : ℤ) R.r21 R.r01 ∨
      compHalfX3 R = halfPointX (-(R.r11 : ℤ)) R.r21 (-R.r01) := Or.inr rfl
  have m4c : canonHalfX4 R = halfPointX (R.r11 : ℤ) R.r12 R.r10 ∨
      canonHalfX4 R = halfPointX (-(R.r11 : ℤ)) R.r12 (-R.r10) := Or.inl rfl
  have m4p : compHalfX4 R = halfPointX (R.r11 : ℤ) R.r12 R.r10 ∨
      compHalfX4 R = halfPointX (-(R.r11 : ℤ)) R.r12 (-R.r10) := Or.inr rfl
  have d12 : u ≠ v := hvu.ne'
  have d13 : u ≠ u + v := fun h => hv.ne' (by linarith only [h])
  have d14 : u ≠ u - v := fun h => hv.ne' (by linarith only [h])
  have d23 : v ≠ u + v := fun h => hu.ne' (by linarith only [h])
  have d24 : v ≠ u - v := fun h => hu2v (by linarith only [h])
  have d34 : u + v ≠ u - v := fun h => hv.ne' (by linarith only [h])
  have huv_pos : 0 < u + v := add_pos hu hv
  have hsub_pos : 0 < u - v := sub_pos.mpr hvu
  have hnodup : [canonHalfX1 R, canonHalfX2 R, canonHalfX3 R, canonHalfX4 R,
      compHalfX1 R, compHalfX2 R, compHalfX3 R, compHalfX4 R].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (h | h | h | h | h | h | h)
      · exact cross_ne_pos_halfPoint hu hv d12 tc1 tc2 pX1_pos m1c m2c h
      · exact cross_ne_pos_halfPoint hu huv_pos d13 tc1 tc3 pX1_pos m1c m3c h
      · exact cross_ne_pos_halfPoint hu hsub_pos d14 tc1 tc4 pX1_pos m1c m4c h
      · exact self1_ne h
      · exact cross_ne_pos_halfPoint hu hv d12 tc1 tc2 pX1_pos m1c m2p h
      · exact cross_ne_pos_halfPoint hu huv_pos d13 tc1 tc3 pX1_pos m1c m3p h
      · exact cross_ne_pos_halfPoint hu hsub_pos d14 tc1 tc4 pX1_pos m1c m4p h
    · rintro (h | h | h | h | h | h)
      · exact cross_ne_pos_halfPoint hv huv_pos d23 tc2 tc3 pX2_pos m2c m3c h
      · exact cross_ne_pos_halfPoint hv hsub_pos d24 tc2 tc4 pX2_pos m2c m4c h
      · exact cross_ne_pos_halfPoint hv hu d12.symm tc2 tc1 pX2_pos m2c m1p h
      · exact self2_ne h
      · exact cross_ne_pos_halfPoint hv huv_pos d23 tc2 tc3 pX2_pos m2c m3p h
      · exact cross_ne_pos_halfPoint hv hsub_pos d24 tc2 tc4 pX2_pos m2c m4p h
    · rintro (h | h | h | h | h)
      · exact cross_ne_pos_halfPoint huv_pos hsub_pos d34 tc3 tc4 pX3_pos m3c m4c h
      · exact cross_ne_pos_halfPoint huv_pos hu d13.symm tc3 tc1 pX3_pos m3c m1p h
      · exact cross_ne_pos_halfPoint huv_pos hv d23.symm tc3 tc2 pX3_pos m3c m2p h
      · exact self3_ne h
      · exact cross_ne_pos_halfPoint huv_pos hsub_pos d34 tc3 tc4 pX3_pos m3c m4p h
    · rintro (h | h | h | h)
      · exact cross_ne_pos_halfPoint hsub_pos hu d14.symm tc4 tc1 pX4_pos m4c m1p h
      · exact cross_ne_pos_halfPoint hsub_pos hv d24.symm tc4 tc2 pX4_pos m4c m2p h
      · exact cross_ne_pos_halfPoint hsub_pos huv_pos d34.symm tc4 tc3 pX4_pos m4c m3p h
      · exact self4_ne h
    · rintro (h | h | h)
      · exact cross_ne_pos_halfPoint hu hv d12 tc1 tc2 pXp1_pos m1p m2p h
      · exact cross_ne_pos_halfPoint hu huv_pos d13 tc1 tc3 pXp1_pos m1p m3p h
      · exact cross_ne_pos_halfPoint hu hsub_pos d14 tc1 tc4 pXp1_pos m1p m4p h
    · rintro (h | h)
      · exact cross_ne_pos_halfPoint hv huv_pos d23 tc2 tc3 pXp2_pos m2p m3p h
      · exact cross_ne_pos_halfPoint hv hsub_pos d24 tc2 tc4 pXp2_pos m2p m4p h
    · exact ⟨cross_ne_pos_halfPoint huv_pos hsub_pos d34 tc3 tc4 pXp3_pos m3p m4p, not_false⟩
  refine ⟨⟨f1.1, f2.1, f3.1, f4.1, f1.2, f2.2, f3.2, f4.2⟩,
    ⟨by rw [f1.1, f2.1]; ring, by rw [f1.1, f3.1]; ring,
     by rw [f2.1, f3.1]; ring, by rw [f4.1, f1.1]; ring⟩,
    ⟨pX3_gt2, hX31, hX12,
     by unfold canonHalfX2; rw [r02Z, r20Z]; exact ht2_lt4,
     hX14,
     by unfold canonHalfX4; rw [r12Z, r10Z]; exact ht4_lt4,
     h24_gt, h24_lt, hspread⟩,
    ⟨pXp2_pos, hXp21, hXp13, pXp4_pos, hXp41⟩,
    hnodup⟩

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
  obtain ⟨h1, h2, h3, h4, hs1, hs2, hs3, hs4, hr1, hr2, hr3, hr4, _, _, _⟩ :=
    normalized_canonical_legs_link_roots R C u v hpos hluc hv hvu
  exact abscissa_splitting_of_legs R C u v
    (legP1 R) (legQ1 R) (legP2 R) (legQ2 R) (legP3 R) (legQ3 R) (legP4 R) (legQ4 R)
    hpos hluc hv hvu hu2v h1 h2 h3 h4 hs1 hs2 hs3 hs4 hr1 hr2 hr3 hr4

end MagicSquared.Descent.GlobalDescentInvariants
