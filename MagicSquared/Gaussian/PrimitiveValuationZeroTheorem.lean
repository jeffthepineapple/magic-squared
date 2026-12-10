import MagicSquared.Core.Basic
import MagicSquared.Core.Lucas
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.Ultrametric
import MagicSquared.Modular.PrimeMod4
import MagicSquared.Descent.CoprimeStepGCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Primitive Valuation-Zero & Three `p`-Coprime Triangles Theorem

For **any** primitive magic square of squares `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
`IsMagicSquareOfSquares R.toSquare`) with Lucas parametrization `R.toSquare = lucasSquare C u v`
and **any** prime `p ∣ R.r11`:

1. **Zero Minimum Step Valuation (`primitive_min_vp_eq_zero`)**:
   By `CoprimeStepGCD.not_prime_dvd_r11_and_steps`, `gcd(R.r11, gcd(|u|, |v|)) = 1`, so `p` cannot
   divide both `u` and `v`; hence `min (vp p u) (vp p v) = 0`.
2. **At Least Three `p`-Coprime Steps (`primitive_three_steps_vp_eq_zero`)**:
   By `PrimeMod4.primitive_center_primes_one_mod_four`, `p % 4 = 1` (so `p ≠ 2`). Combining
   `min (vp p u) (vp p v) = 0` with `Ultrametric.odd_prime_valuation_three_min` forces **at least
   `3` of `[vp p u, vp p v, vp p (u + v), vp p (u - v)]` to equal `0`** (`¬ ((p : ℤ) ∣ d)`).
3. **Leg-Step Divisibility Equivalence & Three `p`-Coprime Magic Triangles
   (`pythagorean_prime_dvd_legs_and_step_iff`, `primitive_lucas_triangles_three_p_coprime`,
   `four_pythagorean_triangles_of_primitive_magic`)**:
   For any `0 < A < B` with `A ^ 2 + B ^ 2 = R.r11 ^ 2`, `p ∣ A ↔ p ∣ B ↔ (p : ℤ) ∣ 2 * A * B`
   (and `↔ p ∣ Nat.gcd A B`). Consequently, **at least `3` of the `4` magic Pythagorean triangles
   of `R` are `p`-coprime (`¬ (p ∣ Nat.gcd pᵢ qᵢ)`)** simultaneously for every prime `p ∣ R.r11`.
-/

namespace MagicSquared.Gaussian.PrimitiveValuationZeroTheorem

open RootSquare3x3 MagicSquared.Ultrametric MagicSquared.Descent.CoprimeStepGCD

/-! ## Valuation, Divisibility, and Split-Prime Helpers -/

/-- For prime `p` and nonzero `d : ℤ`, `(p : ℤ) ∣ d` iff `1 ≤ vp p d`. -/
theorem dvd_iff_one_le_vp {p : ℕ} (hp : Nat.Prime p) {d : ℤ} (hd : d ≠ 0) :
    (p : ℤ) ∣ d ↔ 1 ≤ vp p d := by
  simpa using pow_dvd_iff_le_vp hp hd 1

/-- For prime `p` and nonzero `d : ℤ`, `vp p d = 0` iff `¬ ((p : ℤ) ∣ d)`. -/
theorem vp_eq_zero_iff_not_dvd {p : ℕ} (hp : Nat.Prime p) {d : ℤ} (hd : d ≠ 0) :
    vp p d = 0 ↔ ¬ ((p : ℤ) ∣ d) := by
  rw [dvd_iff_one_le_vp hp hd]
  omega

/-- For prime `p` and `d : ℤ`, `Nat.Coprime p d.natAbs` iff `¬ ((p : ℤ) ∣ d)`. -/
theorem coprime_natAbs_iff_not_dvd {p : ℕ} (hp : Nat.Prime p) (d : ℤ) :
    Nat.Coprime p d.natAbs ↔ ¬ ((p : ℤ) ∣ d) := by
  rw [hp.coprime_iff_not_dvd, ← Int.natCast_dvd]

/-- Every prime `p ∣ R.r11` of a primitive magic square of squares satisfies `p % 4 = 1` and
`p ≠ 2`. -/
theorem primitive_center_prime_mod_four_and_ne_two (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p : ℕ} (hp : Nat.Prime p) (hc : p ∣ R.r11) :
    p % 4 = 1 ∧ p ≠ 2 := by
  have hp4 : p % 4 = 1 := (primitive_center_primes_one_mod_four R hpos hprim hmag).1 p hp hc
  exact ⟨hp4, by omega⟩

/-! ## Part 1: `min (vp p u) (vp p v) = 0` for Every Prime `p ∣ R.r11` -/

/-- **Part 1 (`primitive_min_vp_eq_zero`)**:
For any primitive `R : RootSquare3x3` with `R.toSquare = lucasSquare C u v` and any prime
`p ∣ R.r11`, `min (vp p u) (vp p v) = 0`. -/
theorem primitive_min_vp_eq_zero (R : RootSquare3x3) (_hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v)
    {p : ℕ} (hp : Nat.Prime p) (hc : p ∣ R.r11) :
    min (vp p u) (vp p v) = 0 := by
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨_, hu, hv, _, _⟩ := lucas_four_steps_distinct C u v hmagL.2.1
  have hnot_both := not_prime_dvd_r11_and_steps hp R hprim hluc hc
  by_contra hne
  exact hnot_both ⟨(dvd_iff_one_le_vp hp hu).mpr (by omega),
    (dvd_iff_one_le_vp hp hv).mpr (by omega)⟩

/-! ## Part 2: At Least 3 of the 4 Step Valuations Equal `0` -/

private theorem three_of_four_zero_or {a b c d : ℕ} (h : [a, b, c, d].count 0 ≥ 3) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 0) ∨
    (a = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq] at h
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp_all

private theorem countP_bounds_of_three_not {α : Type*} {P : α → Prop} [DecidablePred P]
    {x₁ x₂ x₃ x₄ : α}
    (hor : (¬ P x₁ ∧ ¬ P x₂ ∧ ¬ P x₃) ∨ (¬ P x₁ ∧ ¬ P x₂ ∧ ¬ P x₄) ∨
           (¬ P x₁ ∧ ¬ P x₃ ∧ ¬ P x₄) ∨ (¬ P x₂ ∧ ¬ P x₃ ∧ ¬ P x₄)) :
    [x₁, x₂, x₃, x₄].countP (fun x => decide (¬ P x)) ≥ 3 ∧
    [x₁, x₂, x₃, x₄].countP (fun x => decide (P x)) ≤ 1 := by
  refine ⟨?_, ?_⟩ <;> simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] <;>
    (rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h3, h4⟩ <;>
      split_ifs <;> omega)

/-- **Part 2 (`primitive_three_steps_vp_eq_zero`)**:
For any primitive `R : RootSquare3x3` with `R.toSquare = lucasSquare C u v` and any prime
`p ∣ R.r11`, `min (vp p u) (vp p v) = 0` and at least `3` of
`[vp p u, vp p v, vp p (u + v), vp p (u - v)]` equal `0` (equivalently `¬ ((p : ℤ) ∣ d)` and
`Nat.Coprime p d.natAbs`). -/
theorem primitive_three_steps_vp_eq_zero (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v)
    {p : ℕ} (hp : Nat.Prime p) (hc : p ∣ R.r11) :
    min (vp p u) (vp p v) = 0 ∧
    [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 ∧
    [u, v, u + v, u - v].countP (fun d => decide (¬ ((p : ℤ) ∣ d))) ≥ 3 ∧
    [u, v, u + v, u - v].countP (fun d => decide ((p : ℤ) ∣ d)) ≤ 1 ∧
    [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs].countP
      (fun d => decide (Nat.Coprime p d)) ≥ 3 ∧
    ((¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ v) ∧ ¬ ((p : ℤ) ∣ (u + v))) ∨
     (¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ v) ∧ ¬ ((p : ℤ) ∣ (u - v))) ∨
     (¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ (u + v)) ∧ ¬ ((p : ℤ) ∣ (u - v))) ∨
     (¬ ((p : ℤ) ∣ v) ∧ ¬ ((p : ℤ) ∣ (u + v)) ∧ ¬ ((p : ℤ) ∣ (u - v)))) := by
  have hp2 : p ≠ 2 := (primitive_center_prime_mod_four_and_ne_two R hpos hprim hmag hp hc).2
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v hmagL.2.1
  have hmin : min (vp p u) (vp p v) = 0 :=
    primitive_min_vp_eq_zero R hpos hprim hmag hluc hp hc
  have hcnt : [vp p u, vp p v, vp p (u + v), vp p (u - v)].count 0 ≥ 3 := by
    have h3 := (odd_prime_valuation_three_min hp hp2 hu hv hadd hsub).1
    rwa [hmin] at h3
  have hor_nd :
      (¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ v) ∧ ¬ ((p : ℤ) ∣ (u + v))) ∨
      (¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ v) ∧ ¬ ((p : ℤ) ∣ (u - v))) ∨
      (¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ (u + v)) ∧ ¬ ((p : ℤ) ∣ (u - v))) ∨
      (¬ ((p : ℤ) ∣ v) ∧ ¬ ((p : ℤ) ∣ (u + v)) ∧ ¬ ((p : ℤ) ∣ (u - v))) := by
    rw [← vp_eq_zero_iff_not_dvd hp hu, ← vp_eq_zero_iff_not_dvd hp hv,
        ← vp_eq_zero_iff_not_dvd hp hadd, ← vp_eq_zero_iff_not_dvd hp hsub]
    exact three_of_four_zero_or hcnt
  obtain ⟨hc_nd, hc_dvd⟩ := countP_bounds_of_three_not (P := fun d : ℤ => (p : ℤ) ∣ d) hor_nd
  refine ⟨hmin, hcnt, hc_nd, hc_dvd, ?_, hor_nd⟩
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq,
    coprime_natAbs_iff_not_dvd hp]
  rcases hor_nd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h3, h4⟩ <;>
    split_ifs <;> omega

/-! ## Part 3: Pythagorean Leg Divisibility & Three `p`-Coprime Magic Triangles -/

/-- General odd-prime Pythagorean leg/step divisibility equivalence: for any odd prime `p ∣ c` and
any `A, B : ℕ` with `A ^ 2 + B ^ 2 = c ^ 2`, `p ∣ A`, `p ∣ B`, `p ∣ Nat.gcd A B`, and
`(p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)` are all equivalent. -/
theorem odd_prime_pythagorean_dvd_iff {p c A B : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hc : p ∣ c) (hpy : A ^ 2 + B ^ 2 = c ^ 2) :
    (p ∣ A ↔ p ∣ B) ∧
    (p ∣ B ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)) ∧
    (p ∣ A ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)) ∧
    (p ∣ Nat.gcd A B ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)) := by
  have hpc2 : p ∣ A ^ 2 + B ^ 2 := hpy ▸ dvd_pow hc (by decide : 2 ≠ 0)
  have hAB : p ∣ A ↔ p ∣ B :=
    ⟨fun hpA => hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpA (by decide : 2 ≠ 0))).mp hpc2),
     fun hpB => hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hpB (by decide : 2 ≠ 0))).mp hpc2)⟩
  have hp_not_two : ¬ (p ∣ 2) := fun h2 =>
    (Nat.prime_two.eq_one_or_self_of_dvd p h2).elim hp.ne_one hp2
  have hBstep : p ∣ B ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ) := by
    refine ⟨fun hpB => dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpB) (2 * (A : ℤ)),
      fun hstep => ?_⟩
    have hnat : p ∣ (2 * A) * B :=
      Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hstep)
    exact (hp.dvd_mul.mp hnat).elim
      (fun h2A => hAB.mp ((hp.dvd_mul.mp h2A).resolve_left hp_not_two)) id
  have hAstep : p ∣ A ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ) := hAB.trans hBstep
  exact ⟨hAB, hBstep, hAstep, by
    rw [Nat.dvd_gcd_iff]
    exact ⟨fun h => hBstep.mp h.2, fun h => ⟨hAstep.mpr h, hBstep.mpr h⟩⟩⟩

/-- **Part 3a (`pythagorean_prime_dvd_legs_and_step_iff`)**:
For any primitive `R : RootSquare3x3`, any prime `p ∣ R.r11`, and any `0 < A < B` with
`A ^ 2 + B ^ 2 = R.r11 ^ 2`, `p ∣ A ↔ p ∣ B ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)`
(and `↔ p ∣ Nat.gcd A B`). -/
theorem pythagorean_prime_dvd_legs_and_step_iff (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p A B : ℕ} (hp : Nat.Prime p) (hc : p ∣ R.r11)
    (_hA : 0 < A) (_hAB : A < B) (hpy : A ^ 2 + B ^ 2 = R.r11 ^ 2) :
    (p ∣ A ↔ p ∣ B) ∧
    (p ∣ B ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)) ∧
    (p ∣ A ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)) ∧
    (p ∣ Nat.gcd A B ↔ (p : ℤ) ∣ 2 * (A : ℤ) * (B : ℤ)) :=
  odd_prime_pythagorean_dvd_iff hp
    (primitive_center_prime_mod_four_and_ne_two R hpos hprim hmag hp hc).2 hc hpy

/-- For any triangle `A ^ 2 + B ^ 2 = R.r11 ^ 2` realizing a signed step `2 * A * B = |d|` on a
primitive `R` and any prime `p ∣ R.r11`, `¬ (p ∣ Nat.gcd A B) ↔ ¬ ((p : ℤ) ∣ d)`. -/
theorem primitive_triangle_p_coprime_iff_step_not_dvd (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {p A B : ℕ} {d : ℤ} (hp : Nat.Prime p) (hc : p ∣ R.r11)
    (hpy : A ^ 2 + B ^ 2 = R.r11 ^ 2) (hstep : 2 * (A : ℤ) * (B : ℤ) = |d|) :
    ¬ (p ∣ Nat.gcd A B) ↔ ¬ ((p : ℤ) ∣ d) := by
  have hp2 : p ≠ 2 := (primitive_center_prime_mod_four_and_ne_two R hpos hprim hmag hp hc).2
  have hgcd := (odd_prime_pythagorean_dvd_iff hp hp2 hc hpy).2.2.2
  have habs_dvd : (p : ℤ) ∣ |d| ↔ (p : ℤ) ∣ d := by
    rcases abs_choice d with h | h
    · rw [h]
    · rw [h]; exact dvd_neg
  rw [hgcd, hstep, habs_dvd]

/-- **Part 3b (`primitive_lucas_triangles_three_p_coprime`)**:
For any primitive `R : RootSquare3x3` with `R.toSquare = lucasSquare C u v`, any four Pythagorean
triangles `(pᵢ, qᵢ)` (`pᵢ ^ 2 + qᵢ ^ 2 = R.r11 ^ 2`) realizing `|u|, |v|, |u + v|, |u - v|`, and
any prime `p ∣ R.r11`, **at least `3` of the `4` triangles are `p`-coprime
(`¬ (p ∣ Nat.gcd pᵢ qᵢ)`)**. -/
theorem primitive_lucas_triangles_three_p_coprime (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v)
    {p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ}
    (h1c : p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2) (h1s : 2 * (p₁ : ℤ) * (q₁ : ℤ) = |u|)
    (h2c : p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2) (h2s : 2 * (p₂ : ℤ) * (q₂ : ℤ) = |v|)
    (h3c : p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2) (h3s : 2 * (p₃ : ℤ) * (q₃ : ℤ) = |u + v|)
    (h4c : p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2) (h4s : 2 * (p₄ : ℤ) * (q₄ : ℤ) = |u - v|)
    {p : ℕ} (hp : Nat.Prime p) (hc : p ∣ R.r11) :
    [Nat.gcd p₁ q₁, Nat.gcd p₂ q₂, Nat.gcd p₃ q₃, Nat.gcd p₄ q₄].countP
      (fun g => decide (¬ (p ∣ g))) ≥ 3 ∧
    [Nat.gcd p₁ q₁, Nat.gcd p₂ q₂, Nat.gcd p₃ q₃, Nat.gcd p₄ q₄].countP
      (fun g => decide (p ∣ g)) ≤ 1 ∧
    ((¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₃ q₃)) ∨
     (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) ∨
     (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₃ q₃) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) ∨
     (¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₃ q₃) ∧ ¬ (p ∣ Nat.gcd p₄ q₄))) := by
  have hor_tri :
      (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₃ q₃)) ∨
      (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) ∨
      (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₃ q₃) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) ∨
      (¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₃ q₃) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) := by
    rw [primitive_triangle_p_coprime_iff_step_not_dvd R hpos hprim hmag hp hc h1c h1s,
        primitive_triangle_p_coprime_iff_step_not_dvd R hpos hprim hmag hp hc h2c h2s,
        primitive_triangle_p_coprime_iff_step_not_dvd R hpos hprim hmag hp hc h3c h3s,
        primitive_triangle_p_coprime_iff_step_not_dvd R hpos hprim hmag hp hc h4c h4s]
    exact (primitive_three_steps_vp_eq_zero R hpos hprim hmag hluc hp hc).2.2.2.2.2
  obtain ⟨hc_nd, hc_dvd⟩ := countP_bounds_of_three_not (P := fun g : ℕ => p ∣ g) hor_tri
  exact ⟨hc_nd, hc_dvd, hor_tri⟩

private theorem extract_lucas_step_triangles (R : RootSquare3x3) (hpos : R.AllPos)
    (hmag : IsMagicSquareOfSquares R.toSquare)
    {C u v : ℤ} (hluc : R.toSquare = lucasSquare C u v) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2 ∧ 2 * (p₁ : ℤ) * (q₁ : ℤ) = |u|) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2 ∧ 2 * (p₂ : ℤ) * (q₂ : ℤ) = |v|) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2 ∧ 2 * (p₃ : ℤ) * (q₃ : ℤ) = |u + v|) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2 ∧ 2 * (p₄ : ℤ) * (q₄ : ℤ) = |u - v|) := by
  have hc_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hC : C = (R.r11 : ℤ) ^ 2 := center_eq_r11_sq_of_lucas R hluc
  have hmagL : IsMagicSquareOfSquares (lucasSquare C u v) := hluc ▸ hmag
  obtain ⟨_, hu, hv, hadd, hsub⟩ := lucas_four_steps_distinct C u v hmagL.2.1
  have P : ∀ x ∈ (lucasSquare C u v).toList, IsPosSquare x := hmagL.2.2
  obtain ⟨p₁, q₁, h1p, h1q, h1c, h1s⟩ :=
    pythagorean_of_pair R.r11 hc_pos (C - u) (C + u) (by rw [← hC]; ring)
      (P _ (by simp [Square3x3.toList, lucasSquare]))
      (P _ (by simp [Square3x3.toList, lucasSquare])) (by omega)
  obtain ⟨p₂, q₂, h2p, h2q, h2c, h2s⟩ :=
    pythagorean_of_pair R.r11 hc_pos (C - v) (C + v) (by rw [← hC]; ring)
      (P _ (by simp [Square3x3.toList, lucasSquare]))
      (P _ (by simp [Square3x3.toList, lucasSquare])) (by omega)
  obtain ⟨p₃, q₃, h3p, h3q, h3c, h3s⟩ :=
    pythagorean_of_pair R.r11 hc_pos (C - u - v) (C + u + v) (by rw [← hC]; ring)
      (P _ (by simp [Square3x3.toList, lucasSquare]))
      (P _ (by simp [Square3x3.toList, lucasSquare])) (by omega)
  obtain ⟨p₄, q₄, h4p, h4q, h4c, h4s⟩ :=
    pythagorean_of_pair R.r11 hc_pos (C - u + v) (C + u - v) (by rw [← hC]; ring)
      (P _ (by simp [Square3x3.toList, lucasSquare]))
      (P _ (by simp [Square3x3.toList, lucasSquare])) (by omega)
  have e1 : |C - u - (R.r11 : ℤ) ^ 2| = |u| := by
    rw [show C - u - (R.r11 : ℤ) ^ 2 = -u by rw [hC]; ring, abs_neg]
  have e2 : |C - v - (R.r11 : ℤ) ^ 2| = |v| := by
    rw [show C - v - (R.r11 : ℤ) ^ 2 = -v by rw [hC]; ring, abs_neg]
  have e3 : |C - u - v - (R.r11 : ℤ) ^ 2| = |u + v| := by
    rw [show C - u - v - (R.r11 : ℤ) ^ 2 = -(u + v) by rw [hC]; ring, abs_neg]
  have e4 : |C - u + v - (R.r11 : ℤ) ^ 2| = |u - v| := by
    rw [show C - u + v - (R.r11 : ℤ) ^ 2 = -(u - v) by rw [hC]; ring, abs_neg]
  exact ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    ⟨h1p, h1q, h1c, e1 ▸ h1s⟩, ⟨h2p, h2q, h2c, e2 ▸ h2s⟩,
    ⟨h3p, h3q, h3c, e3 ▸ h3s⟩, ⟨h4p, h4q, h4c, e4 ▸ h4s⟩⟩

private theorem abs_sum_diff_cases (u v : ℤ) :
    (|u + v| = |u| + |v| ∧ (|u - v| + |v| = |u| ∨ |u - v| + |u| = |v|)) ∨
    (|u - v| = |u| + |v| ∧ (|u + v| + |v| = |u| ∨ |u + v| + |u| = |v|)) := by
  rcases abs_cases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases v with ⟨_, _⟩ | ⟨_, _⟩ <;>
  rcases abs_cases (u + v) with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases (u - v) with ⟨_, _⟩ | ⟨_, _⟩ <;>
  first
  | (exfalso; linarith)
  | (left; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (left; exact ⟨by linarith, Or.inr (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inl (by linarith)⟩)
  | (right; exact ⟨by linarith, Or.inr (by linarith)⟩)

/-- **Part 3c (`four_pythagorean_triangles_of_primitive_magic`)**:
Every primitive magic square of squares `R : RootSquare3x3` yields four pairwise distinct magic
Pythagorean triangles `(p₁, q₁), (p₂, q₂), (p₃, q₃), (p₄, q₄)` of hypotenuse `R.r11` satisfying
`p₃ * q₃ = p₁ * q₁ + p₂ * q₂` and `p₄ * q₄ = |p₁ * q₁ - p₂ * q₂|` such that **simultaneously for
every prime `p ∣ R.r11`**, at least `3` of the `4` triangles satisfy `¬ (p ∣ Nat.gcd pᵢ qᵢ)`. -/
theorem four_pythagorean_triangles_of_primitive_magic (R : RootSquare3x3) (hpos : R.AllPos)
    (hprim : R.IsPrimitive) (hmag : IsMagicSquareOfSquares R.toSquare) :
    ∃ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
      (0 < p₁ ∧ p₁ < q₁ ∧ p₁ ^ 2 + q₁ ^ 2 = R.r11 ^ 2) ∧
      (0 < p₂ ∧ p₂ < q₂ ∧ p₂ ^ 2 + q₂ ^ 2 = R.r11 ^ 2) ∧
      (0 < p₃ ∧ p₃ < q₃ ∧ p₃ ^ 2 + q₃ ^ 2 = R.r11 ^ 2) ∧
      (0 < p₄ ∧ p₄ < q₄ ∧ p₄ ^ 2 + q₄ ^ 2 = R.r11 ^ 2) ∧
      ((p₁, q₁) ≠ (p₂, q₂) ∧ (p₁, q₁) ≠ (p₃, q₃) ∧ (p₁, q₁) ≠ (p₄, q₄) ∧
        (p₂, q₂) ≠ (p₃, q₃) ∧ (p₂, q₂) ≠ (p₄, q₄) ∧ (p₃, q₃) ≠ (p₄, q₄)) ∧
      (2 * p₁ * q₁ ≠ 2 * p₂ * q₂ ∧ 2 * p₁ * q₁ ≠ 2 * p₃ * q₃ ∧ 2 * p₁ * q₁ ≠ 2 * p₄ * q₄ ∧
        2 * p₂ * q₂ ≠ 2 * p₃ * q₃ ∧ 2 * p₂ * q₂ ≠ 2 * p₄ * q₄ ∧
        2 * p₃ * q₃ ≠ 2 * p₄ * q₄) ∧
      p₃ * q₃ = p₁ * q₁ + p₂ * q₂ ∧
      (p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ R.r11 →
        [Nat.gcd p₁ q₁, Nat.gcd p₂ q₂, Nat.gcd p₃ q₃, Nat.gcd p₄ q₄].countP
          (fun g => decide (¬ (p ∣ g))) ≥ 3 ∧
        [Nat.gcd p₁ q₁, Nat.gcd p₂ q₂, Nat.gcd p₃ q₃, Nat.gcd p₄ q₄].countP
          (fun g => decide (p ∣ g)) ≤ 1 ∧
        ((¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₃ q₃)) ∨
         (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) ∨
         (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₃ q₃) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) ∨
         (¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₃ q₃) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)))) := by
  obtain ⟨M, hM⟩ := hmag.1
  set C : ℤ := R.toSquare.a11
  set u : ℤ := R.toSquare.a22 - R.toSquare.a11
  set v : ℤ := R.toSquare.a20 - R.toSquare.a11
  have hluc : R.toSquare = lucasSquare C u v := ((isMagic_iff_lucas R.toSquare M).mp hM).2
  have hnd := (lucas_four_steps_distinct C u v (hluc ▸ hmag).2.1).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := hnd
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      ⟨h1p, h1q, h1c, h1s⟩, ⟨h2p, h2q, h2c, h2s⟩,
      ⟨h3p, h3q, h3c, h3s⟩, ⟨h4p, h4q, h4c, h4s⟩⟩ :=
    extract_lucas_step_triangles R hpos hmag hluc
  have ne_step : ∀ {a b c d : ℕ} {s t : ℤ},
      2 * (a : ℤ) * (b : ℤ) = |s| → 2 * (c : ℤ) * (d : ℤ) = |t| →
      s.natAbs ≠ t.natAbs → 2 * a * b ≠ 2 * c * d := fun hs ht hne heq =>
    hne (Int.natAbs_eq_natAbs_iff.mpr (abs_eq_abs.mp (by rw [← hs, ← ht]; exact_mod_cast heq)))
  have pr_ne : ∀ {a b c d : ℕ}, 2 * a * b ≠ 2 * c * d → (a, b) ≠ (c, d) := by
    rintro a b c d h ⟨rfl, rfl⟩; exact h rfl
  have m12 := ne_step h1s h2s d12; have m13 := ne_step h1s h3s d13
  have m14 := ne_step h1s h4s d14; have m23 := ne_step h2s h3s d23
  have m24 := ne_step h2s h4s d24; have m34 := ne_step h3s h4s d34
  rcases abs_sum_diff_cases u v with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · have k3 : p₃ * q₃ = p₁ * q₁ + p₂ * q₂ := by
      exact_mod_cast (show ((p₃ * q₃ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) by push_cast; linarith)
    have k4 : p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁ := by
      rcases hd with hd | hd
      · have : p₄ * q₄ + p₂ * q₂ = p₁ * q₁ := by
          exact_mod_cast (show ((p₄ * q₄ + p₂ * q₂ : ℕ) : ℤ) = p₁ * q₁ by push_cast; linarith)
        omega
      · have : p₄ * q₄ + p₁ * q₁ = p₂ * q₂ := by
          exact_mod_cast (show ((p₄ * q₄ + p₁ * q₁ : ℕ) : ℤ) = p₂ * q₂ by push_cast; linarith)
        omega
    exact ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
      ⟨pr_ne m12, pr_ne m13, pr_ne m14, pr_ne m23, pr_ne m24, pr_ne m34⟩,
      ⟨m12, m13, m14, m23, m24, m34⟩, k3, k4, fun p hp hc =>
      primitive_lucas_triangles_three_p_coprime R hpos hprim hmag hluc
        h1c h1s h2c h2s h3c h3s h4c h4s hp hc⟩
  · have k3 : p₄ * q₄ = p₁ * q₁ + p₂ * q₂ := by
      exact_mod_cast (show ((p₄ * q₄ : ℕ) : ℤ) = ((p₁ * q₁ + p₂ * q₂ : ℕ) : ℤ) by push_cast; linarith)
    have k4 : p₃ * q₃ = p₁ * q₁ - p₂ * q₂ ∨ p₃ * q₃ = p₂ * q₂ - p₁ * q₁ := by
      rcases hd with hd | hd
      · have : p₃ * q₃ + p₂ * q₂ = p₁ * q₁ := by
          exact_mod_cast (show ((p₃ * q₃ + p₂ * q₂ : ℕ) : ℤ) = p₁ * q₁ by push_cast; linarith)
        omega
      · have : p₃ * q₃ + p₁ * q₁ = p₂ * q₂ := by
          exact_mod_cast (show ((p₃ * q₃ + p₁ * q₁ : ℕ) : ℤ) = p₂ * q₂ by push_cast; linarith)
        omega
    refine ⟨p₁, q₁, p₂, q₂, p₄, q₄, p₃, q₃,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h4p, h4q, h4c⟩, ⟨h3p, h3q, h3c⟩,
      ⟨pr_ne m12, pr_ne m14, pr_ne m13, pr_ne m24, pr_ne m23, pr_ne m34.symm⟩,
      ⟨m12, m14, m13, m24, m23, m34.symm⟩, k3, k4, fun p hp hc => ?_⟩
    obtain ⟨_, _, hor⟩ :=
      primitive_lucas_triangles_three_p_coprime R hpos hprim hmag hluc
        h1c h1s h2c h2s h3c h3s h4c h4s hp hc
    have hor' :
        (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₄ q₄)) ∨
        (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₃ q₃)) ∨
        (¬ (p ∣ Nat.gcd p₁ q₁) ∧ ¬ (p ∣ Nat.gcd p₄ q₄) ∧ ¬ (p ∣ Nat.gcd p₃ q₃)) ∨
        (¬ (p ∣ Nat.gcd p₂ q₂) ∧ ¬ (p ∣ Nat.gcd p₄ q₄) ∧ ¬ (p ∣ Nat.gcd p₃ q₃)) := by
      rcases hor with ⟨a, b, c⟩ | ⟨a, b, d⟩ | ⟨a, c, d⟩ | ⟨b, c, d⟩
      · exact Or.inr (Or.inl ⟨a, b, c⟩)
      · exact Or.inl ⟨a, b, d⟩
      · exact Or.inr (Or.inr (Or.inl ⟨a, d, c⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b, d, c⟩))
    obtain ⟨hc_nd, hc_dvd⟩ := countP_bounds_of_three_not (P := fun g : ℕ => p ∣ g) hor'
    exact ⟨hc_nd, hc_dvd, hor'⟩

end MagicSquared.Gaussian.PrimitiveValuationZeroTheorem
