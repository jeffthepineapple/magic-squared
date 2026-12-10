import MagicSquared.Core.Basic
import MagicSquared.Core.Primitive
import MagicSquared.Core.Pythagorean
import MagicSquared.Modular.PrimeMod4
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unconditional Computable Center-Candidate Checker and Soundness

This module defines `checkCenterCandidate (c : ℕ) : Bool`, an unconditional computable sieve
predicate on candidate center roots `c` of primitive `3×3` magic squares of distinct positive
squares, and proves `checkCenterCandidate_sound`:

* Every primitive magic square of squares `R : RootSquare3x3` (`R.AllPos`, `R.IsPrimitive`,
  `IsMagicSquareOfSquares R.toSquare`) satisfies `checkCenterCandidate R.r11 = true`.

There is no `c < 65` cutoff or unproved side condition:
1. `primitive_center_primes_one_mod_four` proves `R.r11 % 4 = 1` and that every prime dividing
   `R.r11` is `≡ 1 (mod 4)` (excluding `3, 7, 11, 19, 23`).
2. `four_pythagorean_triangles_of_magic` yields Pythagorean triangles `(pᵢ, qᵢ)` (`i = 1..4`)
   with `0 < pᵢ < qᵢ`, `pᵢ² + qᵢ² = c²`, distinct half-steps `p₁ * q₁ ≠ p₂ * q₂`, sum
   `p₃ * q₃ = p₁ * q₁ + p₂ * q₂`, and absolute difference `p₄ * q₄ = |p₁ * q₁ - p₂ * q₂|`.
3. The structural `O(c)` two-pointer scan `collectAreasLoop` collects every half-step `p * q`
   with `0 < p < q` and `p² + q² = c²` without `WellFounded.fix` closures, enabling both pure
   kernel `decide` on small inputs (`c = 1`, `c = 65`) and fast compiled shard verification across
   `[1, 50000]`.
-/

namespace MagicSquared.Certificates

/-- Tail-recursive two-pointer circle scan over `p < q` collecting `p * q` for every Pythagorean
pair `p² + q² = cc`. Uses structural recursion on `fuel` with unboxed `ℕ` arithmetic so both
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

private theorem mem_collectAreasLoop_of_mem_acc (cc : ℕ) :
    ∀ (fuel p q : ℕ) (acc : List ℕ) {x : ℕ}, x ∈ acc → x ∈ collectAreasLoop cc p q acc fuel
  | 0, _, _, _, _, hx => hx
  | fuel + 1, p, q, acc, x, hx => by
    unfold collectAreasLoop
    split_ifs
    · exact mem_collectAreasLoop_of_mem_acc cc fuel (p + 1) (q - 1) ((p * q) :: acc)
        (List.mem_cons_of_mem _ hx)
    · exact mem_collectAreasLoop_of_mem_acc cc fuel (p + 1) q acc hx
    · exact mem_collectAreasLoop_of_mem_acc cc fuel p (q - 1) acc hx
    · exact hx

private theorem mem_collectAreasLoop_of_target {cc p₀ q₀ : ℕ}
    (hpq₀ : p₀ < q₀) (hpy : p₀ * p₀ + q₀ * q₀ = cc) :
    ∀ (fuel p q : ℕ) (acc : List ℕ),
      p ≤ p₀ → q₀ ≤ q → (p₀ - p) + (q - q₀) < fuel →
      p₀ * q₀ ∈ collectAreasLoop cc p q acc fuel
  | 0, _, _, _, _, _, hfuel => by omega
  | fuel + 1, p, q, acc, hp, hq, hfuel => by
    have hpq : p < q := by omega
    unfold collectAreasLoop
    rw [if_pos hpq]
    by_cases hbeq : (p * p + q * q == cc) = true
    · rw [if_pos hbeq]
      have hs : p * p + q * q = p₀ * p₀ + q₀ * q₀ := by
        have h1 : p * p + q * q = cc := beq_iff_eq.mp hbeq
        omega
      by_cases hp_eq : p = p₀
      · subst hp_eq
        have hqq : q * q = q₀ * q₀ := by omega
        have hq_eq : q = q₀ := by
          by_contra hne
          have hlt : q₀ < q := by omega
          have hmul : q₀ * q₀ < q * q := Nat.mul_self_lt_mul_self hlt
          omega
        subst hq_eq
        exact mem_collectAreasLoop_of_mem_acc cc fuel (p + 1) (q - 1) ((p * q) :: acc)
          (List.mem_cons_self _ _)
      · have hp_lt : p < p₀ := by omega
        have hpp : p * p < p₀ * p₀ := Nat.mul_self_lt_mul_self hp_lt
        have hqq : q₀ * q₀ < q * q := by omega
        have hq_lt : q₀ < q := by
          by_contra hge
          have hle : q ≤ q₀ := Nat.le_of_not_lt hge
          have hmul : q * q ≤ q₀ * q₀ := Nat.mul_le_mul hle hle
          omega
        exact mem_collectAreasLoop_of_target hpq₀ hpy fuel (p + 1) (q - 1) ((p * q) :: acc)
          (by omega) (by omega) (by omega)
    · rw [if_neg hbeq]
      have hs_ne : p * p + q * q ≠ cc := by
        intro heq
        exact hbeq (beq_iff_eq.mpr heq)
      by_cases hslt : p * p + q * q < cc
      · rw [if_pos hslt]
        have hqq : q₀ * q₀ ≤ q * q := Nat.mul_le_mul hq hq
        have hpp : p * p < p₀ * p₀ := by omega
        have hp_lt : p < p₀ := by
          by_contra hge
          have hle : p₀ ≤ p := Nat.le_of_not_lt hge
          have hmul : p₀ * p₀ ≤ p * p := Nat.mul_le_mul hle hle
          omega
        exact mem_collectAreasLoop_of_target hpq₀ hpy fuel (p + 1) q acc
          (by omega) hq (by omega)
      · rw [if_neg hslt]
        have hsgt : cc < p * p + q * q := by omega
        have hpp : p * p ≤ p₀ * p₀ := Nat.mul_le_mul hp hp
        have hqq : q₀ * q₀ < q * q := by omega
        have hq_lt : q₀ < q := by
          by_contra hge
          have hle : q ≤ q₀ := Nat.le_of_not_lt hge
          have hmul : q * q ≤ q₀ * q₀ := Nat.mul_le_mul hle hle
          omega
        exact mem_collectAreasLoop_of_target hpq₀ hpy fuel p (q - 1) acc
          hp (by omega) (by omega)

/-- Every Pythagorean leg pair `(p, q)` with `0 < p < q` and `p² + q² = c²` produces its half-step
`p * q` in `pythagoreanAreas c`. -/
theorem mem_pythagoreanAreas_of_legs {c p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hpy : p ^ 2 + q ^ 2 = c ^ 2) :
    p * q ∈ pythagoreanAreas c := by
  have hmul : p * p + q * q = c * c := by simpa only [pow_two] using hpy
  have hqc : q < c := by
    by_contra hge
    have hle : c ≤ q := Nat.le_of_not_lt hge
    have hcc : c * c ≤ q * q := Nat.mul_le_mul hle hle
    have hp2 : 0 < p * p := Nat.mul_pos hp hp
    omega
  exact mem_collectAreasLoop_of_target hpq hmul (2 * c) 1 (c - 1) []
    (by omega) (by omega) (by omega)

private theorem mod_ne_zero_of_prime_three_mod_four {n p : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hall : ∀ q : ℕ, Nat.Prime q → q ∣ n → q % 4 = 1) :
    (n % p == 0) = false := by
  rw [beq_eq_false_iff_ne]
  intro hmod
  have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have h1 : p % 4 = 1 := hall p hp hdvd
  omega

/-- **Unconditional Checker Soundness.** Every primitive positive `3×3` magic square of squares
`R` satisfies `checkCenterCandidate R.r11 = true`. -/
theorem checkCenterCandidate_sound (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
    checkCenterCandidate R.r11 = true := by
  obtain ⟨hall, hmod4⟩ := primitive_center_primes_one_mod_four R hpos hprim hmagic
  have hcpos : 0 < R.r11 := hpos.2.2.2.2.1
  have hcen : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄,
    ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, ⟨h4p, h4q, h4c⟩,
    _, ⟨m12, _, _, _, _, _⟩, hsum, hdiff⟩ :=
      four_pythagorean_triangles_of_magic R.toSquare hmagic R.r11 hcpos hcen
  have ha1 : p₁ * q₁ ∈ pythagoreanAreas R.r11 := mem_pythagoreanAreas_of_legs h1p h1q h1c
  have ha2 : p₂ * q₂ ∈ pythagoreanAreas R.r11 := mem_pythagoreanAreas_of_legs h2p h2q h2c
  have ha3 : p₃ * q₃ ∈ pythagoreanAreas R.r11 := mem_pythagoreanAreas_of_legs h3p h3q h3c
  have ha4 : p₄ * q₄ ∈ pythagoreanAreas R.r11 := mem_pythagoreanAreas_of_legs h4p h4q h4c
  have d12 : p₁ * q₁ ≠ p₂ * q₂ := by
    intro hab
    apply m12
    rw [Nat.mul_assoc, hab, ← Nat.mul_assoc]
  have hf4 : (R.r11 % 4 != 1) = false := by simp [hmod4]
  have hf3 : (R.r11 % 3 == 0) = false :=
    mod_ne_zero_of_prime_three_mod_four (by decide) (by decide) hall
  have hf7 : (R.r11 % 7 == 0) = false :=
    mod_ne_zero_of_prime_three_mod_four (by decide) (by decide) hall
  have hf11 : (R.r11 % 11 == 0) = false :=
    mod_ne_zero_of_prime_three_mod_four (by decide) (by decide) hall
  have hf19 : (R.r11 % 19 == 0) = false :=
    mod_ne_zero_of_prime_three_mod_four (by decide) (by decide) hall
  have hf23 : (R.r11 % 23 == 0) = false :=
    mod_ne_zero_of_prime_three_mod_four (by decide) (by decide) hall
  unfold checkCenterCandidate
  rw [hf4, hf3, hf7, hf11, hf19, hf23]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [List.any_eq_true]
  rcases lt_or_gt_of_ne d12 with hlt | hgt
  · refine ⟨p₂ * q₂, ha2, ?_⟩
    rw [List.any_eq_true]
    refine ⟨p₁ * q₁, ha1, ?_⟩
    have h4eq : p₄ * q₄ = p₂ * q₂ - p₁ * q₁ := by
      rcases hdiff with h | h
      · have hp4pos : 0 < p₄ * q₄ := Nat.mul_pos h4p (lt_trans h4p h4q)
        omega
      · exact h
    have hsum' : p₂ * q₂ + p₁ * q₁ = p₃ * q₃ := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    exact ⟨⟨hlt, hsum' ▸ ha3⟩, h4eq ▸ ha4⟩
  · refine ⟨p₁ * q₁, ha1, ?_⟩
    rw [List.any_eq_true]
    refine ⟨p₂ * q₂, ha2, ?_⟩
    have h4eq : p₄ * q₄ = p₁ * q₁ - p₂ * q₂ := by
      rcases hdiff with h | h
      · exact h
      · have hp4pos : 0 < p₄ * q₄ := Nat.mul_pos h4p (lt_trans h4p h4q)
        omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    exact ⟨⟨hgt, hsum ▸ ha3⟩, h4eq ▸ ha4⟩

/-- Contrapositive soundness: if `checkCenterCandidate R.r11 = false`, then `R` cannot be a
primitive magic square of squares. -/
theorem not_magic_primitive_of_check_false (R : RootSquare3x3)
    (hcheck : checkCenterCandidate R.r11 = false) (hpos : R.AllPos) (hprim : R.IsPrimitive) :
    ¬ IsMagicSquareOfSquares R.toSquare := by
  intro hmagic
  have htrue := checkCenterCandidate_sound R hpos hprim hmagic
  rw [hcheck] at htrue
  exact Bool.false_ne_true htrue

/-- Bounded sieve lifting: if `checkCenterCandidate k = false` for all `1 ≤ k ≤ B`, then every
`3×3` magic square of squares (primitive or scaled) has center root `c > B`. -/
theorem center_gt_of_check_range_false (B : ℕ)
    (hB : ∀ k : ℕ, 1 ≤ k → k ≤ B → checkCenterCandidate k = false)
    (S : Square3x3) (hS : IsMagicSquareOfSquares S) (c : ℕ) (hc : S.a11 = (c : ℤ) ^ 2) :
    B < c := by
  obtain ⟨R, hpos, hprim, hmagic, g, hg, hscale⟩ := exists_primitive_divisor_of_magic S hS
  have hr11_pos : 0 < R.r11 := hpos.2.2.2.2.1
  have hsq : ((g * R.r11 : ℕ) : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
    have ha11 : R.toSquare.a11 = (R.r11 : ℤ) ^ 2 := rfl
    rw [ha11, hc] at hscale
    push_cast
    linarith
  have hgc : g * R.r11 = c := by
    have hsq_nat : (g * R.r11) ^ 2 = c ^ 2 := by exact_mod_cast hsq
    rcases lt_trichotomy (g * R.r11) c with hlt | heq | hgt
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hlt two_ne_zero).ne
    · exact heq
    · exact absurd hsq_nat (Nat.pow_lt_pow_left hgt two_ne_zero).ne'
  have hle : R.r11 ≤ c := by
    rw [← hgc]
    exact Nat.le_mul_of_pos_left R.r11 hg
  by_contra hnot
  have hcB : c ≤ B := Nat.le_of_not_lt hnot
  have hfalse : checkCenterCandidate R.r11 = false :=
    hB R.r11 hr11_pos (Nat.le_trans hle hcB)
  exact not_magic_primitive_of_check_false R hfalse hpos hprim hmagic

theorem checkCenterCandidate_zero : checkCenterCandidate 0 = false := rfl

theorem checkCenterCandidate_one : checkCenterCandidate 1 = false := by decide

theorem checkCenterCandidate_65 : checkCenterCandidate 65 = false := by decide

end MagicSquared.Certificates

export MagicSquared.Certificates
  (pythagoreanAreas checkCenterCandidate checkCenterCandidate_sound
   not_magic_primitive_of_check_false center_gt_of_check_range_false
   checkCenterCandidate_zero checkCenterCandidate_one checkCenterCandidate_65)
