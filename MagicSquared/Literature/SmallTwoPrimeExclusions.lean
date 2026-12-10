import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import Mathlib.Tactic.Ring

/-!
# Pure-Kernel Exclusions of Small Two-Prime Center Roots (`85, 145, 185, 205, 221`)

For a primitive `3×3` magic square of distinct positive squares with center entry `c²`, every prime
divisor of `c` satisfies `p ≡ 1 (mod 4)`, and `c` requires at least four ordered positive
Pythagorean decompositions `0 < p < q` with `p² + q² = c²` (`ω(c) ≥ 2`). After `c = 65 = 5 × 13`
(excluded in `MagicSquared.Gaussian.Center65Impossibility`), the next five squarefree products of
two distinct primes `≡ 1 (mod 4)` are:

* `c = 85  =  5 × 17` (`85²  =  7225`): pairs `(13, 84), (36, 77), (40, 75), (51, 68)`,
  half-step areas `[1092, 2772, 3000, 3468]`.
* `c = 145 =  5 × 29` (`145² = 21025`): pairs `(17, 144), (24, 143), (87, 116), (100, 105)`,
  half-step areas `[2448, 3432, 10092, 10500]`.
* `c = 185 =  5 × 37` (`185² = 34225`): pairs `(57, 176), (60, 175), (104, 153), (111, 148)`,
  half-step areas `[10032, 10500, 15912, 16428]`.
* `c = 205 =  5 × 41` (`205² = 42025`): pairs `(45, 200), (84, 187), (123, 164), (133, 156)`,
  half-step areas `[9000, 15708, 20172, 20748]`.
* `c = 221 = 13 × 17` (`221² = 48841`): pairs `(21, 220), (85, 204), (104, 195), (140, 171)`,
  half-step areas `[4620, 17340, 20280, 23940]`.

In all five cases, the set of half-step areas `p * q` is **sum-free** (`a + b ∉ areas`), contradicting
the relation `p₃ * q₃ = p₁ * q₁ + p₂ * q₂` required by `four_pythagorean_triangles_of_magic`.

To verify these exclusions purely in Lean's kernel via `decide` (with zero `native_decide`), we
formulate an `O(c)` floor-root certificate checker (`checkPairsComplete` + `checkAreaSumFree`):
for each `1 ≤ p < B` (with `c² < B² + (B + 1)²`), a 3-step Heron approximation `k` certifies either
`(p, k) ∈ pairs` with `k² = c² - p²` or `k² < c² - p² < (k + 1)²` (ruling out any integer square root).
-/

namespace MagicSquared.Literature.SmallTwoPrimeExclusions

/-! ## General `O(c)` Kernel-Decidable Pythagorean Certificate Engine -/

private theorem nat_eq_of_sq_eq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.pow_lt_pow_left hab (by decide)).ne
  · exact hab
  · exact absurd h (Nat.pow_lt_pow_left hab (by decide)).ne'

private theorem not_sq_between_consecutive {q k : ℕ}
    (h1 : k ^ 2 < q ^ 2) (h2 : q ^ 2 < (k + 1) ^ 2) : False := by
  have hkq : k < q := by
    by_contra hle
    have hge : q ≤ k := by omega
    exact absurd h1 (not_lt_of_ge (Nat.pow_le_pow_left hge 2))
  have hqk : q < k + 1 := by
    by_contra hle
    have hge : k + 1 ≤ q := by omega
    exact absurd h2 (not_lt_of_ge (Nat.pow_le_pow_left hge 2))
  omega

/-- Every positive Pythagorean leg of `p² + q² = c²` is strictly less than `c`. -/
theorem leg_lt_of_sq_sum {p q c : ℕ} (hp : 0 < p) (h : p ^ 2 + q ^ 2 = c ^ 2) : q < c := by
  by_contra hge
  have hqc : c ≤ q := by omega
  have hq2 : c ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqc 2
  have hp2 : 1 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  omega

/-- One integer Heron iteration toward `⌊√n⌋`. -/
def isqrtStep (n x : ℕ) : ℕ := (x + n / x) / 2

/-- Fast unverified candidate for `⌊√n⌋` starting from `x0` (soundness is checked at each `p` by
`checkLegAt`, so correctness does not depend on convergence properties of `approxSqrt`). -/
def approxSqrt (n x0 : ℕ) : ℕ :=
  let x1 := isqrtStep n x0
  let x2 := isqrtStep n x1
  let x3 := isqrtStep n x2
  if x3 ^ 2 ≤ n then x3 else x3 - 1

/-- Per-leg certificate check at smaller leg `p`: either `p = 0`, or `c² - p² = k²` with
`(p, k) ∈ pairs`, or `c² - p²` lies strictly between consecutive squares `k²` and `(k + 1)²`. -/
def checkLegAt (c : ℕ) (pairs : List (ℕ × ℕ)) (p : ℕ) : Bool :=
  p == 0 ||
  let rem := c ^ 2 - p ^ 2
  let k := approxSqrt rem (c - p ^ 2 / (2 * c))
  if k ^ 2 == rem then
    decide ((p, k) ∈ pairs)
  else
    decide (k ^ 2 < rem ∧ rem < (k + 1) ^ 2)

/-- Complete `O(c)` certificate that `pairs` is the exact list of ordered positive Pythagorean
decompositions `0 < p < q` of `c²`. -/
def checkPairsComplete (c B : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  decide (c ^ 2 < B ^ 2 + (B + 1) ^ 2) &&
  (List.range B).all (checkLegAt c pairs) &&
  pairs.all (fun pq => decide (0 < pq.1 ∧ pq.1 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = c ^ 2))

/-- Certificate that the half-step area products `p * q` for `(p, q) ∈ pairs` form a sum-free set. -/
def checkAreaSumFree (pairs : List (ℕ × ℕ)) : Bool :=
  let areas := pairs.map (fun pq => pq.1 * pq.2)
  areas.all (fun a => areas.all (fun b => decide (a + b ∉ areas)))

/-- Soundness of `checkPairsComplete`: characterizes all ordered positive solutions `(p, q)` to
`p² + q² = c²`. -/
theorem pythagorean_pairs_iff_of_cert {c B : ℕ} {pairs : List (ℕ × ℕ)}
    (hcert : checkPairsComplete c B pairs = true) (p q : ℕ) :
    (0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = c ^ 2) ↔ (p, q) ∈ pairs := by
  unfold checkPairsComplete at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨⟨hB, hall⟩, hvalid⟩ := hcert
  constructor
  · rintro ⟨hp, hpq, hsum⟩
    have hpB : p < B := by
      by_contra hge
      have hp_ge : B ≤ p := by omega
      have hq_ge : B + 1 ≤ q := by omega
      have hp2 : B ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
      have hq2 : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
      omega
    have hleg := hall p (List.mem_range.mpr hpB)
    unfold checkLegAt at hleg
    have hp0 : (p == 0) = false := beq_false_of_ne (by omega)
    rw [hp0, Bool.false_or] at hleg
    dsimp only at hleg
    set rem := c ^ 2 - p ^ 2
    set k := approxSqrt rem (c - p ^ 2 / (2 * c))
    have hrem : rem = q ^ 2 := by omega
    by_cases hk : k ^ 2 = rem
    · have hk_true : (k ^ 2 == rem) = true := beq_iff_eq.mpr hk
      rw [hk_true, if_pos rfl, decide_eq_true_eq] at hleg
      have hqk : q = k := nat_eq_of_sq_eq (by omega)
      subst hqk
      exact hleg
    · have hk_false : (k ^ 2 == rem) = false := beq_false_of_ne hk
      rw [hk_false] at hleg
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hleg
      rw [hrem] at hleg
      exact False.elim (not_sq_between_consecutive hleg.1 hleg.2)
  · intro hmem
    exact hvalid (p, q) hmem

/-- Bounded-leg variant (`0 < p < q < c`) of `pythagorean_pairs_iff_of_cert`. -/
theorem pythagorean_pairs_lt_iff_of_cert {c B : ℕ} {pairs : List (ℕ × ℕ)}
    (hcert : checkPairsComplete c B pairs = true) (p q : ℕ) :
    (0 < p ∧ p < q ∧ q < c ∧ p ^ 2 + q ^ 2 = c ^ 2) ↔ (p, q) ∈ pairs := by
  constructor
  · rintro ⟨hp, hpq, _, hsum⟩
    exact (pythagorean_pairs_iff_of_cert hcert p q).mp ⟨hp, hpq, hsum⟩
  · intro hmem
    obtain ⟨hp, hpq, hsum⟩ := (pythagorean_pairs_iff_of_cert hcert p q).mpr hmem
    exact ⟨hp, hpq, leg_lt_of_sq_sum hp hsum, hsum⟩

/-- Every ordered positive Pythagorean pair `(p, q)` for `c` has product `p * q` in the mapped area
list of `pairs`. -/
theorem pythagorean_area_mem_of_cert {c B : ℕ} {pairs : List (ℕ × ℕ)}
    (hcert : checkPairsComplete c B pairs = true)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = c ^ 2) :
    p * q ∈ pairs.map (fun pq => pq.1 * pq.2) := by
  have hmem := (pythagorean_pairs_iff_of_cert hcert p q).mp ⟨hp, hpq, hsum⟩
  exact List.mem_map_of_mem (f := fun pq : ℕ × ℕ => pq.1 * pq.2) hmem

/-- Soundness of `checkAreaSumFree`: no two half-step area products sum to a third. -/
theorem no_two_areas_sum_to_third_of_cert {pairs : List (ℕ × ℕ)}
    (hsumfree : checkAreaSumFree pairs = true) :
    ∀ a ∈ pairs.map (fun pq => pq.1 * pq.2),
      ∀ b ∈ pairs.map (fun pq => pq.1 * pq.2),
        a + b ∉ pairs.map (fun pq => pq.1 * pq.2) := by
  unfold checkAreaSumFree at hsumfree
  dsimp only at hsumfree
  simp only [List.all_eq_true, decide_eq_true_eq] at hsumfree
  exact hsumfree

/-- Master soundness theorem: any positive hypotenuse `c` passing `checkPairsComplete` and
`checkAreaSumFree` cannot be the center root of a `3×3` magic square of distinct positive squares. -/
theorem no_magic_square_center_of_cert {c B : ℕ} {pairs : List (ℕ × ℕ)}
    (hc : 0 < c)
    (hcert : checkPairsComplete c B pairs = true)
    (hsumfree : checkAreaSumFree pairs = true) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, _p₄, _q₄,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, -, -, -, hsum, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  have ha1 := pythagorean_area_mem_of_cert hcert h1p h1q h1c
  have ha2 := pythagorean_area_mem_of_cert hcert h2p h2q h2c
  have ha3 := pythagorean_area_mem_of_cert hcert h3p h3q h3c
  rw [hsum] at ha3
  exact no_two_areas_sum_to_third_of_cert hsumfree (p₁ * q₁) ha1 (p₂ * q₂) ha2 ha3

/-! ## Case `c = 85 = 5 × 17` (`85² = 7225`) -/

/-- Ordered positive Pythagorean decompositions of `85²`. -/
def pairs85 : List (ℕ × ℕ) := [(13, 84), (36, 77), (40, 75), (51, 68)]

private theorem cert_pairs_85 : checkPairsComplete 85 61 pairs85 = true := by decide

private theorem cert_sumfree_85 : checkAreaSumFree pairs85 = true := by decide

/-- Complete classification of ordered positive Pythagorean pairs `(p, q)` with `p² + q² = 85²`. -/
theorem pythagorean_pairs_85 (p q : ℕ) :
    (0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = 85 ^ 2) ↔
      (p, q) ∈ ([(13, 84), (36, 77), (40, 75), (51, 68)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_iff_of_cert cert_pairs_85 p q

/-- Bounded-leg version `0 < p < q < 85` of `pythagorean_pairs_85`. -/
theorem pythagorean_pairs_85_lt (p q : ℕ) :
    (0 < p ∧ p < q ∧ q < 85 ∧ p ^ 2 + q ^ 2 = 85 ^ 2) ↔
      (p, q) ∈ ([(13, 84), (36, 77), (40, 75), (51, 68)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_lt_iff_of_cert cert_pairs_85 p q

/-- Half-step area products `p * q` for `p² + q² = 85²`. -/
theorem pythagorean_area_mem_85 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = 85 ^ 2) :
    p * q ∈ ([1092, 2772, 3000, 3468] : List ℕ) :=
  pythagorean_area_mem_of_cert cert_pairs_85 hp hpq hsum

/-- **Impossibility of center `85²`.** No `3×3` magic square of distinct positive squares has center
entry `85² = 7225`. -/
theorem no_magic_square_center_85 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (85 : ℤ) ^ 2 :=
  no_magic_square_center_of_cert (by decide) cert_pairs_85 cert_sumfree_85

/-- Explicit literal variant of `no_magic_square_center_85` (`85² = 7225`). -/
theorem no_magic_square_center_7225 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 7225 := by
  intro hcen
  exact no_magic_square_center_85 S hS (by rw [hcen]; rfl)

/-! ## Case `c = 145 = 5 × 29` (`145² = 21025`) -/

/-- Ordered positive Pythagorean decompositions of `145²`. -/
def pairs145 : List (ℕ × ℕ) := [(17, 144), (24, 143), (87, 116), (100, 105)]

private theorem cert_pairs_145 : checkPairsComplete 145 103 pairs145 = true := by decide

private theorem cert_sumfree_145 : checkAreaSumFree pairs145 = true := by decide

/-- Complete classification of ordered positive Pythagorean pairs `(p, q)` with `p² + q² = 145²`. -/
theorem pythagorean_pairs_145 (p q : ℕ) :
    (0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = 145 ^ 2) ↔
      (p, q) ∈ ([(17, 144), (24, 143), (87, 116), (100, 105)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_iff_of_cert cert_pairs_145 p q

/-- Bounded-leg version `0 < p < q < 145` of `pythagorean_pairs_145`. -/
theorem pythagorean_pairs_145_lt (p q : ℕ) :
    (0 < p ∧ p < q ∧ q < 145 ∧ p ^ 2 + q ^ 2 = 145 ^ 2) ↔
      (p, q) ∈ ([(17, 144), (24, 143), (87, 116), (100, 105)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_lt_iff_of_cert cert_pairs_145 p q

/-- Half-step area products `p * q` for `p² + q² = 145²`. -/
theorem pythagorean_area_mem_145 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = 145 ^ 2) :
    p * q ∈ ([2448, 3432, 10092, 10500] : List ℕ) :=
  pythagorean_area_mem_of_cert cert_pairs_145 hp hpq hsum

/-- **Impossibility of center `145²`.** No `3×3` magic square of distinct positive squares has
center entry `145² = 21025`. -/
theorem no_magic_square_center_145 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (145 : ℤ) ^ 2 :=
  no_magic_square_center_of_cert (by decide) cert_pairs_145 cert_sumfree_145

/-- Explicit literal variant of `no_magic_square_center_145` (`145² = 21025`). -/
theorem no_magic_square_center_21025 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 21025 := by
  intro hcen
  exact no_magic_square_center_145 S hS (by rw [hcen]; rfl)

/-! ## Case `c = 185 = 5 × 37` (`185² = 34225`) -/

/-- Ordered positive Pythagorean decompositions of `185²`. -/
def pairs185 : List (ℕ × ℕ) := [(57, 176), (60, 175), (104, 153), (111, 148)]

private theorem cert_pairs_185 : checkPairsComplete 185 131 pairs185 = true := by decide

private theorem cert_sumfree_185 : checkAreaSumFree pairs185 = true := by decide

/-- Complete classification of ordered positive Pythagorean pairs `(p, q)` with `p² + q² = 185²`. -/
theorem pythagorean_pairs_185 (p q : ℕ) :
    (0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = 185 ^ 2) ↔
      (p, q) ∈ ([(57, 176), (60, 175), (104, 153), (111, 148)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_iff_of_cert cert_pairs_185 p q

/-- Bounded-leg version `0 < p < q < 185` of `pythagorean_pairs_185`. -/
theorem pythagorean_pairs_185_lt (p q : ℕ) :
    (0 < p ∧ p < q ∧ q < 185 ∧ p ^ 2 + q ^ 2 = 185 ^ 2) ↔
      (p, q) ∈ ([(57, 176), (60, 175), (104, 153), (111, 148)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_lt_iff_of_cert cert_pairs_185 p q

/-- Half-step area products `p * q` for `p² + q² = 185²`. -/
theorem pythagorean_area_mem_185 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = 185 ^ 2) :
    p * q ∈ ([10032, 10500, 15912, 16428] : List ℕ) :=
  pythagorean_area_mem_of_cert cert_pairs_185 hp hpq hsum

/-- **Impossibility of center `185²`.** No `3×3` magic square of distinct positive squares has
center entry `185² = 34225`. -/
theorem no_magic_square_center_185 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (185 : ℤ) ^ 2 :=
  no_magic_square_center_of_cert (by decide) cert_pairs_185 cert_sumfree_185

/-- Explicit literal variant of `no_magic_square_center_185` (`185² = 34225`). -/
theorem no_magic_square_center_34225 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 34225 := by
  intro hcen
  exact no_magic_square_center_185 S hS (by rw [hcen]; rfl)

/-! ## Case `c = 205 = 5 × 41` (`205² = 42025`) -/

/-- Ordered positive Pythagorean decompositions of `205²`. -/
def pairs205 : List (ℕ × ℕ) := [(45, 200), (84, 187), (123, 164), (133, 156)]

private theorem cert_pairs_205 : checkPairsComplete 205 145 pairs205 = true := by decide

private theorem cert_sumfree_205 : checkAreaSumFree pairs205 = true := by decide

/-- Complete classification of ordered positive Pythagorean pairs `(p, q)` with `p² + q² = 205²`. -/
theorem pythagorean_pairs_205 (p q : ℕ) :
    (0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = 205 ^ 2) ↔
      (p, q) ∈ ([(45, 200), (84, 187), (123, 164), (133, 156)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_iff_of_cert cert_pairs_205 p q

/-- Bounded-leg version `0 < p < q < 205` of `pythagorean_pairs_205`. -/
theorem pythagorean_pairs_205_lt (p q : ℕ) :
    (0 < p ∧ p < q ∧ q < 205 ∧ p ^ 2 + q ^ 2 = 205 ^ 2) ↔
      (p, q) ∈ ([(45, 200), (84, 187), (123, 164), (133, 156)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_lt_iff_of_cert cert_pairs_205 p q

/-- Half-step area products `p * q` for `p² + q² = 205²`. -/
theorem pythagorean_area_mem_205 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = 205 ^ 2) :
    p * q ∈ ([9000, 15708, 20172, 20748] : List ℕ) :=
  pythagorean_area_mem_of_cert cert_pairs_205 hp hpq hsum

/-- **Impossibility of center `205²`.** No `3×3` magic square of distinct positive squares has
center entry `205² = 42025`. -/
theorem no_magic_square_center_205 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (205 : ℤ) ^ 2 :=
  no_magic_square_center_of_cert (by decide) cert_pairs_205 cert_sumfree_205

/-- Explicit literal variant of `no_magic_square_center_205` (`205² = 42025`). -/
theorem no_magic_square_center_42025 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 42025 := by
  intro hcen
  exact no_magic_square_center_205 S hS (by rw [hcen]; rfl)

/-! ## Case `c = 221 = 13 × 17` (`221² = 48841`) -/

/-- Ordered positive Pythagorean decompositions of `221²`. -/
def pairs221 : List (ℕ × ℕ) := [(21, 220), (85, 204), (104, 195), (140, 171)]

private theorem cert_pairs_221 : checkPairsComplete 221 157 pairs221 = true := by decide

private theorem cert_sumfree_221 : checkAreaSumFree pairs221 = true := by decide

/-- Complete classification of ordered positive Pythagorean pairs `(p, q)` with `p² + q² = 221²`. -/
theorem pythagorean_pairs_221 (p q : ℕ) :
    (0 < p ∧ p < q ∧ p ^ 2 + q ^ 2 = 221 ^ 2) ↔
      (p, q) ∈ ([(21, 220), (85, 204), (104, 195), (140, 171)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_iff_of_cert cert_pairs_221 p q

/-- Bounded-leg version `0 < p < q < 221` of `pythagorean_pairs_221`. -/
theorem pythagorean_pairs_221_lt (p q : ℕ) :
    (0 < p ∧ p < q ∧ q < 221 ∧ p ^ 2 + q ^ 2 = 221 ^ 2) ↔
      (p, q) ∈ ([(21, 220), (85, 204), (104, 195), (140, 171)] : List (ℕ × ℕ)) :=
  pythagorean_pairs_lt_iff_of_cert cert_pairs_221 p q

/-- Half-step area products `p * q` for `p² + q² = 221²`. -/
theorem pythagorean_area_mem_221 {p q : ℕ}
    (hp : 0 < p) (hpq : p < q) (hsum : p ^ 2 + q ^ 2 = 221 ^ 2) :
    p * q ∈ ([4620, 17340, 20280, 23940] : List ℕ) :=
  pythagorean_area_mem_of_cert cert_pairs_221 hp hpq hsum

/-- **Impossibility of center `221²`.** No `3×3` magic square of distinct positive squares has
center entry `221² = 48841`. -/
theorem no_magic_square_center_221 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (221 : ℤ) ^ 2 :=
  no_magic_square_center_of_cert (by decide) cert_pairs_221 cert_sumfree_221

/-- Explicit literal variant of `no_magic_square_center_221` (`221² = 48841`). -/
theorem no_magic_square_center_48841 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 48841 := by
  intro hcen
  exact no_magic_square_center_221 S hS (by rw [hcen]; rfl)

/-! ## Unified Exclusion Summary -/

/-- Unified pure-kernel exclusion of the five smallest two-prime (`p × q`, `p < q` primes `≡ 1 (mod 4)`)
center roots after `65`: `85, 145, 185, 205, 221`. -/
theorem small_two_prime_center_exclusions (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ (85 : ℤ) ^ 2 ∧
    S.a11 ≠ (145 : ℤ) ^ 2 ∧
    S.a11 ≠ (185 : ℤ) ^ 2 ∧
    S.a11 ≠ (205 : ℤ) ^ 2 ∧
    S.a11 ≠ (221 : ℤ) ^ 2 :=
  ⟨no_magic_square_center_85 S hS,
   no_magic_square_center_145 S hS,
   no_magic_square_center_185 S hS,
   no_magic_square_center_205 S hS,
   no_magic_square_center_221 S hS⟩

end MagicSquared.Literature.SmallTwoPrimeExclusions
