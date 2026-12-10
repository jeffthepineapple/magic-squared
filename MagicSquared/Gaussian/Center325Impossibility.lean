import MagicSquared.Core.Basic
import MagicSquared.Core.Pythagorean
import MagicSquared.Certificates.CheckerSoundness
import Mathlib.Tactic.NormNum

/-!
# Pure-Kernel Impossibility of the Eight Smallest `p² * q` Center Roots (`≤ 1500`)

After prime powers `p ^ k` (excluded unconditionally in `PrimePowerImpossibility`) and semiprimes
`p * q` (excluded unconditionally in `SemiprimeCenterImpossibility`), the smallest remaining
candidate center roots `c` composed solely of primes `≡ 1 (mod 4)` with two prime factors have
exponent shape `c = p² * q` (`p ≠ q` primes `≡ 1 (mod 4)`), beginning at `c = 325 = 5² × 13`.

The eight such `p² * q` center roots below `1500` are:
* `c = 325  = 5² × 13`  (`325²  = 105625`)
* `c = 425  = 5² × 17`  (`425²  = 180625`, center of Bremner's 1999 `7`-of-`9` magic square)
* `c = 725  = 5² × 29`  (`725²  = 525625`)
* `c = 845  = 5  × 13²` (`845²  = 714025`)
* `c = 925  = 5² × 37`  (`925²  = 855625`)
* `c = 1025 = 5² × 41`  (`1025² = 1050625`)
* `c = 1325 = 5² × 53`  (`1325² = 1755625`)
* `c = 1445 = 5  × 17²` (`1445² = 2088025`)

Each `c = p² * q` admits exactly `7` ordered positive Pythagorean pairs `0 < r < s` with
`r² + s² = c²`. Using `CheckerSoundness.pythagoreanAreas` (the verified `O(c)` two-pointer circle
scan) and pure kernel `decide` (zero `native_decide`), we evaluate all `8` half-step area lists
`pythagoreanAreas c` and verify that **every one of the eight `7`-element half-step sets is
sum-free** (`a + b ∉ pythagoreanAreas c`).

By `four_pythagorean_triangles_of_magic` and `mem_pythagoreanAreas_of_legs`, sum-freeness rules out
**all** `3 × 3` magic squares of distinct positive squares (both primitive and non-primitive!) at
every `c ∈ {325, 425, 725, 845, 925, 1025, 1325, 1445}` without needing separate divisor splits,
and simultaneously certifies `checkCenterCandidate c = false` for each `c`. In particular,
`no_magic_square_center_425` proves that Bremner's `c = 425` (`M = 541875`) `7`-of-`9` magic square
has **no** full `9`-of-`9` sibling sharing its center or magic sum.
-/

namespace MagicSquared.Gaussian.Center325Impossibility

open MagicSquared.Certificates

/-! ## Sum-Free Area Soundness Bridge -/

/-- Decidable check that no two elements of `areas` sum to an element of `areas`. -/
def isSumFreeAreas (areas : List ℕ) : Bool :=
  areas.all fun a => areas.all fun b => decide (a + b ∉ areas)

/-- If `pythagoreanAreas c = areas` and `areas` is sum-free, then **no** `3 × 3` magic square of
`9` distinct positive squares (primitive or scaled) can have center entry `(c : ℤ) ^ 2`. -/
theorem no_magic_square_of_pythagoreanAreas_sumFree {c : ℕ} {areas : List ℕ}
    (hc : 0 < c)
    (hareas : pythagoreanAreas c = areas)
    (hsf : isSumFreeAreas areas = true) :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  intro S hS hcen
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, _p₄, _q₄,
      ⟨h1p, h1q, h1c⟩, ⟨h2p, h2q, h2c⟩, ⟨h3p, h3q, h3c⟩, -, -, -, hsum, -⟩ :=
    four_pythagorean_triangles_of_magic S hS c hc hcen
  have ha1 : p₁ * q₁ ∈ areas := hareas ▸ mem_pythagoreanAreas_of_legs h1p h1q h1c
  have ha2 : p₂ * q₂ ∈ areas := hareas ▸ mem_pythagoreanAreas_of_legs h2p h2q h2c
  have ha3 : p₃ * q₃ ∈ areas := hareas ▸ mem_pythagoreanAreas_of_legs h3p h3q h3c
  rw [hsum] at ha3
  unfold isSumFreeAreas at hsf
  simp only [List.all_eq_true, decide_eq_true_eq] at hsf
  exact hsf (p₁ * q₁) ha1 (p₂ * q₂) ha2 ha3

/-- Primitive specialization from `checkCenterCandidate c = false`. -/
theorem not_magic_primitive_of_center_eq {c : ℕ}
    (hcheck : checkCenterCandidate c = false)
    (R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = c) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_check_false R (hr ▸ hcheck) hpos hprim

/-! ## 1. Center `c = 325 = 5² × 13` (`325² = 105625`) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 325²`. -/
theorem pythagoreanAreas_325 :
    pythagoreanAreas 325 = [51612, 50700, 46200, 37500, 28392, 25200, 11628] := by
  decide

theorem checkCenterCandidate_325 : checkCenterCandidate 325 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_325]; decide

theorem not_magic_primitive_center_325 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 325) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_325 R hpos hprim hr

/-- **Impossibility of center `325²` (`5² × 13`, smallest `p² * q` candidate).** -/
theorem no_magic_square_center_325 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (325 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_325 (by decide)

theorem no_magic_square_center_105625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 105625 := by
  intro hcen; exact no_magic_square_center_325 S hS (by norm_num [hcen])

/-! ## 2. Center `c = 425 = 5² × 17` (`425² = 180625`, Bremner's 7-of-9 Center) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 425²`. -/
theorem pythagoreanAreas_425 :
    pythagoreanAreas 425 = [90288, 86700, 75000, 69300, 48552, 36192, 27300] := by
  decide

theorem checkCenterCandidate_425 : checkCenterCandidate 425 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_425]; decide

theorem not_magic_primitive_center_425 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 425) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_425 R hpos hprim hr

/-- **Impossibility of center `425²` (`5² × 17`).** Proves that Bremner's `c = 425` `7`-of-`9`
magic square of squares has no `9`-of-`9` sibling with center `425² = 180625`. -/
theorem no_magic_square_center_425 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (425 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_425 (by decide)

theorem no_magic_square_center_180625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 180625 := by
  intro hcen; exact no_magic_square_center_425 S hS (by norm_num [hcen])

/-- Nonexistence of any `9`-of-`9` magic square of squares at Bremner's center `425² = 180625`. -/
theorem not_exists_magic_square_bremner_center :
    ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S ∧ S.a11 = (425 : ℤ) ^ 2 := by
  rintro ⟨S, hS, hcen⟩
  exact no_magic_square_center_425 S hS hcen

/-- **No `9`-of-`9` sibling at Bremner's magic sum `541875 = 3 × 425²`.** -/
theorem no_magic_square_bremner_magic_sum_541875 (S : Square3x3)
    (hS : IsMagicSquareOfSquares S) : ¬ IsMagicSum S 541875 := by
  intro hM
  have h3 : (541875 : ℤ) = 3 * S.a11 := magic_sum_eq_three_center S 541875 hM
  have ha11 : S.a11 = (425 : ℤ) ^ 2 := by norm_num at h3 ⊢; omega
  exact no_magic_square_center_425 S hS ha11

/-! ## 3. Center `c = 725 = 5² × 29` (`725² = 525625`) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 725²`. -/
theorem pythagoreanAreas_725 :
    pythagoreanAreas 725 = [262500, 252300, 228228, 214452, 141288, 85800, 61200] := by
  decide

theorem checkCenterCandidate_725 : checkCenterCandidate 725 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_725]; decide

theorem not_magic_primitive_center_725 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 725) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_725 R hpos hprim hr

/-- **Impossibility of center `725²` (`5² × 29`).** -/
theorem no_magic_square_center_725 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (725 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_725 (by decide)

theorem no_magic_square_center_525625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 525625 := by
  intro hcen; exact no_magic_square_center_725 S hS (by norm_num [hcen])

/-! ## 4. Center `c = 845 = 5 × 13²` (`845² = 714025`) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 845²`. -/
theorem pythagoreanAreas_845 :
    pythagoreanAreas 845 = [357000, 342732, 312312, 253500, 170352, 102828, 97092] := by
  decide

theorem checkCenterCandidate_845 : checkCenterCandidate 845 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_845]; decide

theorem not_magic_primitive_center_845 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 845) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_845 R hpos hprim hr

/-- **Impossibility of center `845²` (`5 × 13²`).** -/
theorem no_magic_square_center_845 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (845 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_845 (by decide)

theorem no_magic_square_center_714025 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 714025 := by
  intro hcen; exact no_magic_square_center_845 S hS (by norm_num [hcen])

/-! ## 5. Center `c = 925 = 5² × 37` (`925² = 855625`) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 925²`. -/
theorem pythagoreanAreas_925 :
    pythagoreanAreas 925 = [410700, 402948, 397800, 262500, 250800, 229992, 39732] := by
  decide

theorem checkCenterCandidate_925 : checkCenterCandidate 925 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_925]; decide

theorem not_magic_primitive_center_925 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 925) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_925 R hpos hprim hr

/-- **Impossibility of center `925²` (`5² × 37`).** -/
theorem no_magic_square_center_925 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (925 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_925 (by decide)

theorem no_magic_square_center_855625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 855625 := by
  intro hcen; exact no_magic_square_center_925 S hS (by norm_num [hcen])

/-! ## 6. Center `c = 1025 = 5² × 41` (`1025² = 1050625`) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 1025²`. -/
theorem pythagoreanAreas_1025 :
    pythagoreanAreas 1025 = [518700, 504300, 444912, 392700, 282408, 225000, 65472] := by
  decide

theorem checkCenterCandidate_1025 : checkCenterCandidate 1025 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_1025]; decide

theorem not_magic_primitive_center_1025 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 1025) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_1025 R hpos hprim hr

/-- **Impossibility of center `1025²` (`5² × 41`).** -/
theorem no_magic_square_center_1025 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (1025 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_1025 (by decide)

theorem no_magic_square_center_1050625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 1050625 := by
  intro hcen; exact no_magic_square_center_1025 S hS (by norm_num [hcen])

/-! ## 7. Center `c = 1325 = 5² × 53` (`1325² = 1755625`) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 1325²`. -/
theorem pythagoreanAreas_1325 :
    pythagoreanAreas 1325 = [872508, 842700, 787500, 592800, 471912, 455532, 151800] := by
  decide

theorem checkCenterCandidate_1325 : checkCenterCandidate 1325 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_1325]; decide

theorem not_magic_primitive_center_1325 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 1325) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_1325 R hpos hprim hr

/-- **Impossibility of center `1325²` (`5² × 53`).** -/
theorem no_magic_square_center_1325 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (1325 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_1325 (by decide)

theorem no_magic_square_center_1755625 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 1755625 := by
  intro hcen; exact no_magic_square_center_1325 S hS (by norm_num [hcen])

/-! ## 8. Center `c = 1445 = 5 × 17²` (`1445² = 2088025`) -/

set_option maxRecDepth 8000 in
/-- Exact `7`-element list of half-step areas `p * q` for `0 < p < q` with `p² + q² = 1445²`. -/
theorem pythagoreanAreas_1445 :
    pythagoreanAreas 1445 = [1002252, 966000, 867000, 801108, 650628, 315588, 109668] := by
  decide

theorem checkCenterCandidate_1445 : checkCenterCandidate 1445 = false := by
  unfold checkCenterCandidate; rw [pythagoreanAreas_1445]; decide

theorem not_magic_primitive_center_1445 (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive) (hr : R.r11 = 1445) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_center_eq checkCenterCandidate_1445 R hpos hprim hr

/-- **Impossibility of center `1445²` (`5 × 17²`).** -/
theorem no_magic_square_center_1445 :
    ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (1445 : ℤ) ^ 2 :=
  no_magic_square_of_pythagoreanAreas_sumFree (by decide) pythagoreanAreas_1445 (by decide)

theorem no_magic_square_center_2088025 (S : Square3x3) (hS : IsMagicSquareOfSquares S) :
    S.a11 ≠ 2088025 := by
  intro hcen; exact no_magic_square_center_1445 S hS (by norm_num [hcen])

/-! ## Unified Eight-Center `p² * q` Summary (`c ≤ 1500`) -/

/-- The eight `c = p² * q` (`p ≠ q` primes `≡ 1 (mod 4)`) candidate center roots up to `1500`. -/
def p2qCentersLe1500 : List ℕ := [325, 425, 725, 845, 925, 1025, 1325, 1445]

/-- Pure-kernel `checkCenterCandidate c = false` across all eight `p² * q` centers `≤ 1500`. -/
theorem checkCenterCandidate_p2q_centers :
    ∀ c ∈ ([325, 425, 725, 845, 925, 1025, 1325, 1445] : List ℕ),
      checkCenterCandidate c = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact checkCenterCandidate_325
  · exact checkCenterCandidate_425
  · exact checkCenterCandidate_725
  · exact checkCenterCandidate_845
  · exact checkCenterCandidate_925
  · exact checkCenterCandidate_1025
  · exact checkCenterCandidate_1325
  · exact checkCenterCandidate_1445

/-- No primitive `3 × 3` magic square of squares has center root `R.r11` among the eight `p² * q`
centers `{325, 425, 725, 845, 925, 1025, 1325, 1445}`. -/
theorem not_magic_primitive_p2q_centers (R : RootSquare3x3)
    (hpos : R.AllPos) (hprim : R.IsPrimitive)
    (hmem : R.r11 ∈ ([325, 425, 725, 845, 925, 1025, 1325, 1445] : List ℕ)) :
    ¬ IsMagicSquareOfSquares R.toSquare :=
  not_magic_primitive_of_check_false R (checkCenterCandidate_p2q_centers R.r11 hmem) hpos hprim

/-- **Unified unconditional exclusion of all eight `p² * q` centers `≤ 1500`.**
No `3 × 3` magic square of `9` distinct positive squares (primitive or non-primitive) has center
`(c : ℤ) ^ 2` for any `c ∈ {325, 425, 725, 845, 925, 1025, 1325, 1445}`. -/
theorem no_magic_square_p2q_centers :
    ∀ c ∈ ([325, 425, 725, 845, 925, 1025, 1325, 1445] : List ℕ),
      ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ (c : ℤ) ^ 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact no_magic_square_center_325
  · exact no_magic_square_center_425
  · exact no_magic_square_center_725
  · exact no_magic_square_center_845
  · exact no_magic_square_center_925
  · exact no_magic_square_center_1025
  · exact no_magic_square_center_1325
  · exact no_magic_square_center_1445

end MagicSquared.Gaussian.Center325Impossibility
