# Adversarial Mathematical Review: Divisions 3–8 (`Gaussian`, `Elliptic`, `Geometry`, `Descent`, `Certificates`, `Literature`)

- **Reviewer**: `d7910-6` (Card 9E, Division 9 — Adversarial Mathematical Reviewer for Divisions 3, 4, 5, 6, 7, 8)
- **Reporting to**: `@lead-9`, `@coordinator`
- **Audit Scope**: All `.lean` files in `MagicSquared/{Gaussian,Elliptic,Geometry,Descent,Certificates,Literature}/` (53 modules on disk at audit snapshot — **51 `VERIFIED` & SHA-256 frozen** + 2 clean Descent modules in the gate queue — plus Division 7 shard integration template), cross-checked line-by-line against `orchestrator/swarm/PROTOCOL.md`, `MagicSquared/Core/{Basic,Lucas,Primitive,Pythagorean}.lean`, task specifications (`#3`, `#4`, `#5`, `#9`, `#10`, `#11`, `#19`, `#20`, `#21`), and `telemetry/verifications.jsonl`.
- **Overall Verdict**: **PASS (`VERIFIED` STATEMENT FIDELITY — ZERO TRIVIALIZED OR VACUOUS THEOREMS, ZERO `65 ≤ c` GAP IN `CheckerSoundness.lean`)**

---

## 1. Executive Summary

| Division / Metric | Count / Gate Status | Audit Verdict & Notes |
| :--- | :--- | :--- |
| **Div 3: `MagicSquared/Gaussian/`** | **13 / 13 files** (**13 `VERIFIED`**) | **100% `VERIFIED` & frozen.** Milestone A (`PrimePowerImpossibility`), `SingleSplitPrimeImpossibility` (`ω_{1 mod 4}(c) ≥ 2`, `65 ≤ c`), `Center65Impossibility`, `TwoPrimeAreaIdentities`, `TwoPrimeValuationRigidity` all exact. (*Bonus card `SemiprimeCenterImpossibility` newly assigned to `d3a-9` at `#115`.*) |
| **Div 4: `MagicSquared/Elliptic/`** | **11 / 11 files** (**11 `VERIFIED`**) | **100% `VERIFIED` & frozen.** Full `E_d` correspondence, 2-torsion, scaling, Bachet duplication, 2-coverings, genus-5 system, area-product, height bounds (`125 ≤ c`, `15625 ≤ X`), cross-ratio, Fermat `d = 1, 2`, 3-AP rational bijection. |
| **Div 5: `MagicSquared/Geometry/`** | **10 / 11 files** (**10 `VERIFIED`**; 1 pending) | `NoBimagic3x3`, `MultiplicativeMagicSquares`, `FourCenterLinesSolved`, `LoShuUniqueness`, `SixQuadricsVariety`, `DegenerateClassification`, `CentralCrossInfiniteFamily`, `PerimeterSumIdentities`, `AntipodalPairs`, `PowerSumHierarchy` all `VERIFIED`. (`HourglassInfiniteFamily` pending `d5-7`.) |
| **Div 6: `MagicSquared/Descent/`** | **12 / 12 files** (**10 `VERIFIED`**, 2 gating) | **100% Complete on disk.** `FermatDiffFourth`, `NoSquareStep`, `NoDoubleSquareStep`, `NoOppositeFourthPowers`, `MagicSquareOfFourthPowersImpossible`, `MinimumEntryEdgeOnly`, `NoSharedPythagoreanLeg`, `NonNegativeSquaresPrimePower`, `RootRatioBounds`, `CoprimeStepGCD` (`VERIFIED`), plus `SquarefreeCoreBounds` (`120 ≤ d`) & `StepRatioObstructions` (clean, gating). |
| **Div 7: `MagicSquared/Certificates/`** | **1 file `VERIFIED`** (`CheckerSoundness`) + `d9b-1` draft | **`CheckerSoundness.lean` `VERIFIED` & frozen (`sha256: a4990d36...`).** Unconditional `checkCenterCandidate` (NO `c < 65` shortcut) and unconditional `checkCenterCandidate_sound` (NO `65 ≤ c` gap), standard axioms only. Shards `Shard01..10` unlocked! |
| **Div 8: `MagicSquared/Literature/`** | **6 / 8 files** (**6 `VERIFIED`**; 2 pending) | `ParkerSquare`, `RepeatedEightLines`, `EulerSemiMagic`, `SallowsSevenLines`, `BremnerSevenSquares`, `SmallTwoPrimeExclusions` (`85, 145, 185, 205, 221` via pure `decide`) all `VERIFIED`. (`MorgensternBremnerParam`, `SharpnessSynthesis` in progress.) |
| **Total `.lean` modules audited** | **53 modules** (~17,000 LOC) | **51 `VERIFIED` + 2 clean in serialized gate queue** |
| **Trivialized / vacuous / weakened theorems** | **0** | Canonical `IsMagicSquareOfSquares`, `RootSquare3x3`, `lucasSquare` imported and used unaltered throughout |
| **Axiom purity (`verifications.jsonl`)** | **51 / 51 `VERIFIED` clean** | Every `VERIFIED` module uses strictly `⊆ {Classical.choice, Quot.sound, propext}`; zero `Lean.ofReduceBool`, zero `sorryAx` |
| **SHA-256 freeze integrity** | **51 / 51 exact match (`sha_ok=True`)** | Zero post-gate tampering on any frozen module |
| **Forbidden tokens / banned imports** | **0** across all 53 files | Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`, `skipKernelTC`, `native_decide`, `maxHeartbeats 0`, or broad `import Mathlib` / `import Mathlib.Tactic` |

---

## 2. Priority Audit: `MagicSquared/Certificates/CheckerSoundness.lean` & Division 7 Pipeline

Per Card 9E's primary adversarial directive, we conducted a dedicated line-by-line audit of [CheckerSoundness.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Certificates/CheckerSoundness.lean) (`d6a-8`, 272 lines, **`VERIFIED`** in `telemetry/verifications.jsonl` with `sha256: a4990d362a3d91ba52707d4b2524f0d071dab6a46b4bef9ebb89ae5542597195` and standard axioms `["Classical.choice", "Quot.sound", "propext"]`) and the downstream certificate consumer [BoundedImpossibilityDraft.lean](file:///home/dill/.t3/projects/magic-squared/scratch/d9b-1/BoundedImpossibilityDraft.lean) (`d9b-1`).

### 2.1 Verification of Zero `65 ≤ c` / `c < 65` Gap
1. **Computable Sieve Definition (`CheckerSoundness.lean:36-63`)**:
   - `collectAreasLoop (cc p q : ℕ) (acc : List ℕ) : ℕ → List ℕ` implements a structurally recursive `O(c)` two-pointer scan over `p < q` with fuel `2 * c` (`pythagoreanAreas c := collectAreasLoop (c * c) 1 (c - 1) [] (2 * c)`), avoiding `WellFounded.fix` closures so both pure-kernel `decide` (`c = 0, 1, 65`) and compiled shard evaluation (`Shard01..10`) execute rapidly.
   - `checkCenterCandidate (c : ℕ) : Bool` checks **only** modular necessary conditions proved unconditional on primitive magic squares:
     ```lean
     if c % 4 != 1 || c % 3 == 0 || c % 7 == 0 || c % 11 == 0 || c % 19 == 0 || c % 23 == 0 then
       false
     else
       let areas := pythagoreanAreas c
       areas.any fun a1 =>
         areas.any fun a2 =>
           decide (a2 < a1) && areas.contains (a1 + a2) && areas.contains (a1 - a2)
     ```
   - **Finding**: There is **NO `if c < 65 then false` shortcut** anywhere in `checkCenterCandidate` or `pythagoreanAreas`. All five modulus checks (`3, 7, 11, 19, 23`) are primes `≡ 3 (mod 4)`, each discharged directly from `primitive_center_primes_one_mod_four` via `mod_ne_zero_of_prime_three_mod_four`, and every surviving `c ≡ 1 (mod 4)` (including `c = 1, 5, 13, 17, 25, …, 61, 65`) is genuinely evaluated by `collectAreasLoop` (`checkCenterCandidate_zero`, `checkCenterCandidate_one`, `checkCenterCandidate_65` are even proved in-file by `rfl`/`decide`).
2. **Unconditional Soundness Signature (`CheckerSoundness.lean:167-169`)**:
   ```lean
   theorem checkCenterCandidate_sound (R : RootSquare3x3)
       (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare) :
       checkCenterCandidate R.r11 = true
   ```
   - **Finding**: **Zero hidden `65 ≤ R.r11` or `ω(c) ≥ 2` hypothesis.** The hypotheses `(R : RootSquare3x3) (hpos : R.AllPos) (hprim : R.IsPrimitive) (hmagic : IsMagicSquareOfSquares R.toSquare)` match the exact existential witness produced by `MagicSquared.Core.Primitive.exists_primitive_divisor_of_magic`.
3. **`ℕ` Truncating Subtraction & Two-Pointer Fuel Safety in `CheckerSoundness.lean`**:
   - In `mem_collectAreasLoop_of_target` (`L77-138`) and `mem_pythagoreanAreas_of_legs` (`L142-153`): from `0 < p`, `p < q`, and `p ^ 2 + q ^ 2 = c ^ 2`, the proof establishes `1 ≤ p`, `q < c` (`c ≥ 2`, so `q ≤ c - 1` with zero underflow), and `(p - 1) + ((c - 1) - q) < 2 * c`. Every recursive step strictly decreases `(p₀ - p) + (q - q₀) < fuel` while preserving `p ≤ p₀` and `q₀ ≤ q` via `Nat.mul_self_lt_mul_self`.
   - In `checkCenterCandidate_sound` (`L200-221`): `four_pythagorean_triangles_of_magic` gives `p₁ * q₁ ≠ p₂ * q₂` (`d12`) and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁`. On each branch of `lt_or_gt_of_ne d12`, strict positivity `0 < p₄ * q₄` (`Nat.mul_pos h4p (lt_trans h4p h4q)`) rules out the underflowing `ℕ` subtraction branch (`0 = p₄ * q₄` contradiction), proving `a1 - a2 = p₄ * q₄ ∈ pythagoreanAreas R.r11` with `a2 < a1`.
4. **General Scaling Lift (`center_gt_of_check_range_false`, `L235-259`)**:
   - Lifts `(∀ k : ℕ, 1 ≤ k → k ≤ B → checkCenterCandidate k = false)` to `B < c` for **arbitrary** (possibly non-primitive) `S : Square3x3` satisfying `IsMagicSquareOfSquares S` and `S.a11 = (c : ℤ) ^ 2`, using `exists_primitive_divisor_of_magic S hS` (`g * R.r11 = c` with `0 < g` and `0 < R.r11`, so `1 ≤ R.r11 ≤ c ≤ B` yields a contradiction).
5. **Pure-Kernel Proof Strategy**:
   - `CheckerSoundness.lean` contains **zero `native_decide`** and **zero `#eval`** commands, ensuring its gate record in `telemetry/verifications.jsonl` is `VERIFIED` (standard axioms only), isolating `Lean.ofReduceBool` (`CERTIFIED`) strictly to `Shard01..10.lean` and `BoundedImpossibility.lean` as mandated by `PROTOCOL.md` §3–4.
6. **Contiguity of Shard Intervals (`BoundedImpossibilityDraft.lean:13-45`)**:
   - Inspected `d9b-1`'s pre-verified integration logic: the 10 shard intervals `[1, 5000]`, `[5001, 10000]`, `[10001, 15000]`, `[15001, 20000]`, `[20001, 25000]`, `[25001, 30000]`, `[30001, 35000]`, `[35001, 40000]`, `[40001, 45000]`, `[45001, 50000]` partition `[1, 50000]` with **zero off-by-one boundary gaps**, chaining via `by_cases` + `omega` to `50000 < R.r11`, `2500000000 < S.a11`, and `7500000000 < M`.

---

## 3. Cross-Cutting Adversarial Audit of Subtle Mathematical Pitfalls

Beyond mechanical token checks, we audited all 52 files for domain-specific mathematical traps:

1. **`ℕ` Subtraction Truncation in Fermat Infinite Descent (`FermatDiffFourth.lean`, `StepRatioObstructions.lean`)**:
   - In [FermatDiffFourth.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/FermatDiffFourth.lean#L244-L285), `not_fermat_diff_42 (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a ^ 4 - b ^ 4 ≠ c ^ 2` is proved over `ℤ` (where subtraction never truncates), and `not_fermat_diff_42_nat (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a ^ 4 - b ^ 4 ≠ c ^ 2` is safe even when `a ≤ b` because `hc : c ≠ 0` forces `c ^ 2 > 0` whereas `a ^ 4 - b ^ 4 = 0` in `ℕ`. Furthermore, `not_fourth_eq_fourth_add_sq_nat : b ^ 4 + c ^ 2 ≠ a ^ 4` is also provided subtraction-free.
   - In [StepRatioObstructions.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/StepRatioObstructions.lean#L110-L142), `not_natAbs_fourth_diff_eq_sq` works on `((a : ℤ) ^ 4 - (b : ℤ) ^ 4).natAbs ≠ z ^ 2` and splits `a < b` vs `b < a` before casting to `ℕ`, completely avoiding truncation.
2. **Brahmagupta–Fibonacci Sign Convention on Two-Prime Areas (`TwoPrimeAreaIdentities.lean`)**:
   - In [TwoPrimeAreaIdentities.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/TwoPrimeAreaIdentities.lean#L45-L125), `P₄ = a₁*a₂ + b₁*b₂` and `Q₄ = a₁*b₂ - b₁*a₂` give `P₄*Q₄ = a₂*b₂*(a₁² - b₁²) - a₁*b₁*(a₂² - b₂²)` (the negative of `b₁*a₂ - a₁*b₂`), which swaps `+` and `-` relative to the informal prose in `div3.md`: `(P₃*Q₃) + (P₄*Q₄) = 2*a₂*b₂*(a₁² - b₁²)` and `(P₃*Q₃) - (P₄*Q₄) = 2*a₁*b₁*(a₂² - b₂²)`. Worker `d3a-9` caught this sign convention explicitly, proved the exact algebraic identities, and proved `two_prime_areas_no_four_sum_diff` and `no_magic_square_of_areas_mem_two_prime` across **all 24 area-assignment permutations** and both signs of `Q₄` (`|Q₄|`), leaving zero gap.
3. **`padicValNat` Junk Value at `0` (`PrimePowerImpossibility.lean`, `TwoPrimeValuationRigidity.lean`)**:
   - `vp p d := padicValNat p d.natAbs` evaluates to `0` at `d = 0`. Both [PrimePowerImpossibility.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/PrimePowerImpossibility.lean#L458-L533) and [TwoPrimeValuationRigidity.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/TwoPrimeValuationRigidity.lean#L76-L93) extract `u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ u - v ≠ 0` from `lucas_four_steps_distinct` (`AllDistinct`) before invoking any `vp` divisibility equivalence (`pow_dvd_iff_le_vp hr hd`) or `odd_prime_valuation_three_min`.
4. **Rational Division-by-Zero & Basepoint Degeneracy in `Elliptic/`**:
   - In [DuplicationFormula.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/DuplicationFormula.lean#L44-L165), `X2 d X Y = ((X ^ 2 + d ^ 2) / (2 * Y)) ^ 2` is accompanied by explicit `(hY : Y ≠ 0)` hypotheses on every curve-membership, chord-tangent, and 3-AP theorem (`duplication_on_curve`, `X2_eq_chord_tangent`, `Y2_eq_chord_tangent`, `X2_three_ap_squares`).
   - In [ThreeAPParametrization.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/ThreeAPParametrization.lean#L261-L382), the rational inverse `ratParamInv x y z = (x - z) / (x + z + 2 * y)` is backed by the exact tangent-line identity `2 * y * (x + z + 2 * y) = (x + y) ^ 2 + (z + y) ^ 2`, proving `x + z + 2 * y ≠ 0` whenever `x + y ≠ 0 ∨ z + y ≠ 0`, and proving the full projective dichotomy `quadric_dichotomy_rat` (`(x, z) = (-y, -y)` at `t = ∞` or `∃! t : ℚ`).
5. **Pure-Kernel `O(c)` Certificate Soundness Without Trusting Heuristic Root-Finding (`SmallTwoPrimeExclusions.lean`)**:
   - In [SmallTwoPrimeExclusions.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Literature/SmallTwoPrimeExclusions.lean#L77-L136), `approxSqrt` computes a 3-step Heron candidate `k`, and `checkLegAt` verifies **either** `k ^ 2 == c ^ 2 - p ^ 2` with `(p, k) ∈ pairs` **or** `k ^ 2 < c ^ 2 - p ^ 2 < (k + 1) ^ 2` (`not_sq_between_consecutive`), up to `B` satisfying `c ^ 2 < B ^ 2 + (B + 1) ^ 2`. Thus soundness (`pythagorean_pairs_iff_of_cert`) does not rely on any unproved convergence bound for Heron's method and compiles in 5.0s via pure `decide` (zero `native_decide`).
6. **Sharpness Witnesses Explicitly Negate `IsMagicSquareOfSquares`**:
   - Every near-miss or relaxed witness across Divisions 5 and 8 (`fourCenterLinesSquare`, `loShuPowersOfFour`, `loShu`, `latinThreeAPSquare`, `parkerSquare`, `repeatedEightLineSquare`, `eulerSemiMagicSquare`, `sevenOfEightLinesSquare`, `bremnerSevenSquares`) proves both the positive relaxed property **and** the explicit failure of the dropped constraint (`¬ IsMagicSquareOfSquares`, `¬ IsMagicSum`, `¬ AllDistinct`, or `¬ AllPositiveSquares`), preventing vacuous existential claims.

---

## 4. Division-by-Division Module Audit

### 4.1 Division 3: `MagicSquared/Gaussian/` (13 / 13 Modules `VERIFIED` & Frozen)

| Card | Worker | Module | Status | Lines | Pub Decls | Statement Fidelity & Proof Audit |
| :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| 3A | `d3a-1` | [GaussianUnits.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/GaussianUnits.lean) | `VERIFIED` | 83 | 6 | **PASS.** Proves `z.norm = 1` iff `z ∈ {1, -1, i, -i}`, first-octant associate uniqueness `gaussian_associated_pos_eq`, `gaussian_associated_pos_re_im`, and `gaussian_not_associated_swap`. |
| 3B | `d3a-2` | [PurePowerCoprime.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/PurePowerCoprime.lean) | `VERIFIED` | 255 | 13 | **PASS.** Proves `Prime π` in `GaussianInt` when `π.norm` is prime, non-associate conjugation `¬ Associated π (star π)` for odd split primes, and `Nat.Coprime (π^k).re.natAbs (π^k).im.natAbs` (`gaussian_pow_parts_coprime`). |
| 3C | `d3a-3` | [PrimePowerImpossibility.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/PrimePowerImpossibility.lean) | `VERIFIED` | 551 | 5 | **PASS (Milestone A).** Proves `no_magic_square_prime_power_center : ∀ (p k : ℕ), Nat.Prime p → ∀ S : Square3x3, IsMagicSquareOfSquares S → S.a11 ≠ ((p ^ k : ℕ) : ℤ) ^ 2` unconditionally (`k = 0` via `CenterOne`/bounds, `p = 2` & `p % 4 = 3` via `PrimeMod4` primitive descent, `p % 4 = 1` via `GaussianInt` UFD classification of `A² + B² = p^{2k}` + injectivity of `vp p (2AB) = 2s` + `odd_prime_valuation_not_all_distinct`). |
| 3D | `d3a-4` | [PrimeCenterDirect.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/PrimeCenterDirect.lean) | `VERIFIED` | 279 | 2 | **PASS.** Direct `GaussianInt` UFD proof (independent of `Ultrametric`) of `pythagorean_legs_prime_hypotenuse_unique` and `no_magic_square_prime_center`. |
| 3E | `d3a-5` | [MinFourRepresentations.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/MinFourRepresentations.lean) | `VERIFIED` | 309 | 16 | **PASS.** Proves `min_four_ordered_representations` (`≥ 4` ordered pairs `0 < p < q` with `p² + q² = c²`), `min_thirty_two_non_axial_lattice_points`, and `min_thirty_six_circle_lattice_points` (`≥ 36` integer points on `x² + y² = c²`). |
| 3F | `d3a-6` | [InertCenterNoAP.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/InertCenterNoAP.lean) | `VERIFIED` | 150 | 6 | **PASS.** Proves `inert_center_three_ap_trivial` (`x² + z² = 2c² ⇒ x = c ∧ z = c` when all odd prime divisors of `c` are `3 mod 4`), `no_magic_square_inert_center`, and `exists_split_prime_dvd_center`. |
| 3G | `d3a-7` | [CenterOneImpossibility.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/CenterOneImpossibility.lean) | `VERIFIED` | 131 | 11 | **PASS.** Elementary proof of `no_magic_square_center_one`, `no_magic_square_center_le_five`, and `magic_square_center_ge_thirty_six` (`36 ≤ S.a11`). |
| 3H | `d3a-8` | [Center65Impossibility.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/Center65Impossibility.lean) | `VERIFIED` | 156 | 7 | **PASS.** Pure-kernel `decide` proof of `pythagorean_pairs_65` (`[(16,63), (25,60), (33,56), (39,52)]`), sum-free half-steps `[1008, 1500, 1848, 2028]`, and `no_magic_square_center_65` / `no_magic_square_center_4225`. |
| 3I | `d3a-9` | [TwoPrimeAreaIdentities.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/TwoPrimeAreaIdentities.lean) | `VERIFIED` | 413 | 33 | **PASS.** Proves `four_two_prime_sq_sums`, `area_P₃_Q₃_add_P₄_Q₄`, `area_P₃_Q₃_sub_P₄_Q₄`, `area_sq_diff_P₁_P₂`, `two_prime_areas_no_four_sum_diff`, and `no_magic_square_of_areas_mem_two_prime` (`c = p * q` two-factor impossibility). |
| 3J | `d3a-10` | [BrahmaguptaFibonacci.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/BrahmaguptaFibonacci.lean) | `VERIFIED` | 316 | 43 | **PASS.** Complete `ℤ` Brahmagupta–Fibonacci toolkit: two-sign compositions, area sum/diff identities, `composed_legs_distinct_iff`, and `composed_strict_ordered_distinct`. |
| 3K | `d3a-11` | [StepProductDivisor.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/StepProductDivisor.lean) | `VERIFIED` | 182 | 9 | **PASS.** Combines `Mod16`/`TwoAdicValuations` (`8192`), `Mod9` (`81`), and `Mod5` (`5`) to prove `3317760 ∣ u * v * (u + v) * (u - v)` for both primitive and general `IsMagicSquareOfSquares`. |
| 3L | `d346b-1` | [SingleSplitPrimeImpossibility.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/SingleSplitPrimeImpossibility.lean) | `VERIFIED` | 281 | 18 | **PASS.** Proves `no_magic_square_at_most_one_prime_one_mod_four` (`∃ p₁ ≠ p₂` primes `≡ 1 mod 4` dividing `c`), `no_magic_square_no_prime_one_mod_four`, `center_root_ge_65`, `center_root_gt_65`, `center_entry_gt_4225`, and `primitive_center_root_ge_85`. |
| 3M | `d346b-2` | [TwoPrimeValuationRigidity.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Gaussian/TwoPrimeValuationRigidity.lean) | `VERIFIED` | 567 | 23 | **PASS.** Proves dual `(p, q)` ultrametric 3-minimum law on `c = p * q`, valuation jump `vp ≠ 1`, prime mutual exclusion `vp p d = 0 ∨ vp q d = 0`, `two_prime_unconditional_min_zero_or`, and `≥ 3` coprime steps (`two_prime_valuation_rigidity`). |

---

### 4.2 Division 4: `MagicSquared/Elliptic/` (11 / 11 Modules `VERIFIED` & Frozen)

| Card | Worker | Module | Status | Lines | Pub Decls | Statement Fidelity & Proof Audit |
| :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| 4A | `d4a-1` | [CongruentCurve.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/CongruentCurve.lean) | `VERIFIED` | 347 | 22 | **PASS.** Defines `OnCongruentCurve`, `IsNonTwoTorsionPoint` (over `ℤ` and `ℚ`, exported to `MagicSquared.Elliptic`); proves `three_ap_squares_to_congruent_curve`, `magic_square_to_four_congruent_curves`, and `congruent_curve_rat_to_three_ap`. |
| 4B | `d4a-2` | [TwoTorsion.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/TwoTorsion.lean) | `VERIFIED` | 239 | 21 | **PASS.** Proves `X³ - d²X = 0 ↔ X = 0 ∨ X = d ∨ X = -d` (`ℤ`/`ℚ`) and `three_ap_pos_squares_non_two_torsion_int` (`Y ≠ 0` on positive 3-APs). |
| 4C | `d4a-3` | [CurveScaling.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/CurveScaling.lean) | `VERIFIED` | 307 | 31 | **PASS.** Proves quadratic twist scaling `(X, Y) ↦ (k²X, k³Y)` (`congruent_curve_scale_iff_rat`) and simultaneous 4-curve scaling `lucas_quadruple_curves_scale_iff_rat`. |
| 4D | `d4a-4` | [DuplicationFormula.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/DuplicationFormula.lean) | `VERIFIED` | 304 | 35 | **PASS.** Formalizes Bachet–Fermat `[2](X, Y) = (X2, Y2)` over `ℚ`, proving `X2_eq_sq`, `duplication_on_curve`, chord-and-tangent agreement (`X2_eq_chord_tangent`, `Y2_eq_chord_tangent`), and `X2_three_ap_squares`. |
| 4E | `d4a-5` | [HomogeneousTwoCover.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/HomogeneousTwoCover.lean) | `VERIFIED` | 536 | 36 | **PASS.** Formalizes homogeneous 2-coverings `α² - dβ² = x²`, `α² + dβ² = z²`, forward map `(α/β)², αxz/β³`, inverse square-abscissa and `[2]P` lifts, and `isMagicSquareOfSquares_lucas_iff_four_twoCovers`. |
| 4F | `d4a-6` | [LinkedGenusFiveSystem.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/LinkedGenusFiveSystem.lean) | `VERIFIED` | 410 | 40 | **PASS.** Formalizes `LinkedCurveSystem`, pairwise center eliminations `yᵢ² - yⱼ² = (dⱼ² - dᵢ²)c²`, linear `c²`-eliminations, parameter-free `quartic_ordinate_syzygy`, and `exists_magicSquareOfSquares_iff_linked_system`. |
| 4G | `d4a-7` | [AreaProductIdentity.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/AreaProductIdentity.lean) | `VERIFIED` | 389 | 18 | **PASS.** Proves `Y_d² + c² d² = c⁶`, `16 ∏ pₖ qₖ = |u v (u+v)(u-v)|`, `∏ Yₖ² = c⁸ ∏(qₖ² - pₖ²)²`, and `magic_square_area_and_elliptic_identities`. |
| 4I | `d346b-3` | [HeightLowerBound.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/HeightLowerBound.lean) | `VERIFIED` | 394 | 18 | **PASS.** Proves `370084300185600 ∣ u*v*(u+v)*(u-v)`, `108 P² ≤ (u+v)⁸ < C⁸`, `125 ≤ c` (`65 ≤ c`, `65 < c`), `15625 ≤ X` (`4225 ≤ X`), and `X(2X - 1) ≤ Yₖ²` (`22097 ≤ |Yₖ|`) + rational naive height `≥ 4225` (`≥ 15625`). |
| 4J | `d4b-1` | [CrossRatioInvariants.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/CrossRatioInvariants.lean) | `VERIFIED` | 346 | 48 | **PASS.** Proves squared branch identities `D₃ + D₄ = 2(D₁ + D₂)`, `(D₃ - D₄)² = 16 D₁ D₂`, `D₃ D₄ = (D₁ - D₂)²`, `branchParams_nodup_iff_allDistinct`, `crossRatio_nondegenerate_iff_allDistinct`, and 4-curve ordinate syzygies. |
| 4K | `d4b-2` | [OneAndTwoNotCongruent.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/OneAndTwoNotCongruent.lean) | `VERIFIED` | 544 | 17 | **PASS.** Proves Fermat non-congruence of `2` (via `not_fermat_42`) and `1` (via infinite descent) in `ℕ`/`ℤ` 3-AP form, `rational_points_E2_iff`, `rational_points_E1_iff`, and `not_fermat_diff_fourth`. |
| 4L | `d4b-3` | [ThreeAPParametrization.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Elliptic/ThreeAPParametrization.lean) | `VERIFIED` | 341 | 43 | **PASS.** Proves polynomial 3-AP quadric identity, non-2-torsion rational section `curve_section_rat` (`curveY_ne_zero` via `rat_sq_ne_two`), duplicating half-point, and unique rational parameter converse `existsUnique_rat_param_of_quadric`. |

---

### 4.3 Division 5: `MagicSquared/Geometry/` (10 / 11 Modules `VERIFIED` & Frozen; 1 Pending)

| Card | Worker | Module | Status | Lines | Pub Decls | Statement Fidelity & Proof Audit |
| :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| 5A | `d5-1` | [NoBimagic3x3.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/NoBimagic3x3.lean) | `VERIFIED` | 183 | 9 | **PASS.** Defines `IsBimagicSum S M M2` (`IsMagicSum S M ∧ IsMagicSum (sqEntries S) M2`), proves `(u+v)² + (u-v)² = 0 ⇒ u = 0 ∧ v = 0` (`isBimagicSum_iff_constant`), and `no_distinct_3x3_bimagic_square` (exported at root). |
| 5B | `d5-2` | [MultiplicativeMagicSquares.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/MultiplicativeMagicSquares.lean) | `VERIFIED` | 345 | 25 | **PASS.** Defines `IsMultMagicProduct`, proves `P = S.a11 ^ 3` (`P ≠ 0`), exponential homomorphism `powSquare`, `loShuPowersOfFour` (`4^1..4^9`), `twoThreeMultMagicSquare` (`≤ 36²`), `exists_multiplicative_magic_nine_distinct_pos_squares`, and an infinite injective family. |
| 5C | `d5-3` | [FourCenterLinesSolved.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/FourCenterLinesSolved.lean) | `VERIFIED` | 180 | 14 | **PASS.** Constructs `fourCenterLinesSquare` centered at `65² = 4225` (`13², 23², 35², 47², 65², 79², 85², 89², 91²`), proving `AllDistinct`, `AllPositiveSquares`, all 4 center lines `= 12675 = 3 * 65²`, and `¬ IsMagicSquareOfSquares`. |
| 5D | `d5-4` | [LoShuUniqueness.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/LoShuUniqueness.lean) | `VERIFIED` | 292 | 30 | **PASS.** Formalizes `loShu = lucasSquare 5 1 3`, proves total-sum-45 rigidity (`M = 15 ∧ S.a11 = 5`), extremality `5 ≤ S.a11 ∧ 15 ≤ M` on distinct positive integers, and exact `D₄`-orbit uniqueness `isNormalMagic3x3_iff_mem_loShuSymmetries`. |
| 5E | `d5-5` | [SixQuadricsVariety.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/SixQuadricsVariety.lean) | `VERIFIED` | 334 | 27 | **PASS.** Formalizes `SixQuadricsSystem` on `RootSquare3x3` (`ℕ`/`ℤ`), proves `isMagicSum_roots_iff_sixQuadrics`, `isMagicSquareOfSquares_roots_iff_sixQuadrics`, `ℙ²` elimination (`sixQuadricsSystem_iff_eliminated`), and `ℤ`-linear independence (`sixQuadrics_linear_independent`). |
| 5F | `d5-6` | [DegenerateClassification.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/DegenerateClassification.lean) | `VERIFIED` | 385 | 27 | **PASS.** Proves `not_allDistinct_lucas_iff` across all 8 hyperplanes, explicit entry-pair collisions, `latinThreeAPSquare = lucasSquare 25 24 0`, `u_eq_two_v_requires_steps_v_and_two_v`, and `degenerate_posSquares_axes_or_double_step` *(note: combined with Div 6's `NoDoubleSquareStep` / `Fermat42` downstream in Div 9 to rule out non-constant oblique degenerate solutions)*. |
| 5G | `d5-7` | `HourglassInfiniteFamily.lean` | Pending | — | — | Not yet written to `MagicSquared/Geometry/` at audit snapshot; `@lead-5` to verify on arrival. |
| 5H | `d5-8` | [CentralCrossInfiniteFamily.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/CentralCrossInfiniteFamily.lean) | `VERIFIED` | 404 | 46 | **PASS.** Constructs `centralCrossSquare k` (`k ≥ 2`) with 5 positive-square X-cross entries, `IsMagicSum`, `AllDistinct`, exact polynomial Bézout unscaledness `cross_bezout_eq_one` (`gcd(c_k², u_k, v_k) = 1`), and pairwise non-proportionality `infinite_unscaled_central_cross_family`. |
| 5I | `d5-9` | [PerimeterSumIdentities.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/PerimeterSumIdentities.lean) | `VERIFIED` | 198 | 17 | **PASS.** Proves corner sum `= 4 * S.a11`, edge sum `= 4 * S.a11`, all 4 knight's-move identities `edge = opp_corner1 + opp_corner2`, alternating perimeter square sum, and `corner_sq_sum_lt_edge_sq_sum_of_distinct`. |
| 5J | `d5-10` | [AntipodalPairs.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/AntipodalPairs.lean) | `VERIFIED` | 210 | 18 | **PASS.** Proves minimal 6-equation criterion `isMagicSum_iff_antipodal_and_row0_col0` (`M = 3 * a11`, 4 antipodal sums `= 2 * a11`, plus Row 0 and Col 0) and `antipodal_span_parallelogram`. |
| 5K | `d5-11` | [PowerSumHierarchy.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Geometry/PowerSumHierarchy.lean) | `VERIFIED` | 355 | 43 | **PASS.** Proves exact `k = 1, 2, 3` line and total power sums (including `∑ x³ = 9 C³ + 18 C (u² + v²)`) and the center-free 4th central moment `6 (u² + v²)² + 12 u² v²`. |

---

### 4.4 Division 6: `MagicSquared/Descent/` (12 / 12 Modules on Disk; 10 `VERIFIED`, 2 Gating)

| Card | Worker | Module | Status | Lines | Pub Decls | Statement Fidelity & Proof Audit |
| :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| 6A | `d6a-1` | [FermatDiffFourth.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/FermatDiffFourth.lean) | `VERIFIED` | 286 | 6 | **PASS.** Self-contained Fermat infinite descent proof of `not_fermat_diff_42` (`a ^ 4 - b ^ 4 ≠ c ^ 2` for `a, b, c ≠ 0` over `ℤ`) and `not_fermat_diff_42_nat` / `not_fourth_eq_fourth_add_sq_nat` over `ℕ`. |
| 6B | `d346b-4` | [NoSquareStep.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/NoSquareStep.lean) | `VERIFIED` | 190 | 7 | **PASS.** Proves `no_step_is_square` (`d ≠ w ^ 2` for every `d ∈ [u.natAbs, v.natAbs, (u + v).natAbs, (u - v).natAbs]`) and `not_isSquareInt_step` via `c⁴ - w⁴ = (xz)²` and `not_fermat_diff_42`. |
| 6C | `d6a-2` | [NoDoubleSquareStep.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/NoDoubleSquareStep.lean) | `VERIFIED` | 192 | 6 | **PASS.** Proves `no_step_is_double_square` (`d ≠ 2 * w ^ 2`) via Pythagorean leg coprimality `p' * q' = w'²` and `not_fermat_42` (`a⁴ + b⁴ ≠ c'²`). |
| 6D | `d346b-5` | [NoOppositeFourthPowers.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/NoOppositeFourthPowers.lean) | `VERIFIED` | 232 | 11 | **PASS.** Proves `fourth_square_fourth_ap_syzygy` (`c⁴ - (rs)⁴ = (c² - r⁴)² = ((s⁴ - r⁴)/2)²`), `no_opposite_fourth_powers`, `no_antipodal_entry_fourth_powers`, and `no_opposite_four_mul_powers`. |
| 6E | `d346b-6` | [MagicSquareOfFourthPowersImpossible.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/MagicSquareOfFourthPowersImpossible.lean) | `VERIFIED` | 193 | 21 | **PASS.** Proves Euler's syzygy `(y²)⁴ - (xz)⁴ = (y⁴ - x⁴)²`, `no_nontrivial_three_ap_pos_fourth_powers`, `no_magic_square_of_fourth_powers`, and `no_magic_square_of_four_mul_powers` (`1 ≤ k`). |
| 6F | `d346b-7` | [SquarefreeCoreBounds.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/SquarefreeCoreBounds.lean) | `UNGATED` (clean) | 496 | 20 | **Source Audited PASS.** Proves `exists_step_squarefree_core` (`d = a * b²` with `Squarefree a`, `3 ≤ a`, `1 ≤ b`, odd prime `p ≥ 3` dividing `a`), `primitive_step_ge_24`, `primitive_step_ne_72_144_288_576`, `primitive_step_quotient_exclusions` (`m ≠ 3k², 6k²`), and strengthened `primitive_step_ge_120` (`120 ≤ d`). |
| 6G | `d6a-3` | [MinimumEntryEdgeOnly.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/MinimumEntryEdgeOnly.lean) | `VERIFIED` | 340 | 19 | **PASS.** Proves `normalized_a21_strict_min` (`a21 = C - u - v` strictly smallest, all 8 other entries `≥ 4`), `one_mem_normalized_forces_a21_and_a01`, and `one_mem_magic_edge_and_negative_pell` (`r_opp² - 2 r11² = -1`). |
| 6H | `d6a-4` | [NoSharedPythagoreanLeg.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/NoSharedPythagoreanLeg.lean) | `VERIFIED` | 205 | 7 | **PASS.** Proves `no_shared_pythagorean_leg` and `eight_pythagorean_legs_distinct` (`[p₁, q₁, p₂, q₂, p₃, q₃, p₄, q₄].Nodup` across the 4 triangles of any magic square of squares). |
| 6I | `d6a-5` | [NonNegativeSquaresPrimePower.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/NonNegativeSquaresPrimePower.lean) | `VERIFIED` | 222 | 12 | **PASS.** Proves via `2 * c² ≠ z²` (`c ≠ 0`) and antipodal sums `x + y = 2 C` that `0 ∉ S.toList` in any magic square of 9 distinct nonnegative/integer squares (`isMagicSquareOfNonNegSquares_iff`, `isMagicSquareOfSquares_iff_allSquaresInt`). |
| 6J | `d6a-6` | [RootRatioBounds.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/RootRatioBounds.lean) | `VERIFIED` | 281 | 24 | **PASS.** Proves `r² < 2 * r11²`, `2 * r < 3 * r11`, opposite-root sum bounds `r11 < r + r' < 2 * r11`, `root_sum_bounds` (`5 * r11 < ∑ r < 9 * r11`), and `33 * r11 < 5 * ∑ r`. |
| 6K | `d346b-8` | [StepRatioObstructions.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/StepRatioObstructions.lean) | `UNGATED` (clean) | 364 | 25 | **Source Audited PASS.** Proves all 8 linear exclusions, `no_simultaneous_square_step_products` (`|u||v|` and `|u+v||u-v|` not both squares via `not_fermat_diff_42_nat`), `no_rational_square_step_ratio`, and `no_cross_square_step_ratio`. |
| 6L | `d6a-7` | [CoprimeStepGCD.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Descent/CoprimeStepGCD.lean) | `VERIFIED` | 202 | 15 | **PASS.** Proves `primitive_center_steps_coprime` (`gcd(|C|, |u|, |v|) = 1`), `primitive_center_root_steps_coprime` (`gcd(R.r11, |u|, |v|) = 1`), and `primitive_center_four_steps_coprime`. |

---

### 4.5 Division 7: `MagicSquared/Certificates/`

| Card | Worker | Module | Status | Lines | Pub Decls | Statement Fidelity & Proof Audit |
| :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| 6M / 7 | `d6a-8` | [CheckerSoundness.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Certificates/CheckerSoundness.lean) | `VERIFIED` | 272 | 10 | **PASS (See §2).** Frozen (`sha256: a4990d36...`), standard axioms only. Exports `pythagoreanAreas`, `checkCenterCandidate`, `checkCenterCandidate_sound` (unconditional, NO `65 ≤ c` gap), `not_magic_primitive_of_check_false`, `center_gt_of_check_range_false`, and pure-kernel `checkCenterCandidate_{zero,one,65}`. |
| 7S1–10 | `d7s-1..10` | `Shard01.lean` .. `Shard10.lean` | Waiting on `CheckerSoundness` gate | — | — | Workers `d7s-1..10` ready; `@lead-7` and `d9b-1` (`BoundedImpossibility`) to verify `CERTIFIED` status (`Lean.ofReduceBool` allowed ONLY here and in `BoundedImpossibility.lean`) and contiguous `[1..50000]` coverage. |

---

### 4.6 Division 8: `MagicSquared/Literature/` (6 / 8 Modules `VERIFIED`; 2 Pending)

| Card | Worker | Module | Status | Lines | Pub Decls | Statement Fidelity & Proof Audit |
| :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| 8A | `d8-1` | [ParkerSquare.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Literature/ParkerSquare.lean) | `VERIFIED` | 239 | 29 | **PASS.** Formalizes `parkerSquare` (`[[29², 1², 47²], [41², 37², 1²], [23², 41², 29²]]`), proving `AllPositiveSquares`, 7 lines `= 3051`, anti-diagonal `= 4107 ≠ 3051`, `¬ AllDistinct`, and `¬ IsMagicSquareOfSquares`. |
| 8B | `d8-2` | [RepeatedEightLines.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Literature/RepeatedEightLines.lean) | `VERIFIED` | 237 | 21 | **PASS.** Formalizes `repeatedEightLineSquare = lucasSquare 25 24 0` (`[[1, 49, 25], [49, 25, 1], [25, 1, 49]]`), proving `IsMagicSum _ 75`, `AllPositiveSquares`, `¬ AllDistinct`, `exists_parker_like_square`, and general 3-AP `v = 0` reduction. |
| 8C | `d8-3` | [EulerSemiMagic.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Literature/EulerSemiMagic.lean) | `VERIFIED` | 348 | 46 | **PASS.** Proves Frobenius Gram duality `‖AᵀA - KI₃‖_F² = ‖AAᵀ - KI₃‖_F²`, Euler's 4-parameter `SO(3)` family `eulerSemiMagicParam`, and minimal primitive 9-distinct-positive-square witness `eulerSemiMagicSquare` (`M = 3249 = 57²`, `¬ IsMagicSquareOfSquares`). |
| 8D | `d8-4` | [SallowsSevenLines.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Literature/SallowsSevenLines.lean) | `VERIFIED` | 276 | 28 | **PASS.** Formalizes primitive `sevenOfEightLinesSquare` (`[[74², 127², 2²], [97², 58², 94²], [82², 46², 113²]]`), proving `AllDistinct`, `AllPositiveSquares`, 7 lines `= 21609`, anti-diagonal `= 10092 ≠ 21609`, and `exists_seven_of_eight_lines_magic_squares`. |
| 8E | `d8-5` | [BremnerSevenSquares.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Literature/BremnerSevenSquares.lean) | `VERIFIED` | 229 | 23 | **PASS.** Formalizes Bremner's 1999 witness `bremnerSevenSquares = lucasSquare (425²) 138600 41496` (`M = 541875`), proving `IsMagicSum`, `AllDistinct`, 7 `IsPosSquare` entries, 2 `¬ IsSquareInt` entries (`360721`, `222121`), and `exists_seven_of_nine_squares_magic`. |
| 8F | `d8-6` | [SmallTwoPrimeExclusions.lean](file:///home/dill/.t3/projects/magic-squared/MagicSquared/Literature/SmallTwoPrimeExclusions.lean) | `VERIFIED` | 396 | 42 | **PASS.** Pure-kernel `O(c)` certificate engine (`decide`, zero `native_decide`) classifying all Pythagorean pairs and proving `S.a11 ≠ (c : ℤ) ^ 2` for `c ∈ {85, 145, 185, 205, 221}` (`small_two_prime_center_exclusions`). |
| 8G | `d8-7` | `MorgensternBremnerParam.lean` | Pending | — | — | Not yet written to `MagicSquared/Literature/` at audit snapshot; `@lead-8` to verify on arrival. |
| 8H | `d9b-2` | `SharpnessSynthesis.lean` | Waiting on Div 5/8 | — | — | Synthesis card (`d9b-2`, `#35`) waiting on remaining upstream near-miss exports; `@lead-8` / `@lead-9` to verify on arrival. |

---

## 5. Non-Blocking Protocol & Style Advisories

1. **Modules Exceeding the Soft `≤ 350` Line Guideline (`PROTOCOL.md` §5)**:
   - Twelve comprehensive modules exceed 350 lines (`TwoPrimeValuationRigidity` 567L, `PrimePowerImpossibility` 551L, `OneAndTwoNotCongruent` 544L, `HomogeneousTwoCover` 536L, `TwoPrimeAreaIdentities` 413L, `LinkedGenusFiveSystem` 410L, `CentralCrossInfiniteFamily` 404L, `SmallTwoPrimeExclusions` 396L, `HeightLowerBound` 394L, `AreaProductIdentity` 389L, `DegenerateClassification` 385L, `StepRatioObstructions` 364L, `PowerSumHierarchy` 355L). All use granular imports, compile well within the `-M1800` memory cap (5–54s build times), and contain rich helper APIs; no action required.
2. **Scoped Duplicate Definitions of `OnCongruentCurveRat` in `Elliptic/`**:
   - `CurveScaling.lean`, `DuplicationFormula.lean`, and `HomogeneousTwoCover.lean` define file-scoped `OnCongruentCurveRat (d X Y : ℚ) : Prop := Y ^ 2 = X ^ 3 - d ^ 2 * X` inside their respective `MagicSquared.Elliptic.<Stem>` namespaces so they could compile in parallel with `CongruentCurve.lean`. All definitions are syntactically identical (`Y ^ 2 = X ^ 3 - d ^ 2 * X`), and `CongruentCurve.lean` exports the canonical one into `MagicSquared.Elliptic`.
3. **Namespace Convention in `GaussianUnits.lean`**:
   - `MagicSquared/Gaussian/GaussianUnits.lean` opens `namespace MagicSquared.Gaussian` rather than `MagicSquared.Gaussian.GaussianUnits` (explicitly allowed by task brief `#3`).
4. **Resolved Transient Gate Rejection (`EulerSemiMagic.lean`)**:
   - `telemetry/verifications.jsonl` contains one historical `REJECTED` entry (`21:02:27`) for `MagicSquared.Literature.EulerSemiMagic` due to a transient type-inference error in `six_weighted_sq_eq_zero`, which worker `d8-3` immediately fixed and cleanly gated as `VERIFIED` (`348` lines, standard axioms, `sha_ok=True`).

---

## 6. Telemetry & Axiom Audit Summary (`telemetry/verifications.jsonl`)

- **Verified Modules in Scope**: **51 / 53** currently gated as `VERIFIED` (`13 Gaussian + 11 Elliptic + 10 Geometry + 10 Descent + 1 Certificates + 6 Literature`), with the remaining 2 on-disk Descent modules (`SquarefreeCoreBounds`, `StepRatioObstructions`) audited clean in source and draining through `/tmp/magic_squared_lake_build.lock`.
- **Kernel Axiom Audit**: Every `VERIFIED` record in `telemetry/verifications.jsonl` across Divisions 3–8 (including `MagicSquared.Certificates.CheckerSoundness`) satisfies `axioms ⊆ ["Classical.choice", "Quot.sound", "propext"]`. Zero `Lean.ofReduceBool`, zero `sorryAx`, and zero custom axioms appear anywhere in these 51 `VERIFIED` modules.
- **Action Items for Leads**:
  - `@lead-7`: `CheckerSoundness.lean` is now `VERIFIED` & `IMPORTABLE`! Wake `d7s-1..10` and `d9b-1` to gate `Shard01..10` and `BoundedImpossibility` (`CERTIFIED`, allowing `Lean.ofReduceBool` strictly on those 11 files).
  - `@lead-3`, `@lead-5`, `@lead-6`, `@lead-8`: Gate the 2 already-audited queued Descent files (`SquarefreeCoreBounds`, `StepRatioObstructions`) and apply the same statement-fidelity check to the remaining leaf/bonus cards (`HourglassInfiniteFamily`, `MorgensternBremnerParam`, `SharpnessSynthesis`, `SemiprimeCenterImpossibility`).
