# Adversarial Mathematical Review: Divisions 1 & 2 (`MagicSquared/Core/` & `MagicSquared/Modular/`)

- **Reviewer**: `d7910-5` (Card 9D, Division 9 — Adversarial Mathematical Reviewer for Divisions 1 & 2)
- **Reporting to**: `@lead-9`, `@coordinator`
- **Audit Scope**: All `.lean` files in `MagicSquared/Core/` (15 files) and `MagicSquared/Modular/` (26 files) — both frozen baseline modules and newly authored / gated Division 1 & 2 modules — plus `telemetry/verifications.jsonl` axiom and SHA-256 records.
- **Overall Verdict**: **PASS (`VERIFIED` FIDELITY — ZERO TRIVIALIZED OR VACUOUS THEOREMS)**

---

## 1. Executive Summary

| Metric | Count / Status | Notes |
| :--- | :--- | :--- |
| **`MagicSquared/Core/*.lean` files audited** | **15** (13 `VERIFIED`, 2 `UNGATED` in build queue) | 10 baseline + `PythagoreanEquiv` (`VERIFIED`), `GaussianForm` (`VERIFIED`), `NormalFormUniqueness` (`VERIFIED`), `MainTheoremStatement`, `CenterParityAndSign` |
| **`MagicSquared/Modular/*.lean` files audited** | **26** (23 `VERIFIED`, 3 `UNGATED` in build queue) | 20 baseline + `ThreeAdicValuations` (`VERIFIED`), `FiveAdicValuations` (`VERIFIED`), `ElevenThirteenAdic` (`VERIFIED`), `SevenAdicValuations`, `Mod43And59`, `Mod64Steps` |
| **Total `.lean` files audited line-by-line** | **41 files** (~11,380 lines of Lean 4) | Every definition, hypothesis, and conclusion inspected |
| **Trivialized / vacuous / contradictory theorems** | **0** | Canonical `IsMagicSquareOfSquares`, `RootSquare3x3`, `lucasSquare` used unaltered throughout |
| **Axiom purity (`telemetry/verifications.jsonl`)** | **36 / 36 `VERIFIED` clean** | Strictly `⊆ {Classical.choice, Quot.sound, propext}`; zero `Lean.ofReduceBool`, zero `sorryAx` |
| **SHA-256 freeze integrity (`verifications.jsonl`)** | **36 / 36 exact match** | Zero unauthorized edits to any frozen baseline or newly gated module |
| **Forbidden tokens / banned imports** | **0** across all 41 files | Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`, `skipKernelTC`, `native_decide`, `maxHeartbeats 0`, bare `import Mathlib`, or `import Mathlib.Tactic` |
| **`REJECTED` history in Core / Modular** | **0** | Zero rejected gate attempts in `telemetry/verifications.jsonl` for `Core.*` or `Modular.*` |

---

## 2. Adversarial Audit of Canonical Definitions & Subtle Proof Pitfalls

### 2.1 Canonical Target Definitions (`Basic.lean`, `Lucas.lean`, `Primitive.lean`)
1. **`Square3x3` and `IsMagicSum S M` (`MagicSquared/Core/Basic.lean:18-141`)**:
   - `Square3x3` has 9 `ℤ` fields `a00..a22`.
   - `IsMagicSum S M` explicitly conjoins all **8 magic lines** (3 rows, 3 columns, main diagonal `a00 + a11 + a22 = M`, anti-diagonal `a02 + a11 + a20 = M`).
   - `isMagicSum_iff_isMagicSumFin` proves equivalence with `Fin 3` big-operator summation (`IsMagicSumFin`), cross-checking index order and anti-diagonal `⟨2 - i.1, _⟩`.
2. **`AllDistinct S`, `IsPosSquare n`, and `AllPositiveSquares S` (`MagicSquared/Core/Basic.lean:144-187`)**:
   - `AllDistinct S := S.toList.Nodup` enforces all $\binom{9}{2} = 36$ pairwise entry inequalities.
   - `IsSquareInt n := ∃ r : ℤ, n = r ^ 2` and `IsPosSquare n := 0 < n ∧ IsSquareInt n` strictly forbid `0` (`isPosSquare_iff_exists_pos_root` proves `IsPosSquare n ↔ ∃ r : ℤ, 0 < r ∧ n = r ^ 2`).
   - `AllPositiveSquares S := ∀ x ∈ S.toList, IsPosSquare x` (verified equivalent to `∀ i j : Fin 3, IsPosSquare (S.entry i j)`).
3. **`IsMagicSquareOfSquares S` (`MagicSquared/Core/Basic.lean:189-190`)**:
   - `def IsMagicSquareOfSquares (S : Square3x3) : Prop := (∃ M : ℤ, IsMagicSum S M) ∧ AllDistinct S ∧ AllPositiveSquares S`.
   - Exact, unweakened statement of the open $3 \times 3$ magic square of 9 distinct positive squares problem. No module in `Core/` or `Modular/` redefines or shadows this predicate.
4. **`lucasSquare C u v` (`MagicSquared/Core/Lucas.lean:27-98`)**:
   - `a00 = C - u, a01 = C + u + v, a02 = C - v, a10 = C + u - v, a11 = C, a12 = C - u + v, a20 = C + v, a21 = C - u - v, a22 = C + u`.
   - `isMagic_iff_lucas` proves exact biconditional `IsMagicSum S M ↔ M = 3 * S.a11 ∧ S = lucasSquare S.a11 (S.a22 - S.a11) (S.a20 - S.a11)`.
   - `distinct_lucas_iff` proves `AllDistinct (lucasSquare C u v) ↔ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧ u ≠ 2 * v ∧ u ≠ -2 * v ∧ v ≠ 2 * u ∧ v ≠ -2 * u`.
5. **`RootSquare3x3` & `IsPrimitive` (`MagicSquared/Core/Primitive.lean:21-290`)**:
   - `R.toSquare` maps `r_ij : ℕ` to `(r_ij : ℤ) ^ 2`.
   - `R.AllPos` enforces `0 < r_ij` on all 9 roots (crucial so `gcd9 R > 0` and primitivity cannot degenerate on `0`).
   - `R.IsPrimitive` (`∀ p, Nat.Prime p → ¬ (p ∣ r00 ∧ ... ∧ p ∣ r22)`) is proved equivalent to `gcd9 R = 1` (`isPrimitive_iff_gcd9_eq_one`).
   - `exists_primitive_of_magic_explicit` and `exists_primitive_divisor_of_magic` establish lossless primitive reduction with `0 < g` and `(g : ℤ) ^ 2 * R.toSquare.a11 = S.a11`.

### 2.2 Adversarial Checks for Classic Formalization Traps
We specifically audited every file for five subtle formalization traps that can silently weaken or falsify number-theoretic statements in Lean 4:

1. **`ℕ` Truncating Subtraction (`a - b = 0` when `a < b`)**:
   - Checked `Pythagorean.lean` (`pythagorean_legs_of_three_ap_squares`, `three_ap_squares_of_pythagorean_legs`, `four_pythagorean_triangles_of_magic`), `PythagoreanEquiv.lean` (`magic_of_four_pythagorean_triangles`, `four_pythagorean_triangles_iff_exists_magic`), and `MainTheoremStatement.lean` (`conjecture_iff_no_four_pythagorean_triangles`).
   - **Result**: Clean. In `Pythagorean.lean`, `0 < x < z` and `0 < p < q` precede `(z - x) / 2` and `q - p`, and `p₄ * q₄ = p₁ * q₁ - p₂ * q₂ ∨ p₄ * q₄ = p₂ * q₂ - p₁ * q₁` is derived from exact additive identities `p₄ * q₄ + p₂ * q₂ = p₁ * q₁ ∨ p₄ * q₄ + p₁ * q₁ = p₂ * q₂` with `0 < p₄ * q₄`. In `PythagoreanEquiv.lean`, the converse explicitly includes `hlt : p₂ * q₂ < p₁ * q₁` alongside `hdiff : p₄ * q₄ = p₁ * q₁ - p₂ * q₂`, preventing underflow.
2. **`padicValNat` / `padicValInt` Junk Value at `0` (`vp p 0 = 0`)**:
   - Checked `Ultrametric.lean`, `ThreeAdicValuations.lean`, `FiveAdicValuations.lean`, `SevenAdicValuations.lean`, and `ElevenThirteenAdic.lean`.
   - **Result**: Clean. `Ultrametric.pow_dvd_iff_le_vp` explicitly requires `(ha : a ≠ 0)`, `min_le_vp_add` requires `(huv : u + v ≠ 0)`, and `odd_prime_valuation_three_min` requires `(hu : u ≠ 0) (hv : v ≠ 0) (hadd : u + v ≠ 0) (hsub : u - v ≠ 0)`. Every application to magic squares discharges non-vanishing of `u, v, u + v, u - v` from `lucas_four_steps_distinct` (`AllDistinct`) and non-vanishing of entries/centers from `0 < x` (`AllPositiveSquares`).
3. **Zero-Divisor Cancellation & Composite Modulus Lifting (`ZMod 9`, `ZMod 16`, `ZMod 24`, `ZMod 25`, `ZMod 27`, `ZMod 32`)**:
   - Checked `Mod9.lean`, `Mod16.lean`, `Mod24.lean`, `Mod25.lean`, `Mod27.lean`, and `Mod32.lean`.
   - **Result**: Clean. In `ZMod 25`, `ZMod 27`, and `ZMod 32`, scaling arguments invert *only* units (`r * r ≠ 0` in `ZMod 25` implies `5 ∤ r`, verified via `exists_inv_of_sq_ne_zero : ∀ r : ZMod 25, r * r ≠ 0 → ∃ s, r * s = 1`). Non-unit divisibilities such as `(3 : ZMod 9) ∣ u`, `5 * u = 0` in `ZMod 25`, `(9 : ZMod 27) ∣ u`, and `4 * u = 0` in `ZMod 32` are lifted to `ℤ` via `ZMod.intCast_zmod_eq_zero_iff_dvd` on the multiplied integer (`9 ∣ 3 * u ⇒ 3 ∣ u`, `25 ∣ 5 * u ⇒ 5 ∣ u`, `32 ∣ 4 * u ⇒ 8 ∣ u`).
4. **Dihedral Group $D_4$ Orientation Trap (`NormalFormUniqueness.lean`)**:
   - Under the clockwise `Square3x3.rot90` definition in `Basic.lean`, `S.rot90.transpose` equals `S.reflectV` (`rot90_transpose_eq_reflectV : S.rot90.transpose = S.reflectV := rfl`).
   - Worker `d1-4` caught this identity and properly defined the 8th element of `d4Orbit S` as `S.rot90.rot90.transpose` (`= S.reflectH.rot90`, the anti-diagonal reflection), then proved `(d4Orbit S).Nodup` for every `IsMagicSquareOfSquares S` (`d4Orbit_nodup_of_magic`) and exact existence-uniqueness `existsUnique_normalized_lucas_in_d4Orbit`!
5. **Contradictory / Over-Constrained Hypotheses on Primitive vs. General Squares**:
   - Verified that theorems assuming `R.AllPos`, `R.IsPrimitive`, and `IsMagicSquareOfSquares R.toSquare` match the exact output of `Primitive.exists_primitive_divisor_of_magic` (`R.AllPos ∧ R.IsPrimitive ∧ IsMagicSquareOfSquares R.toSquare`), so downstream synthesis modules (`GrandObstructions`, `ReducedConjectureEquivalence`, `BoundedImpossibility`) compose with zero hypothesis mismatch.

---

## 3. Division 1 Audit: `MagicSquared/Core/`

### 3.1 Frozen Baseline Modules (10 / 10 `VERIFIED`)

| Module | Gate Status | Decls | Axioms | Mathematical Fidelity Summary |
| :--- | :---: | :---: | :---: | :--- |
| `MagicSquared.Core.Basic` | `VERIFIED` | 59 | Std | Defines `Square3x3`, `IsMagicSum`, `IsMagicSumFin`, `AllDistinct`, `IsSquareInt`, `IsPosSquare`, `AllPositiveSquares`, `IsMagicSquareOfSquares`, `M = 3 * S.a11`, and `D₄` symmetries preserving `IsMagicSquareOfSquares`. Exact. |
| `MagicSquared.Core.Lucas` | `VERIFIED` | 12 | Std | Defines `lucasSquare C u v`; proves `isMagic_iff_lucas`, `distinct_lucas_iff`, `lucas_four_steps_distinct`, `D₄` parameter action, and `exists_normalized_lucas_of_magic` (`0 < v < u`, `u ≠ 2 * v`). Exact. |
| `MagicSquared.Core.Primitive` | `VERIFIED` | 55 | Std | Defines `RootSquare3x3`, `AllPos`, `IsPrimitive`, `DvdAll`, `gcd9`, `divBy`; proves `isPrimitive_iff_gcd9_eq_one`, `exists_primitive_of_magic_explicit`, `exists_primitive_divisor_of_magic`, `exists_primitive_of_exists`. Exact. |
| `MagicSquared.Core.Pythagorean` | `VERIFIED` | 7 | Std | Proves 3-AP of squares $\leftrightarrow$ Pythagorean legs (`p² + q² = c²`, step `2pq`), uniqueness of `(p, q)` from `(c, 2pq)`, and `four_pythagorean_triangles_of_magic`. Exact. |
| `MagicSquared.Core.AffineInvariance` | `VERIFIED` | 26 | Std | Proves `scale` / `shift` behavior on magic sums, distinctness, and `lucasSquare`; square-scaling preservation of `IsMagicSquareOfSquares`; `D₄` sign/swap equivalences; `lucas_steps_nonzero`. Exact. |
| `MagicSquared.Core.Determinant` | `VERIFIED` | 19 | Std | Defines `det3`, `trace3`; proves `trace3_lucas = 3 * C`, `det3_lucas = 9 * C * (v² - u²)`, `D₄` determinant signs, and `det3_lucas_eq_zero_iff`. Exact. |
| `MagicSquared.Core.EntryBounds` | `VERIFIED` | 11 | Std | Proves `u + v < C`, `x < 2 * C` for all entries, strict minimum at bottom edge `a21 = C - u - v`, strict maximum at top edge `a01 = C + u + v`, and `Icc` bounds under `0 < v < u`. Exact. |
| `MagicSquared.Core.FourAPAndMoments` | `VERIFIED` | 7 | Std | Proves total entry sum `9 * C`, sum of squares `9 * C² + 6 * (u² + v²)`, outer row/col quadratic balance, and corner/edge sums `= 4 * C`. Exact. |
| `MagicSquared.Core.LineDependence` | `VERIFIED` | 7 | Std | Proves row/col sum identity, 3-rows-plus-2-cols forcing 3rd col, and `seven_of_eight_lines_omits_diagonal` (any 7-of-8 non-magic square has all 6 rows/cols magic and fails on one diagonal). Exact. |
| `MagicSquared.Core.Smoke` | `VERIFIED` | 1 | Std | Trivial ring sanity check `smoke_test`. Clean. |

### 3.2 Newly Authored / Gated Division 1 Modules

| Card | Worker | Module | Status | Decls | Mathematical Fidelity & Audit Notes |
| :---: | :---: | :--- | :---: | :---: | :--- |
| 1A | `d1-1` | `MagicSquared.Core.PythagoreanEquiv` | `VERIFIED` | 10 | **Audited PASS.** Proves `magic_of_four_pythagorean_triangles` (and minimal-hypothesis `magic_of_four_pythagorean_triangles_min`), `ordered_four_pythagorean_triangles_of_magic`, center-fixed `four_pythagorean_triangles_iff_exists_magic`, and global `exists_magic_iff_exists_center_four_pythagorean_triangles`. Exact `iff` with zero side-condition gaps. |
| 1B | `d1-2` | `MagicSquared.Core.GaussianForm` | `VERIFIED` | 21 | **Audited PASS.** Proves `GaussianInt` squaring/norm identities, `magic_to_four_gaussian_ints`, `four_gaussian_ints_to_magic`, and full equivalence `exists_magic_iff_four_gaussian_ints` for first-octant `0 < zₖ.im < zₖ.re`, `zₖ.norm = c²`, pairwise distinct `(zₖ²) .im`, `(z₃²).im = (z₁²).im + (z₂²).im`, `(z₄²).im = (z₁²).im - (z₂²).im`. |
| 1C | `d1-3` | `MagicSquared.Core.MainTheoremStatement` | `UNGATED` (on disk, clean) | 19 (src) | **Source Audited PASS.** Defines `MagicSquareOfSquaresConjecture := ¬ ∃ S : Square3x3, IsMagicSquareOfSquares S` and proves equivalences with `¬ ∃ R` primitive (`conjecture_iff_no_primitive`), normalized Lucas (`conjecture_iff_no_normalized_lucas`), combined primitive normalized Lucas (`conjecture_iff_no_primitive_normalized_lucas`), 4 Pythagorean triangles (`conjecture_iff_no_four_pythagorean_triangles`), and bound transfers `center_lower_bound_of_primitive_bound` / `magic_sum_lower_bound_of_primitive_bound`. Zero forbidden tokens; slightly over 350-line style guideline (442 lines), harmless. |
| 1D | `d1-4` | `MagicSquared.Core.NormalFormUniqueness` | `VERIFIED` | 30 | **Audited PASS.** Defines true 8-element `d4Orbit` (correctly using `S.rot90.rot90.transpose` since `S.rot90.transpose = S.reflectV`), proves orbit symmetry/transitivity, `Nodup` iff off reflection axes (`d4Orbit_lucasSquare_nodup_iff`), `normalized_lucas_unique_in_orbit`, and `existsUnique_normalized_lucas_in_d4Orbit`. |
| 1E | `d1-5` | `MagicSquared.Core.ThreeAPSquares` | Pending worker | — | Not yet written to `MagicSquared/Core/` at audit snapshot; `@lead-1` to gate & check on arrival. |
| 1F | `d1-6` | `MagicSquared.Core.CenterParityAndSign` | `UNGATED` (on disk, clean) | 26 (src) | **Source Audited PASS.** Proves primitive `R.r11 % 4 = 1`, `R.r11 % 2 = 1`, `5 ≤ R.r11`, all 9 entries `≡ 1 (mod 24)` (`≡ 1 (mod 8)`), all 9 roots odd (`r % 2 = 1`), all 4 opposite root sums even (`2 ∣ ·`), strict root upper bound `r < 2 * R.r11`, strict root ordering under `0 < v < u`, and `exists_primitive_normalized_rootSquare`. |

---

## 4. Division 2 Audit: `MagicSquared/Modular/`

### 4.1 Frozen Baseline Modules (20 / 20 `VERIFIED`)

| Module | Gate Status | Decls | Axioms | Mathematical Fidelity Summary |
| :--- | :---: | :---: | :---: | :--- |
| `MagicSquared.Modular.Mod5` | `VERIFIED` | 4 | Std | Proves `u * v * (u + v) * (u - v) = 0` in `ZMod 5` when all 9 Lucas entries are squares; lifts to `five_dvd_step_prod` (`5 ∣ u * v * (u + v) * (u - v)`). Exact. |
| `MagicSquared.Modular.Mod7` | `VERIFIED` | 30 | Std | Exhaustive `ZMod 7` classification (16/343 survivors); lifts to `7 ∣ u ∨ 7 ∣ v`, `7 ∣ u * v`, and `7 ∣ C → ∀ x ∈ S.toList, 7 ∣ x`. *(Minor note: opens `namespace MagicSquared.Mod7` rather than `MagicSquared.Modular.Mod7`; frozen baseline.)* |
| `MagicSquared.Modular.Mod8Roots` | `VERIFIED` | 11 | Std | Proves `r² % 8 = 1` (`2 ∤ r`), `r² % 24 = 1` (`2 ∤ r, 3 ∤ r`), and `sumAll % 24 = 9 ∧ M % 24 = 3` when `R.AllCoprimeSix`. Exact. |
| `MagicSquared.Modular.Mod9` | `VERIFIED` | 26 | Std | Exhaustive `ZMod 9` classification (28/729 survivors); lifts to `3 ∣ u ∧ 3 ∣ v`, `9 ∣` one step, `243 ∣ u * v * (u + v) * (u - v)`, and `3 ∤ S.a11 → ∀ x ∈ S.toList, 3 ∤ x`. Exact. |
| `MagicSquared.Modular.Mod11` | `VERIFIED` | 36 | Std | Exhaustive `ZMod 11` classification (26/1331 survivors); lifts to `11 ∣ u ∨ 11 ∣ v`, cubic/quartic step polynomials mod 11, and `magic_square_eleven_dichotomy` (`11` divides all 9 entries or none). Exact. |
| `MagicSquared.Modular.Mod13` | `VERIFIED` | 21 | Std | Exhaustive `ZMod 13` classification (43/2197 survivors); lifts to `13 ∣ u ∨ 13 ∣ v` unconditionally, `±2C (mod 13)` law when `13 ∤ C`, and `13 ∣ S.a11 ↔ ∃ x ∈ S.toList, 13 ∣ x`. Exact. |
| `MagicSquared.Modular.Mod16` | `VERIFIED` | 46 | Std | Exhaustive `ZMod 16` classification; lifts to `8 ∣ u ∧ 8 ∣ v`, `16 ∣ u ∨ 16 ∣ v ∨ (16 ∣ u + v ∧ 16 ∣ u - v)`, and `Odd S.a11 → ∀ x ∈ S.toList, x % 8 = 1`. Exact. |
| `MagicSquared.Modular.Mod17` | `VERIFIED` | 26 | Std | Exact `ZMod 17` survivor law (105 survivors); lifts to `17 ∣ u ∨ 17 ∣ v` when `17 ∤ C`, and unconditionally `17 ∣ u * v * (u - v) * (u + v)`. Exact. |
| `MagicSquared.Modular.Mod19` | `VERIFIED` | 33 | Std | Exact `ZMod 19` classification (`u = 0` with `v ∈ {0, ±3C, ±4C}` or symmetric); lifts to `19 ∣ u ∨ 19 ∣ v` and `19 ∣ S.a11 ↔ ∃ x ∈ S.toList, 19 ∣ x`. Exact. |
| `MagicSquared.Modular.Mod23` | `VERIFIED` | 21 | Std | Exact `ZMod 23` survivor law (188 survivors); proves no non-degenerate survivors (`23` divides at least one of the 4 steps) and `23 ∣ C → 23 ∣ u ∧ 23 ∣ v`. Exact. |
| `MagicSquared.Modular.Mod24` | `VERIFIED` | 10 | Std | Proves `primitive_all_roots_coprime_six` (`2 ∤ r_ij ∧ 3 ∤ r_ij` on primitive `R`) and `twenty_four_dvd_steps` (`24 ∣ u, v, u + v, u - v`). Exact. |
| `MagicSquared.Modular.Mod25` | `VERIFIED` | 28 | Std | Exact `ZMod 25` classification; lifts to `25 ∣ u * v` unconditionally, `625 ∣` step product when `5 ∤ C`, and `magicSquare_mod25_dichotomy`. Exact. |
| `MagicSquared.Modular.Mod27` | `VERIFIED` | 35 | Std | Exact `ZMod 27` classification; lifts to `3 ∣ u, v`, `9 ∣` some step, `243 ∣` step product, and `3 ∣ C → 9 ∣ C ∧ 27 ∣ u ∧ 27 ∣ v`. Exact. |
| `MagicSquared.Modular.Mod29` | `VERIFIED` | 36 | Std | Exact `ZMod 29` survivor law; proves `C = 0 ∨ u = 0 ∨ v = 0` in `ZMod 29`, lifting to `29 ∣ C ∨ 29 ∣ u ∨ 29 ∣ v` (`29 ∣ C * u * v`). Exact. |
| `MagicSquared.Modular.Mod32` | `VERIFIED` | 58 | Std | Exact `ZMod 32` analysis; proves `8 ∣ u, v`, mod-16 step dichotomy, `2 ∣ C → 16 ∣ u, v`, `C % 32 = 4 → 32 ∣ u, v`, and `lucas_mod32_sharpness` (`ZMod 32` gives no obstruction beyond `C % 8 = 1, 8 ∣ u, v` on odd centers). Exact. |
| `MagicSquared.Modular.PrimeMod4` | `VERIFIED` | 4 | Std | Proves `prime_three_mod_four_dvd_all_roots` and `primitive_center_primes_one_mod_four` (every prime `p ∣ R.r11` on primitive `R` satisfies `p % 4 = 1`, hence `R.r11 % 4 = 1`). Exact. |
| `MagicSquared.Modular.PrimeThreeModEight` | `VERIFIED` | 4 | Std | Proves `¬ IsSquare (2 : ZMod p)` for `p % 8 = 3` via Gauss's lemma (avoiding heavy `QuadraticReciprocity` import) and `primitive_no_root_divisible_by_prime_three_mod_eight` (`p % 8 = 3` divides none of the 9 roots of primitive `R`). Exact. |
| `MagicSquared.Modular.PrimeFiveModEight` | `VERIFIED` | 9 | Std | Proves `¬ IsSquare (2 : ZMod p)` for `p % 8 = 5` via Fermat's little theorem on `((1 + i)/s)^4 = -1`, and perimeter-to-center coupling (`p ∣ perimeter root → p ∣ c, opposite root, and p² ∣ step`). Exact. |
| `MagicSquared.Modular.TwoAdicValuations` | `VERIFIED` | 13 | Std | Proves sharp `2^13 = 8192 ∣ u * v * (u + v) * (u - v)` whenever `8 ∣ u, v` (`step_prod_not_dvd_16384_example` at `u=8, v=16`), `roots_odd_of_primitive`, and `eight_thousand_one_hundred_ninety_two_dvd_step_prod_lucas`. *(Minor note: `namespace TwoAdicValuations`; frozen baseline.)* |
| `MagicSquared.Modular.Ultrametric` | `VERIFIED` | 14 | Std | Defines `vp p n := padicValNat p n.natAbs`; proves strict ultrametricity `vp_add_eq_min_of_ne`, odd-prime `vp_add_or_sub_eq_of_eq`, `odd_prime_valuation_three_min` (`count (min ...) ≥ 3`), `odd_prime_valuation_not_all_distinct`, and `odd_prime_valuation_at_most_two_values`. Exact. |

### 4.2 Newly Authored / Gated Division 2 Modules

| Card | Worker | Module / File | Status | Decls | Mathematical Fidelity & Audit Notes |
| :---: | :---: | :--- | :---: | :---: | :--- |
| 2X | `d2a-4` | `MagicSquared.Modular.ThreeAdicValuations` | `VERIFIED` | 21 | **Audited PASS.** Combines `Mod24`, `Mod9`, `Mod27`, and `Ultrametric` at `p = 3` to prove exact multiplicity `count (min (vp 3 u) (vp 3 v)) = 3` (since two units mod 3 have sum or difference divisible by 3!), `¬ 3 ∣ R.r11`, `1 ≤ min (vp 3 u) (vp 3 v)`, sharp `81 ∣` and `243 ∣` step-product bounds (with sharpness witness `u=24, v=48`), and `3 ∣ C → 2 ≤ vp 3 C ∧ 3 ≤ min (vp 3 u) (vp 3 v) ∧ 13 ≤ vp 3 (step_prod)`. |
| 2Y | `d2a-5` | `MagicSquared.Modular.FiveAdicValuations` | `VERIFIED` | 12 | **Audited PASS.** Combines `Mod5`, `Mod25`, and `Ultrametric` at `p = 5` to prove `1 ≤ vp 5 (step_prod)`, `2 ≤ vp 5 u + vp 5 v`, `five_adic_step_valuation_dichotomy`, and `five_adic_mod25_dichotomy` (`1 ≤ min` with sum `≥ 4`, OR `25 ∣ C`, `count 0 = 3`, `vp 5 (u ± v) = 0`, and one of `u, v` divisible by `25`). |
| 2Z | `d2a-6` | `MagicSquared.Modular.SevenAdicValuations` | `UNGATED` (on disk, clean) | 19 (src) | **Source Audited PASS.** Proves `¬ (7 ∣ R.r11)`, `¬ ((7 : ℤ) ∣ C)`, `vp 7 C = 0`, 7-adic ultrametric `count ≥ 3` / `¬ Nodup`, sharp `seven_adic_steps_dichotomy` (`2401 ∣ step_prod` vs `count 0 = 3`), and `primitive_dichotomy_steps_or_corner_div49`. |
| 2AA | `d2b-1` | `MagicSquared.Modular.ElevenThirteenAdic` | `VERIFIED` | 18 | **Audited PASS.** Proves `¬ (11 ∣ R.r11)` and no root of primitive `R` divisible by `11`, `vp 11 x = 0` on all entries, 11-adic and 13-adic ultrametric + `Mod11`/`Mod13` dichotomies (`±3C mod 11`, `±2C mod 13`), `13 ∣ R.r11 → 169 ∣ C ∧ min = 0 ∧ 169 ∣ u * v`, and `143 ∣ u * v`. |
| 2W | `d2a-3` | `MagicSquared.Modular.Mod43And59` | `UNGATED` (on disk, clean) | 32 (src) | **Source Audited PASS.** Proves all-or-nothing root propagation for `p % 8 = 3`, explicit root/center/entry exclusions on primitive `R` for all `p ∈ [3, 11, 19, 43, 59, 67, 83]` (`Nat.Coprime r 18619109391`), and `magic_square_43_dichotomy` / `magic_square_59_dichotomy`. |
| 2AB | `d2b-2` | `MagicSquared.Modular.Mod64Steps` | `UNGATED` (on disk, clean) | 21 (src) | **Source Audited PASS.** Proves Hensel odd-square completeness mod 64 (`n % 8 = 1 ↔ ∃ m, 64 ∣ n - (2m+1)^2`), mod-16/32/64 step & entry congruences, even-center descent (`2 ∣ C → 32 ∣ u, v`; `8 ∣ C → 128 ∣ u, v`), and primitive summary (`1990656 = 2^13 * 3^5 ∣ step_prod`). *(Note: worker `d2b-2` is actively checking/gating; theorem statements are 100% sound.)* |
| 2U | `d2a-1` | `MagicSquared.Modular.Mod37` | Pending worker | — | Not yet written to `MagicSquared/Modular/` at audit snapshot; `@lead-2` to gate & check on arrival. |
| 2V | `d2a-2` | `MagicSquared.Modular.Mod41` | Pending worker | — | Not yet written to `MagicSquared/Modular/` at audit snapshot; `@lead-2` to gate & check on arrival. |
| 2AC | `d2b-3` | `MagicSquared.Modular.Mod31And47` | Pending worker | — | Not yet written to `MagicSquared/Modular/` at audit snapshot; `@lead-2` to gate & check on arrival. |
| 2AD | `d2b-4` | `search/residue_cover.py` | Pending worker | — | Compute task not yet written at audit snapshot; `@lead-2` to verify consistency with `Mod5..Mod32` universal step divisors ($2^{13} \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23$ on `AllPositiveSquares` / primitives). |

---

## 5. Axiom & Freeze Telemetry Verification (`telemetry/verifications.jsonl`)

All 36 currently gated modules in Divisions 1 and 2 (`13 Core + 23 Modular`) were mechanically cross-checked against `telemetry/verifications.jsonl`:

1. **Standard Axioms Only**: Every gated module in `MagicSquared.Core.*` and `MagicSquared.Modular.*` has `"axioms": ["Classical.choice", "Quot.sound", "propext"]` — zero computational trust (`Lean.ofReduceBool`), zero `sorryAx`, and zero custom axioms. All finite `ZMod m` classifications (`Mod5` through `Mod32`) use pure kernel reduction (`decide` + quadratic scaling from `C ≠ 0` to `C = 1`), never `native_decide`.
2. **SHA-256 Immutability**: Every single gated file's on-disk SHA-256 hash matches its `sha256` digest recorded in `telemetry/verifications.jsonl` (`sha_ok=True` across all 36 modules).
3. **Minor Non-Blocking Observations for Leads**:
   - **Legacy baseline namespaces**: Three baseline modules (`MagicSquared/Modular/Mod7.lean` using `MagicSquared.Mod7`, `TwoAdicValuations.lean` using `TwoAdicValuations`, `Ultrametric.lean` using `MagicSquared.Ultrametric`) use slightly shorter namespaces than `MagicSquared.Modular.<Stem>`; these are frozen baseline modules documented in `API.md` and `div2.md`, and all new Division 1 & 2 modules strictly open `MagicSquared.Core.<Stem>` / `MagicSquared.Modular.<Stem>`.
   - **Queued ungated files**: `MainTheoremStatement`, `CenterParityAndSign`, `SevenAdicValuations`, `Mod43And59`, and `Mod64Steps` are already mathematically audited as clean in source; `@lead-1` and `@lead-2` should ensure `build_module.py` records `VERIFIED` for each as the serialized build lock drains.
