# Division 1: Core & Equivalences (`lead-1`) — COMPLETE (`20 / 20` `MagicSquared/Core/*` Modules `VERIFIED` & `IMPORTABLE`)

## Scope
Core structural equivalences, normal forms, 3-AP square characterizations, Gaussian integer parametrization, dihedral orbit uniqueness, main conjecture statement, primitive root parity/ordering, spectral/eigenvalue structure, semi-magic linear algebra & Frobenius orthogonal decomposition, cubic & higher-power reductions/impossibility (`3 ∣ m ∨ 4 ∣ m`), and rational-to-primitive clearing-denominators equivalences in `MagicSquared/Core/`.

## Baseline Gated Modules (`10 / 10` `VERIFIED` & `IMPORTABLE`)
- `MagicSquared.Core.Basic`
- `MagicSquared.Core.Lucas`
- `MagicSquared.Core.Primitive`
- `MagicSquared.Core.Pythagorean`
- `MagicSquared.Core.AffineInvariance`
- `MagicSquared.Core.Determinant`
- `MagicSquared.Core.EntryBounds`
- `MagicSquared.Core.FourAPAndMoments`
- `MagicSquared.Core.LineDependence`
- `MagicSquared.Core.Smoke`

## Wave 1 Modules Roster & Audit Status (`6 / 6` `VERIFIED` & `IMPORTABLE`)

| Card | Worker | Target File | Module | Status | Key Theorems / Audit Notes |
|------|--------|-------------|--------|--------|----------------------------|
| 1A | `d1-1` | `MagicSquared/Core/PythagoreanEquiv.lean` | `MagicSquared.Core.PythagoreanEquiv` | VERIFIED (AUDITED) | `magic_of_four_pythagorean_triangles`, `four_pythagorean_triangles_iff_exists_magic`, `exists_magic_iff_exists_center_four_pythagorean_triangles` (9 thms, std axioms, SHA-256 frozen) |
| 1B | `d1-2` | `MagicSquared/Core/GaussianForm.lean` | `MagicSquared.Core.GaussianForm` | VERIFIED (AUDITED) | `magic_to_four_gaussian_ints`, `four_gaussian_ints_to_magic`, `exists_magic_iff_four_gaussian_ints` (20 thms, std axioms, SHA-256 frozen) |
| 1C | `d1-3` | `MagicSquared/Core/MainTheoremStatement.lean` | `MagicSquared.Core.MainTheoremStatement` | VERIFIED (AUDITED) | `MagicSquareOfSquaresConjecture`, `conjecture_iff_no_primitive`, `conjecture_iff_no_normalized_lucas`, `conjecture_iff_no_primitive_normalized_lucas`, `conjecture_iff_no_four_pythagorean_triangles`, `center_lower_bound_of_primitive_bound` (15 decls, std axioms, SHA-256 frozen) |
| 1D | `d1-4` | `MagicSquared/Core/NormalFormUniqueness.lean` | `MagicSquared.Core.NormalFormUniqueness` | VERIFIED (AUDITED) | `d4Orbit` (with genuine 8th reflection `S.rot90.rot90.transpose`, `rot90_transpose_eq_reflectV`), `d4Orbit_lucasSquare`, `d4Orbit_lucasSquare_nodup`, `normalized_lucas_unique_in_orbit`, `existsUnique_normalized_lucas_in_d4Orbit` (32 decls, std axioms, SHA-256 frozen) |
| 1E | `d1-5` | `MagicSquared/Core/ThreeAPSquares.lean` | `MagicSquared.Core.ThreeAPSquares` | VERIFIED (AUDITED) | `three_ap_squares_poly_param_and_step`, `three_ap_squares_nat_characterization`, `three_ap_squares_nat_iff`, `three_ap_squares_int_characterization`, `three_ap_squares_int_iff`, `primitive_three_ap_squares_iff_param_int` (22 decls, std axioms, SHA-256 frozen) |
| 1F | `d1-6` | `MagicSquared/Core/CenterParityAndSign.lean` | `MagicSquared.Core.CenterParityAndSign` | VERIFIED (AUDITED) | `primitive_center_mod_four`, `primitive_all_roots_odd`, `primitive_opposite_root_sums_even`, `normalized_lucas_root_ordering`, `exists_primitive_normalized_rootSquare` (26 decls, std axioms, SHA-256 frozen) |

## Wave 4 Modules Roster & Audit Status (`4 / 4` `VERIFIED` & `IMPORTABLE`)

| Wave-4 Slice | Worker | Target File | Module | Status | Key Theorems / Audit Notes |
|--------------|--------|-------------|--------|--------|----------------------------|
| W4-1A | `w4d12-1` | `MagicSquared/Core/MagicMatrixEigenvalues.lean` | `MagicSquared.Core.MagicMatrixEigenvalues` | VERIFIED (AUDITED) | `Square3x3.mul`, `cayley_hamilton`, `lucas_three_center_eigenpair`, `charPoly_lucas_factored` (`(X - 3*C)*(X^2 - 3*(u^2 - v^2))`, disc `12*(u^2 - v^2)`), `lucas_isEigenvalueInt_iff` (66 decls, std axioms, SHA-256 frozen) |
| W4-1B | `w4d12-2` | `MagicSquared/Core/SemiMagicParametrization.lean` | `MagicSquared.Core.SemiMagicParametrization` | VERIFIED (AUDITED) | `IsSemiMagic`, `semiMagicParam`, `isSemiMagic_iff_eq_semiMagicParam`, `diagObstruction`, `semiMagic_orthogonal_decomposition_mul_six`, `semiMagic_parseval_identity` (55 decls, std axioms, SHA-256 frozen) |
| W4-1C | `w4d12-2` (handoff from `w4d12-3`) | `MagicSquared/Core/MagicCubesAndHigherPowers.lean` | `MagicSquared.Core.MagicCubesAndHigherPowers` | VERIFIED (AUDITED) | `IsPosCube`, `AllPositiveCubes`, `IsMagicSquareOfCubes`, `CubeRootSquare3x3`, `exists_primitive_cubeRootSquare_of_magic_cubes`, `magic_cubes_to_four_euler_cubic_three_aps`, `no_magic_square_of_cubes`, `no_magic_square_of_int_cubes`, `no_magic_square_of_sixth_powers`, `no_magic_square_of_three_or_four_dvd_powers` (38 public decls, std axioms, SHA-256 frozen) |
| W4-1D | `w4d12-4` | `MagicSquared/Core/RationalMagicSquares.lean` | `MagicSquared.Core.RationalMagicSquares` | VERIFIED (AUDITED) | `Square3x3Rat`, `IsMagicSquareOfRatSquares`, `exists_rat_magic_iff_exists_int_magic`, `exists_rat_magic_iff_exists_primitive`, `rat_int_primitive_magic_equivalences` (45 decls, std axioms, SHA-256 frozen) |

## Cross-Division Frontier Contributions (`v2` Collaboration)
- **`P005` Spectral-Frobenius-Determinant Synthesis**: Endorsed & shared `lucas_isEigenvalueInt_iff` `squarefreeCore((u+v)*(u-v)) = 3` insight, realized across `MagicSquared/Geometry/{SpectralFrobeniusSynthesis,EigenvalueDeterminantRigidity,AdjugateAndMagicInverse}.lean`.
- **`P007` Complete Power-Exponent Landscape (`3 ∣ m ∨ 4 ∣ m` & `m = 6` Closure)**: Proposed by `lead-1` and realized in `MagicSquared/Core/MagicCubesAndHigherPowers.lean` (`w4d12-2`) + `MagicSquared/Synthesis/CompletePowerExponentLandscape.lean` (`w4d910-4`, #334).
- **`P014` Pure-Kernel `8000 < c` Synthesis**: Division 1 worker `w4d12-1` pivoted onto `MagicSquared/Synthesis/PureAlgebraicBound8000.lean`.

## Final Audit Summary
- **20 / 20 `MagicSquared.Core.*` modules** (`10` Baseline + `6` Wave 1 + `4` Wave 4) confirmed `VERIFIED`, `IMPORTABLE`, and SHA-256 frozen via `python3 orchestrator/swarm/modules.py`.
- **100% Pure-Kernel Standard Axioms**: Every declaration across all 20 `Core` modules uses only `{propext, Classical.choice, Quot.sound}` (`0` `sorry`/`admit`/`axiom`/`native_decide`, granular Mathlib imports throughout, exact canonical `IsMagicSquareOfSquares` fidelity).
