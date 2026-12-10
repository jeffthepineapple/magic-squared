#!/usr/bin/env python3
"""Generate orchestrator/swarm/registry.json, task cards, division trackers, and Swarm UI plan.json."""

import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SWARM_DIR = os.path.join(ROOT, "orchestrator", "swarm")
TASKS_DIR = os.path.join(SWARM_DIR, "tasks")
DIVS_DIR = os.path.join(SWARM_DIR, "divisions")
PLAN_JSON = "/home/dill/.gemini/antigravity/brain/0eabc89d-6a22-4228-aa0e-6768f4d620bb/.system_generated/swarm/plan.json"

ROSTER = [
    # Leads (10)
    ("lead-1", 1, "LEAD-1", "orchestrator/swarm/divisions/div1.md", "Lead Core & Equivalences", "t-core"),
    ("lead-2", 2, "LEAD-2", "orchestrator/swarm/divisions/div2.md", "Lead Modular & p-adic", "t-mod-gauss"),
    ("lead-3", 3, "LEAD-3", "orchestrator/swarm/divisions/div3.md", "Lead Gaussian & omega(c)", "t-mod-gauss"),
    ("lead-4", 4, "LEAD-4", "orchestrator/swarm/divisions/div4.md", "Lead Elliptic Curves", "t-ell-desc"),
    ("lead-5", 5, "LEAD-5", "orchestrator/swarm/divisions/div5.md", "Lead Algebraic Geometry", "t-geom-lit"),
    ("lead-6", 6, "LEAD-6", "orchestrator/swarm/divisions/div6.md", "Lead Infinite Descent", "t-ell-desc"),
    ("lead-7", 7, "LEAD-7", "orchestrator/swarm/divisions/div7.md", "Lead Sieves & Certificates", "t-cert-sieve"),
    ("lead-8", 8, "LEAD-8", "orchestrator/swarm/divisions/div8.md", "Lead Literature Witnesses", "t-geom-lit"),
    ("lead-9", 9, "LEAD-9", "orchestrator/swarm/divisions/div9.md", "Lead Synthesis & Review", "t-synth-dash"),
    ("lead-10", 10, "LEAD-10", "orchestrator/swarm/divisions/div10.md", "Lead Integration & Dashboard", "t-synth-dash"),
    # Div 1 (6)
    ("d1-1", 1, "1A", "MagicSquared/Core/PythagoreanEquiv.lean", "Prove 4-triangle equivalence iff", "t-core"),
    ("d1-2", 1, "1B", "MagicSquared/Core/GaussianForm.lean", "Prove Gaussian integer formulation", "t-core"),
    ("d1-3", 1, "1C", "MagicSquared/Core/MainTheoremStatement.lean", "Formalize main conjecture equivalences", "t-core"),
    ("d1-4", 1, "1D", "MagicSquared/Core/NormalFormUniqueness.lean", "Prove D4 orbit & normal form uniqueness", "t-core"),
    ("d1-5", 1, "1E", "MagicSquared/Core/ThreeAPSquares.lean", "Parametrize 3-APs of positive squares", "t-core"),
    ("d1-6", 1, "1F", "MagicSquared/Core/CenterParityAndSign.lean", "Prove primitive odd-root parity laws", "t-core"),
    # Div 2 (10)
    ("d2a-1", 2, "2U", "MagicSquared/Modular/Mod37.lean", "Prove ZMod 37 local obstructions", "t-mod-gauss"),
    ("d2a-2", 2, "2V", "MagicSquared/Modular/Mod41.lean", "Prove ZMod 41 local obstructions", "t-mod-gauss"),
    ("d2a-3", 2, "2W", "MagicSquared/Modular/Mod43And59.lean", "Exclude primes 3 mod 8 from roots", "t-mod-gauss"),
    ("d2a-4", 2, "2X", "MagicSquared/Modular/ThreeAdicValuations.lean", "Prove 3-adic step valuation laws", "t-mod-gauss"),
    ("d2a-5", 2, "2Y", "MagicSquared/Modular/FiveAdicValuations.lean", "Prove 5-adic step valuation dichotomy", "t-mod-gauss"),
    ("d2a-6", 2, "2Z", "MagicSquared/Modular/SevenAdicValuations.lean", "Prove 7-adic center & step laws", "t-mod-gauss"),
    ("d2b-1", 2, "2AA", "MagicSquared/Modular/ElevenThirteenAdic.lean", "Prove 11-adic and 13-adic laws", "t-mod-gauss"),
    ("d2b-2", 2, "2AB", "MagicSquared/Modular/Mod64Steps.lean", "Prove deeper 2-adic mod 64 laws", "t-mod-gauss"),
    ("d2b-3", 2, "2AC", "MagicSquared/Modular/Mod31And47.lean", "Prove ZMod 31 and 47 exclusions", "t-mod-gauss"),
    ("d2b-4", 2, "2AD", "search/residue_cover.py", "Compute prime-power residue covers", "t-mod-gauss"),
    # Div 3 (13)
    ("d3a-1", 3, "3A", "MagicSquared/Gaussian/GaussianUnits.lean", "Fix & gate GaussianInt unit lemmas", "t-mod-gauss"),
    ("d3a-2", 3, "3B", "MagicSquared/Gaussian/PurePowerCoprime.lean", "Prove Gaussian prime power coprimality", "t-mod-gauss"),
    ("d3a-3", 3, "3C", "MagicSquared/Gaussian/PrimePowerImpossibility.lean", "Prove prime-power center impossibility", "t-mod-gauss"),
    ("d3a-4", 3, "3D", "MagicSquared/Gaussian/PrimeCenterDirect.lean", "Prove direct prime center impossibility", "t-mod-gauss"),
    ("d3a-5", 3, "3E", "MagicSquared/Gaussian/MinFourRepresentations.lean", "Prove >=4 Pythagorean representations", "t-mod-gauss"),
    ("d3a-6", 3, "3F", "MagicSquared/Gaussian/InertCenterNoAP.lean", "Prove inert centers forbid 3-APs", "t-mod-gauss"),
    ("d3a-7", 3, "3G", "MagicSquared/Gaussian/CenterOneImpossibility.lean", "Exclude small centers c <= 5", "t-mod-gauss"),
    ("d3a-8", 3, "3H", "MagicSquared/Gaussian/Center65Impossibility.lean", "Exclude smallest 2-prime center c=65", "t-mod-gauss"),
    ("d3a-9", 3, "3I", "MagicSquared/Gaussian/TwoPrimeAreaIdentities.lean", "Prove two-prime area composition laws", "t-mod-gauss"),
    ("d3a-10", 3, "3J", "MagicSquared/Gaussian/BrahmaguptaFibonacci.lean", "Prove Brahmagupta-Fibonacci identities", "t-mod-gauss"),
    ("d3a-11", 3, "3K", "MagicSquared/Gaussian/StepProductDivisor.lean", "Prove 3,317,760 divides step product", "t-mod-gauss"),
    # Div 3b, 4c, 6b second-order proofs (8)
    ("d346b-1", 3, "3L", "MagicSquared/Gaussian/SingleSplitPrimeImpossibility.lean", "Prove >=2 primes 1 mod 4 & c>=65", "t-mod-gauss"),
    ("d346b-2", 3, "3M", "MagicSquared/Gaussian/TwoPrimeValuationRigidity.lean", "Prove p,q valuation rigidity on c=pq", "t-mod-gauss"),
    ("d346b-3", 4, "4I", "MagicSquared/Elliptic/HeightLowerBound.lean", "Prove abscissa height bound X >= 4225", "t-ell-desc"),
    ("d346b-4", 6, "6B", "MagicSquared/Descent/NoSquareStep.lean", "Prove no step is a square w^2", "t-ell-desc"),
    ("d346b-5", 6, "6D", "MagicSquared/Descent/NoOppositeFourthPowers.lean", "Prove no opposite entries are 4th powers", "t-ell-desc"),
    ("d346b-6", 6, "6E", "MagicSquared/Descent/MagicSquareOfFourthPowersImpossible.lean", "Prove no magic square of 4th powers", "t-ell-desc"),
    ("d346b-7", 6, "6F", "MagicSquared/Descent/SquarefreeCoreBounds.lean", "Prove step squarefree core & >=120 bound", "t-ell-desc"),
    ("d346b-8", 6, "6K", "MagicSquared/Descent/StepRatioObstructions.lean", "Prove step product & ratio obstructions", "t-ell-desc"),
    # Div 4 (11)
    ("d4a-1", 4, "4A", "MagicSquared/Elliptic/CongruentCurve.lean", "Map magic squares to 4 congruent curves", "t-ell-desc"),
    ("d4a-2", 4, "4B", "MagicSquared/Elliptic/TwoTorsion.lean", "Classify 2-torsion on E_d", "t-ell-desc"),
    ("d4a-3", 4, "4C", "MagicSquared/Elliptic/CurveScaling.lean", "Prove quadratic scaling on E_d", "t-ell-desc"),
    ("d4a-4", 4, "4D", "MagicSquared/Elliptic/DuplicationFormula.lean", "Prove Bachet-Fermat duplication on E_d", "t-ell-desc"),
    ("d4a-5", 4, "4E", "MagicSquared/Elliptic/HomogeneousTwoCover.lean", "Formalize coupled 2-covering space", "t-ell-desc"),
    ("d4a-6", 4, "4F", "MagicSquared/Elliptic/LinkedGenusFiveSystem.lean", "Eliminate center across genus-5 system", "t-ell-desc"),
    ("d4a-7", 4, "4G", "MagicSquared/Elliptic/AreaProductIdentity.lean", "Relate triangle areas to elliptic Y", "t-ell-desc"),
    ("d4b-1", 4, "4J", "MagicSquared/Elliptic/CrossRatioInvariants.lean", "Prove four-curve pencil invariants", "t-ell-desc"),
    ("d4b-2", 4, "4K", "MagicSquared/Elliptic/OneAndTwoNotCongruent.lean", "Prove 1 and 2 are not congruent numbers", "t-ell-desc"),
    ("d4b-3", 4, "4L", "MagicSquared/Elliptic/ThreeAPParametrization.lean", "Prove rational 3-AP curve parametrization", "t-ell-desc"),
    # Div 5 (11)
    ("d5-1", 5, "5A", "MagicSquared/Geometry/NoBimagic3x3.lean", "Prove Benson-Jacoby no 3x3 bimagic", "t-geom-lit"),
    ("d5-2", 5, "5B", "MagicSquared/Geometry/MultiplicativeMagicSquares.lean", "Construct multiplicative magic of squares", "t-geom-lit"),
    ("d5-3", 5, "5C", "MagicSquared/Geometry/FourCenterLinesSolved.lean", "Verify 4-center-line 9-square witness", "t-geom-lit"),
    ("d5-4", 5, "5D", "MagicSquared/Geometry/LoShuUniqueness.lean", "Prove Lo Shu normal 3x3 center=5", "t-geom-lit"),
    ("d5-5", 5, "5E", "MagicSquared/Geometry/SixQuadricsVariety.lean", "Prove 6-quadric variety equivalence", "t-geom-lit"),
    ("d5-6", 5, "5F", "MagicSquared/Geometry/DegenerateClassification.lean", "Classify 8 degenerate Lucas loci", "t-geom-lit"),
    ("d5-7", 5, "5G", "MagicSquared/Geometry/HourglassInfiniteFamily.lean", "Construct infinite 7-square hourglasses", "t-geom-lit"),
    ("d5-8", 5, "5H", "MagicSquared/Geometry/CentralCrossInfiniteFamily.lean", "Construct infinite 5-square crosses", "t-geom-lit"),
    ("d5-9", 5, "5I", "MagicSquared/Geometry/PerimeterSumIdentities.lean", "Prove corner, edge & knight identities", "t-geom-lit"),
    ("d5-10", 5, "5J", "MagicSquared/Geometry/AntipodalPairs.lean", "Prove antipodal pair characterization", "t-geom-lit"),
    ("d5-11", 5, "5K", "MagicSquared/Geometry/PowerSumHierarchy.lean", "Prove k=1,2,3 power-sum hierarchy", "t-geom-lit"),
    # Div 6 (12) + 7A in d6a-8
    ("d6a-1", 6, "6A", "MagicSquared/Descent/FermatDiffFourth.lean", "Prove a^4 - b^4 != c^2 via descent", "t-ell-desc"),
    ("d6a-2", 6, "6C", "MagicSquared/Descent/NoDoubleSquareStep.lean", "Prove no step is 2*w^2 via FLT4", "t-ell-desc"),
    ("d6a-3", 6, "6G", "MagicSquared/Descent/MinimumEntryEdgeOnly.lean", "Prove entry 1 can only sit on an edge", "t-ell-desc"),
    ("d6a-4", 6, "6H", "MagicSquared/Descent/NoSharedPythagoreanLeg.lean", "Prove all 8 Pythagorean legs distinct", "t-ell-desc"),
    ("d6a-5", 6, "6I", "MagicSquared/Descent/NonNegativeSquaresPrimePower.lean", "Prove 0 never appears in nonneg magic", "t-ell-desc"),
    ("d6a-6", 6, "6J", "MagicSquared/Descent/RootRatioBounds.lean", "Prove root sum and ratio bounds", "t-ell-desc"),
    ("d6a-7", 6, "6L", "MagicSquared/Descent/CoprimeStepGCD.lean", "Prove gcd(C, u, v) = 1 on primitives", "t-ell-desc"),
    ("d6a-8", 7, "7A", "MagicSquared/Certificates/CheckerSoundness.lean", "Prove unconditional center checker sound", "t-cert-sieve"),
    # Div 7/9/10 Cohort 2 compute, review & tooling (10)
    ("d7910-1", 7, "7G", "search/crosscheck.py", "Cross-check primitive centers c<=10^6", "t-cert-sieve"),
    ("d7910-2", 7, "7F", "search/smt_probe.py", "Probe 8-of-9 near-miss configurations", "t-cert-sieve"),
    ("d7910-3", 7, "7D", "search/verify_summary.py", "Audit search.json and Lean shards", "t-cert-sieve"),
    ("d7910-4", 9, "9F", "orchestrator/swarm/MATHLIB_API.md", "Map Mathlib v4.16 number-theory APIs", "t-synth-dash"),
    ("d7910-5", 9, "9D", "orchestrator/swarm/reviews/core_modular_review.md", "Audit Core & Modular statement fidelity", "t-synth-dash"),
    ("d7910-6", 9, "9E", "orchestrator/swarm/reviews/gaussian_descent_review.md", "Audit Gaussian/Elliptic/Descent fidelity", "t-synth-dash"),
    ("d7910-7", 10, "10A", "orchestrator/integrate.py", "Build MagicSquared.lean integrator", "t-synth-dash"),
    ("d7910-8", 10, "10D", "orchestrator/extract_graph.py", "Extract verified Lean dependency DAG", "t-synth-dash"),
    ("d7910-9", 10, "10C", "orchestrator/update_dashboard.py", "Upgrade HTML DAG & wave dashboard", "t-synth-dash"),
    ("d7910-10", 10, "10E", "orchestrator/status_report.py", "Generate division & milestone report", "t-synth-dash"),
    # Div 7 certified shards (10)
    ("d7s-1", 7, "7B_01", "MagicSquared/Certificates/Shard01.lean", "Certify centers 1..5000", "t-cert-sieve"),
    ("d7s-2", 7, "7B_02", "MagicSquared/Certificates/Shard02.lean", "Certify centers 5001..10000", "t-cert-sieve"),
    ("d7s-3", 7, "7B_03", "MagicSquared/Certificates/Shard03.lean", "Certify centers 10001..15000", "t-cert-sieve"),
    ("d7s-4", 7, "7B_04", "MagicSquared/Certificates/Shard04.lean", "Certify centers 15001..20000", "t-cert-sieve"),
    ("d7s-5", 7, "7B_05", "MagicSquared/Certificates/Shard05.lean", "Certify centers 20001..25000", "t-cert-sieve"),
    ("d7s-6", 7, "7B_06", "MagicSquared/Certificates/Shard06.lean", "Certify centers 25001..30000", "t-cert-sieve"),
    ("d7s-7", 7, "7B_07", "MagicSquared/Certificates/Shard07.lean", "Certify centers 30001..35000", "t-cert-sieve"),
    ("d7s-8", 7, "7B_08", "MagicSquared/Certificates/Shard08.lean", "Certify centers 35001..40000", "t-cert-sieve"),
    ("d7s-9", 7, "7B_09", "MagicSquared/Certificates/Shard09.lean", "Certify centers 40001..45000", "t-cert-sieve"),
    ("d7s-10", 7, "7B_10", "MagicSquared/Certificates/Shard10.lean", "Certify centers 45001..50000", "t-cert-sieve"),
    # Div 8 (7 + d9b-2 = 8)
    ("d8-1", 8, "8A", "MagicSquared/Literature/ParkerSquare.lean", "Formalize Parker Square properties", "t-geom-lit"),
    ("d8-2", 8, "8B", "MagicSquared/Literature/RepeatedEightLines.lean", "Formalize 8-line repeated-square witness", "t-geom-lit"),
    ("d8-3", 8, "8C", "MagicSquared/Literature/EulerSemiMagic.lean", "Formalize Euler 9-square semi-magic", "t-geom-lit"),
    ("d8-4", 8, "8D", "MagicSquared/Literature/SallowsSevenLines.lean", "Formalize 7-of-8-line 9-square witness", "t-geom-lit"),
    ("d8-5", 8, "8E", "MagicSquared/Literature/BremnerSevenSquares.lean", "Formalize Bremner 7-of-9 magic witness", "t-geom-lit"),
    ("d8-6", 8, "8F", "MagicSquared/Literature/SmallTwoPrimeExclusions.lean", "Prove pure exclusions for c=85 and c=145", "t-geom-lit"),
    ("d8-7", 8, "8G", "MagicSquared/Literature/MorgensternBremnerParam.lean", "Formalize additional 7-of-9 magic squares", "t-geom-lit"),
    # Synthesis, glue & final audit (6)
    ("d9b-1", 7, "7C", "MagicSquared/Certificates/BoundedImpossibility.lean", "Glue shards into c > 50,000 theorem", "t-cert-sieve"),
    ("d9b-2", 8, "8H", "MagicSquared/Literature/SharpnessSynthesis.lean", "Prove unified sharpness synthesis", "t-geom-lit"),
    ("d9b-3", 9, "9A", "MagicSquared/Synthesis/GrandObstructions.lean", "Prove master unconditional obstructions", "t-synth-dash"),
    ("d9b-4", 9, "9B", "MagicSquared/Synthesis/ReducedConjectureEquivalence.lean", "Prove reduced conjecture equivalence", "t-synth-dash"),
    ("d9b-5", 9, "9C", "MagicSquared/Synthesis/PowerAndVariantTable.lean", "Prove power & variant landscape theorem", "t-synth-dash"),
    ("d9b-6", 10, "10B", "MagicSquared/Audit.lean", "Verify exact types of headline theorems", "t-synth-dash"),
    # Wave 4 — Certified Shards 50,001..150,000 (20)
    ("w4cert-1", 7, "7B_11", "MagicSquared/Certificates/Shard11.lean", "Certify centers 50001..55000", "t-cert-sieve"),
    ("w4cert-2", 7, "7B_12", "MagicSquared/Certificates/Shard12.lean", "Certify centers 55001..60000", "t-cert-sieve"),
    ("w4cert-3", 7, "7B_13", "MagicSquared/Certificates/Shard13.lean", "Certify centers 60001..65000", "t-cert-sieve"),
    ("w4cert-4", 7, "7B_14", "MagicSquared/Certificates/Shard14.lean", "Certify centers 65001..70000", "t-cert-sieve"),
    ("w4cert-5", 7, "7B_15", "MagicSquared/Certificates/Shard15.lean", "Certify centers 70001..75000", "t-cert-sieve"),
    ("w4cert-6", 7, "7B_16", "MagicSquared/Certificates/Shard16.lean", "Certify centers 75001..80000", "t-cert-sieve"),
    ("w4cert-7", 7, "7B_17", "MagicSquared/Certificates/Shard17.lean", "Certify centers 80001..85000", "t-cert-sieve"),
    ("w4cert-8", 7, "7B_18", "MagicSquared/Certificates/Shard18.lean", "Certify centers 85001..90000", "t-cert-sieve"),
    ("w4cert-9", 7, "7B_19", "MagicSquared/Certificates/Shard19.lean", "Certify centers 90001..95000", "t-cert-sieve"),
    ("w4cert-10", 7, "7B_20", "MagicSquared/Certificates/Shard20.lean", "Certify centers 95001..100000", "t-cert-sieve"),
    ("w4cert-11", 7, "7B_21", "MagicSquared/Certificates/Shard21.lean", "Certify centers 100001..105000", "t-cert-sieve"),
    ("w4cert-12", 7, "7B_22", "MagicSquared/Certificates/Shard22.lean", "Certify centers 105001..110000", "t-cert-sieve"),
    ("w4cert-13", 7, "7B_23", "MagicSquared/Certificates/Shard23.lean", "Certify centers 110001..115000", "t-cert-sieve"),
    ("w4cert-14", 7, "7B_24", "MagicSquared/Certificates/Shard24.lean", "Certify centers 115001..120000", "t-cert-sieve"),
    ("w4cert-15", 7, "7B_25", "MagicSquared/Certificates/Shard25.lean", "Certify centers 120001..125000", "t-cert-sieve"),
    ("w4cert-16", 7, "7B_26", "MagicSquared/Certificates/Shard26.lean", "Certify centers 125001..130000", "t-cert-sieve"),
    ("w4cert-17", 7, "7B_27", "MagicSquared/Certificates/Shard27.lean", "Certify centers 130001..135000", "t-cert-sieve"),
    ("w4cert-18", 7, "7B_28", "MagicSquared/Certificates/Shard28.lean", "Certify centers 135001..140000", "t-cert-sieve"),
    ("w4cert-19", 7, "7B_29", "MagicSquared/Certificates/Shard29.lean", "Certify centers 140001..145000", "t-cert-sieve"),
    ("w4cert-20", 7, "7B_30", "MagicSquared/Certificates/Shard30.lean", "Certify centers 145001..150000", "t-cert-sieve"),
    # Wave 4 — Div 1 & Div 2 (11)
    ("w4d12-1", 1, "1G", "MagicSquared/Core/MagicMatrixEigenvalues.lean", "Prove Cayley-Hamilton & magic spectrum", "t-core"),
    ("w4d12-2", 1, "1H", "MagicSquared/Core/SemiMagicParametrization.lean", "Parametrize 5D semi-magic space", "t-core"),
    ("w4d12-3", 1, "1I", "MagicSquared/Core/MagicCubesAndHigherPowers.lean", "Formalize magic squares of cubes", "t-core"),
    ("w4d12-4", 1, "1J", "MagicSquared/Core/RationalMagicSquares.lean", "Prove Q-to-Z primitive equivalence", "t-core"),
    ("w4d12-5", 2, "2AE", "MagicSquared/Modular/Mod53.lean", "Prove ZMod 53 local obstructions", "t-mod-gauss"),
    ("w4d12-6", 2, "2AF", "MagicSquared/Modular/Mod61.lean", "Prove ZMod 61 local obstructions", "t-mod-gauss"),
    ("w4d12-7", 2, "2AG", "MagicSquared/Modular/Mod71And79.lean", "Prove ZMod 71 and 79 exclusions", "t-mod-gauss"),
    ("w4d12-8", 2, "2AH", "MagicSquared/Modular/Mod81Steps.lean", "Prove mod-81 3-adic step congruences", "t-mod-gauss"),
    ("w4d12-9", 2, "2AI", "MagicSquared/Modular/MasterStepDivisor.lean", "Prove master step-product divisor", "t-mod-gauss"),
    ("w4d12-10", 2, "2AJ", "MagicSquared/Modular/QuadraticResidueObstruction8of9.lean", "Prove 8-of-9 missing-center QR laws", "t-mod-gauss"),
    ("w4d12-11", 2, "2AK", "MagicSquared/Modular/ModCubesObstruction.lean", "Prove ZMod 9 cube-magic obstructions", "t-mod-gauss"),
    # Wave 4 — Div 3 Gaussian Frontier (8)
    ("w4gauss-1", 3, "3O", "MagicSquared/Gaussian/PrimitiveValuationZeroTheorem.lean", "Prove >=3 triangles p-coprime per prime", "t-mod-gauss"),
    ("w4gauss-2", 3, "3P", "MagicSquared/Gaussian/TwoPrimeGeneralStructure.lean", "Prove 2-prim+1p+1q law for c=p^a*q^b", "t-mod-gauss"),
    ("w4gauss-3", 3, "3Q", "MagicSquared/Gaussian/Center325Impossibility.lean", "Exclude p^2*q centers 325,425,725,845", "t-mod-gauss"),
    ("w4gauss-4", 3, "3R", "MagicSquared/Gaussian/Center1105Impossibility.lean", "Exclude 3-prime centers 1105,1885,2465", "t-mod-gauss"),
    ("w4gauss-5", 3, "3S", "MagicSquared/Gaussian/UniversalPureLowerBound1000.lean", "Prove pure-kernel c > 1500 lower bound", "t-mod-gauss"),
    ("w4gauss-6", 3, "3T", "MagicSquared/Gaussian/RepresentationCountFormula.lean", "Prove Finset representation count bounds", "t-mod-gauss"),
    ("w4gauss-7", 3, "3U", "MagicSquared/Gaussian/P2QValuationObstruction.lean", "Prove p^2*q 7-triangle valuation laws", "t-mod-gauss"),
    ("w4gauss-8", 3, "3V", "MagicSquared/Gaussian/ThreePrimeAreaStructure.lean", "Prove 3-prime c=pqr primitive existence", "t-mod-gauss"),
    # Wave 4 — Div 4, Div 5, Div 6 (18)
    ("w4d456-1", 4, "4M", "MagicSquared/Elliptic/SquareAndDoubleSquareTwists.lean", "Prove E_{k^2} and E_{2k^2} rank-0 over Q", "t-ell-desc"),
    ("w4d456-2", 4, "4N", "MagicSquared/Elliptic/TwoIsogenyDescent.lean", "Prove 2-isogeny and dual factorization", "t-ell-desc"),
    ("w4d456-3", 4, "4O", "MagicSquared/Elliptic/FourTorsionAbsence.lean", "Prove no rational 4-torsion on E_d", "t-ell-desc"),
    ("w4d456-4", 4, "4P", "MagicSquared/Elliptic/PointAdditionLaw.lean", "Prove chord law & 2-torsion translations", "t-ell-desc"),
    ("w4d456-5", 4, "4Q", "MagicSquared/Elliptic/SimultaneousSelmerConditions.lean", "Prove magic points lie in 2*E_d(Q)", "t-ell-desc"),
    ("w4d456-6", 4, "4R", "MagicSquared/Elliptic/CanonicalCongruentExamples.lean", "Verify congruent numbers 5,6,7..34", "t-ell-desc"),
    ("w4d456-7", 5, "5L", "MagicSquared/Geometry/MissingCornerAndEdgeOrbits.lean", "Classify D4 orbits of 8/9 and 7/9", "t-geom-lit"),
    ("w4d456-8", 5, "5M", "MagicSquared/Geometry/GramMatrixAndOrthogonality.lean", "Prove Frobenius orthogonal Parseval law", "t-geom-lit"),
    ("w4d456-9", 5, "5N", "MagicSquared/Geometry/FourByFourEulerMagicSquares.lean", "Construct Euler 4x4 of 16 squares", "t-geom-lit"),
    ("w4d456-10", 5, "5O", "MagicSquared/Geometry/HigherMultimagic3x3.lean", "Prove no distinct (1,3)-magic or trimagic", "t-geom-lit"),
    ("w4d456-11", 5, "5P", "MagicSquared/Geometry/DeterminantZeroLocus.lean", "Classify determinant vanishing locus", "t-geom-lit"),
    ("w4d456-12", 5, "5Q", "MagicSquared/Geometry/MissingCenterEightSquares.lean", "Formalize non-square-center 8/9 & 6/9", "t-geom-lit"),
    ("w4d456-13", 6, "6M", "MagicSquared/Descent/NoCongruentStepOneOrTwo.lean", "Prove every step has odd prime core >=3", "t-ell-desc"),
    ("w4d456-14", 6, "6N", "MagicSquared/Descent/NoEqualStepSquarefreeCores.lean", "Forbid simultaneous twist-pair curves", "t-ell-desc"),
    ("w4d456-15", 6, "6O", "MagicSquared/Descent/SixthAndTwelfthPowersImpossible.lean", "Prove 4|m impossible & 6th-power bound", "t-ell-desc"),
    ("w4d456-16", 6, "6P", "MagicSquared/Descent/PellCornerAndEdgeEquations.lean", "Prove antipodal Pell & GCD laws", "t-ell-desc"),
    ("w4d456-17", 6, "6Q", "MagicSquared/Descent/PythagoreanLegGapBounds.lean", "Prove leg parity and gap ordering", "t-ell-desc"),
    ("w4d456-18", 6, "6R", "MagicSquared/Descent/StepSumAndDifferenceBounds.lean", "Prove 4*step_prod < C^4 = c^8 envelope", "t-ell-desc"),
    # Wave 4 — Div 7 & Div 8 (12)
    ("w4d78-1", 7, "7H", "MagicSquared/Certificates/BoundedImpossibility150k.lean", "Glue Shards 11..30 into c > 150,000", "t-cert-sieve"),
    ("w4d78-2", 7, "7I", "search/sieve_1e9.py", "Extend Gaussian sieve to c <= 10^9", "t-cert-sieve"),
    ("w4d78-3", 7, "7J", "search/p2q_explorer.py", "Analyze minimal open p^2*q family", "t-cert-sieve"),
    ("w4d78-4", 7, "7K", "search/congruent_quadruples.py", "Find congruent quadruples (u,v,u+v,u-v)", "t-cert-sieve"),
    ("w4d78-5", 8, "8I", "MagicSquared/Literature/FourCongruentStepsWitness.lean", "Verify 4-congruent-step quadruple in Lean", "t-geom-lit"),
    ("w4d78-6", 8, "8J", "MagicSquared/Literature/TwoByTwoImpossibility.lean", "Prove 2x2 distinct magic square impossible", "t-geom-lit"),
    ("w4d78-7", 8, "8K", "MagicSquared/Literature/BoyerMagicOfSquares5x5.lean", "Construct 5x5 magic square of 25 squares", "t-geom-lit"),
    ("w4d78-8", 8, "8L", "MagicSquared/Literature/LabrunieSevenOfNine.lean", "Prove Bremner D4 orbit & non-sq 6/9", "t-geom-lit"),
    ("w4d78-9", 8, "8M", "MagicSquared/Literature/MagicCubesEulerReduction.lean", "Prove cubic 3-AP reduction to Y^2=X^3-432", "t-geom-lit"),
    ("w4d78-10", 8, "8N", "MagicSquared/Literature/TunnellCriterionExamples.lean", "Verify congruent vs non-congruent table", "t-geom-lit"),
    ("w4d78-11", 8, "8O", "MagicSquared/Literature/AntimagicAndHeterosquare.lean", "Construct heterosquare of 1^2..9^2", "t-geom-lit"),
    ("w4d78-12", 8, "8P", "MagicSquared/Literature/NearMissTaxonomicTable.lean", "Prove 6-benchmark taxonomy tuples", "t-geom-lit"),
    # Wave 4 — Div 9 & Div 10 (12)
    ("w4d910-1", 9, "9G", "MagicSquared/Synthesis/DimensionalLandscape.lean", "Synthesize n=1,2,3,4,5 dimensional table", "t-synth-dash"),
    ("w4d910-2", 9, "9H", "MagicSquared/Synthesis/TwoPrimeCompleteFrontier.lean", "Synthesize omega<=2 & c>1500 pure bound", "t-synth-dash"),
    ("w4d910-3", 9, "9I", "MagicSquared/Synthesis/EllipticObstructionIsolation.lean", "Isolate shared-abscissa elliptic barrier", "t-synth-dash"),
    ("w4d910-4", 9, "9J", "MagicSquared/Synthesis/MultimagicComplete.lean", "Synthesize (1,2) & (1,3) multimagic ban", "t-synth-dash"),
    ("w4d910-5", 9, "9K", "MagicSquared/Synthesis/UltimateObstructions150k.lean", "Synthesize c>150k & master obstructions", "t-synth-dash"),
    ("w4d910-6", 9, "9L", "orchestrator/swarm/reviews/wave4_gaussian_elliptic_review.md", "Audit Wave 4 Core/Mod/Gauss/Ell/Desc", "t-synth-dash"),
    ("w4d910-7", 9, "9M", "orchestrator/swarm/reviews/wave4_geometry_certs_review.md", "Audit Wave 4 Geom/Certs/Lit/Synth", "t-synth-dash"),
    ("w4d910-8", 10, "10F", "MagicSquared/AuditWave4.lean", "Kernel-audit Wave 4 pure theorems", "t-synth-dash"),
    ("w4d910-9", 10, "10G", "MagicSquared/CertifiedAudit.lean", "Kernel-audit certified 50k & 150k bounds", "t-synth-dash"),
    ("w4d910-10", 10, "10H", "orchestrator/fast_audit.py", "Build <10s whole-library axiom auditor", "t-synth-dash"),
    ("w4d910-11", 10, "10I", "orchestrator/theorem_catalog.py", "Generate full theorem compendium", "t-synth-dash"),
    ("w4d910-12", 10, "10J", "orchestrator/wave4_reconcile.py", "Audit 188-agent file-ownership disjointness", "t-synth-dash"),
]

THREADS_META = [
    ("t-core", "Core equivalences & D4 symmetry", "Canonical reductions, Gaussian form, and conjecture equivalences."),
    ("t-mod-gauss", "Modular, p-adic & Gaussian bounds", "Local obstructions, prime-power impossibility, and step divisibility."),
    ("t-ell-desc", "Elliptic curves & Fermat descent", "Congruent curve models, square/2-square step & 4th-power impossibility."),
    ("t-geom-lit", "Algebraic geometry & near-misses", "Six-quadric surface, no bimagic, infinite families, and sharpness witnesses."),
    ("t-cert-sieve", "Sieves & Lean-certified bounds", "Unconditional center checker, certified shards c<=150000, and 10^9 sieves."),
    ("t-synth-dash", "Synthesis, audit & live dashboard", "Master synthesis theorems, adversarial audit, and interactive HTML DAG."),
]


def write_plan_json(active_names: set[str]) -> None:
    try:
        os.makedirs(os.path.dirname(PLAN_JSON), exist_ok=True)
        tasks_map = {w: desc for w, _, _, _, desc, _ in ROSTER if w in active_names}
        threads = []
        for tid, title, goal in THREADS_META:
            members = [w for w, _, _, _, _, wt in ROSTER if wt == tid and w in active_names]
            if members:
                threads.append({"id": tid, "title": title, "goal": goal, "tasks": members})
        doc = {
            "goal": {
                "title": "Lean 4 Magic Square of Squares Swarm",
                "line": "Prove obstructions, near-misses, and certified bounds across 10 divisions.",
            },
            "tasks": tasks_map,
            "threads": threads,
        }
        with open(PLAN_JSON, "w", encoding="utf-8") as f:
            json.dump(doc, f, indent=2)
    except OSError:
        pass


def main() -> None:
    os.makedirs(TASKS_DIR, exist_ok=True)
    os.makedirs(DIVS_DIR, exist_ok=True)

    registry = {
        "total_workers": len(ROSTER),
        "workers": [
            {
                "worker": w,
                "division": div,
                "card": card,
                "file": fp,
                "summary": desc,
                "thread": th,
            }
            for w, div, card, fp, desc, th in ROSTER
        ],
    }
    with open(os.path.join(SWARM_DIR, "registry.json"), "w", encoding="utf-8") as f:
        json.dump(registry, f, indent=2)

    for w, div, card, fp, desc, th in ROSTER:
        card_path = os.path.join(TASKS_DIR, f"{card}.md")
        with open(card_path, "w", encoding="utf-8") as f:
            f.write(
                f"# Task Card {card} ({w} — Division {div})\n\n"
                f"- **Worker**: `{w}`\n"
                f"- **Lead**: `@lead-{div}`\n"
                f"- **Owned File**: `{fp}`\n"
                f"- **Summary**: {desc}\n\n"
                f"Follow `orchestrator/swarm/PROTOCOL.md` and your board assignment brief.\n"
            )

    for div in range(1, 11):
        div_path = os.path.join(DIVS_DIR, f"div{div}.md")
        if not os.path.exists(div_path):
            rows = [r for r in ROSTER if r[1] == div and not r[0].startswith("lead-")]
            lines = [f"# Division {div} Tracker (`lead-{div}`)", "", "| Worker | Card | File | Summary |", "|---|---|---|---|"]
            for w, _, card, fp, desc, _ in rows:
                lines.append(f"| `{w}` | `{card}` | `{fp}` | {desc} |")
            with open(div_path, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")

    write_plan_json({w for w, _, _, _, _, _ in ROSTER})
    print(f"Wrote registry.json ({len(ROSTER)} workers), {len(ROSTER)} task cards, division trackers, and plan.json.")


if __name__ == "__main__":
    main()
