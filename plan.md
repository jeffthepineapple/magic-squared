# Plan: Multi-Team Lean 4 Swarm for the $3 \times 3$ Magic Square of Squares

## 1. Objective & Problem Statement

Attempt to resolve—or establish substantial, machine-checked progress toward—the **Magic Square of Squares** problem in **Lean 4 + Mathlib**, using a wave-based swarm of specialized subagent teams attacking the problem from all mathematical and computational angles, with a live interactive HTML lemma-dependency and progress dashboard.

### Formal Statement (Target Conjecture)
Does there exist a $3 \times 3$ grid of **nine distinct positive perfect squares** whose rows, columns, and two main diagonals all share the same magic sum $M$?

Equivalently (via the Lucas parametrization), do there exist integers $c > 0$ and $u, v \in \mathbb{Z}$ such that all nine expressions
$$c^2, \quad c^2 \pm u, \quad c^2 \pm v, \quad c^2 \pm (u + v), \quad c^2 \pm (u - v)$$
are **distinct positive perfect squares**?

Equivalently (via Gaussian integers / Pythagorean triples), do there exist four primitive-or-scaled right triangles with the **same hypotenuse $c$** whose legs $(p_k, q_k)$ ($k=1,2,3,4$) produce areas $A_k = \frac{1}{2} p_k q_k$ satisfying
$$A_3 = A_1 + A_2, \qquad A_4 = A_1 - A_2$$
with all nine derived squares distinct?

---

## 2. Environment & Repository Architecture

Currently, `/home/dill/.t3/projects/magic-squared` is a fresh repository and `elan` / `lean` / `lake` are not installed on `PATH`.

### Phase 0: Toolchain & Project Bootstrap
1. Install `elan` (Lean version manager) and pin a stable Lean 4 + Mathlib release (`lean-toolchain`).
2. Initialize the Lake project (`lakefile.toml`) with `mathlib` dependency and fetch precompiled `.olean` caches (`lake exe cache get`) so agent verification builds complete in seconds rather than minutes.
3. Establish a clean, conflict-free directory layout so parallel teams never collide on the same files:

```text
magic-squared/
├── plan.md
├── lakefile.toml
├── lean-toolchain
├── MagicSquared/
│   ├── Core/                  # Verified shared definitions & canonical equivalences
│   │   ├── Basic.lean         # MagicSquareOfSquares, distinctness, D4 symmetries
│   │   ├── Lucas.lean         # (c, u, v) parametrization & 4x 3-AP reduction
│   │   ├── Primitive.lean     # GCD = 1 reduction & scaling invariance
│   │   └── Pythagorean.lean   # 4 equal-hypotenuse right triangles / Z[i] form
│   ├── Modular/               # p-adic & modular obstructions (Div 2)
│   ├── Gaussian/              # Z[i] factorization & omega(c) bounds (Div 3)
│   ├── Elliptic/              # Congruent numbers & elliptic curve models (Div 4)
│   ├── Geometry/              # Surface S ⊂ P^8, degenerate loci, 7/9 & 8/9 (Div 5)
│   ├── Descent/               # Infinite descent & restricted subfamilies (Div 6)
│   ├── Certificates/          # Lean-checked computational certificates (Div 7)
│   ├── Literature/            # Formalized prior results & near-misses (Div 8)
│   └── Staging/               # Per-team scratch modules before Reviewer promotion
├── search/                    # High-speed Python/Rust/C computational sieves & SAT/SMT
├── orchestrator/
│   ├── swarm_runner.py        # Wave-based `run_workflow` orchestration script
│   ├── verify_lean.py         # Zero-sorry & axiom auditor (`lake build` + `#print axioms`)
│   ├── extract_graph.py       # Parses Lean AST/decls -> telemetry/state.json
│   └── registry.json          # Division/team catalog, wave history, open targets
├── telemetry/
│   └── state.json             # Canonical lemma DAG, wave metrics, significance log
└── dashboard/
    └── index.html             # Self-contained interactive HTML progress & DAG viewer
```

---

## 3. Swarm Architecture: 100+ Teams Across 10 Research Divisions

Rather than launching hundreds of unconstrained agents simultaneously (which causes merge conflicts, rate-limit failures, and duplicated work), the swarm is structured as **100+ specialized team assignments** organized into **10 Research Divisions**, executed in **coordinated waves** via `run_workflow` (bounded concurrency of 8–16 active agents per wave, scaling continuously across waves).

### Model-Tier & Workspace Strategy
- **Isolated Workspaces**: Code-writing Lean teams use `workspace="branch"` (or strictly disjoint files under `MagicSquared/Staging/wave_<W>_team_<T>.lean`), eliminating edit collisions.
- **Tiered Models**:
  - `pro` / `inherit`: Proof architects, hard algebraic/number-theoretic teams, cross-pollination synthesizers, and adversarial reviewers.
  - `flash`: Focused lemma provers, tactic grinders, modular-case teams, and computational script writers.
  - `flash_lite`: Fast catalogers, boilerplate formalizers, and telemetry/log summarizers.
- **Strict Promotion Gate**: No file enters `MagicSquared/Core/` or a division's canonical folder unless `verify_lean.py` confirms:
  1. `lake build <Module>` exits 0.
  2. Zero `sorry` / `admit` occurrences.
  3. `#print axioms` contains only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), or is explicitly tagged `COMPUTATIONALLY_VERIFIED` if using `Lean.ofReduceBool` / `native_decide`.

### The 10 Research Divisions (~120 Specialized Team Blueprints)

| Division | Team Count (Logical) | Mathematical Focus & Concrete Attack Angles |
| :--- | :---: | :--- |
| **1. Core & Equivalences** | 10 teams | Canonical definitions, $D_4$ symmetry quotient, Lucas $(c, u, v)$ parametrization, distinctness inequalities ($u, v, u\pm v, u\pm 2v, 2u\pm v \neq 0$), primitive reduction ($\gcd=1$), 4-Pythagorean-triangles equivalence. |
| **2. Modular & $p$-adic Obstructions** | 16 teams | Proof that every prime $p \equiv 3 \pmod 4$ dividing $c$ divides all 9 entries (so primitive $c$ has only prime factors $\equiv 1 \pmod 4$); $24 \mid u, v$; $2$-adic, $3$-adic, $5$-adic, $7$-adic, $11$-adic, $13$-adic valuation trees; automated residue-class cover searches mod $p^k$. |
| **3. Gaussian Integers & $\omega(c)$ Bounds** | 14 teams | Factorization in $\mathbb{Z}[i]$; relating distinct representations $c = p_k^2 + q_k^2$ to the 4 area equations; proving impossibility for $\omega(c) = 1$ and $\omega(c) = 2$ (and small exponent vectors); exhaustive parametric analysis of the minimal open case $\omega(c) = 3$. |
| **4. Congruent Numbers & Elliptic Curves** | 14 teams | Linking $(c^2 \pm d)$ to rational points on $E_d: Y^2 = X^3 - d^2 X$; analyzing simultaneous congruent-number quadruples $(u, v, u+v, u-v)$; genus-1/genus-5 curves obtained by fixing $u/v$; 2-descent / Selmer rank constraints on structured families. |
| **5. Algebraic Geometry & Near-Misses** | 12 teams | Formalizing the surface $S \subset \mathbb{P}^8$ cut out by 6 quadrics; classifying trivial/degenerate curves (repeated entries); **7-of-9** (Bremner families) and **8-of-9** ("hourglass", missing corner/edge/center) subproblems where complete proofs or new obstructions are tractable. |
| **6. Infinite Descent & Subfamily Proofs** | 14 teams | Fermat-style infinite descent on constrained subfamilies: shared factors between $u$ and $v$, square ratios $u/v$, bounding gaps between legs $(p_k, q_k)$, symmetric/palindromic side constraints, and 8-of-9 impossibility families. |
| **7. Computational Sieves & SAT/SMT** | 14 teams | High-speed C/Rust/Python sieves over $c$ with prime factors $\equiv 1 \pmod 4$ (testing for an actual counterexample/solution AND pushing verified lower bounds on $c$); SAT/SMT (Z3/Kissat) encoding of bounded & modular instances; exporting Lean-verifiable certificates. |
| **8. Literature & Benchmark Formalization** | 8 teams | Formalizing known theorems (Euler, Lucas, Bremner 1999, Robertson, Boyer, Labrunie) and verifying famous near-misses (Parker square, Bremner 7-of-9, Sallows) to validate definitions and build reusable lemmas. |
| **9. Synthesis, Cross-Pollination & Critics** | 10 teams | Reads outputs across all divisions each wave; identifies bridging lemmas (e.g., feeding Division 2 $p$-adic constraints into Division 3 $\mathbb{Z}[i]$ casework and Division 7 sieves); hunts for gaps; refactors duplicate lemmas into `Core/`. |
| **10. Verification & Telemetry** | 8 teams | Runs `verify_lean.py`, parses Lean declarations into `telemetry/state.json`, regenerates `dashboard/index.html`, and evaluates stopping/significance criteria after every wave. |

---

## 4. Wave Execution Loop (Continuous Until Significance)

Each wave follows a deterministic 5-stage pipeline:

1. **Plan & Dispatch (Coordinator)**: Reads `telemetry/state.json`, selects the highest-value open lemmas, unexplored angles, and cross-division leads, and dispatches a parallel batch of teams via `run_workflow`.
2. **Parallel Attack (Teams)**:
   - Lean proof teams write candidate proofs in isolated staging modules and iterate locally against `lake build`.
   - Computational teams run sieves/solvers and output either a candidate solution or a verifiable certificate.
3. **Verification & Audit (Gatekeeper)**: Every staging file is checked for compilation, zero `sorry`, and clean axioms. Verified modules are merged into their division namespace; failed attempts are logged with exact error/obstruction notes so future waves do not repeat dead ends.
4. **Telemetry & Dashboard Rebuild**: `extract_graph.py` scans all `.lean` files, builds the full declaration dependency DAG (parsing `theorem`, `lemma`, `def`, `structure`, `sorry`, and cross-references), appends wave metrics to `telemetry/state.json`, and updates `dashboard/index.html`.
5. **Cross-Pollination & Significance Check**: Division 9 synthesizes newly proved lemmas into fresh hypotheses for the next wave and checks the **Significance Criteria** below.

---

## 5. "Something of Importance" — Tiered Stopping & Checkpoint Criteria

Because the full $3 \times 3$ magic square of squares is a centuries-old open problem, the swarm uses explicit, verifiable milestones so it makes continuous real progress without spinning aimlessly or falsely claiming victory:

- **Milestone A (Baseline Library — Auto-Continue)**: Complete zero-`sorry` Lean 4 formalization of `Core/` + classical modular & $\mathbb{Z}[i]$ theorems ($p \equiv 3 \pmod 4$ theorem, $24 \mid u, v$, 4-Pythagorean-triangles equivalence, $\omega(c) \le 2$ impossibility).
- **Milestone B (Substantial Partial Result — Report & Continue)**: Machine-checked Lean 4 proof of a non-trivial restricted impossibility theorem (e.g., new $\omega(c)$ / exponent family obstruction, a verified 8-of-9 subfamily impossibility, or a Lean-certified computational lower bound).
- **Milestone C (Major Breakthrough — Immediate Halt & Present)**:
  1. **Constructive Solution**: An explicit valid $3 \times 3$ magic square of 9 distinct positive squares, verified in Lean 4 with zero axioms beyond kernel reduction.
  2. **Full Impossibility Proof**: A complete, zero-`sorry`, axiom-clean Lean 4 proof of `¬ ∃ S : MagicSquareOfSquares, True`.
  3. **Novel Publishable Theorem**: A verified proof resolving an open restricted case (e.g., an 8-of-9 case or new algebraic/descent obstruction) confirmed by adversarial review.
- **Operational Safeguard**: After every $N$ waves (configurable, e.g., every 5 waves), the coordinator emits a concise status report with updated dashboard metrics so the user can steer priorities, adjust concurrency/budget, or let the swarm continue autonomously.

---

## 6. Interactive HTML Progress & Lemma Graph (`dashboard/index.html`)

Built as a self-contained, zero-server HTML file (renderable directly in the browser and via T3 preview) fed by `telemetry/state.json`, updated automatically after every wave:

1. **Interactive Lemma Dependency DAG**:
   - Force-directed / layered directed graph of every Lean `def`, `lemma`, and `theorem`.
   - Color-coded node states:
     - **Green (`PROVED`)**: Compiled in Lean 4, zero `sorry`, clean axioms.
     - **Cyan (`CERTIFIED`)**: Computationally verified certificate checked in Lean 4.
     - **Amber (`IN_PROGRESS`)**: Currently assigned to an active team.
     - **Gray (`OPEN / SORRY`)**: Formalized target statement awaiting proof.
     - **Red (`REFUTED / DEAD_END`)**: Disproved hypothesis or dead-end approach (preserved as institutional memory).
   - Filter by Division, Wave, or Status; click any node to inspect its Lean signature, file path, dependencies, axioms, and originating team.
2. **Progress Over Waves Chart**:
   - Multi-series timeline showing cumulative **Proved Lemmas**, **Open Targets**, **Refuted Hypotheses**, **Verified Lean LOC**, and **Computational Search Bound ($c_{\max}$)** per wave.
3. **Division & Team Activity Matrix**:
   - Per-division completion bar, active teams, recent breakthroughs, and current bottleneck lemmas.
4. **Live Breakthrough & Verification Log**:
   - Timestamped feed of newly promoted zero-`sorry` theorems and computational discoveries.

---

## 7. Execution Phases (What Happens After Approval)

1. **Phase 0 — Bootstrap**: Install `elan`/Lean 4/Mathlib, create project scaffold, build `verify_lean.py`, `extract_graph.py`, and initial `dashboard/index.html`.
2. **Phase 1 — Foundation Wave (Waves 1–2)**: Division 1 & 2 teams formalize `Core/` and the classical modular/Gaussian reductions with zero `sorry`; first live HTML lemma graph generated.
3. **Phase 2 — Multi-Angle Fan-Out (Waves 3–8)**: Launch full 10-division waves across $\mathbb{Z}[i]$ factorization, congruent numbers/elliptic curves, 8-of-9 near-misses, infinite descent, and high-speed computational sieves.
4. **Phase 3 — Deep Synthesis & Sustained Attack (Waves 9+)**: Division 9 continuously mines proved lemmas and computational patterns to spawn targeted follow-up teams, iterating until a Tier-C breakthrough is achieved or the user pauses/redirects.
