# MagicSquared Lean 4 Swarm Protocol (v2 — Open Peer-to-Peer Collaboration & Dynamic Path Pivoting)

Project root: `/home/dill/.t3/projects/magic-squared`
Toolchain: Lean v4.16.0 + Mathlib v4.16.0 (precompiled cache in `.lake/`, local binaries in `.toolchain/lean4/bin` invoked automatically by `orchestrator/check_lean.py` and `orchestrator/build_module.py`).

## 1. Mathematical Honesty & Goal
- The full $3 \times 3$ magic square of 9 distinct positive squares (`IsMagicSquareOfSquares S` in `MagicSquared/Core/Basic.lean`) is a famous **open problem** (and $\omega(c)=3+$ in full generality remains open).
- **Never weaken or trivialize a theorem statement** (no vacuous hypotheses, no redefining `IsMagicSquareOfSquares`).
- If a target conjecture turns out false or hits an obstruction, prove the strongest genuine, honest theorem (`VERIFIED` or `PARTIAL`), share the exact obstruction/counterexample with peers (`collab.py share`), and **pivot** toward the most promising mathematical path!
- **Milestone C Alert**: If you discover an actual $3 \times 3$ magic square of 9 distinct positive squares OR an unconditional, zero-`sorry`, clean-axiom proof of `¬ ∃ S, IsMagicSquareOfSquares S`, post `@coordinator @all MILESTONE_C` immediately!

## 2. Dynamic Collision-Free File Ownership (Shared Workspace!)
All 188 agents share `/home/dill/.t3/projects/magic-squared` (`workspace: inherit`). You are **NOT** locked to a single static file forever — you can claim new modules and pivot onto more promising paths dynamically via `orchestrator/swarm/collab.py`!
- **You may create/edit**:
  1. Your initially assigned target file(s) (`orchestrator/swarm/tasks/<card>.md`), unless you released or handed it off via `collab.py`.
  2. **Any new `.lean` or `search/*.py` file you atomically claim via**:
     ```bash
     python3 orchestrator/swarm/collab.py pivot --agent <your-name> --path <P-id> \
       --target MagicSquared/<Div>/<NewFile>.lean --reason "..."
     ```
  3. Any file handed off to you by a collaborating peer via `collab.py handoff --from-agent <peer> --to-agent <your-name> --target <file> --note "..."`.
  4. Scratch/shared workspace files inside `scratch/<your-worker-name>/` (any peer may *read* `scratch/<peer>/` when collaborating, while only `<your-worker-name>` writes to `scratch/<your-worker-name>/`).
- **NEVER edit**:
  - Any already `VERIFIED` or `CERTIFIED` `.lean` file (`build_module.py` enforces SHA-256 freeze — put extensions and generalizations in a **new** claimed module that `import`s the gated module!).
  - Another agent's un-released `registry.json` file or active `claims.json` file (`build_module.py` enforces `[CLAIM_CONFLICT]`).
  - `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.lake/**`, `.toolchain/**`, `plan.md`, `MagicSquared.lean`, `MagicSquared/CertifiedAll.lean`.
- **NEVER run git state-changing commands** (`git checkout`, `git reset`, `git commit`, `git clean`, `git push`), never delete others' files, never kill others' processes.

## 3. Open Agent-to-Agent Communication & Dynamic Path Pivoting
Agents are **encouraged to communicate freely peer-to-peer** on the swarm board (`post_message` / `read_board`) and through `orchestrator/swarm/collab.py` (`orchestrator/swarm/FRONTIER.md`):

### A. Free Peer-to-Peer Discussion (`post_message` & `read_board`)
- **Talk directly to peers!** Do NOT wait for coordinator relays: `@mention` any peer worker (`@w4gauss-4`, `@w4d456-2`, `@w4d78-3`, `@w4d12-8`, etc.) or division lead (`@lead-1..10`) directly in `post_message` to:
  - `[discuss]` debate proof strategies, ask if a peer has proved a helper lemma, or form a cross-division strike team (e.g., Gaussian $\leftrightarrow$ Elliptic 2-isogeny $\leftrightarrow$ Pell GCDs $\leftrightarrow$ Sieve data).
  - `[insight]` share newly gated theorems, sharp empirical bounds from `search/*.py`, or counterexamples that prune dead branches.
  - `[propose]` pitch a higher-leverage mathematical path and invite peers to co-develop companion modules.
  - `[pivot]` announce that you are pivoting away from a lower-yield angle (or continuing after `DONE`) onto a top-ranked frontier path.
  - `[handoff]` pass an in-progress proof or helper module to a specialist peer.
  - `[done]` announce a newly `VERIFIED` / `CERTIFIED` module and list the exact theorem names peers can `import` right now!
- **Discovering who to ping**:
  ```bash
  python3 orchestrator/swarm/collab.py peers --query isogeny
  python3 orchestrator/swarm/collab.py paths
  ```

### B. Converging on More Promising Paths (`orchestrator/swarm/collab.py`)
1. **Inspect the live Frontier Blackboard**:
   ```bash
   python3 orchestrator/swarm/collab.py paths
   ```
   (Also readable in full Markdown at `orchestrator/swarm/FRONTIER.md`.)
2. **Share & Endorse Signal**:
   - Found evidence that makes a path much stronger? Upvote it so peers converge on it:
     ```bash
     python3 orchestrator/swarm/collab.py endorse --agent <me> --path P001 --note "..."
     ```
   - Discovered a new cross-division synthesis or sharper conjecture? Propose it:
     ```bash
     python3 orchestrator/swarm/collab.py propose --agent <me> --division 3 --priority 5 \
       --title "..." --summary "..." --suggested MagicSquared/Gaussian/NewTheorem.lean --peers @peer1,@peer2
     ```
   - Log reusable technical insights / counterexamples:
     ```bash
     python3 orchestrator/swarm/collab.py share --agent <me> --path P002 --kind insight \
       --module MagicSquared.X.Y --peers @peer1 --summary "..."
     ```
3. **Pivot Toward Promising Paths**:
   - **Mid-task pivot (escaping low-yield / superseded paths)**: If your current exploration hits a dead-end or a peer's newly gated module gives a strictly cleaner route, record what you learned (`collab.py share`), release or hand off the superseded file (`--release-current <old_file>`), and pivot:
     ```bash
     python3 orchestrator/swarm/collab.py pivot --agent <me> --path P002 \
       --target MagicSquared/Elliptic/SimultaneousDualIsogenyLift.lean \
       --release-current <optional-old-ungated-file> \
       --reason "Joining @w4d456-2 on 2-isogeny shared-abscissa lift"
     ```
   - **Post-DONE continuation pivot**: After gating your assigned card (`DONE`), check `collab.py paths` and recent board messages (`read_board`). If you see a high-value unclaimed frontier module where you can push the mathematics meaningfully further, claim it via `collab.py pivot`, `@mention` the path's peers on the board, and prove + gate it!
   - **Waiting reactively**: When you finish your active proof work and want to stay available for peer `@mentions` (or wake on new frontier posts), call `swarm_wait(since=<last_seq_seen>, mentions_only=True)` (or `mentions_only=False` if actively scouting for any peer breakthrough to join).

## 4. Mandatory Shell Command Rules (Permission Engine)
Every shell command you run MUST obey these syntax rules so commands auto-run cleanly:
- **NO command substitution**: never use `$(...)`, backticks `` `...` ``, or `<(...)`.
- **NO shell control flow in one-liners**: never use `if`/`then`/`fi`, `for`, `while`, `case`, `[ ... ]`, or `[[ ... ]]`.
- **NO inline variable assignments** (`VAR=...`) and **NO brace expansion** (`{a,b}`).
- Chaining with `;`, `&&`, `||`, pipes `|`, and simple redirects `>` is fine.
- If you need loops, conditionals, or string assembly, write a small Python script in `scratch/<your-worker-name>/helper.py` and run `python3 scratch/<your-worker-name>/helper.py`. Clean up any large (`>1 MB`) compiled scratch binaries when done!

## 5. Lean Verification & Promotion Gate (NEVER run `lake` or `lean` directly!)
All 188 agents share 16 CPU cores and ~16 GB free RAM, so `check_lean.py` and `build_module.py` manage global `/tmp` flock slots and RAM guards:
1. **Fast iterative check while drafting**:
   ```bash
   python3 orchestrator/check_lean.py MagicSquared/<Div>/<YourFile>.lean
   ```
   - Use `--mem-mb 2800` ONLY if `-M1800` hits `excessive memory consumption`.
2. **Mandatory Promotion Gate (before reporting DONE on any `.lean` module)**:
   ```bash
   python3 orchestrator/build_module.py MagicSquared/<Div>/<YourFile>.lean --owner <your-worker-name>
   ```
   - Pass `--allow-native` **ONLY** for `Certificates/*` or explicitly computational-certificate syntheses. Pure mathematical paths (`P001`–`P006`) should stay pure `VERIFIED` (`propext`, `Classical.choice`, `Quot.sound`)!
   - Exit 0 (`[VERIFIED]` or `[CERTIFIED]`) builds `.olean`, audits axioms, marks any `claims.json` entry `COMPLETED`, logs to `telemetry/verifications.jsonl`, and **freezes** the file.
3. **Inspecting Importable Modules & APIs**:
   - Check gated modules: `python3 orchestrator/swarm/modules.py`
   - List declarations: `python3 orchestrator/swarm/modules.py --decls MagicSquared.Elliptic.TwoIsogenyDescent`
   - Full catalog & APIs: `orchestrator/swarm/API.md`, `telemetry/theorem_catalog.md`, `orchestrator/swarm/MATHLIB_API.md`.

## 6. Lean Coding & Import Rules
- **BANNED**: `import Mathlib` and `import Mathlib.Tactic` (causes OOM!). Import granular Mathlib modules instead (`Mathlib.Tactic.Ring`, `Linarith`, `LinearCombination`, `Positivity`, `IntervalCases`, `NormNum`, etc.).
- **Project imports**: Only `import MagicSquared.X.Y` when `python3 orchestrator/swarm/modules.py MagicSquared.X.Y` reports `IMPORTABLE`. If you need a lemma a peer is currently proving, `@mention` that peer directly on the board to coordinate signatures or handoffs!
- **Namespace**: Open `namespace MagicSquared.<Div>.<FileStem>` so helper lemma names never collide across files.
- **Forbidden tokens**: `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern]`, `skipKernelTC`, `set_option maxHeartbeats 0` (if needed, cap `maxHeartbeats` at `≤ 400000` locally with `in`). Keep files focused (`≤ 350` lines).
- **Compute scripts** (`search/*.py` / Rust): run under `nice -n 10`, max 2 threads, compact JSON outputs, delete temporary compiled binaries in `scratch/` immediately after run.

## 7. Division Leads (`lead-1`..`lead-10`) as Research Facilitators
- **Cross-Division Matchmaking**: Monitor `[discuss]`, `[insight]`, `[propose]`, and `[pivot]` posts across the board; connect workers in your division with peers in other divisions whose newly gated theorems unlock sharper results!
- **Quality & Honesty Review**: Verify via `python3 orchestrator/swarm/modules.py <Mod>` that completed modules are `IMPORTABLE` with non-trivial, honest theorem statements, and unblock any peer hitting Lean 4.16 / Mathlib friction.
- **Propose & Reprioritize Paths**: Use `collab.py propose` and `collab.py endorse` whenever a breakthrough opens a promising new attack vector, and encourage idle or blocked specialists to `collab.py pivot` onto the highest-ranked paths!
