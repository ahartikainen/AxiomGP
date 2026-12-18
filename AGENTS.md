# AxiomGP — instructions for contributors and coding agents

## Mission and first action

Build a trustworthy scientific library for Gaussian-process and stochastic
inference, from mathematical Lean specifications to efficient Rust algorithms
and thin Python, R and Julia interfaces. Correctness first, then scalability.
See [product definition](docs/product.md), [development stages](docs/development-roadmap.md)
and [verification policy](docs/verification.md) before choosing an algorithm.

**Current campaign: close the finite-reference L2 gaps, then mathematical L3
laws and error theorems, then native refinement (L4) and bindings.**
Do not start a parallel production implementation just to inflate progress.

At the start of every task:

1. Inspect `git status --short`, `git log -1 --oneline` and the manifests in
   your actual checkout. Do not assume the previous agent's version or cache.
2. Read [agent workflow](docs/agent-workflow.md). Run
   `python3 scripts/agent_tasks.py --check` and
   `python3 scripts/agent_tasks.py --open`. Choose one work package and one
   bounded obligation. Suggested first packages are WP-P01–WP-P04, WP-D01–WP-D03,
   WP-E01–WP-E02 and WP-N01–WP-N02 (the next process/numerics campaign).
3. Run `python3 scripts/agent_tasks.py --task WP-P01` (replace the ID with your
   selected package). Read its linked scopes, modules, assumptions and remaining
   obligations; inspect existing definitions/theorems and related Mathlib lemmas
   before adding code. For each research subject read `docs/l2-closure.md`.
4. Agree on deliverables and a time budget; use the smallest coherent module
   or lemma chain. Stop at a reviewable batch even when more work remains.

## Source of truth

- `research/roadmap.json`: subject IDs and reference coverage (not full
  scientific or native certification).
- `verification/current.json`: precise scoped claims, assumptions, modules,
  theorems and next obligations. `verification/theorems.json`: exact inventory.
- `research/work-packages.json`: suggested work partition and acceptance targets,
  **not** a second source of proof status.
- `lean/AxiomGP/`, `lean/AxiomGPTests/`: authoritative implementations,
  formal proofs and executable fixtures. `docs/l2-closure.md`, `docs/progress.*`
  and the README progress block are generated; do not hand-edit them.
- `verification/delivery.json`, `benchmarks/registry.json`: delivery state
  separate from proof levels. No production runtime is implemented yet.

## Non-negotiable rules

- Keep Lean 4.36.0 and the pinned Mathlib revision in `lakefile.toml` /
  `lake-manifest.json`. Dependency changes need explicit owner approval.
- Never use `sorry`, `admit`, custom axioms, `unsafe`, `partial`,
  `native_decide`, `run_tac`, kernel bypasses, disabled checks or an expanded
  axiom allow-list to get a green audit. Never remove/skip failing guards or
  weaken a prior theorem/assumption contract. If a theorem is false, supply its
  counterexample and propose an explicit correction for review.
- Use the existing typed finite algebra (`Vec`, `Mat`, `QVec`, `QMat`),
  Gaussian moments, checked solves and provider contracts. Reuse before adding
  abstractions. Prefer narrowly imported modules to monolithic imports.
- Preserve exact semantics: covariance vs precision, dimensions, units,
  constraints, invalid inputs, degeneracy and absence of observations. No
  hidden jitter, clipping, pseudo-observations, dropping data or fallback that
  changes the model. Distinguish totality, accepted-output correctness, laws,
  convergence, and native numerical error.
- A proof must support an actual project obligation; count is secondary.
  Build the new module, add success/failure fixtures and audit the new theorem
  receipts. Register every theorem and scope. No status promotion based only
  on a checked example or a related scope. Do not fabricate validation evidence.
- Keep the existing theorem declaration grammar understood by
  `scripts/audit.py`; if it must be changed, update the audit fail-closed in a
  separate reviewed task. Do not evade declaration inventory.
- Scientific references, derivations, complexity and limitations belong in
  research notes/docs rather than implementation-source bibliographies.
  Verify a paper and its assumptions before adding a citation or claim.
- No network publishing, pushes, workflow dispatch, PR creation, remote
  branch changes, merges or destructive history operations without explicit
  authorization for this task. Local development and patch generation only.
  Respect the user's existing working tree; do not clean unrelated changes.

## End-of-task checklist

- Run incremental Lean checks, inventory, and regression fixtures as described
  in `docs/agent-workflow.md`; run the complete audit where feasible.
- Regenerate and check the closure register and progress outputs when manifests
  change. Report targeted versus full validation explicitly.
- Record base commit, task/subject IDs, files, newly proved claims and
  assumptions, exact commands and exits, counts, evidence paths, blockers and
  next smallest obligation using the handoff template.
- Deliver a reviewable local commit and/or `git format-patch` output. Do not
  push. If interrupted, preserve only validated work in a commit and state what
  remains unverified. Ask for review rather than silently relaxing requirements.
