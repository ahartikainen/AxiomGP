# AxiomGP

A Lean-first scientific computing project for Gaussian processes, stochastic processes, random fields, filtering, smoothing and structured probabilistic computation. Verification is incremental; the current proof levels and planned native/language targets are shown below. This repository does not yet claim production-level formally verified inference.

<!-- AXIOMGP-PROGRESS:BEGIN -->
## Library progress

**Round 0030** — 146 research subjects, 199 scoped verification entries, 867 registered theorems.

[![AxiomGP full-library progress](docs/progress.svg)](docs/progress.html)

**Scope levels:** L0: 0 · L1: 0 · L2: 199 · L3: 0 · L4: 0.

**Research subjects:** 20 complete reference claims · 124 partial · 2 planned.

**Other delivery targets:** 36 benchmark adapters and 4 native/language targets (not proof levels).

Green = L4; purple = L3; blue = L2; amber = L1; slate = L0; grey outline = planned. Outlined numbered circles mean partial coverage. Counts describe the committed manifests, not a new successful proof audit or a percentage of the entire project. Roadmap subjects and proof scopes overlap; do not add them together.

[Interactive offline HTML](docs/progress.html) — download and open locally for search, filters, item details, theorem names and next obligations. GitHub renders the SVG directly in this README; it does not execute the HTML file from the repository view. See [progress maintenance](docs/progress.md).

<!-- AXIOMGP-PROGRESS:END -->

## Project plan and local development

- [Project mission and intended product](docs/product.md): scientific scope, shared mathematical/native interfaces and completion criteria.
- [Development roadmap and stage gates](docs/development-roadmap.md): finite references → laws/convergence → Rust refinement → Python/R/Julia and release.
- [AGENTS.md](AGENTS.md): requirements for local coding agents, proof integrity and delivery boundaries.
- [Agent workflow](docs/agent-workflow.md) and [work packages](research/work-packages.json): choose a bounded task and inspect its linked scopes, acceptance cases and later obligations.

From the repository root, `python3 scripts/agent_tasks.py --open` lists packages with open reference subjects; `python3 scripts/agent_tasks.py --task WP-D01` explains one package. The queue reads status from the existing manifests rather than keeping independent completion counts.

## L2 closure work

[Per-subject L2 closure register](docs/l2-closure.md) — current reference scopes and remaining obligations for every research subject. Regenerate with `python3 scripts/l2_closure.py` after manifest changes.

## Build and audit

Pinned Lean 4.36.0 / Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Elan and Lake). From the repository root:

```sh
lean --version
lake --version
lake exe cache get
lake build
python3 scripts/audit.py
python3 scripts/progress.py --check
python3 scripts/l2_closure.py --check
python3 scripts/agent_tasks.py --check
```

After a manifest change, regenerate the README visualization and offline dashboard with `python3 scripts/progress.py` before committing.

The `Lean CI and proof audit` workflow also runs on push, PR and manual dispatch with no parameters. It produces one `zip-axiomgp-audit-...` artifact containing a single evidence ZIP, including available failure logs. Every run audits the complete registered theorem inventory and regression suite, not just the latest round. Do not upgrade the toolchain without reviewing proof and dependency changes.

## Example reference

```lean
import AxiomGP
open AxiomGP AxiomGP.Linear

def model : GaussianProcesses.Model ℚ ℚ :=
  ⟨fun _ => 0, Kernels.constant 1⟩

#eval (GaussianProcesses.predict model
  (fun (_ : Fin 1) => 0) (fun (_ : Fin 1) => 1)
  (fun _ _ => 1) (fun _ => 4)).map
  (fun z => (z.posterior.mean 0, z.posterior.covariance 0 0))
-- some (2, 1/2), exact rational reference; assumes valid joint moments
```

## Organization

- `lean/AxiomGP/Foundations`: typed algebra, rank-aware and constrained checked solves, LDL, moment and finite Gaussian law bridges.
- `lean/AxiomGP`: kernels, GP/BLUP, state space, splines, precision fields, structured approximations, processes, SDE/SPDE, local non-Gaussian and probabilistic numerics.
- `lean/AxiomGPTests`: executable fixtures including singular matrices, duplicate observations, invalid neighbors and bad provider output.
- `verification/current.json` and `theorems.json`: scoped proof claims and theorem inventory. `research/roadmap.json`: planned and partially covered research subjects; these are not family-wide certification.
- `benchmarks/registry.json`: extensible external black-box targets including GPy, GPyTorch and GPflow; see the benchmark delivery statuses in the dashboard.
- `rust/`, `bindings/python/`, `bindings/r/`, `bindings/julia/`: native and language delivery boundaries.

Read [Round 0029](docs/round-0029.md), [Round 0028](docs/round-0028.md), [Round 0027](docs/round-0027.md), [Round 0026](docs/round-0026.md), [Rounds 0016–0025](docs/round-0016-0025.md), [Rounds 0009–0015](docs/round-0009-0015.md), [Rounds 0006–0008](docs/round-0006-0008.md), [Round 0005](docs/round-0005.md), [Round 0004](docs/round-0004.md), [interoperability](docs/interoperability.md), [architecture](docs/architecture.md), [verification policy](docs/verification.md), and [research registry](research/README.md). AxiomAD, AxiomInfer and AxiomGeo adapters are optional future integrations, not dependencies of the Lean build. License choice is pending repository-owner selection.
