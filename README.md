# AxiomGP

A Lean-first scientific computing project for Gaussian processes, stochastic processes, random fields, filtering, smoothing and structured probabilistic computation. **Round 0015: Lean only. 109 scoped L2 components (including analytic Matérn noise PSD); one real-valued transition specification remains L0 pending an executable enclosure evaluator.** Rust algorithms and Python/R/Julia bindings are planned, not implemented. Verification is incremental; this repository does not yet claim production-level formally verified inference.

## Build and audit

Pinned Lean 4.36.0 / Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Elan and Lake). From the repository root:

```sh
lean --version
lake --version
lake exe cache get
lake build
python3 scripts/audit.py
```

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
- `benchmarks/registry.json`: extensible external black-box targets including GPy, GPyTorch and GPflow; no benchmark adapters yet.
- `rust/`, `bindings/python/`, `bindings/r/`, `bindings/julia/`: reserved design boundaries.

Read [Rounds 0009–0015](docs/round-0009-0015.md), [Rounds 0006–0008](docs/round-0006-0008.md), [Round 0005](docs/round-0005.md), [Round 0004](docs/round-0004.md), [interoperability](docs/interoperability.md), [architecture](docs/architecture.md), [verification policy](docs/verification.md), and [research registry](research/README.md). AxiomAD, AxiomInfer and AxiomGeo adapters are optional future integrations, not dependencies of the Lean build. No L4 native claims. License choice is pending repository-owner selection.
