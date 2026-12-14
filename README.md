# AxiomGP

A Lean-first scientific computing project for Gaussian processes, stochastic processes, random fields, filtering, smoothing and structured probabilistic computation. **Round 0001: Lean only.** Rust algorithms and Python/R/Julia bindings are planned, not implemented. Verification is incremental; this repository does not yet claim production-level formally verified inference.

## Build and audit

Pinned Lean 4.36.0 / Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Elan and Lake). From the repository root:

```sh
lean --version
lake --version
lake exe cache get
lake build
python3 scripts/audit.py
```

The `Lean CI and proof audit` workflow also runs on push, PR and manual dispatch with no parameters. It produces one `zip-axiomgp-audit-...` artifact. Do not upgrade the toolchain without reviewing proof and dependency changes.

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

- `lean/AxiomGP/Foundations`: typed algebra, checked solves and LDL, moment and valid Gaussian parameter specifications.
- `lean/AxiomGP`: kernels, GP/BLUP, state space, splines, precision fields, structured approximations, processes, SDE/SPDE, local non-Gaussian and probabilistic numerics.
- `lean/AxiomGPTests`: executable fixtures including singular matrices, duplicate observations, invalid neighbors and bad provider output.
- `verification/current.json` and `theorems.json`: scoped proof claims and theorem inventory. `research/roadmap.json`: planned (not credited) methods.
- `benchmarks/registry.json`: extensible external black-box targets including GPy, GPyTorch and GPflow; no benchmark adapters yet.
- `rust/`, `bindings/python/`, `bindings/r/`, `bindings/julia/`: reserved design boundaries.

Read [architecture](docs/architecture.md), [verification policy](docs/verification.md), and [research registry](research/README.md). AxiomAD and AxiomInfer adapters are optional future integrations, not dependencies of the Lean build. No L4 native claims. License choice is pending repository-owner selection.
