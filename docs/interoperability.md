# Interoperability (Round 0003)

The contracts below are AxiomGP's proposed finite mathematical boundary. They do not import AxiomAD, AxiomInfer or AxiomGeo, and do not claim compatibility with those repositories' current concrete APIs. Keep a single owner of each optimized algorithm and use optional integration packages later. Extract a minimal shared contract package only after the semantics stabilize across consumers; do not introduce a mandatory AxiomCore dependency now.

## Ownership and reference scope

| Owner | Canonical functionality | AxiomGP-facing contract |
| --- | --- | --- |
| AxiomAD | Generic numerical algebra, differentiation, optimization, selected inversion and matrix functions | `NumericalProvider`, `ExactOperator`, `checkedApply`, `solveTangent`, `Objective`, `SmoothObjective` |
| AxiomInfer | General samplers, inference and probability machinery | `LatentGaussianProvider`, `addObjective`, `reconstructAt`, checked canonical latent reconstruction |
| AxiomGeo | Coordinates, mesh construction, spatial indexing, geometry, deterministic FEM assembly | `SpatialDomain`, `MeshView`, `checkBarycentric`, typed finite observation operators |
| AxiomGP | Structured Gaussian inference, stochastic models, filtering, random fields, GP-specific solver orchestration | `conditionWith`, covariance/precision/transition and model contracts |

Use external providers under the same contracts; no dependence on provider names for mathematical correctness. The reference checks an output against exact equations or reference endpoints. This is intentionally expensive and does not dictate native performance. Exact algebra may support singular systems without requiring a unique gain; given the stated symmetry and consistent innovation, accepted gains yield the same posterior moments. This is not a conditional probability-law theorem.

## Campaign mapping

| Campaign | Current scoped reference | Still required |
| --- | --- | --- |
| INT001 | Dimension-indexed arrays and read-only views (IO-011) | Machine sizes, dtypes, signed strides |
| INT002 | Operator, adjoint, composition and checked solves (IO-003, IO-004) | Optimized native correspondence |
| INT003 | Tangent equation and quadratic expansion (IO-005, IO-006) | Differentiability of solve map, native custom derivative registration |
| INT004 | Real Frechet addition and rational objective composition (IO-007) | General log densities, support, Hessian semantics |
| INT005 | Checked canonical latent reconstruction (IO-008, IO-015) | Conditional laws, actual AxiomInfer adapters |
| INT006 | Mesh/frame labels, barycentric reconstruction, finite averaging (IO-009, IO-010) | AxiomGeo adapter, geometry and continuum integration |
| INT007 | Tape and counter ranges (IO-012) | RNG law, native replay and independence |
| INT008 | Deterministic componentwise bounds with compatible endpoints (IO-013) | Model, approximation, floating-point, probabilistic bounds |
| INT009 | Evidence identity/level and policy checks (IO-014) | Proof replay, authentication and cross-library certificates |
| INT010 | Lean regression fixtures | Actual cross-repository conformance fixtures |
| INT011 | Contract identity, major/minor and capability negotiation (IO-014) | Serialization and semantic version compatibility |
| INT012 | Logical array exchange (IO-011) | C ABI handles, ownership, errors, concurrency and layout safety |

## Native and language boundary (future)

Logical shape is rows then columns. `MatrixLayout` counts elements, not bytes, and currently uses natural strides and read-only views (broadcast reads may alias). Before a native read or write, check the exact machine address range, size overflow, alignment, dtype and memory ownership; require nonaliasing for mutable views. A frame/unit string match is only a label check, not a proof of coordinate equivalence. Counter ranges establish disjoint addresses for a fixed key, not independent random draws.

A declared numerical error is distinct from a checked bound: `DeclaredBound` is policy metadata; `VectorBound` checks exact endpoints and componentwise absolute errors. Statistical uncertainty is never a numerical error certificate. Only compose bounds for the same quantity and unit with matching intermediate vector. More general norms and probabilistic claims require separate contracts.

`EvidenceReceipt` matches provider identity, revision, build and manifest fingerprints and a reported level; it does not authenticate those values. Native evidence will need to bind actual code, versions, toolchain, execution path, theorem inventory and independently replayed proof receipts. No verification level is inherited automatically from a provider. The `strictModel` flag selects declared exact models, not verified machine arithmetic.

Optional Rust integration packages can depend on both participating libraries; the core packages must not depend on integrations. Share a versioned fixture schema and compare outputs with exact references before enabling fast backends. Python/R/Julia should call the same Rust engine via validated native adapters, with no numerical algorithm duplication. No Rust code or binding implementation is part of this round.
