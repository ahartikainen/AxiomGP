# Reserved Rust implementation

Round 0001 intentionally contains no Rust algorithms. Future small workspace: `axiomgp-core` (model/operator contracts), `axiomgp-reference` (simple corresponding native code), `axiomgp` (optimized CPU, sparse and optional accelerators), `axiomgp-ffi` (ABI). Depend on AxiomAD/AxiomInfer only through explicit optional adapters. Verify exact reference, then f64 refinement, then parallelism; do not silently advertise L4 from tests. The Lean package must not depend on Rust.
