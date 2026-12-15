# Round 0029 — structured solvers and variational references

Local-only continuation of Round 0028; no GitHub write or workflow dispatch.

## Finite exact references

- Rectangular rational Moore–Penrose inverse: a successful squared-Gram solve supplies a candidate satisfying the four Penrose identities. The returned least-squares solution minimizes the residual and uniquely minimizes the norm among residual minimizers. Canonical supported conditioning checks observation support and cross covariance compatibility, agrees with the existing rank-aware moment update, and preserves PSD given joint PSD. Acceptance is conditional on successful certified rank solves.
- Krylov power-basis minimum residual and Galerkin energy optimality; rational unnormalized Lanczos local recurrence; line-minimization and residual-error certificates with supplied coercivity. No fast Arnoldi, block solver or convergence claim.
- Symbolic fill and masked positive LDL; selected Takahashi recurrence and proof of equality to the inverse on a dependency-closed mask. Selected recurrence certification does not need a dense inverse. Finite function storage is not compressed sparse execution. Automatic closure and factorization acceptance remain open.
- Gaussian natural-parameter site aggregation and checked posterior mean/covariance. Positive LDL pivots and the real logarithm inequality establish the trace-logdet objective gap, hence finite variational optimality under the stated certificates. The real objective is a noncomputable specification; the probability-law ELBO identity and numerical log evaluation remain open.
- Projector trace splitting (supplied-probe Hutch++ reference), and greedy positive-diagonal covariance deflation with PSD residual and trace stopping certificate. No random-probe variance theorem or native complexity claim.

The new fixtures use exact rational expected results, including singular, rectangular, zero-dimensional, rejected and sparse cases. The variational fixtures exercise the exact rational factors in the real objective proof. The registered declarations and targeted kernel receipts are independently inventoried.

Two roadmap entries are promoted within the finite reference boundary: supported pseudoinverse conditioning and selected sparse inverse entries. The rest of the broad research families are not promoted solely because related scoped proofs were added. Consult the current manifests and generated closure register for precise assumptions and remaining obligations.

Full-library verification remains a separate audit; this campaign targets the new modules and regression fixtures without remote execution.
