import AxiomGP.Foundations.Constrained
import AxiomGP.Foundations.RankSolve
import AxiomGP.Kernels.Core

/-! Value and supplied derivative feature rows share one interpolation system.
This supports finite-basis Hermite interpolation and generalized kernel systems
whose differentiated Gram matrices are provided by a validated kernel. It does
not assert differentiability of arbitrary supplied rows or radial kernels. -/
namespace AxiomGP.Geostatistics.Hermite
open Linear
variable {n p : Nat}

def observationGram (a : QMat n p) : QMat n n := mm a (transpose a)

theorem observationGram_psd (a : QMat n p) : IsPSD (observationGram a) := gram_psd a

def interpolate (a : QMat n p) (y : QVec n) : Option (QVec p) := do
  let w ← solveConsistentVec (observationGram a) y
  pure (mv (transpose a) w)

theorem interpolate_exact (a : QMat n p) (y : QVec n) (z : QVec p)
    (h : interpolate a y = some z) : mv a z = y := by
  unfold interpolate at h
  cases hs : solveConsistentVec (observationGram a) y with
  | none => simp [hs] at h
  | some w =>
    simp [hs] at h
    subst z
    rw [← mv_mm]
    exact solveConsistentVec_residual _ _ _ hs

def evaluate (row : QVec p) (coefficients : QVec p) : ℚ := dot row coefficients

/-- Generalized Hermite kernel interpolation with an explicit side-condition
matrix for polynomial drift. The caller supplies the value/derivative Gram
matrix and rows, e.g. from a differentiable radial basis kernel. -/
def kernelInterpolate (gram : QMat n n) (drift : QMat n p) (y : QVec n) :
    Option (Constrained.Solution ℚ n p) := Constrained.solve ⟨gram,y,transpose drift,vzero⟩

theorem kernelInterpolate_constraints (gram : QMat n n) (drift : QMat n p) (y : QVec n)
    (z : Constrained.Solution ℚ n p) (h : kernelInterpolate gram drift y = some z) :
    mv (transpose drift) z.primal = vzero ∧ vadd (mv gram z.primal) (mv drift z.multiplier) = y :=
  Constrained.solve_valid _ _ h

end AxiomGP.Geostatistics.Hermite
