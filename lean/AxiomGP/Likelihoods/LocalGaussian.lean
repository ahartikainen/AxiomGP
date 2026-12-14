import AxiomGP.Foundations.Solve

/-! Local Gaussian/Newton approximations consume explicit derivatives. Derivative
correctness, Laplace normalization, EP, VI and convergence are later obligations. -/
namespace AxiomGP.Likelihoods
open Linear

structure RealLikelihood (Y : Type) where
  logDensity : Y → ℝ → ℝ

structure LocalQuadratic (n : Nat) where
  center : Vec ℚ n
  score : Vec ℚ n
  negativeHessian : Mat ℚ n n

def step {n : Nat} (q : LocalQuadratic n) : Option (Vec ℚ n) := do
  let delta ← solveVec q.negativeHessian q.score
  pure (vadd q.center delta)

theorem step_direction_residual {n : Nat} (q : LocalQuadratic n) (d : Vec ℚ n)
    (h : solveVec q.negativeHessian q.score = some d) : mv q.negativeHessian d = q.score :=
  solveVec_residual _ _ _ h

end AxiomGP.Likelihoods
