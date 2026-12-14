import AxiomGP.Foundations.Moments
import AxiomGP.Foundations.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace AxiomGP.GaussianProcesses
open Linear BigOperators

structure LikelihoodStats where
  quadraticForm : ℚ
  determinant : ℚ
  deriving Repr

def likelihoodStats {n : Nat} (model : Moments ℚ n) (y : Vec ℚ n) : Option LikelihoodStats := do
  let factor ← ldl model.covariance
  let residual := vsub y model.mean
  let z ← solveVec model.covariance residual
  pure ⟨dot residual z, ∏ i, factor.diagonal i⟩

theorem factor_determinant_positive {n : Nat} (a : Mat ℚ n n) (f : LDL n) (h : ldl a = some f) :
    0 < ∏ i, f.diagonal i := by
  have hv := ldl_sound a f h
  exact Finset.prod_pos (fun i _ => (hv.2.1 i).2)

/-- Real-valued expression from rational sufficient statistics. Transcendental
native approximations and the determinant/density correspondence are later work. -/
noncomputable def logDensityExpression (n : Nat) (s : LikelihoodStats) : ℝ :=
  -(n * Real.log (2 * Real.pi) + Real.log (s.determinant : ℝ) + (s.quadraticForm : ℝ)) / 2

/-- An affine update for a supplied joint prior draw (Matheron's update). RNG and
probability-law correctness are separate from this pathwise expression. -/
def conditionalDraw {n m : Nat} (g : Mat ℚ n m) (priorTarget : Vec ℚ n)
    (priorObserved actual : Vec ℚ m) : Vec ℚ n :=
  vadd priorTarget (mv g (vsub actual priorObserved))

theorem conditionalDraw_zero_innovation {n m : Nat} (g : Mat ℚ n m) (target : Vec ℚ n) (y : Vec ℚ m) :
    conditionalDraw g target y y = target := by
  simp [conditionalDraw, Linear.vsub_self, mv_zero, Linear.vadd_zero]

end AxiomGP.GaussianProcesses
