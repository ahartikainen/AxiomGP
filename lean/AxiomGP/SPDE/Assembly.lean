import AxiomGP.SPDE.Discrete
import AxiomGP.Foundations.Algebra

/-! Finite weighted graph and element assembly. Local linear functionals may be
edge differences, element gradients or mass quadrature rows. No continuum
mesh convergence or stochastic forcing theorem is implied. -/
namespace AxiomGP.SPDE
open Linear

structure Edge (n : Nat) where
  source : Fin n
  target : Fin n

def incidence {n e : Nat} (edges : Vec (Edge n) e) : QMat e n := fun i j =>
  (if j = (edges i).target then 1 else 0) - (if j = (edges i).source then 1 else 0)

theorem incidence_constant {n e : Nat} (edges : Vec (Edge n) e) (c : ℚ) :
    mv (incidence edges) (fun _ => c) = vzero := by
  funext i
  simp [incidence, mv, dot, sub_mul, Finset.sum_sub_distrib, ite_mul, vzero]

def weightedAssembly {n e : Nat} (localRows : QMat e n) (weights : QVec e) : QMat n n :=
  mm (mm (transpose localRows) (diag weights)) localRows

theorem weightedAssembly_psd {n e : Nat} (localRows : QMat e n) (weights : QVec e)
    (hw : ∀ i, 0 ≤ weights i) : IsPSD (weightedAssembly localRows weights) := by
  simpa only [weightedAssembly, transpose_transpose] using congruence_psd (diag_psd weights hw) (transpose localRows)

def graphLaplacian {n e : Nat} (edges : Vec (Edge n) e) (weights : QVec e) : QMat n n :=
  weightedAssembly (incidence edges) weights

theorem graphLaplacian_psd {n e : Nat} (edges : Vec (Edge n) e) (weights : QVec e)
    (hw : ∀ i, 0 ≤ weights i) : IsPSD (graphLaplacian edges weights) := weightedAssembly_psd _ _ hw

theorem graphLaplacian_constant {n e : Nat} (edges : Vec (Edge n) e) (weights : QVec e) (c : ℚ) :
    mv (graphLaplacian edges weights) (fun _ => c) = vzero := by
  unfold graphLaplacian weightedAssembly
  rw [mv_mm, incidence_constant, mv_zero]

end AxiomGP.SPDE
