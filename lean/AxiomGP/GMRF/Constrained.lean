import AxiomGP.GMRF.Information
import AxiomGP.Foundations.Constrained
import AxiomGP.Foundations.FiniteGaussian

/-! Executable intrinsic precision model using a weighted Gram factor and exact
KKT constraints. This constructs a constrained mode, not a normalized measure. -/
namespace AxiomGP.GMRF
open Linear

structure IntrinsicReference (n p r : Nat) where
  factor : Mat ℚ n r
  weights : Vec ℚ r
  information : Vec ℚ n
  constraint : Mat ℚ p n
  rhs : Vec ℚ p

def intrinsicProblem {n p r : Nat} (s : IntrinsicReference n p r) : Constrained.Problem ℚ n p :=
  ⟨mm (mm s.factor (diag s.weights)) (transpose s.factor), s.information, s.constraint, s.rhs⟩

def intrinsicMode {n p r : Nat} (s : IntrinsicReference n p r) : Option (Constrained.Solution ℚ n p) :=
  if ∀ i, 0 ≤ s.weights i then Constrained.solve (intrinsicProblem s) else none

theorem intrinsicMode_sound {n p r : Nat} (s : IntrinsicReference n p r) (z : Constrained.Solution ℚ n p)
    (h : intrinsicMode s = some z) : IsPSD (intrinsicProblem s).quadraticMatrix ∧ Constrained.Valid (intrinsicProblem s) z := by
  unfold intrinsicMode at h
  split at h
  next hw => exact ⟨congruence_psd (diag_psd s.weights hw) s.factor, Constrained.solve_valid _ _ h⟩
  next _ => contradiction

theorem intrinsicMode_optimal {n p r : Nat} (s : IntrinsicReference n p r) (z : Constrained.Solution ℚ n p)
    (x : Vec ℚ n) (h : intrinsicMode s = some z) (hx : Constrained.Feasible (intrinsicProblem s) x) :
    Constrained.objective (intrinsicProblem s) z.primal ≤ Constrained.objective (intrinsicProblem s) x := by
  obtain ⟨hp, hv⟩ := intrinsicMode_sound s z h
  exact Constrained.optimal _ z x hp hv hx

end AxiomGP.GMRF
