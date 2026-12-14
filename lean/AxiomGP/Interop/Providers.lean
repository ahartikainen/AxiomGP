import AxiomGP.Foundations.Moments
import AxiomGP.GMRF.Information

/-! Dependency inversion: no imports from AxiomAD/AxiomInfer yet. A provider must
satisfy its mathematical contract; an external implementation is not certified
merely because it implements this interface. -/
namespace AxiomGP.Interop
open Linear

structure NumericalProvider where
  name : String
  version : String
  solve : (n m : Nat) → Mat ℚ n n → Mat ℚ n m → Option (Mat ℚ n m)

def referenceNumerics : NumericalProvider := ⟨"axiomgp-reference", "1", fun _ _ => Linear.solve⟩

def checkedSolve (provider : NumericalProvider) {n m : Nat} (a : Mat ℚ n n) (b : Mat ℚ n m) :
    Option (Mat ℚ n m) := do
  let x ← provider.solve n m a b
  checkSolution a b x

theorem checkedProvider_residual (provider : NumericalProvider) {n m : Nat} (a : Mat ℚ n n)
    (b z : Mat ℚ n m) (h : checkedSolve provider a b = some z) : mm a z = b := by
  unfold checkedSolve at h
  cases hp : provider.solve n m a b with
  | none => simp [hp] at h
  | some x =>
    simp only [hp] at h
    exact checkSolution_sound _ _ _ _ h

/-- Exact-reference shapes for an AxiomAD-facing differentiable scalar objective.
A real/native adapter must separately define floating point and derivative semantics. -/
structure Objective (n : Nat) where
  value : Vec ℚ n → Option ℚ
  gradient : Vec ℚ n → Option (Vec ℚ n)
  hessian : Option (Vec ℚ n → Option (Mat ℚ n n))

/-- AxiomInfer-facing model boundary: marginal objective and optional Gaussian
latent reconstruction. No sampling implementation or posterior certification. -/
structure LatentGaussianProvider (parameters latent : Nat) where
  objective : Objective parameters
  conditional : Vec ℚ parameters → Option (GMRF.Canonical latent)

inductive Exactness where
  | exactModel | discretized | bounded | stochasticBound | convergent | heuristic
  deriving Repr, DecidableEq

inductive Representation where
  | covariance | precision | stateSpace | basis | spectral | differential | graphical | tensor
  deriving Repr, DecidableEq

structure SolverContract where
  id : String
  representation : Representation
  exactness : Exactness
  supportsMissing : Bool
  supportsLinearObservations : Bool
  deriving Repr

def permitted (strict : Bool) (s : SolverContract) : Bool := !strict || s.exactness == .exactModel

theorem strict_only_exact (s : SolverContract) (h : permitted true s = true) : s.exactness = .exactModel := by
  simpa [permitted] using h

end AxiomGP.Interop
