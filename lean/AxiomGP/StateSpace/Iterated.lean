import AxiomGP.StateSpace.Nonlinear
import AxiomGP.Foundations.ConditioningIdentities

/-! Iterated EKF: every relinearization uses the ORIGINAL prior, avoiding
counting the same measurement repeatedly. Bounded iteration count; convergence
and differentiability of the supplied Jacobians are separate obligations. -/
namespace AxiomGP.StateSpace.Nonlinear
open Linear
variable {n m : Nat}

def linearizeAt (h : QVec n → QVec m) (jacobian : QVec n → QMat m n) (noise : QMat m m)
    (atPoint : QVec n) : LinearObservation ℚ n m :=
  ⟨jacobian atPoint, vsub (h atPoint) (mv (jacobian atPoint) atPoint), noise⟩

theorem linearize_at (h : QVec n → QVec m) (j : QVec n → QMat m n) (r : QMat m m) (x : QVec n) :
    vadd (mv (linearizeAt h j r x).operator x) (linearizeAt h j r x).offset = h x := by
  funext i
  simp [linearizeAt, vadd, vsub]

def iteratedStep (prior : Moments ℚ n) (h : QVec n → QVec m) (j : QVec n → QMat m n)
    (r : QMat m m) (y : QVec m) (estimate : QVec n) : Option (Moments ℚ n) := do
  let z ← Conditioning.condition prior (linearizeAt h j r estimate) y
  pure z.posterior

theorem iteratedStep_psd (prior : Moments ℚ n) (h : QVec n → QVec m) (j : QVec n → QMat m n)
    (r : QMat m m) (y : QVec m) (estimate : QVec n) (z : Moments ℚ n)
    (hp : IsPSD prior.covariance) (hr : IsPSD r) (hz : iteratedStep prior h j r y estimate = some z) :
    IsPSD z.covariance := by
  unfold iteratedStep at hz
  cases hs : Conditioning.condition prior (linearizeAt h j r estimate) y with
  | none => simp [hs] at hz
  | some s =>
    simp [hs] at hz
    subst z
    exact Conditioning.condition_psd _ _ _ _ hp hr hs

def iterated (prior : Moments ℚ n) (h : QVec n → QVec m) (j : QVec n → QMat m n)
    (r : QMat m m) (y : QVec m) : Nat → Moments ℚ n → Option (Moments ℚ n)
  | 0, current => some current
  | k+1, current => do
    let next ← iteratedStep prior h j r y current.mean
    iterated prior h j r y k next

theorem iterated_psd (prior : Moments ℚ n) (h : QVec n → QVec m) (j : QVec n → QMat m n)
    (r : QMat m m) (y : QVec m) (k : Nat) (current z : Moments ℚ n)
    (hp : IsPSD prior.covariance) (hr : IsPSD r) (hc : IsPSD current.covariance)
    (hz : iterated prior h j r y k current = some z) : IsPSD z.covariance := by
  induction k generalizing current with
  | zero => simp [iterated] at hz; subst z; exact hc
  | succ k ih =>
    simp only [iterated] at hz
    cases hs : iteratedStep prior h j r y current.mean with
    | none => simp [hs] at hz
    | some s =>
      simp [hs] at hz
      exact ih s (iteratedStep_psd _ _ _ _ _ _ _ hp hr hs) hz

end AxiomGP.StateSpace.Nonlinear
