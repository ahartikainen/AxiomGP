import AxiomGP.Foundations.Moments

/-! Supplied-Jacobian EKF and weighted-point moment references. The caller supplies
sigma points/weights; no specific UKF, cubature or ensemble-generation theorem is implied. -/
namespace AxiomGP.StateSpace.Nonlinear
open Linear

def ekfObservation {n m : Nat} (x : Moments ℚ n) (h : Vec ℚ n → Vec ℚ m)
    (jacobian : Mat ℚ m n) (noise : Mat ℚ m m) : JointMoments ℚ n m :=
  ⟨x, ⟨h x.mean, madd (mm (mm jacobian x.covariance) (transpose jacobian)) noise⟩,
    mm x.covariance (transpose jacobian)⟩

def ekfUpdate {n m : Nat} (x : Moments ℚ n) (h : Vec ℚ n → Vec ℚ m)
    (jacobian : Mat ℚ m n) (noise : Mat ℚ m m) (y : Vec ℚ m) : Option (ConditioningResult n m) :=
  Conditioning.conditionJoint (ekfObservation x h jacobian noise) y

theorem ekf_observation_psd {n m : Nat} (x : Moments ℚ n) (h : Vec ℚ n → Vec ℚ m)
    (jacobian : Mat ℚ m n) (noise : Mat ℚ m m) (hx : IsPSD x.covariance) (hr : IsPSD noise) :
    IsPSD (ekfObservation x h jacobian noise).observed.covariance :=
  psd_add (congruence_psd hx jacobian) hr

structure WeightedPoints (n p : Nat) where
  points : Mat ℚ n p
  meanWeights : Vec ℚ p
  covarianceWeights : Vec ℚ p

def mean {n p : Nat} (s : WeightedPoints n p) : Vec ℚ n := mv s.points s.meanWeights

def centered {n p : Nat} (s : WeightedPoints n p) : Mat ℚ n p := fun i j => s.points i j - mean s i

def covariance {n p : Nat} (s : WeightedPoints n p) : Mat ℚ n n :=
  mm (mm (centered s) (diag s.covarianceWeights)) (transpose (centered s))

theorem covariance_psd {n p : Nat} (s : WeightedPoints n p) (h : ∀ i, 0 ≤ s.covarianceWeights i) :
    IsPSD (covariance s) := congruence_psd (diag_psd s.covarianceWeights h) (centered s)

def moments {n p : Nat} (s : WeightedPoints n p) : Moments ℚ n := ⟨mean s, covariance s⟩

end AxiomGP.StateSpace.Nonlinear
