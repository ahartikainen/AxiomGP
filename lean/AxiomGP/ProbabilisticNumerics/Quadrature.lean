import AxiomGP.Foundations.Moments

namespace AxiomGP.ProbabilisticNumerics
open Linear

/-- Supplied kernel integrals define a finite joint-moment problem for a linear functional.
Correctness of the supplied continuous integrals is an independent obligation. -/
structure QuadratureSpec (n : Nat) where
  observed : Moments ℚ n
  integralMean : ℚ
  integralVariance : ℚ
  integralCross : Vec ℚ n

def joint {n : Nat} (s : QuadratureSpec n) : JointMoments ℚ 1 n :=
  ⟨⟨fun _ => s.integralMean, fun _ _ => s.integralVariance⟩, s.observed, fun _ j => s.integralCross j⟩

def integrate {n : Nat} (s : QuadratureSpec n) (y : Vec ℚ n) : Option (ConditioningResult 1 n) :=
  Conditioning.conditionJoint (joint s) y

theorem integral_gain {n : Nat} (s : QuadratureSpec n) (y : Vec ℚ n) (z : ConditioningResult 1 n)
    (h : integrate s y = some z) : mm z.gain z.innovationCovariance = (joint s).cross :=
  Conditioning.conditionJoint_gain _ _ _ h

/-- Finite block averages and general linear sensor responses are the same operator. -/
def blockMoments {n m : Nat} (x : Moments ℚ n) (weights : Mat ℚ m n) : Moments ℚ m :=
  Moments.transform x weights vzero mzero

theorem block_psd {n m : Nat} (x : Moments ℚ n) (weights : Mat ℚ m n) (h : IsPSD x.covariance) :
    IsPSD (blockMoments x weights).covariance := by
  have hz : (mzero : Mat ℚ m m) = diag (vzero : Vec ℚ m) := by
    funext i j
    simp [mzero, diag, vzero]
  unfold blockMoments
  apply Moments.transform_psd x weights vzero mzero h
  rw [hz]
  exact diag_psd _ (fun _ => le_refl 0)

end AxiomGP.ProbabilisticNumerics
