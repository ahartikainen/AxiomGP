import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Foundations.Algebra

/-! Round 024. Finite Gaussian probabilistic collocation, including exact
linear constraints. The coefficient prior and collocation operator may come
from an ODE/PDE discretization, but continuum consistency is separate. -/
namespace AxiomGP.ProbabilisticNumerics.Collocation
open Linear
variable {n m : Nat}

def exactObservation (a : QMat m n) : LinearObservation ℚ n m := ⟨a,vzero,mzero⟩

def solve (prior : Moments ℚ n) (a : QMat m n) (y : QVec m) : Option (Conditioning.SupportedResult n m) :=
  Conditioning.conditionSupported (JointMoments.linear prior (exactObservation a)) y

theorem solve_constraints (prior : Moments ℚ n) (a : QMat m n) (y : QVec m)
    (z : Conditioning.SupportedResult n m) (h : solve prior a y = some z)
    (hp : IsPSD prior.covariance) :
    mv a z.result.posterior.mean = y ∧ mm a z.result.posterior.covariance = mzero := by
  unfold solve Conditioning.conditionSupported at h
  let s := mm (mm a prior.covariance) (transpose a)
  let cross := mm prior.covariance (transpose a)
  let d := vsub y (mv a prior.mean)
  have hs : (JointMoments.linear prior (exactObservation a)).observed.covariance = s := by
    simp [JointMoments.linear,Moments.observe,Moments.transform,exactObservation,s,madd_zero]
  have hd : vsub y (JointMoments.linear prior (exactObservation a)).observed.mean = d := by
    simp [JointMoments.linear,Moments.observe,Moments.transform,exactObservation,d,Linear.vadd_zero]
  have hc : (JointMoments.linear prior (exactObservation a)).cross = cross := rfl
  rw [hs,hd,hc] at h
  cases hw : solveConsistentVec s d with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hg : Conditioning.consistentGain s cross with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      injection h with he; subst z
      have hgs := Conditioning.consistentGain_residual _ _ _ hg
      have hws := solveConsistentVec_residual _ _ _ hw
      have hags : mm (mm a g) s = s := by rw [mm_assoc,hgs]; exact (mm_assoc _ _ _).symm
      have htrans : transpose cross = mm a prior.covariance := by
        unfold cross; rw [transpose_mm,transpose_transpose,transpose_of_symmetric hp.1]
      have hgt : mm s (transpose g) = transpose cross := by
        have hsSymm : IsSymmetric s := (congruence_psd hp a).1
        simpa only [transpose_mm,transpose_of_symmetric hsSymm] using congrArg transpose hgs
      constructor
      · change mv a (vadd prior.mean (mv g d)) = y
        rw [mv_add,← mv_mm,← hws,← mv_mm,hags,hws]
        funext i; simp [d,vadd,vsub]
      · change mm a (msub prior.covariance (mm g (transpose cross))) = mzero
        rw [mm_sub_right,← mm_assoc,← hgt,← mm_assoc,hags,hgt,htrans,msub_self]

end AxiomGP.ProbabilisticNumerics.Collocation
