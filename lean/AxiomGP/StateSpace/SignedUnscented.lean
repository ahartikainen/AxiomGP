import AxiomGP.StateSpace.PointFilter
import AxiomGP.Foundations.JointCovariance

/-! Scaled symmetric sigma rule with signed central mean and covariance
weights, including the usual central covariance correction. An exact weighted
factor and rational radius avoid irrational evaluation. Nonlinear moments and
the full observation joint block must pass a semidefinite factor check. -/
namespace AxiomGP.StateSpace.Nonlinear
open Linear BigOperators
variable {n m p r : Nat}

def signedSigma (f : FiniteGaussian.Factor ℚ n r) (s correction : ℚ) : WeightedPoints n (r+r+1) :=
  {(symmetricSigma f s) with covarianceWeights := fun i => sigmaWeights f s i + if i=0 then correction else 0}

theorem signedSigma_mean (f : FiniteGaussian.Factor ℚ n r) (s c : ℚ) :
    mean (signedSigma f s c) = f.mean := sigma_mean f s

theorem signedSigma_covariance (f : FiniteGaussian.Factor ℚ n r) (s c : ℚ) (hs : s ≠ 0) :
    covariance (signedSigma f s c) = f.moments.covariance := by
  rw [← sigma_covariance f s hs]
  funext i j
  change FiniteGaussian.factorCov (centered (signedSigma f s c)) (signedSigma f s c).covarianceWeights i j =
    FiniteGaussian.factorCov (centered (symmetricSigma f s)) (symmetricSigma f s).covarianceWeights i j
  rw [FiniteGaussian.factorCov_entry,FiniteGaussian.factorCov_entry]
  apply Finset.sum_congr rfl
  intro k _
  simp only [centered,signedSigma_mean,sigma_mean]
  by_cases hk : k = 0
  · subst k
    simp [signedSigma,symmetricSigma,sigmaCoordinates]
  · simp [signedSigma,symmetricSigma,hk]

def checkedSignedSigma (f : FiniteGaussian.Factor ℚ n r) (s c : ℚ) : Option (WeightedPoints n (r+r+1)) :=
  if s ≠ 0 ∧ (∀ j, 0 ≤ f.variance j) then some (signedSigma f s c) else none

theorem checkedSignedSigma_sound (f : FiniteGaussian.Factor ℚ n r) (s c : ℚ) (z : WeightedPoints n (r+r+1))
    (h : checkedSignedSigma f s c = some z) : (∑ i, z.meanWeights i) = 1 ∧
      mean z = f.mean ∧ covariance z = f.moments.covariance ∧ IsPSD (covariance z) := by
  unfold checkedSignedSigma at h
  split at h
  next hs =>
    injection h with hz; subst z
    refine ⟨sigmaWeights_sum f s,signedSigma_mean _ _ _,signedSigma_covariance _ _ _ hs.1,?_⟩
    rw [signedSigma_covariance _ _ _ hs.1]
    exact FiniteGaussian.factor_psd f hs.2
  next _ => contradiction

def signedPredict (a : WeightedPoints n p) (f : QVec n → QVec m) (q : QMat m m) : Option (Moments ℚ m) := do
  if (∑ i, a.meanWeights i) ≠ 1 then none else
    let _ ← ldlPSD q
    let z := pointPredict a f q
    let _ ← ldlPSD z.covariance
    pure z

theorem signedPredict_sound (a : WeightedPoints n p) (f : QVec n → QVec m) (q : QMat m m) (z : Moments ℚ m)
    (h : signedPredict a f q = some z) : z = pointPredict a f q ∧ IsPSD q ∧ IsPSD z.covariance := by
  unfold signedPredict at h
  split at h
  next _ => contradiction
  next _ =>
    cases hq : ldlPSD q with
    | none => simp [hq] at h
    | some l =>
      simp only [hq] at h
      change (ldlPSD (pointPredict a f q).covariance >>= fun _ => some (pointPredict a f q)) = some z at h
      cases hz : ldlPSD (pointPredict a f q).covariance with
      | none => simp [hz] at h
      | some b =>
        simp only [hz] at h
        injection h with he; subst z
        exact ⟨rfl,ldlPSD_psd _ _ hq,ldlPSD_psd _ _ hz⟩

def signedUpdate (a : WeightedPoints n p) (f : QVec n → QVec m) (r : QMat m m) (y : QVec m) :
    Option (Conditioning.SupportedResult n m) := do
  if (∑ i, a.meanWeights i) ≠ 1 then none else
    let _ ← ldlPSD r
    Conditioning.checkedJoint (pointJoint a f r) y

theorem signedUpdate_sound (a : WeightedPoints n p) (f : QVec n → QVec m) (r : QMat m m) (y : QVec m)
    (z : Conditioning.SupportedResult n m) (h : signedUpdate a f r y = some z) :
    IsPSD r ∧ IsPSD (Conditioning.jointCovariance (pointJoint a f r)) ∧
      Conditioning.conditionSupported (pointJoint a f r) y = some z ∧ IsPSD z.result.posterior.covariance := by
  unfold signedUpdate at h
  split at h
  next _ => contradiction
  next _ =>
    cases hr : ldlPSD r with
    | none => simp [hr] at h
    | some l =>
      simp only [hr] at h
      exact ⟨ldlPSD_psd _ _ hr,Conditioning.checkedJoint_sound _ _ _ h⟩

end AxiomGP.StateSpace.Nonlinear
