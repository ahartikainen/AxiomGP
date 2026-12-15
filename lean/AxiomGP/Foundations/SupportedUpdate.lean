import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Foundations.Algebra

/-! Rank-aware linear conditioning: the accepted result has the actual posterior
moment formulas, Joseph covariance, positive variance reduction and retention
of already exact linear observations. These facts also apply to singular priors. -/
namespace AxiomGP.Conditioning
open Linear
variable {n m k : Nat}

theorem supported_posterior (x : JointMoments ℚ n m) (y : QVec m) (z : SupportedResult n m)
    (h : conditionSupported x y = some z) :
    z.result.posterior.mean = vadd x.target.mean (mv z.result.gain (vsub y x.observed.mean)) ∧
    z.result.posterior.covariance = msub x.target.covariance (mm z.result.gain (transpose x.cross)) := by
  unfold conditionSupported at h
  cases hw : solveConsistentVec x.observed.covariance (vsub y x.observed.mean) with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hg : consistentGain x.observed.covariance x.cross with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      injection h with hz; subst z
      exact ⟨rfl,rfl⟩

def linearSupported (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m) :
    Option (SupportedResult n m) := conditionSupported (JointMoments.linear x o) y

theorem linearSupported_joseph (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m)
    (z : SupportedResult n m) (hp : IsSymmetric x.covariance) (h : linearSupported x o y = some z) :
    z.result.posterior.covariance = joseph x.covariance o.operator o.noise z.result.gain := by
  have hz := (supported_posterior _ _ _ h).2
  have hg := (conditionSupported_sound _ _ _ h).2
  rw [hz]
  exact (joseph_subtractive _ _ _ _ hp hg).symm

theorem linearSupported_psd (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m)
    (z : SupportedResult n m) (hp : IsPSD x.covariance) (hr : IsPSD o.noise)
    (h : linearSupported x o y = some z) : IsPSD z.result.posterior.covariance := by
  rw [linearSupported_joseph x o y z hp.1 h]
  exact joseph_psd _ _ _ _ hp hr

theorem supported_reduction (x : JointMoments ℚ n m) (y : QVec m) (z : SupportedResult n m)
    (hs : IsSymmetric x.observed.covariance) (h : conditionSupported x y = some z) :
    msub x.target.covariance z.result.posterior.covariance =
      mm (mm z.result.gain x.observed.covariance) (transpose z.result.gain) := by
  have hg := (conditionSupported_sound _ _ _ h).2
  have ht : transpose x.cross = mm x.observed.covariance (transpose z.result.gain) := by
    rw [← hg,transpose_mm,transpose_of_symmetric hs]
  rw [(supported_posterior _ _ _ h).2, ht, ← mm_assoc]
  funext i j
  simp [msub]

theorem linearSupported_reduction_psd (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m)
    (z : SupportedResult n m) (hp : IsPSD x.covariance) (hr : IsPSD o.noise)
    (h : linearSupported x o y = some z) : IsPSD (msub x.covariance z.result.posterior.covariance) := by
  have hs : IsPSD (JointMoments.linear x o).observed.covariance := Moments.transform_psd _ _ _ _ hp hr
  change IsPSD (msub (JointMoments.linear x o).target.covariance z.result.posterior.covariance)
  rw [supported_reduction _ _ _ hs.1 h]
  exact congruence_psd hs _

/-- Updating with any supported observation retains every already exact linear
functional. This uses the support witness, not invertibility of the innovation. -/
theorem linearSupported_preserves (x : Moments ℚ n) (o : LinearObservation ℚ n m) (y : QVec m)
    (z : SupportedResult n m) (a : QMat k n) (hp : IsPSD x.covariance) (hr : IsPSD o.noise)
    (ha : mm a x.covariance = mzero) (h : linearSupported x o y = some z) :
    mv a z.result.posterior.mean = mv a x.mean ∧ mm a z.result.posterior.covariance = mzero := by
  let j := JointMoments.linear x o
  let g := z.result.gain
  have hs : IsSymmetric j.observed.covariance := (Moments.transform_psd _ _ _ _ hp hr).1
  obtain ⟨hw,hg⟩ := conditionSupported_sound j y z h
  obtain ⟨hm,hc⟩ := supported_posterior j y z h
  have hcross : mm a j.cross = mzero := by
    change mm a (mm x.covariance (transpose o.operator)) = mzero
    rw [← mm_assoc,ha,mm_zero_left]
  have hzero : mm (mm a g) j.observed.covariance = mzero := by
    rw [mm_assoc,hg,hcross]
  have ht : transpose j.cross = mm j.observed.covariance (transpose g) := by
    rw [← hg,transpose_mm,transpose_of_symmetric hs]
  constructor
  · rw [hm,mv_add,← mv_mm,← hw,← mv_mm]
    change vadd (mv a x.mean) (mv (mm (mm a g) j.observed.covariance) z.supportWitness) = mv a x.mean
    rw [hzero]
    have he : mv (mzero : QMat k m) z.supportWitness = vzero := by
      funext i; simp [mv,dot,mzero,vzero]
    rw [he,Linear.vadd_zero]
  · rw [hc,mm_sub_right]
    change msub (mm a x.covariance) (mm a (mm g (transpose j.cross))) = mzero
    rw [ha,← mm_assoc,ht,← mm_assoc,hzero,mm_zero_left,msub_self]

end AxiomGP.Conditioning
