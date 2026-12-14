import AxiomGP.StateSpace.SigmaPoints
import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Foundations.Pathwise
import AxiomGP.Foundations.Algebra

/-! Weighted joint point filtering. Mean and covariance weights are kept distinct;
negative covariance weights are rejected by the checked update. This covers the
nonnegative-weight UKF/cubature and ensemble moment update, not every UKF tuning. -/
namespace AxiomGP.StateSpace.Nonlinear
open Linear
variable {n m p r : Nat}

def pointCross (a : WeightedPoints n p) (b : WeightedPoints m p) : QMat n m :=
  mm (mm (centered a) (diag a.covarianceWeights)) (transpose (centered b))

def pointJoint (a : WeightedPoints n p) (h : QVec n → QVec m) (noise : QMat m m) : JointMoments ℚ n m :=
  let b := mapPoints a h
  ⟨moments a, ⟨mean b, madd (covariance b) noise⟩, pointCross a b⟩

/-- Residual covariance in Joseph form for arbitrary paired point clouds. -/
def pointJoseph (a : WeightedPoints n p) (h : QVec n → QVec m) (noise : QMat m m)
    (g : QMat n m) : QMat n n :=
  let d := msub (centered a) (mm g (centered (mapPoints a h)))
  madd (mm (mm d (diag a.covarianceWeights)) (transpose d)) (mm (mm g noise) (transpose g))

theorem pointJoseph_psd (a : WeightedPoints n p) (h : QVec n → QVec m) (noise : QMat m m)
    (g : QMat n m) (hw : ∀ i, 0 ≤ a.covarianceWeights i) (hr : IsPSD noise) :
    IsPSD (pointJoseph a h noise g) :=
  psd_add (congruence_psd (diag_psd a.covarianceWeights hw) _) (congruence_psd hr g)

theorem pointJoseph_eq (a : WeightedPoints n p) (h : QVec n → QVec m) (noise : QMat m m)
    (g : QMat n m) (hg : mm g (pointJoint a h noise).observed.covariance = (pointJoint a h noise).cross) :
    pointJoseph a h noise g = msub (covariance a) (mm g (transpose (pointJoint a h noise).cross)) := by
  let x := centered a
  let y := centered (mapPoints a h)
  let w := diag a.covarianceWeights
  have hw : transpose w = w := transpose_of_symmetric (diag_symmetric _)
  change mm g (madd (mm (mm y w) (transpose y)) noise) = mm (mm x w) (transpose y) at hg
  have he := congrArg (fun z => mm z (transpose g)) hg
  simp only [mm_add_right, mm_add_left, mm_assoc] at he
  change madd (mm (mm (msub x (mm g y)) w) (transpose (msub x (mm g y))))
      (mm (mm g noise) (transpose g)) = msub (mm (mm x w) (transpose x))
        (mm g (transpose (mm (mm x w) (transpose y))))
  simp only [transpose_sub, transpose_mm, transpose_transpose, hw, mm_sub_left, mm_sub_right, mm_assoc]
  funext i j
  have hentry := congrFun (congrFun he i) j
  simp only [madd, msub] at hentry ⊢
  linarith

/-- A full moment update with rank-aware gain, explicit missing-support failure,
and nonnegative covariance weights. The caller supplies PSD measurement noise. -/
def pointUpdate (a : WeightedPoints n p) (h : QVec n → QVec m) (noise : QMat m m)
    (y : QVec m) : Option (Moments ℚ n) := do
  if ¬ (∀ j, 0 ≤ a.covarianceWeights j) then none else
    let z ← Conditioning.conditionSupported (pointJoint a h noise) y
    pure ⟨z.result.posterior.mean, pointJoseph a h noise z.result.gain⟩

theorem pointUpdate_psd (a : WeightedPoints n p) (h : QVec n → QVec m) (noise : QMat m m)
    (y : QVec m) (z : Moments ℚ n) (hr : IsPSD noise) (hz : pointUpdate a h noise y = some z) :
    IsPSD z.covariance := by
  unfold pointUpdate at hz
  split at hz
  next _ => contradiction
  next hw =>
    have hp : ∀ j, 0 ≤ a.covarianceWeights j := not_not.mp hw
    cases hs : Conditioning.conditionSupported (pointJoint a h noise) y with
    | none => simp [hs] at hz
    | some s =>
      simp [hs] at hz
      subst z
      exact pointJoseph_psd a h noise s.result.gain hp hr

/-- Sigma-point prediction with explicitly supplied process noise. -/
def pointPredict (a : WeightedPoints n p) (f : QVec n → QVec m) (q : QMat m m) : Moments ℚ m :=
  ⟨mean (mapPoints a f), madd (covariance (mapPoints a f)) q⟩

theorem pointPredict_psd (a : WeightedPoints n p) (f : QVec n → QVec m) (q : QMat m m)
    (hw : ∀ i, 0 ≤ a.covarianceWeights i) (hq : IsPSD q) : IsPSD (pointPredict a f q).covariance :=
  psd_add (mapPoints_psd a f hw) hq

/-- Uniform spherical-radial cubature via an exact rational factor. The caller
supplies the radius; accept only when all noncentral weights are exactly 1/(2r).
The zero-weight center is retained for shape compatibility. General irrational
radii will require a real/native factor backend. -/
def checkedCubature (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) : Option (WeightedPoints n (r+r+1)) :=
  if r ≠ 0 ∧ (∀ j, pairWeight f s j = 1 / (2 * (r : ℚ))) then checkedSigma f s else none

theorem checkedCubature_sound (f : FiniteGaussian.Factor ℚ n r) (s : ℚ) (z : WeightedPoints n (r+r+1))
    (h : checkedCubature f s = some z) : mean z = f.mean ∧ covariance z = f.moments.covariance ∧
      (∀ j, 0 ≤ z.covarianceWeights j) ∧ IsPSD (covariance z) := by
  unfold checkedCubature at h
  split at h
  next _ => exact checkedSigma_sound f s z h
  next _ => contradiction

/-- Positive-weight scaled unscented rule. A separate central covariance
correction models the usual beta/alpha tuning; validate it rather than silently
clipping negative weights. This need not exactly match the prior covariance if
input points are not the symmetric sigma rule. -/
def withCentralCorrection (a : WeightedPoints n (p+1)) (c : ℚ) : Option (WeightedPoints n (p+1)) :=
  let b : WeightedPoints n (p+1) := {a with covarianceWeights := fun i => a.covarianceWeights i + (if i = 0 then c else 0)}
  if ∀ i, 0 ≤ b.covarianceWeights i then some b else none

theorem centralCorrection_psd (a : WeightedPoints n (p+1)) (c : ℚ) (b : WeightedPoints n (p+1))
    (h : withCentralCorrection a c = some b) : IsPSD (covariance b) := by
  unfold withCentralCorrection at h
  dsimp only at h
  split at h
  next hv =>
    injection h with hz
    subst b
    exact covariance_psd _ hv
  next _ => contradiction

end AxiomGP.StateSpace.Nonlinear
