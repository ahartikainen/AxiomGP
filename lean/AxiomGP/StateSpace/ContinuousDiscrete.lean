import AxiomGP.StateSpace.Information
import AxiomGP.Foundations.Factorization
import AxiomGP.StateSpace.Nonlinear

/-! Rational Euler steps of continuous-discrete moment equations. The
Kalman-Bucy candidate is independently checked for positive-definite covariance;
this is not an exact Riccati flow or a discretization-error theorem. -/
namespace AxiomGP.StateSpace.ContinuousDiscrete
open Linear BigOperators
variable {n m p : Nat}

def driftCovariance (a p q : QMat n n) : QMat n n :=
  madd (madd (mm a p) (mm p (transpose a))) q

theorem driftCovariance_symm (a p q : QMat n n) (hp : IsSymmetric p) (hq : IsSymmetric q) :
    IsSymmetric (driftCovariance a p q) := by
  apply symmetric_add _ hq
  intro i j
  have ht : transpose (mm a p) = mm p (transpose a) := by rw [transpose_mm,transpose_of_symmetric hp]
  change mm a p i j + mm p (transpose a) i j = mm a p j i + mm p (transpose a) j i
  rw [← ht]; exact add_comm _ _

def riccati (a p q : QMat n n) (h : QMat m n) (w : QMat m m) : QMat n n :=
  msub (driftCovariance a p q) (mm (mm (mm (mm p (transpose h)) w) h) p)

def raw (a q : QMat n n) (h : QMat m n) (w : QMat m m) (x : Moments ℚ n) (increment : QVec m) (dt : ℚ) : Moments ℚ n :=
  ⟨vadd (vadd x.mean (vscale dt (mv a x.mean))) (mv (mm (mm x.covariance (transpose h)) w)
    (vsub increment (vscale dt (mv h x.mean)))),
    madd x.covariance (mscale dt (riccati a x.covariance q h w))⟩

def step (a q : QMat n n) (h : QMat m n) (r : QMat m m) (x : Moments ℚ n) (dy : QVec m) (dt : ℚ) : Option (Moments ℚ n) := do
  if dt < 0 then none else
    let _ ← ldl r
    let w ← checkedInverse r
    let z := raw a q h w x dy dt
    let _ ← ldl z.covariance
    pure z

theorem step_psd (a q : QMat n n) (h : QMat m n) (r : QMat m m) (x z : Moments ℚ n) (dy : QVec m) (dt : ℚ)
    (hs : step a q h r x dy dt = some z) : IsPSD z.covariance := by
  unfold step at hs
  split at hs
  next _ => contradiction
  next _ =>
    cases hr : ldl r with
    | none => simp [hr] at hs
    | some fr =>
      simp only [hr] at hs
      cases hw : checkedInverse r with
      | none => simp [hw] at hs
      | some w =>
        simp only [hw] at hs
        change (do
          let _ ← ldl (raw a q h w x dy dt).covariance
          pure (raw a q h w x dy dt)) = some z at hs
        cases hz : ldl (raw a q h w x dy dt).covariance with
        | none => simp [hz] at hs
        | some f =>
          simp only [hz] at hs
          injection hs with he; subst z
          exact ldl_psd _ _ hz

/-- Deterministic ensemble transform with uniform mean/covariance weights.
The transform and target moments are supplied, then independently checked.
This supports rank-deficient ensembles and does not invent a square root. -/
def ensemble (points : QMat n p) : Nonlinear.WeightedPoints n p :=
  ⟨points,(fun _ => 1/(p:ℚ)),(fun _ => 1/(p:ℚ))⟩

def transformedEnsemble (prior : QMat n p) (t : QMat p p) (targetMean : QVec n) : QMat n p :=
  fun i j => targetMean i + mm (Nonlinear.centered (ensemble prior)) t i j

def ensembleTransform (prior : QMat n p) (t : QMat p p) (target : Moments ℚ n) : Option (QMat n p) :=
  let candidate := transformedEnsemble prior t target.mean
  let z := ensemble candidate
  if 0 < p ∧ (∀ i, Nonlinear.mean z i = target.mean i) ∧
      (∀ i j, Nonlinear.covariance z i j = target.covariance i j) then some candidate else none

theorem ensembleTransform_sound (prior : QMat n p) (t : QMat p p) (target : Moments ℚ n) (out : QMat n p)
    (hs : ensembleTransform prior t target = some out) :
    Nonlinear.mean (ensemble out) = target.mean ∧ Nonlinear.covariance (ensemble out) = target.covariance ∧ IsPSD target.covariance := by
  unfold ensembleTransform at hs
  dsimp only at hs
  split at hs
  next hv =>
    injection hs with he; subst out
    have hc := funext (fun i => funext (hv.2.2 i))
    refine ⟨funext hv.2.1,hc,?_⟩
    rw [← hc]
    exact Nonlinear.covariance_psd _ (fun _ => div_nonneg (by norm_num) (by positivity))
  next _ => contradiction
end AxiomGP.StateSpace.ContinuousDiscrete
