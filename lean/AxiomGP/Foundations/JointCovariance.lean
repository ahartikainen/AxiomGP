import AxiomGP.Foundations.SupportedUpdate
import AxiomGP.Foundations.Pathwise
import AxiomGP.Foundations.SemidefiniteLDL

/-! Checked joint covariance, including singular and signed-quadrature
moments. A PSD block covariance implies a PSD conditional Schur residual,
without requiring an invertible innovation. -/
namespace AxiomGP.Conditioning
open Linear
variable {n m d a b : Nat}

def jointCovariance (x : JointMoments ℚ n m) : QMat (n+m) (n+m) :=
  Fin.addCases (fun i => Fin.addCases (x.target.covariance i) (x.cross i))
    (fun i => Fin.addCases (transpose x.cross i) (x.observed.covariance i))

def targetSelect : QMat n (n+m) := select (Fin.castAdd m)
def observedSelect : QMat m (n+m) := select (Fin.natAdd n)

theorem selected_cross (p : QMat d d) (i : Vec (Fin d) a) (j : Vec (Fin d) b) :
    Pathwise.cross p (select i) (select j) = fun u v => p (i u) (j v) := by
  funext u v
  simp [Pathwise.cross,mm,select,transpose,ite_mul,mul_ite]

theorem joint_target (x : JointMoments ℚ n m) :
    Pathwise.cross (jointCovariance x) targetSelect targetSelect = x.target.covariance := by
  rw [targetSelect,selected_cross]
  funext i j; simp [jointCovariance]

theorem joint_observed (x : JointMoments ℚ n m) :
    Pathwise.cross (jointCovariance x) observedSelect observedSelect = x.observed.covariance := by
  rw [observedSelect,selected_cross]
  funext i j; simp [jointCovariance]

theorem joint_cross (x : JointMoments ℚ n m) :
    Pathwise.cross (jointCovariance x) targetSelect observedSelect = x.cross := by
  rw [targetSelect,observedSelect,selected_cross]
  funext i j; simp [jointCovariance]

theorem supportedJoint_psd (x : JointMoments ℚ n m) (y : QVec m) (z : SupportedResult n m)
    (hp : IsPSD (jointCovariance x)) (h : conditionSupported x y = some z) :
    IsPSD z.result.posterior.covariance := by
  let o : Pathwise.JointOperator ℚ (n+m) n m := ⟨targetSelect,observedSelect⟩
  have ha : Pathwise.cross (jointCovariance x) o.target o.target = x.target.covariance := joint_target x
  have hb : Pathwise.cross (jointCovariance x) o.observation o.observation = x.observed.covariance := joint_observed x
  have hc : Pathwise.cross (jointCovariance x) o.target o.observation = x.cross := joint_cross x
  have hg := (conditionSupported_sound _ _ _ h).2
  rw [← hb,← hc] at hg
  have hr := Pathwise.residual_covariance (jointCovariance x) o z.result.gain hp.1 hg
  rw [ha,hc] at hr
  rw [(supported_posterior _ _ _ h).2,← hr]
  exact Pathwise.residual_covariance_psd _ _ _ hp

/-- Independently certify the complete joint block before accepting a moment
update. This is intentionally conservative if factorization fails. -/
def checkedJoint (x : JointMoments ℚ n m) (y : QVec m) : Option (SupportedResult n m) := do
  let _ ← ldlPSD (jointCovariance x)
  conditionSupported x y

theorem checkedJoint_sound (x : JointMoments ℚ n m) (y : QVec m) (z : SupportedResult n m)
    (h : checkedJoint x y = some z) : IsPSD (jointCovariance x) ∧
      conditionSupported x y = some z ∧ IsPSD z.result.posterior.covariance := by
  unfold checkedJoint at h
  cases hl : ldlPSD (jointCovariance x) with
  | none => simp [hl] at h
  | some l =>
    simp only [hl] at h
    have hp := ldlPSD_psd _ _ hl
    exact ⟨hp,h,supportedJoint_psd _ _ _ hp h⟩

end AxiomGP.Conditioning
