import AxiomGP.StateSpace.Linear
import AxiomGP.Foundations.Factorization
import AxiomGP.StateSpace.PointFilter

/-! Student-t scalar latent precision and a rational checked signed-weight
moment update. Positive definite covariance is certified independently;
indefinite or singular candidate covariances are rejected by this reference. -/
namespace AxiomGP.StateSpace.Robust
open Linear BigOperators
variable {n m p : Nat}

def studentPrecision (nu variance residual : ℚ) : Option ℚ :=
  if 0 < nu ∧ 0 < variance then some ((nu+1)/(nu+residual^2/variance)) else none
theorem studentPrecision_positive (nu v e w : ℚ) (h : studentPrecision nu v e = some w) : 0 < w := by
  unfold studentPrecision at h
  split at h
  next hp =>
    injection h with hw; subst w
    exact div_pos (by linarith [hp.1]) (add_pos_of_pos_of_nonneg hp.1 (div_nonneg (sq_nonneg e) hp.2.le))
  next _ => contradiction

def studentNoise (nu v e : ℚ) : Option (QMat 1 1) := do
  let w ← studentPrecision nu v e
  pure (fun _ _ => v/w)
theorem studentNoise_psd (nu v e : ℚ) (r : QMat 1 1) (h : studentNoise nu v e = some r) : IsPSD r := by
  unfold studentNoise at h
  cases hw : studentPrecision nu v e with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    injection h with hr; subst r
    have hv : 0 < v := by
      unfold studentPrecision at hw
      split at hw
      next hp => exact hp.2
      next _ => contradiction
    have he : (fun (_ _ : Fin 1) => v/w) = diag (fun (_ : Fin 1) => v/w) := by
      funext i j; simp [diag,Subsingleton.elim i j]
    rw [he]
    exact diag_psd _ (fun _ => div_nonneg hv.le (studentPrecision_positive _ _ _ _ hw).le)

/-- One local robust measurement update; no IRLS convergence claim. -/
def studentUpdate (x : Moments ℚ n) (h : QMat 1 n) (offset y : QVec 1) (nu v : ℚ) : Option (Moments ℚ n) := do
  let r ← studentNoise nu v (y 0 - (mv h x.mean 0 + offset 0))
  let z ← Conditioning.condition x ⟨ h,offset,r ⟩ y
  pure z.posterior

theorem studentUpdate_psd (x : Moments ℚ n) (h : QMat 1 n) (offset y : QVec 1) (nu v : ℚ)
    (z : Moments ℚ n) (hp : IsPSD x.covariance) (hz : studentUpdate x h offset y nu v = some z) : IsPSD z.covariance := by
  unfold studentUpdate at hz
  cases hr : studentNoise nu v (y 0 - (mv h x.mean 0 + offset 0)) with
  | none => simp [hr] at hz
  | some r =>
    simp only [hr] at hz
    change (do
      let c ← Conditioning.condition x ⟨h,offset,r⟩ y
      pure c.posterior) = some z at hz
    cases hc : Conditioning.condition x ⟨h,offset,r⟩ y with
    | none => simp [hc] at hz
    | some c =>
      simp only [hc] at hz
      injection hz with he; subst z
      exact Conditioning.condition_psd _ _ _ _ hp (studentNoise_psd _ _ _ _ hr) hc

def signedMoments (a : Nonlinear.WeightedPoints n p) : Option (Moments ℚ n) := do
  if (∑ i, a.meanWeights i) ≠ 1 then none else
    let z := Nonlinear.moments a
    let _ ← ldl z.covariance
    pure z
theorem signedMoments_psd (a : Nonlinear.WeightedPoints n p) (z : Moments ℚ n)
    (h : signedMoments a = some z) : IsPSD z.covariance ∧ z = Nonlinear.moments a := by
  unfold signedMoments at h
  split at h
  next _ => contradiction
  next _ =>
    cases hl : ldl (Nonlinear.moments a).covariance with
    | none => simp [hl] at h
    | some l =>
      simp only [hl] at h
      injection h with hz; subst z
      exact ⟨ldl_psd _ _ hl,rfl⟩
end AxiomGP.StateSpace.Robust
