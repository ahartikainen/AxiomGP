import AxiomGP.StateSpace.SignedUnscented
import AxiomGP.StateSpace.Linear

/-! Canonical scaled unscented rule for an exact rational square-root
certificate, and a complete predict/measure reference using that rule.
The covariance-factor and root checks explicitly reject unrepresentable or
invalid inputs. Signed central covariance weights are not clipped. -/
namespace AxiomGP.StateSpace.Nonlinear
open Linear BigOperators FiniteGaussian
variable {n m r : Nat}

def unitFactor (f : Factor ℚ n r) (roots : QVec r) : Factor ℚ n r :=
  ⟨f.mean,fun i j => f.loading i j * roots j,fun _ => 1⟩

theorem unitFactor_moments (f : Factor ℚ n r) (roots : QVec r) (h : ∀ j, roots j^2 = f.variance j) :
    (unitFactor f roots).moments = f.moments := by
  have he : factorCov (unitFactor f roots).loading (unitFactor f roots).variance = factorCov f.loading f.variance := by
    funext i j
    rw [factorCov_entry,factorCov_entry]
    apply Finset.sum_congr rfl
    intro k _
    simp only [unitFactor]
    rw [← h k]
    ring
  change (⟨f.mean,factorCov (unitFactor f roots).loading (unitFactor f roots).variance⟩ : Moments ℚ n) =
    ⟨f.mean,factorCov f.loading f.variance⟩
  rw [he]

structure Scaling where
  alpha : ℚ
  beta : ℚ
  kappa : ℚ
  radius : ℚ
  deriving Repr

def canonicalRule (f : Factor ℚ n r) (roots : QVec r) (p : Scaling) : Option (WeightedPoints n (r+r+1)) :=
  if 0 < p.alpha ∧ 0 < r ∧ 0 < p.radius ∧
    p.radius^2 = p.alpha^2*((r:ℚ)+p.kappa) ∧ (∀ j, 0 ≤ roots j ∧ roots j^2 = f.variance j) then
    checkedSignedSigma (unitFactor f roots) p.radius (1-p.alpha^2+p.beta)
  else none

theorem canonicalRule_sound (f : Factor ℚ n r) (roots : QVec r) (p : Scaling) (z : WeightedPoints n (r+r+1))
    (h : canonicalRule f roots p = some z) :
    (∑ j, z.meanWeights j) = 1 ∧ mean z = f.mean ∧ covariance z = f.moments.covariance ∧
      IsPSD (covariance z) := by
  unfold canonicalRule at h
  split at h
  next hp =>
    obtain ⟨hw,hm,hc,hpsd⟩ := checkedSignedSigma_sound _ _ _ _ h
    rw [unitFactor_moments f roots (fun j => (hp.2.2.2.2 j).2)] at hc
    exact ⟨hw,hm,hc,hpsd⟩
  next _ => contradiction

theorem canonicalRule_weights (f : Factor ℚ n r) (roots : QVec r) (p : Scaling) (z : WeightedPoints n (r+r+1))
    (h : canonicalRule f roots p = some z) :
    z.meanWeights 0 = 1-(r:ℚ)/p.radius^2 ∧ z.covarianceWeights 0 = z.meanWeights 0+1-p.alpha^2+p.beta ∧
    (∀ j : Fin r, z.meanWeights (Fin.succ (Fin.castAdd r j)) = 1/(2*p.radius^2)) := by
  unfold canonicalRule at h
  split at h
  next hp =>
    unfold checkedSignedSigma at h
    split at h
    next _ =>
      injection h with hz; subst z
      have hr : p.radius ≠ 0 := ne_of_gt hp.2.2.1
      refine ⟨?_,?_,?_⟩
      · simp only [signedSigma,symmetricSigma,sigmaWeights,Fin.cases_zero,centerWeight,pairWeight,unitFactor,
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp [hr]
      · simp only [signedSigma,symmetricSigma,ite_true]
        ring
      · intro j
        simp [signedSigma,symmetricSigma,sigmaWeights,pairWeight,unitFactor]
    next _ => contradiction
  next _ => contradiction

/-- Supply square-root certificates for the exact prior and predicted LDL
weights; both may contain zeros. The observation rule is regenerated from
the predicted moments, so process noise participates in the measurement. -/
def canonicalStep (prior : Moments ℚ n) (f : QVec n → QVec n) (h : QVec n → QVec m)
    (q : QMat n n) (r : QMat m m) (y : QVec m) (priorRoots predictedRoots : QVec n)
    (p : Scaling) : Option (StateSpace.Filtered n) := do
  let a ← covarianceFactor prior
  let points ← canonicalRule a priorRoots p
  let predicted ← signedPredict points f q
  let b ← covarianceFactor predicted
  let obs ← canonicalRule b predictedRoots p
  let z ← signedUpdate obs h r y
  pure ⟨predicted,z.result.posterior⟩

theorem canonicalStep_sound (prior : Moments ℚ n) (f : QVec n → QVec n) (g : QVec n → QVec m)
    (q : QMat n n) (r : QMat m m) (y : QVec m) (priorRoots predictedRoots : QVec n) (p : Scaling)
    (z : StateSpace.Filtered n) (h : canonicalStep prior f g q r y priorRoots predictedRoots p = some z) :
    IsPSD prior.covariance ∧ IsPSD q ∧ IsPSD r ∧ IsPSD z.predicted.covariance ∧ IsPSD z.filtered.covariance := by
  unfold canonicalStep at h
  cases ha : covarianceFactor prior with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h
    change (do
      let points ← canonicalRule a priorRoots p
      let predicted ← signedPredict points f q
      let b ← covarianceFactor predicted
      let obs ← canonicalRule b predictedRoots p
      let z ← signedUpdate obs g r y
      pure (⟨predicted,z.result.posterior⟩ : StateSpace.Filtered n)) = some z at h
    cases hp : canonicalRule a priorRoots p with
    | none => simp [hp] at h
    | some points =>
      simp only [hp] at h
      change (do
        let predicted ← signedPredict points f q
        let b ← covarianceFactor predicted
        let obs ← canonicalRule b predictedRoots p
        let z ← signedUpdate obs g r y
        pure (⟨predicted,z.result.posterior⟩ : StateSpace.Filtered n)) = some z at h
      cases hpred : signedPredict points f q with
      | none => simp [hpred] at h
      | some pred =>
        simp only [hpred] at h
        change (do
          let b ← covarianceFactor pred
          let obs ← canonicalRule b predictedRoots p
          let z ← signedUpdate obs g r y
          pure (⟨pred,z.result.posterior⟩ : StateSpace.Filtered n)) = some z at h
        cases hb : covarianceFactor pred with
        | none => simp [hb] at h
        | some b =>
          simp only [hb] at h
          change (do
            let obs ← canonicalRule b predictedRoots p
            let z ← signedUpdate obs g r y
            pure (⟨pred,z.result.posterior⟩ : StateSpace.Filtered n)) = some z at h
          cases ho : canonicalRule b predictedRoots p with
          | none => simp [ho] at h
          | some obs =>
            simp only [ho] at h
            change (signedUpdate obs g r y >>= fun u => some (⟨pred,u.result.posterior⟩ : StateSpace.Filtered n)) = some z at h
            cases hs : signedUpdate obs g r y with
            | none => simp [hs] at h
            | some u =>
              simp only [hs] at h
              injection h with hz; subst z
              obtain ⟨hprior,hv⟩ := covarianceFactor_sound _ _ ha
              have hpriorPSD := factor_psd a hv
              rw [hprior] at hpriorPSD
              obtain ⟨_,hq,hpPSD ⟩ := signedPredict_sound _ _ _ _ hpred
              obtain ⟨hr,_,_,hfPSD ⟩ := signedUpdate_sound _ _ _ _ _ hs
              exact ⟨hpriorPSD,hq,hr,hpPSD,hfPSD ⟩

end AxiomGP.StateSpace.Nonlinear
