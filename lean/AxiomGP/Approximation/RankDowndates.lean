import AxiomGP.Approximation.StructuredUpdates
import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.ProbabilisticNumerics.Collocation

/-! Checked Woodbury downdates and finite pivoted covariance deflation.
The downdated matrix must pass independent inverse checks; covariance
applications additionally require a PSD premise on the modified matrix. -/
namespace AxiomGP.Approximation.RankDowndates
open Linear
variable {n r : Nat}

def downdate (a ainv : QMat n n) (u : QMat n r) : Option (QMat n n) := do
  let p ← checkInverse a ainv
  let z := mm p u
  let small := msub eye (mm (transpose u) z)
  let g ← Conditioning.gain small z
  checkInverse (msub a (mm u (transpose u))) (madd p (mm (mm g (transpose u)) p))

theorem downdate_inverse (a ainv : QMat n n) (u : QMat n r) (b : QMat n n)
    (h : downdate a ainv u = some b) : mm (msub a (mm u (transpose u))) b = eye ∧
      mm b (msub a (mm u (transpose u))) = eye := by
  unfold downdate at h
  cases hp : checkInverse a ainv with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    change (do
      let g ← Conditioning.gain (msub eye (mm (transpose u) (mm p u))) (mm p u)
      checkInverse (msub a (mm u (transpose u))) (madd p (mm (mm g (transpose u)) p))) = some b at h
    cases hg : Conditioning.gain (msub eye (mm (transpose u) (mm p u))) (mm p u) with
    | none => simp [hg] at h
    | some g => simp only [hg] at h; exact checkInverse_sound _ _ _ h

/-- One step of pivoted covariance deflation, using a supplied coordinate.
Positive pivot and exact observation residual are checked by conditioning. -/
def pivotStep (p : QMat n n) (i : Fin n) : Option (QMat n n) := do
  if p i i <= 0 then none else
    let z ← Conditioning.condition (⟨vzero,p⟩ : Moments ℚ n)
      (⟨select (fun (_ : Fin 1) => i),vzero,mzero⟩ : LinearObservation ℚ n 1) vzero
    pure z.posterior.covariance

theorem pivotStep_psd (p z : QMat n n) (i : Fin n) (hp : IsPSD p) (h : pivotStep p i = some z) : IsPSD z := by
  unfold pivotStep at h
  split at h
  next _ => contradiction
  next _ =>
    cases hc : Conditioning.condition (⟨vzero,p⟩ : Moments ℚ n)
      (⟨select (fun (_ : Fin 1) => i),vzero,mzero⟩ : LinearObservation ℚ n 1) vzero with
    | none => simp [hc] at h
    | some v =>
      simp only [hc] at h
      injection h with hz; subst z
      exact Conditioning.condition_psd _ _ _ _ hp psd_zero hc

def deflate (p : QMat n n) : List (Fin n) → Option (QMat n n)
  | [] => some p
  | i::is => do
    let z ← pivotStep p i
    deflate z is

theorem deflate_psd (p z : QMat n n) (is : List (Fin n)) (hp : IsPSD p) (h : deflate p is = some z) : IsPSD z := by
  induction is generalizing p with
  | nil => simp [deflate] at h; subst z; exact hp
  | cons i is ih =>
    simp only [deflate] at h
    cases hs : pivotStep p i with
    | none => simp [hs] at h
    | some v => simp only [hs] at h; exact ih v (pivotStep_psd _ _ _ hp hs) h
end AxiomGP.Approximation.RankDowndates
