import AxiomGP.Foundations.Factorization
import AxiomGP.Foundations.WeightedFactors

/-! Checked rational LDL with zero pivots. A zero pivot is admissible only
when its entire uneliminated residual column is zero. Reconstruction is
verified independently; no completeness or native stability claim. -/
namespace AxiomGP.Linear
open BigOperators
variable {n : Nat}

def LDL.ValidPSD (f : LDL n) (a : QMat n n) : Prop :=
  (∀ i j, f.reconstruct i j = a i j) ∧
  (∀ i, f.lower i i = 1 ∧ 0 ≤ f.diagonal i) ∧
  (∀ i j, i.val < j.val → f.lower i j = 0)

instance (f : LDL n) (a : QMat n n) : Decidable (f.ValidPSD a) := by
  unfold LDL.ValidPSD; infer_instance

def checkPSDLDL (a : QMat n n) (f : LDL n) : Option (LDL n) :=
  if f.ValidPSD a then some f else none

theorem checkPSDLDL_sound (a : QMat n n) (f z : LDL n) (h : checkPSDLDL a f = some z) : z.ValidPSD a := by
  unfold checkPSDLDL at h
  split at h
  next hv => injection h with hz; subst z; exact hv
  next _ => contradiction

def ldlPSDStep (a : QMat n n) (f : LDL n) (k : Fin n) : Option (LDL n) :=
  let residual (i : Fin n) := a i k - ∑ j : Fin n,
    if j.val < k.val then f.lower i j * f.lower k j * f.diagonal j else 0
  let d := residual k
  if d < 0 then none else
    if d = 0 then
      if ∀ i, k.val < i.val → residual i = 0 then
        some ⟨fun i j => if j = k ∧ k.val < i.val then 0 else f.lower i j,
          fun i => if i = k then 0 else f.diagonal i⟩
      else none
    else some ⟨fun i j => if j = k ∧ k.val < i.val then residual i/d else f.lower i j,
      fun i => if i = k then d else f.diagonal i⟩

def ldlPSDRaw (a : QMat n n) : Option (LDL n) :=
  (List.finRange n).foldlM (ldlPSDStep a) ⟨ eye,vzero ⟩

def ldlPSD (a : QMat n n) : Option (LDL n) := do
  let f ← ldlPSDRaw a
  checkPSDLDL a f

theorem ldlPSD_sound (a : QMat n n) (f : LDL n) (h : ldlPSD a = some f) : f.ValidPSD a := by
  unfold ldlPSD at h
  cases hr : ldlPSDRaw a with
  | none => simp [hr] at h
  | some z => simp only [hr] at h; exact checkPSDLDL_sound a z f h

theorem ldlPSD_psd (a : QMat n n) (f : LDL n) (h : ldlPSD a = some f) : IsPSD a := by
  have hv := ldlPSD_sound a f h
  have he : f.reconstruct = a := by funext i j; exact hv.1 i j
  rw [← he]
  exact congruence_psd (diag_psd f.diagonal (fun i => (hv.2.1 i).2)) f.lower

theorem positiveLDL_validPSD (a : QMat n n) (f : LDL n) (h : f.Valid a) : f.ValidPSD a :=
  ⟨h.1,fun i => ⟨(h.2.1 i).1,(h.2.1 i).2.le⟩,h.2.2⟩

def covarianceFactor (x : Moments ℚ n) : Option (FiniteGaussian.Factor ℚ n n) := do
  let f ← ldlPSD x.covariance
  pure ⟨x.mean,f.lower,f.diagonal⟩

theorem covarianceFactor_sound (x : Moments ℚ n) (f : FiniteGaussian.Factor ℚ n n)
    (h : covarianceFactor x = some f) : f.moments = x ∧ (∀ i, 0 ≤ f.variance i) := by
  unfold covarianceFactor at h
  cases hl : ldlPSD x.covariance with
  | none => simp [hl] at h
  | some l =>
    simp only [hl] at h
    injection h with hf; subst f
    have hv := ldlPSD_sound _ _ hl
    have he : l.reconstruct = x.covariance := by funext i j; exact hv.1 i j
    constructor
    · change (⟨x.mean,l.reconstruct⟩ : Moments ℚ n) = x
      rw [he]
    · exact fun i => (hv.2.1 i).2

end AxiomGP.Linear
