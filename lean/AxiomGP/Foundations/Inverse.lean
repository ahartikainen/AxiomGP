import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Checked two-sided inverse for covariance/precision representation conversion. -/
namespace AxiomGP.Linear
variable {n : Nat}

def checkInverse (a b : QMat n n) : Option (QMat n n) :=
  if (∀ i j, mm a b i j = eye i j) ∧ (∀ i j, mm b a i j = eye i j) then some b else none

theorem checkInverse_sound (a b z : QMat n n) (h : checkInverse a b = some z) :
    mm a z = eye ∧ mm z a = eye := by
  unfold checkInverse at h
  split at h
  next hv =>
    injection h with hz
    subst z
    exact ⟨funext (fun i => funext (hv.1 i)), funext (fun i => funext (hv.2 i))⟩
  next _ => contradiction

def checkedInverse (a : QMat n n) : Option (QMat n n) := do
  let b ← inverse a
  checkInverse a b

theorem checkedInverse_sound (a z : QMat n n) (h : checkedInverse a = some z) :
    mm a z = eye ∧ mm z a = eye := by
  unfold checkedInverse at h
  cases hr : inverse a with
  | none => simp [hr] at h
  | some b =>
    simp [hr] at h
    exact checkInverse_sound _ _ _ h

theorem two_sided_inverse_symmetric (a b : QMat n n) (ha : IsSymmetric a)
    (hab : mm a b = eye) (_hba : mm b a = eye) : transpose b = b := by
  have ht : mm (transpose b) a = eye := by
    simpa only [transpose_mm, transpose_of_symmetric ha, transpose_eye] using congrArg transpose hab
  calc
    transpose b = mm (transpose b) eye := (mm_eye _).symm
    _ = mm (transpose b) (mm a b) := by rw [hab]
    _ = mm (mm (transpose b) a) b := (mm_assoc _ _ _).symm
    _ = b := by rw [ht, eye_mm]

theorem checkedInverse_psd (a b : QMat n n) (ha : IsPSD a) (h : checkedInverse a = some b) : IsPSD b := by
  obtain ⟨hab,hba⟩ := checkedInverse_sound a b h
  have ht := two_sided_inverse_symmetric a b ha.1 hab hba
  have hp := congruence_psd ha b
  rwa [hba, eye_mm, ht] at hp

end AxiomGP.Linear
