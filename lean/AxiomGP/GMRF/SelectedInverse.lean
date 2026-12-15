import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.Factorization

/-! Round 018. Dense exact reference for the descending Takahashi recursion
on a unit lower LDL factor. A production selected-sparsity implementation
must prove its dependency closure. The reference computes all upper entries,
mirrors them, and checks both inverse residuals. -/
namespace AxiomGP.GMRF.SelectedInverse
open Linear BigOperators
variable {n : Nat}

def tailTerm (l z : QMat n n) (i j : Fin n) : ℚ :=
  ∑ k : Fin n, if i < k then l k i*z k j else 0

def offDiagonal (l z : QMat n n) (i : Fin n) : QMat n n :=
  fun a b => if a = i ∧ i < b then -tailTerm l z i b
    else if b = i ∧ i < a then -tailTerm l z i a else z a b

def step (f : LDL n) (z : QMat n n) (i : Fin n) : QMat n n :=
  let w := offDiagonal f.lower z i
  fun a b => if a = i ∧ b = i then 1/f.diagonal i - tailTerm f.lower w i i else w a b

def raw (f : LDL n) : QMat n n := (List.finRange n).reverse.foldl (step f) mzero

def inverse (a : QMat n n) : Option (QMat n n) := do
  let f ← ldl a
  checkInverse a (raw f)

theorem offDiagonal_symm (l z : QMat n n) (i : Fin n) (hz : IsSymmetric z) :
    IsSymmetric (offDiagonal l z i) := by
  intro a b
  by_cases ha : a = i
  · subst a
    by_cases hb : i < b
    · simp [offDiagonal, hb, ne_of_gt hb]
    · simp [offDiagonal, hb, hz i b]
  · by_cases hb : b = i
    · subst b
      by_cases hc : i < a
      · simp [offDiagonal, hc, ha]
      · simp [offDiagonal, hc, hz a i]
    · simp [offDiagonal, ha, hb, hz a b]

theorem step_diagonal (f : LDL n) (z : QMat n n) (i : Fin n) :
    step f z i i i = 1/f.diagonal i - tailTerm f.lower (offDiagonal f.lower z i) i i := by
  simp [step]

theorem step_offDiagonal (f : LDL n) (z : QMat n n) (i j : Fin n) (h : i < j) :
    step f z i i j = -tailTerm f.lower z i j := by
  simp [step, offDiagonal, h, ne_of_lt h, ne_of_gt h]

theorem inverse_sound (a z : QMat n n) (h : inverse a = some z) :
    mm a z = eye ∧ mm z a = eye := by
  unfold inverse at h
  cases hf : ldl a with
  | none => simp [hf] at h
  | some f => simp only [hf] at h; exact checkInverse_sound _ _ _ h

/-- A requested marginal is returned only after the recurrence has produced a
verified inverse. Sparse selective execution is not claimed by this routine. -/
def selected (a : QMat n n) (indices : QMat n n → QVec n) : Option (QVec n) := do
  let z ← inverse a
  pure (indices z)

def marginalVariances (a : QMat n n) : Option (QVec n) := selected a (fun z i => z i i)

theorem marginalVariances_sound (a : QMat n n) (v : QVec n)
    (h : marginalVariances a = some v) : ∃ z, mm a z = eye ∧ mm z a = eye ∧ ∀ i, v i = z i i := by
  unfold marginalVariances selected at h
  cases hz : inverse a with
  | none => simp [hz] at h
  | some z =>
    simp only [hz] at h
    injection h with he; subst v
    exact ⟨z, (inverse_sound _ _ hz).1, (inverse_sound _ _ hz).2, fun _ => rfl⟩

end AxiomGP.GMRF.SelectedInverse
