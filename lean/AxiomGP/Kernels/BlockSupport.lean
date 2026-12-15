import AxiomGP.Kernels.Core
import AxiomGP.Kernels.Observation
import AxiomGP.Foundations.Euclidean

/-! Exact finite change of support with nonnegative normalized quadrature.
Uniform entrywise covariance error propagates without amplification to block
averages; continuum quadrature error must be supplied separately. -/
namespace AxiomGP.Kernels.BlockSupport
open Linear BigOperators
variable {n m p : Nat}

def Normalized (w : QVec n) : Prop := (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1
instance (w : QVec n) : Decidable (Normalized w) := by unfold Normalized; infer_instance

def average (w : QVec n) (x : QVec n) : ℚ := dot w x

def cross (a : QVec n) (k : QMat n m) (b : QVec m) : ℚ := dot a (mv k b)

theorem average_constant (w : QVec n) (c : ℚ) (h : Normalized w) : average w (fun _ => c) = c := by
  simp only [average,dot,← Finset.sum_mul,h.2,one_mul]

theorem average_bounds (w x : QVec n) (lo hi : ℚ) (h : Normalized w)
    (hx : ∀ i, lo ≤ x i ∧ x i ≤ hi) : lo ≤ average w x ∧ average w x ≤ hi := by
  rw [← average_constant w lo h, ← average_constant w hi h]
  unfold average dot
  exact ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (h.1 i)),
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (h.1 i))⟩

theorem cross_bounds (a : QVec n) (b : QVec m) (k : QMat n m) (lo hi : ℚ)
    (ha : Normalized a) (hb : Normalized b) (h : ∀ i j, lo ≤ k i j ∧ k i j ≤ hi) :
    lo ≤ cross a k b ∧ cross a k b ≤ hi := by
  apply average_bounds a _ lo hi ha
  intro i
  have he : mv k b i = average b (k i) := dot_comm _ _
  rw [he]
  exact average_bounds b _ lo hi hb (h i)

theorem cross_sub (a : QVec n) (b : QVec m) (k l : QMat n m) :
    cross a (msub k l) b = cross a k b - cross a l b := by
  unfold cross
  have he : mv (msub k l) b = vsub (mv k b) (mv l b) := by
    funext i; exact dot_sub_left (k i) (l i) b
  rw [he,dot_sub_right]

theorem cross_error (a : QVec n) (b : QVec m) (k l : QMat n m) (eps : ℚ)
    (ha : Normalized a) (hb : Normalized b) (h : ∀ i j, |k i j-l i j| ≤ eps) :
    |cross a k b - cross a l b| ≤ eps := by
  rw [← cross_sub,abs_le]
  exact cross_bounds a b (msub k l) (-eps) eps ha hb (fun i j => abs_le.mp (h i j))

def blockGram (w : QMat p n) (k : QMat n n) : QMat p p := mm (mm w k) (transpose w)

theorem blockGram_entry (w : QMat p n) (k : QMat n n) (i j : Fin p) :
    blockGram w k i j = cross (w i) k (w j) := by
  simp only [blockGram,cross,mm_assoc]
  rfl

theorem blockGram_error (w : QMat p n) (k l : QMat n n) (eps : ℚ)
    (hw : ∀ i, Normalized (w i)) (h : ∀ i j, |k i j-l i j| ≤ eps) (i j : Fin p) :
    |blockGram w k i j - blockGram w l i j| ≤ eps := by
  rw [blockGram_entry,blockGram_entry]
  exact cross_error _ _ _ _ _ (hw i) (hw j) h

def checkedBlock (w : QMat p n) (k : QMat n n) : Option (QMat p p) :=
  if ∀ i, Normalized (w i) then some (blockGram w k) else none

theorem checkedBlock_psd (w : QMat p n) (k : QMat n n) (z : QMat p p) (hk : IsPSD k)
    (h : checkedBlock w k = some z) : IsPSD z ∧ ∀ i, Normalized (w i) := by
  unfold checkedBlock at h
  split at h
  next hw => injection h with hz; subst z; exact ⟨congruence_psd hk _,hw⟩
  next _ => contradiction

end AxiomGP.Kernels.BlockSupport
