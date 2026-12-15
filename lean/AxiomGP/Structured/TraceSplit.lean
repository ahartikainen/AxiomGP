import AxiomGP.Foundations.Pseudoinverse
import AxiomGP.Structured.Probing

/-! Hutch++ range/complement trace decomposition using an exact rational
orthogonal projector, including rank-deficient sketch bases. The executable
reference uses supplied probes; random-probe variance bounds remain open. -/
namespace AxiomGP.Structured.TraceSplit
open Linear BigOperators
variable {n k r : Nat}

def trace (a : QMat n n) : ℚ := ∑ i, a i i

theorem trace_cycle (a : QMat n n) (b : QMat n n) : trace (mm a b) = trace (mm b a) := by
  unfold trace mm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem trace_add (a b : QMat n n) : trace (madd a b) = trace a + trace b := by
  simp [trace,madd,Finset.sum_add_distrib]

def projector (u : QMat n k) : Option (QMat n n) := do
  let g ← Pseudoinverse.compute u
  pure (mm u g)

theorem projector_valid (u : QMat n k) (p : QMat n n) (h : projector u = some p) :
    mm p p = p ∧ transpose p = p ∧ mm p u = u := by
  unfold projector at h
  cases hg : Pseudoinverse.compute u with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h; injection h with hp; subst p
    have hv := Pseudoinverse.compute_sound _ _ hg
    exact ⟨(Pseudoinverse.projection_idempotent _ _ hv).1,hv.2.2.1,hv.1⟩

def complement (p : QMat n n) : QMat n n := msub eye p

theorem complement_valid (p : QMat n n) (hp : mm p p = p) (ht : transpose p = p) :
    mm (complement p) (complement p) = complement p ∧ transpose (complement p) = complement p ∧
      mm p (complement p) = mzero ∧ madd p (complement p) = eye := by
  unfold complement
  constructor
  · rw [mm_sub_left,mm_sub_right,mm_sub_right,eye_mm,mm_eye,eye_mm,hp,msub_self]
    funext i j; simp [msub,mzero]
  constructor
  · rw [transpose_sub,transpose_eye,ht]
  constructor
  · rw [mm_sub_right,mm_eye,hp,msub_self]
  · funext i j; simp [madd,msub]

theorem trace_projected (a p : QMat n n) (h : mm p p = p) : trace (mm (mm p a) p) = trace (mm a p) := by
  rw [mm_assoc,trace_cycle p,mm_assoc, h]

theorem trace_decomposition (a p : QMat n n) (hp : mm p p = p) (ht : transpose p = p) :
    trace a = trace (mm (mm p a) p) + trace (mm (mm (complement p) a) (complement p)) := by
  obtain ⟨hq,_,_,hs⟩ := complement_valid p hp ht
  rw [trace_projected a p hp,trace_projected a (complement p) hq,← trace_add,← mm_add_right,hs,mm_eye]

theorem projected_psd (a p : QMat n n) (ha : IsPSD a) (hp : transpose p = p) :
    IsPSD (mm (mm p a) p) := by
  have h := congruence_psd ha p
  rwa [hp] at h

def estimate (a : QMat n n) (u : QMat n k) (v : QMat r n) (w : QVec r) : Option ℚ := do
  let p ← projector u
  let q := complement p
  pure (trace (mm (mm p a) p) + Probing.estimate (mm (mm q a) q) v w)

theorem estimate_exact (a : QMat n n) (u : QMat n k) (v : QMat r n) (w : QVec r) (z : ℚ)
    (hp : Probing.probeMoment v w = eye) (h : estimate a u v w = some z) : z = trace a := by
  unfold estimate at h
  cases hq : projector u with
  | none => simp [hq] at h
  | some p =>
    simp only [hq] at h
    injection h with hz; subst z
    have hv := projector_valid _ _ hq
    rw [Probing.estimate_exact _ _ _ hp]
    exact (trace_decomposition a p hv.1 hv.2.1).symm

theorem estimate_nonnegative (a : QMat n n) (u : QMat n k) (v : QMat r n) (w : QVec r) (z : ℚ)
    (ha : IsPSD a) (hw : ∀ i, 0 ≤ w i) (h : estimate a u v w = some z) : 0 ≤ z := by
  unfold estimate at h
  cases hq : projector u with
  | none => simp [hq] at h
  | some p =>
    simp only [hq] at h
    injection h with hz; subst z
    have hv := projector_valid _ _ hq
    have hs := projected_psd a p ha hv.2.1
    have ht := projected_psd a (complement p) ha (complement_valid p hv.1 hv.2.1).2.1
    apply add_nonneg
    · unfold trace
      apply Finset.sum_nonneg
      intro i _
      have he := hs.2 (fun j => if j=i then 1 else 0)
      simpa [quadratic,mv,dot,ite_mul,mul_ite] using he
    · unfold Probing.estimate
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (ht.2 (v i)))

end AxiomGP.Structured.TraceSplit
