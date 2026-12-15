import AxiomGP.Approximation.StructuredUpdates
import AxiomGP.Foundations.JointCovariance

/-! Inducing covariance decomposition for possibly singular inducing blocks.
Inducing observations are centered; the block is checked before conditioning.
The low-rank and residual parts are both PSD, with exact FITC marginal variances. -/
namespace AxiomGP.Approximation.SupportedInducing
open Linear BigOperators Conditioning
variable {n m : Nat}

def joint (k : QMat n n) (c : QMat n m) (u : QMat m m) : JointMoments ℚ n m :=
  ⟨⟨vzero,k⟩,⟨vzero,u⟩,c⟩

structure Split (n m : Nat) where
  gain : QMat n m
  low : QMat n n
  residual : QMat n n

def split (k : QMat n n) (c : QMat n m) (u : QMat m m) : Option (Split n m) := do
  let z ← checkedJoint (joint k c u) vzero
  let g := z.result.gain
  pure ⟨g,mm (mm g u) (transpose g),z.result.posterior.covariance⟩

theorem split_sound (k : QMat n n) (c : QMat n m) (u : QMat m m) (z : Split n m)
    (h : split k c u = some z) :
    mm z.gain u = c ∧ z.low = mm (mm z.gain u) (transpose z.gain) ∧
    IsPSD z.low ∧ IsPSD z.residual ∧ madd z.low z.residual = k := by
  unfold split at h
  cases hs : checkedJoint (joint k c u) vzero with
  | none => simp [hs] at h
  | some s =>
    simp only [hs] at h
    injection h with hz; subst z
    obtain ⟨hp,hc,hr⟩ := checkedJoint_sound _ _ _ hs
    have hu : IsPSD u := by
      change IsPSD (joint k c u).observed.covariance
      rw [← joint_observed (joint k c u)]
      exact congruence_psd hp _
    have hg : mm s.result.gain u = c := (conditionSupported_sound _ _ _ hc).2
    have he : s.result.posterior.covariance = msub k (mm s.result.gain (transpose c)) :=
      (supported_posterior _ _ _ hc).2
    refine ⟨hg,rfl,congruence_psd hu _,hr,?_⟩
    have ht : transpose c = mm u (transpose s.result.gain) := by
      rw [← hg,transpose_mm,transpose_of_symmetric hu.1]
    rw [he,ht,← mm_assoc]
    funext i j; simp [madd,msub]

def fitc (z : Split n m) (noise : QVec n) : QMat n n :=
  StructuredUpdates.fitc z.low (fun i => z.residual i i) noise

theorem fitc_psd (k : QMat n n) (c : QMat n m) (u : QMat m m) (z : Split n m)
    (noise : QVec n) (h : split k c u = some z) (hn : ∀ i, 0 ≤ noise i) : IsPSD (fitc z noise) := by
  obtain ⟨_,_,hl,hr,_⟩ := split_sound k c u z h
  apply StructuredUpdates.fitc_psd _ _ _ hl _ hn
  intro i
  have he := hr.2 (fun j => if j = i then 1 else 0)
  simpa [quadratic,dot,mv,ite_mul,mul_ite] using he

theorem fitc_marginal (k : QMat n n) (c : QMat n m) (u : QMat m m) (z : Split n m)
    (noise : QVec n) (h : split k c u = some z) (i : Fin n) : fitc z noise i i = k i i + noise i := by
  have he := congrFun (congrFun (split_sound k c u z h).2.2.2.2 i) i
  change z.low i i + z.residual i i = k i i at he
  rw [fitc,StructuredUpdates.fitc_diagonal,he]

theorem fitc_cross (z : Split n m) (noise : QVec n) (i j : Fin n) (h : i ≠ j) :
    fitc z noise i j = z.low i j := StructuredUpdates.fitc_offDiagonal _ _ _ _ _ h

theorem residual_trace_nonnegative (k : QMat n n) (c : QMat n m) (u : QMat m m) (z : Split n m)
    (h : split k c u = some z) : 0 ≤ StructuredUpdates.trace z.residual := by
  have hr := (split_sound k c u z h).2.2.2.1
  apply Finset.sum_nonneg
  intro i _
  have he := hr.2 (fun j => if j = i then 1 else 0)
  simpa [quadratic,dot,mv,ite_mul,mul_ite] using he

end AxiomGP.Approximation.SupportedInducing
