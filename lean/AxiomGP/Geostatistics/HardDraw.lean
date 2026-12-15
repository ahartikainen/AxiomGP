import AxiomGP.ProbabilisticNumerics.Collocation
import AxiomGP.Foundations.Pathwise
import AxiomGP.Foundations.SupportedUpdate
import AxiomGP.Foundations.Euclidean

/-! Supported Matheron draws for exact finite linear observations. The source
sample is accepted only if it lies in the affine support of the prior; the
conditional target must also be supported. This does not generate randomness. -/
namespace AxiomGP.Geostatistics.HardDraw
open Linear Conditioning
variable {n m k : Nat}

def operator (a : QMat m n) : Pathwise.JointOperator ℚ n n m := ⟨eye,a⟩

def sample (x : Moments ℚ n) (a : QMat m n) (y : QVec m) (priorDraw : QVec n) : Option (QVec n) := do
  let _ ← solveConsistentVec x.covariance (vsub priorDraw x.mean)
  let post ← ProbabilisticNumerics.Collocation.solve x a y
  pure (Pathwise.draw (operator a) post.result.gain priorDraw y)

theorem sample_residual (x : Moments ℚ n) (a : QMat m n) (y : QVec m) (priorDraw z : QVec n)
    (hp : IsSymmetric x.covariance) (h : sample x a y priorDraw = some z) :
    ∃ (post : SupportedResult n m) (w : QVec n),
      ProbabilisticNumerics.Collocation.solve x a y = some post ∧
      mv x.covariance w = vsub priorDraw x.mean ∧
      z = vadd post.result.posterior.mean (mv post.result.posterior.covariance w) := by
  unfold sample at h
  cases hw : solveConsistentVec x.covariance (vsub priorDraw x.mean) with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hs : ProbabilisticNumerics.Collocation.solve x a y with
    | none => simp [hs] at h
    | some post =>
      simp only [hs] at h
      injection h with hz; subst z
      have hw' := solveConsistentVec_residual _ _ _ hw
      have hj : linearSupported x (ProbabilisticNumerics.Collocation.exactObservation a) y = some post := hs
      obtain ⟨hm,hc⟩ := supported_posterior _ _ _ hj
      change post.result.posterior.mean = vadd x.mean (mv post.result.gain (vsub y (vadd (mv a x.mean) vzero))) at hm
      rw [Linear.vadd_zero] at hm
      change post.result.posterior.covariance = msub x.covariance (mm post.result.gain (transpose (mm x.covariance (transpose a)))) at hc
      rw [transpose_mm,transpose_transpose,transpose_of_symmetric hp] at hc
      let g := post.result.gain
      have he : mm (Pathwise.residual (operator a) g) x.covariance = post.result.posterior.covariance := by
        rw [hc]
        simp [Pathwise.residual,operator,mm_sub_left,eye_mm,mm_assoc,g]
      have hz : priorDraw = vadd x.mean (mv x.covariance w) := by rw [hw',add_difference]
      refine ⟨post,w,rfl,hw',?_⟩
      rw [Pathwise.draw_affine,hz,mv_add,← mv_mm,he,hm]
      have hx : mv (Pathwise.residual (operator a) g) x.mean = vsub x.mean (mv g (mv a x.mean)) := by
        rw [← mv_mm]
        change mv (msub eye (mm g a)) x.mean = vsub x.mean (mv (mm g a) x.mean)
        funext i
        simp [mv,dot,msub,eye,diag,sub_mul,Finset.sum_sub_distrib,vsub,ite_mul]
      rw [hx,mv_sub]
      funext i; simp [vadd,vsub,g]; ring

theorem sample_satisfies (x : Moments ℚ n) (a : QMat m n) (y : QVec m) (priorDraw z : QVec n)
    (hp : IsPSD x.covariance) (h : sample x a y priorDraw = some z) : mv a z = y := by
  obtain ⟨post,w,hs,_,hz⟩ := sample_residual x a y priorDraw z hp.1 h
  obtain ⟨hm,hc⟩ := ProbabilisticNumerics.Collocation.solve_constraints _ _ _ _ hs hp
  rw [hz,mv_add,← mv_mm,hm,hc]
  funext i; simp [vadd,mv,dot,mzero]

theorem sample_retains (x : Moments ℚ n) (a : QMat m n) (y : QVec m) (priorDraw z : QVec n)
    (b : QMat k n) (hp : IsPSD x.covariance) (hb : mm b x.covariance = mzero)
    (h : sample x a y priorDraw = some z) : mv b z = mv b x.mean := by
  obtain ⟨post,w,hs,_,hz⟩ := sample_residual x a y priorDraw z hp.1 h
  obtain ⟨hm,hc⟩ := linearSupported_preserves x (ProbabilisticNumerics.Collocation.exactObservation a) y post b hp psd_zero hb hs
  rw [hz,mv_add,← mv_mm,hm,hc]
  funext i; simp [vadd,mv,dot,mzero]

theorem sample_in_posterior_support (x : Moments ℚ n) (a : QMat m n) (y : QVec m) (priorDraw z : QVec n)
    (hp : IsSymmetric x.covariance) (h : sample x a y priorDraw = some z) :
    ∃ post : SupportedResult n m, ProbabilisticNumerics.Collocation.solve x a y = some post ∧
      ∃ w, mv post.result.posterior.covariance w = vsub z post.result.posterior.mean := by
  obtain ⟨post,w,hs,_,hz⟩ := sample_residual x a y priorDraw z hp h
  refine ⟨post,hs,w,?_⟩
  rw [hz]; funext i; simp [vsub,vadd]

end AxiomGP.Geostatistics.HardDraw
