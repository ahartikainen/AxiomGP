import AxiomGP.Approximation.VariationalCanonical
import AxiomGP.Foundations.Determinant
import AxiomGP.Foundations.WeightedFactors
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Full finite Gaussian variational mean/covariance objective gap. The
covariance trace--logdet inequality is proved from positive LDL pivots,
without an eigenvalue approximation. The probabilistic ELBO integration
identity and native transcendental evaluation remain separate obligations. -/
namespace AxiomGP.Approximation.VariationalGap
open Linear BigOperators
variable {n : Nat}

def trace (a : QMat n n) : ℚ := ∑ i, a i i

theorem trace_cycle (a : QMat n n) (b : QMat n n) : trace (mm a b) = trace (mm b a) := by
  unfold trace mm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _; apply Finset.sum_congr rfl; intro j _; ring

def relative (f : LDL n) (s : QMat n n) : QMat n n := mm (mm (transpose f.lower) s) f.lower

theorem trace_relative (p s : QMat n n) (f : LDL n) (hf : f.Valid p) :
    trace (mm p s) = ∑ i, f.diagonal i * relative f s i i := by
  have hp : f.reconstruct = p := funext (fun i => funext (hf.1 i))
  have he : mm p s = mm f.lower (mm (diag f.diagonal) (mm (transpose f.lower) s)) := by
    rw [← hp]; simp only [LDL.reconstruct,mm_assoc]
  rw [he,trace_cycle f.lower]
  rw [mm_assoc]
  change trace (mm (diag f.diagonal) (relative f s)) = _
  unfold trace
  apply Finset.sum_congr rfl
  intro i _
  simp [mm,diag,ite_mul]

theorem pivot_le_diagonal (a : QMat n n) (f : LDL n) (hf : f.Valid a) (i : Fin n) :
    f.diagonal i ≤ a i i := by
  have hr := hf.1 i i
  change FiniteGaussian.factorCov f.lower f.diagonal i i = a i i at hr
  rw [FiniteGaussian.factorCov_entry] at hr
  rw [← hr]
  have he : f.lower i i * f.diagonal i * f.lower i i = f.diagonal i := by simp [(hf.2.1 i).1]
  rw [← he]
  apply Finset.single_le_sum (f := fun k => f.lower i k*f.diagonal k*f.lower i k) _ (Finset.mem_univ i)
  intro j _
  have hnon := (hf.2.1 j).2.le
  have he' : f.lower i j*f.diagonal j*f.lower i j = f.diagonal j*(f.lower i j)^2 := by ring
  rw [he']; exact mul_nonneg hnon (sq_nonneg _)

theorem relative_det (p s : QMat n n) (f : LDL n) (hf : f.Valid p) :
    (Matrix.of (relative f s)).det = (Matrix.of s).det := by
  have hl : (Matrix.of f.lower).IsLowerTriangular := fun i j hij => hf.2.2 i j hij
  have hd : (Matrix.of f.lower).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hl]
    simp [fun i => (hf.2.1 i).1]
  change ((Matrix.of f.lower).transpose * Matrix.of s * Matrix.of f.lower).det = _
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hd,one_mul,mul_one]

theorem product_pivots (p s : QMat n n) (f g : LDL n) (hf : f.Valid p) (hg : g.Valid (relative f s)) :
    ∏ i, f.diagonal i * g.diagonal i = (Matrix.of p).det * (Matrix.of s).det := by
  rw [Finset.prod_mul_distrib,← ldl_det p f hf,← ldl_det (relative f s) g hg,relative_det p s f hf]

theorem trace_pivot_bound (p s : QMat n n) (f g : LDL n) (hf : f.Valid p) (hg : g.Valid (relative f s)) :
    (∑ i, f.diagonal i * g.diagonal i) ≤ trace (mm p s) := by
  rw [trace_relative p s f hf]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pivot_le_diagonal _ _ hg i) (hf.2.1 i).2.le

noncomputable def covarianceGap (p s : QMat n n) : ℝ :=
  (trace (mm p s) : ℝ) - (n : ℝ) - Real.log (((Matrix.of p).det * (Matrix.of s).det : ℚ) : ℝ)

theorem covarianceGap_nonnegative (p s : QMat n n) (f g : LDL n) (hf : f.Valid p) (hg : g.Valid (relative f s)) :
    0 ≤ covarianceGap p s := by
  let d : Fin n → ℝ := fun i => (f.diagonal i : ℝ)*(g.diagonal i : ℝ)
  have hd : ∀ i, 0 < d i := by intro i; exact mul_pos (by exact_mod_cast (hf.2.1 i).2) (by exact_mod_cast (hg.2.1 i).2)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (hd i))
  rw [← Real.log_prod (fun i _ => ne_of_gt (hd i)),Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have hp : ∏ i, d i = (((Matrix.of p).det * (Matrix.of s).det : ℚ) : ℝ) := by
    rw [← product_pivots p s f g hf hg]
    simp [d]
  rw [hp] at hs
  have hb : (∑ i, d i) ≤ (trace (mm p s) : ℝ) := by
    dsimp [d]
    exact_mod_cast trace_pivot_bound p s f g hf hg
  unfold covarianceGap
  linarith

theorem covarianceGap_inverse (p s : QMat n n) (h : mm p s = eye) : covarianceGap p s = 0 := by
  have hm : Matrix.of p * Matrix.of s = (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j; exact congrFun (congrFun h i) j
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_one] at hd
  unfold covarianceGap
  rw [h,hd]
  simp [trace,eye,diag]

noncomputable def objective (q : QMat n n) (stats : VariationalCanonical.Stats n) (m : Moments ℚ n) : ℝ :=
  (VariationalCanonical.meanObjective q stats m.mean : ℝ) + covarianceGap (madd q stats.precision) m.covariance

theorem posterior_objective_optimal (q : QMat n n) (stats : VariationalCanonical.Stats n) (z y : Moments ℚ n)
    (hq : IsPSD q) (hs : IsPSD stats.precision) (hz : VariationalCanonical.posterior q stats = some z)
    (f g : LDL n) (hf : f.Valid (madd q stats.precision)) (hg : g.Valid (relative f y.covariance)) :
    objective q stats z ≤ objective q stats y := by
  have hm := VariationalCanonical.posterior_mean_optimal q stats z y.mean hq hs hz
  have hn := covarianceGap_nonnegative _ _ f g hf hg
  have he := covarianceGap_inverse _ _ (VariationalCanonical.posterior_normal _ _ _ hz).1
  unfold objective
  rw [he,add_zero]
  exact (by exact_mod_cast hm : (VariationalCanonical.meanObjective q stats z.mean : ℝ) ≤ (VariationalCanonical.meanObjective q stats y.mean : ℝ)).trans (le_add_of_nonneg_right hn)

end AxiomGP.Approximation.VariationalGap
