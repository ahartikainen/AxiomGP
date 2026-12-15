import AxiomGP.Geostatistics.RankKriging
import AxiomGP.Kernels.Variogram
import AxiomGP.Foundations.Euclidean

/-! Ordinary intrinsic kriging directly on a conditionally negative definite
semivariogram. No globally proper covariance matrix is required. The assumed
CND property concerns all zero-sum contrasts of the supplied finite matrix. -/
namespace AxiomGP.Geostatistics.Intrinsic
open Linear BigOperators
variable {n : Nat}

def CND (gamma : QMat n n) : Prop := IsSymmetric gamma ∧
  ∀ x : QVec n, (∑ i, x i) = 0 → quadratic gamma x ≤ 0

def error (gamma : QMat n n) (c w : QVec n) : ℚ := 2 * dot w c - quadratic gamma w

def problem (gamma : QMat n n) (c : QVec n) : Constrained.Problem ℚ n 1 :=
  ⟨mscale (-1) gamma,vscale (-1) c,fun _ _ => 1,fun _ => 1⟩

def fit (gamma : QMat n n) (c : QVec n) : Option (Constrained.Solution ℚ n 1) :=
  solveRankKKT (problem gamma c)

theorem objective_eq (gamma : QMat n n) (c w : QVec n) :
    Constrained.objective (problem gamma c) w = error gamma c w := by
  simp [Constrained.objective,problem,error,quadratic_scale,dot_scale_right]; ring

theorem fit_sum (gamma : QMat n n) (c : QVec n) (z : Constrained.Solution ℚ n 1)
    (h : fit gamma c = some z) : (∑ i,z.primal i) = 1 := by
  have hv := (solveRankKKT_valid (problem gamma c) z h).1
  have he := congrFun hv 0
  simpa [Constrained.Feasible,problem,mv,dot] using he

theorem fit_optimal (gamma : QMat n n) (c : QVec n) (z : Constrained.Solution ℚ n 1)
    (w : QVec n) (hg : CND gamma) (h : fit gamma c = some z) (hw : (∑ i,w i) = 1) :
    error gamma c z.primal ≤ error gamma c w := by
  have hv := solveRankKKT_valid (problem gamma c) z h
  have hf : Constrained.Feasible (problem gamma c) w := by
    funext i; simp [problem,mv,dot,hw]
  have hs : IsSymmetric (problem gamma c).quadraticMatrix := by
    intro i j; simp [problem,mscale,hg.1 i j]
  have hd := Constrained.optimum_difference (problem gamma c) z w hs hv hf
  rw [objective_eq,objective_eq] at hd
  change _ = quadratic (mscale (-1) gamma) (vsub w z.primal) at hd
  rw [quadratic_scale] at hd
  have hz : (∑ i, vsub w z.primal i) = 0 := by
    simp [vsub,Finset.sum_sub_distrib,hw,fit_sum gamma c z h]
  have hn := hg.2 _ hz
  linarith

/-- The diagonal of the joint semivariogram is zero at the target. -/
theorem error_nonnegative (gamma : QMat n n) (c w : QVec n) (hw : (∑ i,w i) = 1)
    (h : CND (targetCovariance gamma c 0)) : 0 ≤ error gamma c w := by
  let d : QVec (n+1) := Fin.addCases w (fun _ => -1)
  have hd : (∑ i,d i) = 0 := by simp [d,Fin.sum_univ_add,hw]
  have hn := h.2 d hd
  have he := predictionError_quadratic gamma c 0 w
  change quadratic (targetCovariance gamma c 0) d ≤ 0 at hn
  rw [← he] at hn
  unfold predictionError at hn
  unfold error
  linarith

/-- Valid covariance kernels produce admissible intrinsic semivariograms. -/
theorem covariance_cnd {X : Type} (k : Kernels.Kernel X ℚ) (xs : Vec X n)
    (h : IsPSD (Kernels.gram k xs)) : CND (Kernels.gram (Kernels.semivariogram k) xs) := by
  exact ⟨fun i j => Kernels.semivariogram_symm _ _ _,fun w hz => Kernels.semivariogram_cnd _ _ h w hz⟩

end AxiomGP.Geostatistics.Intrinsic
