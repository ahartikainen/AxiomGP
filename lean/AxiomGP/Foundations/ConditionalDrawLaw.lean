import AxiomGP.Foundations.AffineLaw
import AxiomGP.Foundations.Pathwise
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Law of the Matheron update and independence of the Gaussian residual from
observations. These lemmas are ingredients of disintegration; they do not
assert a chosen conditional probability kernel on null observations. -/
namespace AxiomGP.Pathwise
open Linear MeasureTheory ProbabilityTheory

noncomputable def drawSpec {d n m : Nat} (s : GaussianSpec d) (o : JointOperator ℝ d n m)
    (g : Mat ℝ n m) (y : Vec ℝ m) : GaussianSpec n :=
  GaussianLaw.affineSpec s (residual o g) (mv g y)

theorem drawSpec_covariance {d n m : Nat} (s : GaussianSpec d) (o : JointOperator ℝ d n m)
    (g : Mat ℝ n m) (y : Vec ℝ m)
    (hg : mm g (cross s.moments.covariance o.observation o.observation) =
      cross s.moments.covariance o.target o.observation) :
    (drawSpec s o g y).moments.covariance =
      msub (cross s.moments.covariance o.target o.target)
        (mm g (transpose (cross s.moments.covariance o.target o.observation))) :=
  residual_covariance _ o g s.valid.1 hg

theorem drawSpec_mean {d n m : Nat} (s : GaussianSpec d) (o : JointOperator ℝ d n m)
    (g : Mat ℝ n m) (y : Vec ℝ m) :
    (drawSpec s o g y).moments.mean = draw o g s.moments.mean y := by
  rw [draw_affine]
  funext i
  change mv g y i + mv (residual o g) s.moments.mean i = _
  exact add_comm _ _

theorem law_draw {d n m : Nat} (s : GaussianSpec d) (o : JointOperator ℝ d n m)
    (g : Mat ℝ n m) (y : Vec ℝ m) :
    (GaussianLaw.measure s).map (fun z : EuclideanSpace ℝ (Fin d) =>
      WithLp.toLp 2 (draw o g (fun i => z i) y)) = GaussianLaw.measure (drawSpec s o g y) := by
  have he : (fun z : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (draw o g (fun i => z i) y)) =
      (fun z : EuclideanSpace ℝ (Fin d) => WithLp.toLp 2 (mv g y) + GaussianLaw.euclideanMap (residual o g) z) := by
    funext z
    ext i
    rw [draw_affine]
    change mv (residual o g) (fun j => z j) i + mv g y i = mv g y i + mv (residual o g) (fun j => z j) i
    exact add_comm _ _
  rw [he, GaussianLaw.law_affine]
  rfl

/-- A zero cross-covariance for two rectangular linear maps of one Gaussian
implies independence, including the singular case. -/
theorem linear_independent {d n m : Nat} (s : GaussianSpec d) (a : Mat ℝ n d) (b : Mat ℝ m d)
    (h : cross s.moments.covariance a b = mzero) :
    IndepFun (fun (x : EuclideanSpace ℝ (Fin d)) i => GaussianLaw.euclideanMap a x i)
      (fun (x : EuclideanSpace ℝ (Fin d)) j => GaussianLaw.euclideanMap b x j) (GaussianLaw.measure s) := by
  let : IsGaussian (GaussianLaw.measure s) := GaussianLaw.gaussian s
  let ca : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.comp (GaussianLaw.euclideanMap a)
  let cb : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin m → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap.comp (GaussianLaw.euclideanMap b)
  have hj : HasGaussianLaw (fun (x : EuclideanSpace ℝ (Fin d)) =>
      (fun i => GaussianLaw.euclideanMap a x i, fun j => GaussianLaw.euclideanMap b x j)) (GaussianLaw.measure s) := by
    exact IsGaussian.hasGaussianLaw_id.map_of_measurable (ca.prod cb) (by fun_prop)
  apply hj.indepFun_of_covariance_eval
  intro i j
  rw [GaussianLaw.linear_covariance]
  exact congrFun (congrFun h i) j

theorem residual_independent {d n m : Nat} (s : GaussianSpec d) (o : JointOperator ℝ d n m)
    (g : Mat ℝ n m) (hg : mm g (cross s.moments.covariance o.observation o.observation) =
      cross s.moments.covariance o.target o.observation) :
    IndepFun (fun (x : EuclideanSpace ℝ (Fin d)) i => GaussianLaw.euclideanMap (residual o g) x i)
      (fun (x : EuclideanSpace ℝ (Fin d)) j => GaussianLaw.euclideanMap o.observation x j) (GaussianLaw.measure s) :=
  linear_independent s _ _ (residual_cross_zero _ o g hg)

end AxiomGP.Pathwise
