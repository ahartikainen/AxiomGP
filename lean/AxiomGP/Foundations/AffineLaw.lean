import AxiomGP.Foundations.GaussianLaw
import AxiomGP.Foundations.Algebra

/-! Distribution-level linear maps and finite-coordinate marginalization. No
nonsingularity assumption is necessary. -/
namespace AxiomGP.GaussianLaw
open Linear MeasureTheory ProbabilityTheory BigOperators

noncomputable def euclideanMap {n m : Nat} (a : Mat ℝ m n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin (Matrix.of a)).toContinuousLinearMap

theorem euclideanMap_apply {n m : Nat} (a : Mat ℝ m n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    euclideanMap a x i = mv a (fun j => x j) i := rfl

noncomputable def linearSpec {n m : Nat} (s : GaussianSpec n) (a : Mat ℝ m n) : GaussianSpec m :=
  ⟨⟨mv a s.moments.mean, mm (mm a s.moments.covariance) (transpose a)⟩, congruence_psd s.valid a⟩

/-- The covariance between two rows of linear observations of one Gaussian. -/
theorem linear_covariance {n m p : Nat} (s : GaussianSpec n) (a : Mat ℝ m n) (b : Mat ℝ p n)
    (i : Fin m) (j : Fin p) :
    cov[fun x => euclideanMap a x i, fun x => euclideanMap b x j; measure s] =
      mm (mm a s.moments.covariance) (transpose b) i j := by
  let : IsGaussian (measure s) := gaussian s
  have hEval (k : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) => x k) 2 (measure s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' IsGaussian.memLp_two_id
  simp only [euclideanMap_apply, mv, dot]
  rw [covariance_fun_sum_fun_sum]
  · simp_rw [covariance_const_mul_left, covariance_const_mul_right, law_covariance, mm, transpose,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · intro k
    exact (hEval k).const_mul _
  · intro k
    exact (hEval k).const_mul _

/-- The pushforward through any rectangular linear map is the Gaussian with
transformed parameters, even for rank-deficient maps or covariances. -/
theorem law_linear {n m : Nat} (s : GaussianSpec n) (a : Mat ℝ m n) :
    (measure s).map (euclideanMap a) = measure (linearSpec s a) := by
  let : IsGaussian (measure s) := gaussian s
  let : IsGaussian (measure (linearSpec s a)) := gaussian _
  apply IsGaussian.ext
  · change ∫ x, x ∂((measure s).map (euclideanMap a)) = ∫ x, x ∂(measure (linearSpec s a))
    rw [ContinuousLinearMap.integral_id_map, law_mean, law_mean]
    · rfl
    · exact IsGaussian.integrable_id
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply]
    have hLp (k : Fin m) : MemLp (fun x : EuclideanSpace ℝ (Fin n) => euclideanMap a x k) 2 (measure s) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (euclideanMap a)).comp_memLp' IsGaussian.memLp_two_id
    change covarianceBilin ((measure s).map (fun x => WithLp.toLp 2 (fun k => euclideanMap a x k)))
      (EuclideanSpace.basisFun (Fin m) ℝ i) (EuclideanSpace.basisFun (Fin m) ℝ j) = _
    rw [covarianceBilin_apply_basisFun hLp, linear_covariance]
    unfold measure
    rw [covarianceBilin_multivariateGaussian (psd_to_mathlib (linearSpec s a).valid)]
    simp [linearSpec]

noncomputable def marginalSpec {n m : Nat} (s : GaussianSpec n) (indices : Vec (Fin n) m) : GaussianSpec m :=
  ⟨FiniteGaussian.marginal s.moments indices, FiniteGaussian.marginal_psd _ _ s.valid⟩

theorem marginal_linear {n m : Nat} (s : GaussianSpec n) (indices : Vec (Fin n) m) :
    linearSpec s (select indices) = marginalSpec s indices := by
  have hm : (linearSpec s (select indices)).moments = (marginalSpec s indices).moments := by
    change (⟨mv (select indices) s.moments.mean,
      mm (mm (select indices) s.moments.covariance) (transpose (select indices))⟩ : Moments ℝ m) = _
    rw [select_mv, select_congruence]
    rfl
  cases h₁ : linearSpec s (select indices) with
  | mk x hx =>
    cases h₂ : marginalSpec s indices with
    | mk y hy =>
      simp only [h₁, h₂] at hm
      subst y
      rfl

theorem law_marginal {n m : Nat} (s : GaussianSpec n) (indices : Vec (Fin n) m) :
    (measure s).map (fun x => WithLp.toLp 2 (fun i => x (indices i))) = measure (marginalSpec s indices) := by
  have he : (fun x : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (fun i => x (indices i))) =
      (euclideanMap (select indices)) := by
    funext x
    ext i
    rw [euclideanMap_apply, select_mv]
  rw [he, law_linear, marginal_linear]

/-- Projective consistency of the actual finite Gaussian laws, not just their
parameter arrays. Repeated indices and zero-length marginals are permitted. -/
theorem gp_law_consistency {X : Type} {n m : Nat} (g : GaussianProcessSpec X)
    (xs : Vec X n) (indices : Vec (Fin n) m) :
    (measure (g.finiteMarginal xs)).map (fun x => WithLp.toLp 2 (fun i => x (indices i))) =
      measure (g.finiteMarginal (fun i => xs (indices i))) := by
  rw [law_marginal]
  rfl


noncomputable def translateSpec {n : Nat} (s : GaussianSpec n) (b : Vec ℝ n) : GaussianSpec n :=
  ⟨⟨vadd b s.moments.mean, s.moments.covariance⟩, s.valid⟩

/-- Translation preserves the covariance and shifts the actual Gaussian law. -/
theorem law_translate {n : Nat} (s : GaussianSpec n) (b : Vec ℝ n) :
    (measure s).map (fun x => WithLp.toLp 2 b + x) = measure (translateSpec s b) := by
  let : IsGaussian (measure s) := gaussian s
  let : IsGaussian (measure (translateSpec s b)) := gaussian _
  apply IsGaussian.ext
  · change ∫ x, x ∂((measure s).map (fun x => WithLp.toLp 2 b + x)) =
      ∫ x, x ∂(measure (translateSpec s b))
    rw [integral_map (by fun_prop) (by fun_prop)]
    rw [integral_add (integrable_const _) IsGaussian.integrable_fun_id, integral_const, law_mean, law_mean]
    simp
    rfl
  · rw [covarianceBilin_map_const_add]
    ext u v
    unfold measure
    rw [covarianceBilin_multivariateGaussian (psd_to_mathlib s.valid),
      covarianceBilin_multivariateGaussian (psd_to_mathlib (translateSpec s b).valid)]
    rfl

noncomputable def affineSpec {n m : Nat} (s : GaussianSpec n) (a : Mat ℝ m n) (b : Vec ℝ m) : GaussianSpec m :=
  translateSpec (linearSpec s a) b

theorem law_affine {n m : Nat} (s : GaussianSpec n) (a : Mat ℝ m n) (b : Vec ℝ m) :
    (measure s).map (fun x => WithLp.toLp 2 b + euclideanMap a x) = measure (affineSpec s a b) := by
  have he : (fun x : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 b + euclideanMap a x) =
      (fun z : EuclideanSpace ℝ (Fin m) => WithLp.toLp 2 b + z) ∘ euclideanMap a := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), law_linear, law_translate]
  rfl

end AxiomGP.GaussianLaw
