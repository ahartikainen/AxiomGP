import AxiomGP.Kernels.Closure
import AxiomGP.Kernels.Continuous
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily

/-! Validity on arbitrary finite sample sets, including duplicates. Ideal real
kernels are distinct from matrices assembled from rounded evaluations. -/
namespace AxiomGP.Kernels
open Linear Matrix BigOperators

def rankOne {X : Type} (f : X → ℝ) : Kernel X ℝ := fun x y => f x * f y

theorem rankOne_valid {X : Type} (f : X → ℝ) : Valid (rankOne f) := by
  have h := feature_valid (p := 1) (fun x (_ : Fin 1) => f x)
  have he : feature (fun x (_ : Fin 1) => f x) = rankOne f := by
    funext x y
    simp [feature, dot, rankOne]
  rwa [he] at h

theorem constant_valid {X : Type} (a : ℝ) (ha : 0 ≤ a) : Valid (constant (X := X) a) := by
  have h := scale_valid a (rankOne (fun _ : X => 1)) ha (rankOne_valid _)
  have he : scale a (rankOne (fun _ : X => 1)) = constant a := by
    funext x y
    simp [scale, rankOne, constant]
  rwa [he] at h

/-- Congruence by a possibly signed scalar envelope at each input. -/
def envelope {X : Type} (f : X → ℝ) (k : Kernel X ℝ) : Kernel X ℝ :=
  fun x y => f x * k x y * f y

theorem envelope_valid {X : Type} (f : X → ℝ) (k : Kernel X ℝ) (hk : Valid k) :
    Valid (envelope f k) := by
  have h := product_valid (rankOne f) k (rankOne_valid f) hk
  have he : product (rankOne f) k = envelope f k := by
    funext x y
    simp only [product, rankOne, envelope]
    ring
  rwa [he] at h

theorem series_valid {X : Type} (ks : Nat → Kernel X ℝ) (k : Kernel X ℝ)
    (hv : ∀ i, Valid (ks i)) (hs : ∀ x y, HasSum (fun i => ks i x y) (k x y)) : Valid k := by
  intro n xs
  apply psd_from_mathlib
  have hsum : HasSum (fun i => Matrix.of (gram (ks i) xs)) (Matrix.of (gram k xs)) := by
    change HasSum (fun i a b => ks i (xs a) (xs b)) (fun a b => k (xs a) (xs b))
    exact Pi.hasSum.mpr (fun a => Pi.hasSum.mpr (fun b => hs (xs a) (xs b)))
  exact PosSemidef.of_hasSum hsum (fun i => psd_to_mathlib (hv i n xs))

/-- Entrywise exponential preserves PSD by the power series and Schur product. -/
theorem exp_valid {X : Type} (k : Kernel X ℝ) (hk : Valid k) :
    Valid (fun x y => Real.exp (k x y)) := by
  have hp : ∀ j : Nat, Valid (fun x y => k x y ^ j) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero]
      exact constant_valid (X := X) 1 (by norm_num)
    | succ j ih =>
      simp only [pow_succ]
      exact product_valid (fun x y => k x y ^ j) k ih hk
  apply series_valid (fun j x y => k x y ^ j / (j.factorial : ℝ))
  · intro j
    have h := scale_valid ((j.factorial : ℝ)⁻¹) (fun x y => k x y ^ j) (by positivity) (hp j)
    have he : scale ((j.factorial : ℝ)⁻¹) (fun x y => k x y ^ j) =
        (fun x y => k x y ^ j / (j.factorial : ℝ)) := by
      funext x y
      simp [scale, div_eq_mul_inv, mul_comm]
    rwa [he] at h
  · intro x y
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (k x y)

/-- RBF covariance on any finite-dimensional coordinate space. -/
noncomputable def rbfCoordinates {d : Nat} (p : StationaryParameters) : Kernel (Vec ℝ d) ℝ :=
  fun x y => p.variance * Real.exp (-(dot (vsub x y) (vsub x y)) / (2 * p.lengthScale^2))

theorem rbfCoordinates_valid {d : Nat} (p : StationaryParameters) : Valid (rbfCoordinates (d := d) p) := by
  let k : Kernel (Vec ℝ d) ℝ := scale (1 / p.lengthScale^2) (feature id)
  let f : Vec ℝ d → ℝ := fun x => Real.exp (-dot x x / (2 * p.lengthScale^2))
  have hk : Valid k := scale_valid _ _ (by positivity) (feature_valid id)
  have h := scale_valid p.variance (envelope f (fun x y => Real.exp (k x y))) p.variance_nonnegative
    (envelope_valid f _ (exp_valid k hk))
  have he : scale p.variance (envelope f (fun x y => Real.exp (k x y))) = rbfCoordinates p := by
    funext x y
    simp only [scale, envelope, f, k, feature, id_eq, rbfCoordinates]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 2
    have hl : p.lengthScale ≠ 0 := p.lengthScale_positive.ne'
    have hd : dot (vsub x y) (vsub x y) = dot x x - 2 * dot x y + dot y y := by
      simp [vsub, dot, sub_mul, mul_sub, Finset.sum_sub_distrib]
      have hh : (∑ i, y i * x i) = ∑ i, x i * y i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hh]
      ring
    rw [hd]
    field_simp
    ring
  rwa [he] at h

theorem squaredExponential_valid (p : StationaryParameters) : Valid (squaredExponential p) := by
  have h := pullback_valid (fun x : ℝ => fun _ : Fin 1 => x) (rbfCoordinates p) (rbfCoordinates_valid p)
  have he : pullback (fun x : ℝ => fun _ : Fin 1 => x) (rbfCoordinates p) = squaredExponential p := by
    funext x y
    simp [pullback, rbfCoordinates, squaredExponential, vsub, dot, pow_two]
  rwa [he] at h

/-- Brownian covariance with repeated or unordered sample locations. -/
theorem brownian_nonnegative_valid : Valid (fun x y : NNReal => (min x y : ℝ)) := by
  intro n xs
  classical
  let I := Finset.univ.image xs
  let f : Fin n → I := fun i => ⟨xs i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  apply psd_from_mathlib
  exact (ProbabilityTheory.BrownianReal.posSemidef_covMatrix I).submatrix f

/-- Unit exponential covariance from a rescaled Brownian covariance. -/
theorem exponential_unit_valid : Valid (fun x y : ℝ => Real.exp (-|x-y|)) := by
  let t : ℝ → NNReal := fun x => ⟨Real.exp (2*x), (Real.exp_pos _).le⟩
  let k := pullback t (fun x y : NNReal => (min x y : ℝ))
  have h := envelope_valid (fun x : ℝ => Real.exp (-x)) k (pullback_valid t _ brownian_nonnegative_valid)
  have he : envelope (fun x : ℝ => Real.exp (-x)) k = fun x y : ℝ => Real.exp (-|x-y|) := by
    funext x y
    change Real.exp (-x) * min (Real.exp (2*x)) (Real.exp (2*y)) * Real.exp (-y) = _
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left (Real.exp_le_exp.mpr (by linarith)), abs_of_nonpos (sub_nonpos.mpr hxy),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    · rw [min_eq_right (Real.exp_le_exp.mpr (by linarith)), abs_of_nonneg (sub_nonneg.mpr hyx),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  rwa [he] at h

theorem exponential_valid (p : StationaryParameters) : Valid (exponential p) := by
  have h := scale_valid p.variance _ p.variance_nonnegative
    (pullback_valid (fun x : ℝ => x / p.lengthScale) _ exponential_unit_valid)
  have he : scale p.variance (pullback (fun x : ℝ => x / p.lengthScale)
      (fun x y : ℝ => Real.exp (-|x-y|))) = exponential p := by
    funext x y
    simp only [scale, pullback, exponential, ← sub_div, abs_div, abs_of_pos p.lengthScale_positive, neg_div]
  rwa [he] at h

end AxiomGP.Kernels
