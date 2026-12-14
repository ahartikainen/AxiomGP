import AxiomGP.Kernels.Positive
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Positive mixtures of kernels. Integrability is required for every entry;
Bochner's convention for nonintegrable functions must not silently certify a kernel. -/
namespace AxiomGP.Kernels
open Linear BigOperators MeasureTheory Set

noncomputable def mixture {X T : Type} [MeasurableSpace T] (mu : Measure T)
    (ks : T → Kernel X ℝ) : Kernel X ℝ := fun x y => ∫ t, ks t x y ∂mu

theorem mixture_valid {X T : Type} [MeasurableSpace T] (mu : Measure T)
    (ks : T → Kernel X ℝ) (hv : ∀ᵐ t ∂mu, Valid (ks t))
    (hi : ∀ x y, Integrable (fun t => ks t x y) mu) : Valid (mixture mu ks) := by
  intro n xs
  constructor
  · intro i j
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    exact (ht n xs).1 i j
  · intro z
    have hq : quadratic (gram (mixture mu ks) xs) z =
        ∫ t, quadratic (gram (ks t) xs) z ∂mu := by
      let f (i j : Fin n) (t : T) : ℝ := z i * (ks t (xs i) (xs j) * z j)
      have hf (i j : Fin n) : Integrable (f i j) mu :=
        ((hi (xs i) (xs j)).mul_const (z j)).const_mul (z i)
      have hsum : (∫ t, ∑ i, ∑ j, f i j t ∂mu) = ∑ i, ∑ j, ∫ t, f i j t ∂mu := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          exact integral_finsetSum _ (fun j _ => hf i j)
        · intro i _
          exact integrable_finsetSum _ (fun j _ => hf i j)
      simp only [quadratic, dot, mv, gram, mixture, Finset.mul_sum]
      change _ = ∫ t, ∑ i, ∑ j, f i j t ∂mu
      rw [hsum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, integral_const_mul, integral_mul_const]
    rw [hq]
    apply integral_nonneg_of_ae
    filter_upwards [hv] with t ht
    exact (ht n xs).2 z

/-- Squared Euclidean distance, also usable on exact rational coordinates. -/
def distanceSquared {R : Type} [CommRing R] {d : Nat} (x y : Vec R d) : R :=
  dot (vsub x y) (vsub x y)

theorem distanceSquared_nonneg {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : Nat} (x y : Vec R d) : 0 ≤ distanceSquared x y := by
  unfold distanceSquared dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (vsub x y i))

/-- Exponential of a nonnegative multiple of squared distance. Zero rate is
allowed and gives the constant kernel. -/
noncomputable def gaussianRate {d : Nat} (rate : ℝ) : Kernel (Vec ℝ d) ℝ :=
  fun x y => Real.exp (-rate * distanceSquared x y)

theorem gaussianRate_valid {d : Nat} (rate : ℝ) (hr : 0 ≤ rate) : Valid (gaussianRate (d := d) rate) := by
  rcases eq_or_lt_of_le hr with rfl | hp
  · have h := constant_valid (X := Vec ℝ d) 1 (by norm_num)
    have he : constant (X := Vec ℝ d) (1 : ℝ) = gaussianRate 0 := by
      funext x y
      simp [constant, gaussianRate]
    rwa [he] at h
  · let l := Real.sqrt (1 / (2 * rate))
    have hl : 0 < l := Real.sqrt_pos.2 (by positivity)
    let p : StationaryParameters := ⟨1, l, by norm_num, hl⟩
    have h := rbfCoordinates_valid (d := d) p
    have he : rbfCoordinates (d := d) p = gaussianRate rate := by
      funext x y
      simp only [rbfCoordinates, p, one_mul, gaussianRate, distanceSquared, l]
      rw [Real.sq_sqrt (by positivity)]
      congr 1
      field_simp
    rwa [he] at h

/-- Rational quadratic with arbitrary positive real shape and nonnegative
inverse squared scale. Standard parameters use rate = 1/(2*shape*l^2). -/
noncomputable def rationalQuadratic {d : Nat} (shape rate : ℝ) : Kernel (Vec ℝ d) ℝ :=
  fun x y => (1 + rate * distanceSquared x y) ^ (-shape)

theorem rationalQuadratic_valid {d : Nat} (shape rate : ℝ) (hs : 0 < shape) (hr : 0 ≤ rate) :
    Valid (rationalQuadratic (d := d) shape rate) := by
  let mu := volume.restrict (Ioi (0 : ℝ))
  let ks : ℝ → Kernel (Vec ℝ d) ℝ := fun t x y =>
    t ^ (shape - 1) * Real.exp (-(1 + rate * distanceSquared x y) * t)
  have hv : ∀ᵐ t ∂mu, Valid (ks t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h := scale_valid (t ^ (shape - 1) * Real.exp (-t))
      (gaussianRate (d := d) (t*rate)) (by positivity) (gaussianRate_valid _ (by positivity))
    have he : scale (t ^ (shape - 1) * Real.exp (-t)) (gaussianRate (d := d) (t*rate)) = ks t := by
      funext x y
      simp only [scale, gaussianRate, ks, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rwa [he] at h
  have hi : ∀ x y, Integrable (fun t => ks t x y) mu := by
    intro x y
    apply (Real.GammaIntegral_convergent hs).mono'
    · dsimp [ks]
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hdist := distanceSquared_nonneg x y
      have hpow : 0 ≤ t ^ (shape - 1) := Real.rpow_nonneg ht'.le _
      dsimp [ks]
      rw [abs_of_nonneg (mul_nonneg hpow (Real.exp_pos _).le), mul_comm]
      apply mul_le_mul_of_nonneg_right _ hpow
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (mul_nonneg hr hdist) ht'.le]
  have h := scale_valid (Real.Gamma shape)⁻¹ (mixture mu ks) (by positivity) (mixture_valid mu ks hv hi)
  have he : scale (Real.Gamma shape)⁻¹ (mixture mu ks) = rationalQuadratic (d := d) shape rate := by
    funext x y
    have hp : 0 < 1 + rate * distanceSquared x y := by linarith [mul_nonneg hr (distanceSquared_nonneg x y)]
    simp only [scale, mixture, mu, ks, rationalQuadratic]
    rw [show (fun t : ℝ => t ^ (shape - 1) * Real.exp (-(1 + rate * distanceSquared x y) * t)) =
        (fun t : ℝ => t ^ (shape - 1) * Real.exp (-((1 + rate * distanceSquared x y) * t))) by funext t; ring_nf]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hp, one_div, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]
    field_simp [Real.Gamma_pos_of_pos hs |>.ne']
  rwa [he] at h

end AxiomGP.Kernels
