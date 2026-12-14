import AxiomGP.Kernels.Mixture
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Compactly supported covariance from overlap of moving intervals. This is
valid on a line, and separable products are valid in arbitrary dimensions.
It is not a claim that the radial triangular kernel is PSD in all dimensions. -/
namespace AxiomGP.Kernels
open Linear BigOperators MeasureTheory Set

/-- Unnormalized triangular (moving-window overlap) kernel. -/
def windowOverlap {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] (width : R) : Kernel R R :=
  fun x y => max (width - |x-y|) 0

noncomputable def intervalFeature (width t x : ℝ) : ℝ :=
  (Ioc x (x+width)).indicator (fun _ => (1 : ℝ)) t

theorem intervalFeature_product (width t x y : ℝ) :
    intervalFeature width t x * intervalFeature width t y =
      (Ioc (max x y) (min (x+width) (y+width))).indicator (fun _ => (1 : ℝ)) t := by
  have he : t ∈ Ioc (max x y) (min (x+width) (y+width)) ↔
      t ∈ Ioc x (x+width) ∧ t ∈ Ioc y (y+width) := by
    simp only [mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  unfold intervalFeature
  by_cases hx : t ∈ Ioc x (x+width) <;> by_cases hy : t ∈ Ioc y (y+width) <;> simp [hx, hy, he]

theorem windowOverlap_integral (width x y : ℝ) :
    (∫ t, intervalFeature width t x * intervalFeature width t y) = windowOverlap width x y := by
  simp_rw [intervalFeature_product]
  change (∫ t, (Ioc (max x y) (min (x+width) (y+width))).indicator (1 : ℝ → ℝ) t) = _
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]
  unfold windowOverlap
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, min_eq_left (show x+width ≤ y+width by linarith), abs_of_nonpos (sub_nonpos.mpr hxy)]
    congr 1; ring
  · rw [max_eq_left hyx, min_eq_right (show y+width ≤ x+width by linarith), abs_of_nonneg (sub_nonneg.mpr hyx)]
    congr 1; ring

theorem windowOverlap_valid (width : ℝ) : Valid (windowOverlap width) := by
  let ks : ℝ → Kernel ℝ ℝ := fun t => rankOne (intervalFeature width t)
  have hv : ∀ᵐ t ∂volume, Valid (ks t) := Filter.Eventually.of_forall (fun t => rankOne_valid _)
  have hi : ∀ x y, Integrable (fun t => ks t x y) volume := by
    intro x y
    simp only [ks, rankOne, intervalFeature_product]
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by simp)
  have h := mixture_valid volume ks hv hi
  have he : mixture volume ks = windowOverlap width := by
    funext x y
    exact windowOverlap_integral width x y
  rwa [he] at h

/-- Unit-normalized overlap, with a checked positive width. -/
def compactWindow {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (width : R) : Kernel R R :=
  fun x y => windowOverlap width x y / width

theorem compactWindow_valid (width : ℝ) (hw : 0 < width) : Valid (compactWindow width) := by
  have h := scale_valid width⁻¹ (windowOverlap width) (by positivity) (windowOverlap_valid width)
  have he : scale width⁻¹ (windowOverlap width) = compactWindow width := by
    funext x y
    simp [scale, compactWindow, div_eq_mul_inv, mul_comm]
  rwa [he] at h

theorem compactWindow_diagonal {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (width x : R) (hw : 0 < width) :
    compactWindow width x x = 1 := by
  simp [compactWindow, windowOverlap, max_eq_left hw.le, hw.ne']

theorem compactWindow_support {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (width x y : R) (h : width ≤ |x-y|) :
    compactWindow width x y = 0 := by
  simp [compactWindow, windowOverlap, max_eq_right (sub_nonpos.mpr h)]

end AxiomGP.Kernels
