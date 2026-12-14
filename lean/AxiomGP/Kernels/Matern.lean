import AxiomGP.Kernels.Mixture
import Mathlib.MeasureTheory.Group.Integral

/-! One-dimensional half-integer Matern kernels from overlapping causal
exponential-polynomial features. Proofs cover arbitrary finite sample sets.
This does not assert the multidimensional radial Matern theorem. -/
namespace AxiomGP.Kernels
open Linear BigOperators MeasureTheory Set

noncomputable def gammaMoment (n : Nat) (t : ℝ) : ℝ :=
  (Ioi 0).indicator (fun s : ℝ => s^n * Real.exp (-2*s)) t

theorem gammaMoment_integrable (n : Nat) : Integrable (gammaMoment n) := by
  unfold gammaMoment
  rw [integrable_indicator_iff measurableSet_Ioi]
  have hn : 0 < (n : ℝ)+1 := by positivity
  apply (Real.GammaIntegral_convergent hn).mono'
  · fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hpow : 0 ≤ t^n := pow_nonneg ht'.le _
    rw [show (n : ℝ)+1-1 = (n : ℝ) by ring, Real.rpow_natCast]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow (Real.exp_pos _).le), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hpow

theorem gammaMoment_integral (n : Nat) : (∫ t, gammaMoment n t) = (n.factorial : ℝ) / 2^(n+1) := by
  unfold gammaMoment
  rw [integral_indicator measurableSet_Ioi]
  have hn : 0 < (n : ℝ)+1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (r := 2) hn (by norm_num)
  have he : (n : ℝ)+1-1 = (n : ℝ) := by ring
  simp only [he, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hn' : (n : ℝ)+1 = ((n+1 : Nat) : ℝ) := by push_cast; ring
  rw [hn', Real.rpow_natCast] at h
  calc
    _ = (1/2 : ℝ)^(n+1) * (n.factorial : ℝ) := by simpa [neg_mul] using h
    _ = _ := by rw [div_pow, one_pow]; ring

theorem gammaMoment_shift_integrable (n : Nat) (y : ℝ) : Integrable (fun t => gammaMoment n (t-y)) :=
  (gammaMoment_integrable n).comp_sub_right y

theorem gammaMoment_shift_integral (n : Nat) (y : ℝ) :
    (∫ t, gammaMoment n (t-y)) = (n.factorial : ℝ) / 2^(n+1) := by
  rw [integral_sub_right_eq_self, gammaMoment_integral]

inductive HalfInteger where
  | threeHalves | fiveHalves
  deriving Repr, DecidableEq

def HalfInteger.order : HalfInteger → Nat
  | .threeHalves => 1
  | .fiveHalves => 2

noncomputable def causalFeature (kind : HalfInteger) (t x : ℝ) : ℝ :=
  if x < t then (t-x)^kind.order * Real.exp (-(t-x)) else 0

noncomputable def overlapMoment (kind : HalfInteger) (d s : ℝ) : ℝ :=
  match kind with
  | .threeHalves => gammaMoment 2 s + d * gammaMoment 1 s
  | .fiveHalves => gammaMoment 4 s + (2*d)*gammaMoment 3 s + d^2*gammaMoment 2 s

theorem causalFeature_product (kind : HalfInteger) (x y t : ℝ) (hxy : x ≤ y) :
    causalFeature kind t x * causalFeature kind t y =
      Real.exp (-(y-x)) * overlapMoment kind (y-x) (t-y) := by
  by_cases hy : y < t
  · have hx : x < t := lt_of_le_of_lt hxy hy
    have hs : 0 < t-y := sub_pos.mpr hy
    have he : Real.exp (-(t-x)) * Real.exp (-(t-y)) =
        Real.exp (-(y-x)) * Real.exp (-2*(t-y)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp only [causalFeature, ite_eq_left hx, ite_eq_left hy]
    calc
      _ = ((t-x)^kind.order * (t-y)^kind.order) * (Real.exp (-(t-x)) * Real.exp (-(t-y))) := by ring
      _ = _ := by
        rw [he]
        cases kind <;> simp [HalfInteger.order, overlapMoment, gammaMoment, hs] <;> ring
  · have hs : ¬ 0 < t-y := by simpa [sub_pos] using hy
    cases kind <;> simp [causalFeature, hy, overlapMoment, gammaMoment, hs]

theorem overlapMoment_integrable (kind : HalfInteger) (d y : ℝ) :
    Integrable (fun t => overlapMoment kind d (t-y)) := by
  cases kind
  · exact (gammaMoment_shift_integrable 2 y).add ((gammaMoment_shift_integrable 1 y).const_mul d)
  · exact ((gammaMoment_shift_integrable 4 y).add ((gammaMoment_shift_integrable 3 y).const_mul (2*d))).add
      ((gammaMoment_shift_integrable 2 y).const_mul (d^2))

theorem causalFeature_integrable (kind : HalfInteger) (x y : ℝ) :
    Integrable (fun t => causalFeature kind t x * causalFeature kind t y) := by
  rcases le_total x y with hxy | hyx
  · simp_rw [causalFeature_product kind x y _ hxy]
    exact (overlapMoment_integrable kind (y-x) y).const_mul _
  · simp_rw [mul_comm (causalFeature kind _ x) (causalFeature kind _ y), causalFeature_product kind y x _ hyx]
    exact (overlapMoment_integrable kind (x-y) x).const_mul _

theorem overlapMoment_integral (kind : HalfInteger) (d y : ℝ) :
    (∫ t, overlapMoment kind d (t-y)) =
      match kind with
      | .threeHalves => (1+d)/4
      | .fiveHalves => (3/4)*(1+d+d^2/3) := by
  cases kind
  · simp only [overlapMoment]
    rw [integral_add (gammaMoment_shift_integrable 2 y) ((gammaMoment_shift_integrable 1 y).const_mul d),
      integral_const_mul, gammaMoment_shift_integral, gammaMoment_shift_integral]
    norm_num [Nat.factorial]; ring
  · simp only [overlapMoment]
    have h43 : Integrable (fun t : ℝ => gammaMoment 4 (t-y) + (2*d)*gammaMoment 3 (t-y)) :=
      (gammaMoment_shift_integrable 4 y).add ((gammaMoment_shift_integrable 3 y).const_mul (2*d))
    rw [integral_add h43 ((gammaMoment_shift_integrable 2 y).const_mul (d^2)),
      integral_add (gammaMoment_shift_integrable 4 y) ((gammaMoment_shift_integrable 3 y).const_mul (2*d))]
    simp only [integral_const_mul, gammaMoment_shift_integral]
    norm_num [Nat.factorial]; ring

noncomputable def maternUnit (kind : HalfInteger) : Kernel ℝ ℝ := fun x y =>
  let d := |x-y|
  match kind with
  | .threeHalves => (1+d)*Real.exp (-d)
  | .fiveHalves => (1+d+d^2/3)*Real.exp (-d)

noncomputable def maternScale (kind : HalfInteger) : ℝ :=
  match kind with
  | .threeHalves => 4
  | .fiveHalves => 4/3

theorem maternScale_nonneg (kind : HalfInteger) : 0 ≤ maternScale kind := by
  cases kind <;> norm_num [maternScale]

theorem maternUnit_ordered_integral (kind : HalfInteger) (x y : ℝ) (hxy : x ≤ y) :
    maternScale kind * (∫ t, causalFeature kind t x * causalFeature kind t y) = maternUnit kind x y := by
  simp_rw [causalFeature_product kind x y _ hxy]
  rw [integral_const_mul, overlapMoment_integral]
  have hd : |x-y| = y-x := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  cases kind <;> simp only [maternScale, maternUnit, hd] <;> ring

theorem maternUnit_symm (kind : HalfInteger) (x y : ℝ) : maternUnit kind x y = maternUnit kind y x := by
  unfold maternUnit
  rw [abs_sub_comm x y]

theorem maternUnit_integral (kind : HalfInteger) (x y : ℝ) :
    maternScale kind * (∫ t, causalFeature kind t x * causalFeature kind t y) = maternUnit kind x y := by
  rcases le_total x y with hxy | hyx
  · exact maternUnit_ordered_integral kind x y hxy
  · simp_rw [mul_comm (causalFeature kind _ x) (causalFeature kind _ y)]
    rw [maternUnit_ordered_integral kind y x hyx, maternUnit_symm kind y x]

theorem maternUnit_valid (kind : HalfInteger) : Valid (maternUnit kind) := by
  let ks : ℝ → Kernel ℝ ℝ := fun t => rankOne (causalFeature kind t)
  have h := scale_valid (maternScale kind) (mixture volume ks) (maternScale_nonneg kind)
    (mixture_valid volume ks (Filter.Eventually.of_forall (fun t => rankOne_valid _))
      (causalFeature_integrable kind))
  have he : scale (maternScale kind) (mixture volume ks) = maternUnit kind := by
    funext x y
    exact maternUnit_integral kind x y
  rwa [he] at h

theorem matern32_valid (p : StationaryParameters) : Valid (matern32 p) := by
  let a := Real.sqrt 3 / p.lengthScale
  have ha : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) p.lengthScale_positive.le
  have h := scale_valid p.variance (pullback (fun x : ℝ => a*x) (maternUnit .threeHalves))
    p.variance_nonnegative (pullback_valid _ _ (maternUnit_valid .threeHalves))
  have he : scale p.variance (pullback (fun x : ℝ => a*x) (maternUnit .threeHalves)) = matern32 p := by
    funext x y
    have hd : |a*x-a*y| = Real.sqrt 3 * |x-y| / p.lengthScale := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ha]; dsimp [a]; ring
    simp only [scale, pullback, maternUnit, matern32, hd]
    ring
  rwa [he] at h

theorem matern52_valid (p : StationaryParameters) : Valid (matern52 p) := by
  let a := Real.sqrt 5 / p.lengthScale
  have ha : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) p.lengthScale_positive.le
  have h := scale_valid p.variance (pullback (fun x : ℝ => a*x) (maternUnit .fiveHalves))
    p.variance_nonnegative (pullback_valid _ _ (maternUnit_valid .fiveHalves))
  have he : scale p.variance (pullback (fun x : ℝ => a*x) (maternUnit .fiveHalves)) = matern52 p := by
    funext x y
    have hd : |a*x-a*y| = Real.sqrt 5 * |x-y| / p.lengthScale := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ha]; dsimp [a]; ring
    simp only [scale, pullback, maternUnit, matern52, hd]
    ring
  rwa [he] at h

end AxiomGP.Kernels
