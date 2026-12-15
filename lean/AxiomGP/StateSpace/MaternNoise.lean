import AxiomGP.StateSpace.MaternTransitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-! Round 013: the exact half-integer Matern state-space process noise is PSD.
For unit variance the quadratic of the propagated stationary covariance is
an antitone function of time: its derivative is minus a squared noise-loading
component. The proof covers all real nonnegative time increments and arbitrary
vectors. It is not a certificate for floating-point matrix subtraction. -/
namespace AxiomGP.StateSpace.Stationary
open Linear

noncomputable def poly32a (x : Vec ℝ 2) (t : ℝ) : ℝ := x 0 + t*(x 0-x 1)
noncomputable def poly32b (x : Vec ℝ 2) (t : ℝ) : ℝ := x 1 + t*(x 0-x 1)
noncomputable def energy32 (x : Vec ℝ 2) (t : ℝ) : ℝ :=
  Real.exp (-2*t) * ((poly32a x t)^2+(poly32b x t)^2)

theorem energy32_deriv (x : Vec ℝ 2) (t : ℝ) :
    HasDerivAt (energy32 x) (-4 * Real.exp (-2*t) * (poly32b x t)^2) t := by
  have ht := hasDerivAt_id t
  have ha : HasDerivAt (poly32a x) (x 0-x 1) t := by
    convert (ht.mul_const (x 0-x 1)).const_add (x 0) using 1
    · rfl
    · simp
  have hb : HasDerivAt (poly32b x) (x 0-x 1) t := by
    convert (ht.mul_const (x 0-x 1)).const_add (x 1) using 1
    · rfl
    · simp
  have he : HasDerivAt (fun s : ℝ => Real.exp (-2*s)) (-2*Real.exp (-2*t)) t := by
    convert (ht.const_mul (-2)).exp using 1 <;> simp <;> ring
  convert he.mul ((ha.pow 2).add (hb.pow 2)) using 1
  · rfl
  · simp [poly32a,poly32b]; ring

theorem energy32_antitone (x : Vec ℝ 2) : Antitone (energy32 x) := by
  apply antitone_of_deriv_nonpos (fun t => (energy32_deriv x t).differentiableAt)
  intro t
  rw [(energy32_deriv x t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)

theorem energy32_noise (v h : ℝ) (x : Vec ℝ 2) :
    quadratic (m32 v h).noise x = v * (energy32 x 0 - energy32 x h) := by
  have he : Real.exp (-(h*2)) = (Real.exp (-h))^2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  simp [m32,transitionFor,noiseFor,m32Matrix,m32Cov,energy32,poly32a,poly32b,quadratic,mv,dot,msub,mm,transpose,mscale,eye,diag,Fin.sum_univ_succ]
  ring_nf
  rw [he]
  ring

theorem m32_noise_psd (v h : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) : IsPSD (m32 v h).noise := by
  refine ⟨?_,fun x => ?_⟩
  · intro i j
    have hs := congruence_symmetric (m32_prior_psd v hv).1 (m32Matrix h)
    simp only [m32,transitionFor,noiseFor,msub,(m32_prior_psd v hv).1 i j,hs i j]
  · rw [energy32_noise]
    exact mul_nonneg hv (sub_nonneg.mpr (energy32_antitone x hh))

noncomputable def poly52a (x : Vec ℝ 3) (t : ℝ) : ℝ :=
  x 0+t*(x 0-x 2)+t^2*((x 0-x 1+x 2)/2)
noncomputable def poly52b (x : Vec ℝ 3) (t : ℝ) : ℝ :=
  x 1+t*(x 0+x 1-3*x 2)+t^2*(x 0-x 1+x 2)
noncomputable def poly52c (x : Vec ℝ 3) (t : ℝ) : ℝ :=
  x 2+t*(x 1-2*x 2)+t^2*((x 0-x 1+x 2)/2)
noncomputable def energy52 (x : Vec ℝ 3) (t : ℝ) : ℝ :=
  Real.exp (-2*t) * ((poly52a x t)^2+(poly52b x t)^2/3+(poly52c x t)^2-2*(poly52a x t)*(poly52c x t)/3)

theorem energy52_deriv (x : Vec ℝ 3) (t : ℝ) :
    HasDerivAt (energy52 x) (-(16/3) * Real.exp (-2*t) * (poly52c x t)^2) t := by
  have ht := hasDerivAt_id t
  have ha := (((ht.mul_const (x 0-x 2)).const_add (x 0)).add ((ht.pow 2).mul_const ((x 0-x 1+x 2)/2)))
  have hb := (((ht.mul_const (x 0+x 1-3*x 2)).const_add (x 1)).add ((ht.pow 2).mul_const (x 0-x 1+x 2)))
  have hc := (((ht.mul_const (x 1-2*x 2)).const_add (x 2)).add ((ht.pow 2).mul_const ((x 0-x 1+x 2)/2)))
  have he := (ht.const_mul (-2 : ℝ)).exp
  convert he.mul ((((ha.pow 2).add ((hb.pow 2).div_const 3)).add (hc.pow 2)).sub (((ha.const_mul 2).mul hc).div_const 3)) using 1
  · rfl
  · simp [poly52a,poly52b,poly52c]; ring

theorem energy52_antitone (x : Vec ℝ 3) : Antitone (energy52 x) := by
  apply antitone_of_deriv_nonpos (fun t => (energy52_deriv x t).differentiableAt)
  intro t
  rw [(energy52_deriv x t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)

theorem energy52_noise (v h : ℝ) (x : Vec ℝ 3) :
    quadratic (m52 v h).noise x = v * (energy52 x 0 - energy52 x h) := by
  have he : Real.exp (-(h*2)) = (Real.exp (-h))^2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  simp [m52,transitionFor,noiseFor,m52Matrix,m52Cov,energy52,poly52a,poly52b,poly52c,quadratic,mv,dot,msub,mm,transpose,Fin.sum_univ_succ]
  ring_nf
  rw [he]
  ring

theorem m52_noise_psd (v h : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) : IsPSD (m52 v h).noise := by
  refine ⟨?_,fun x => ?_⟩
  · intro i j
    have hs := congruence_symmetric (m52_prior_psd v hv).1 (m52Matrix h)
    simp only [m52,transitionFor,noiseFor,msub,(m52_prior_psd v hv).1 i j,hs i j]
  · rw [energy52_noise]
    exact mul_nonneg hv (sub_nonneg.mpr (energy52_antitone x hh))

end AxiomGP.StateSpace.Stationary
