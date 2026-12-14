import AxiomGP.StateSpace.Composition
import AxiomGP.Kernels.Continuous
import Mathlib.Tactic.FinCases

/-! Exact real state-space matrices for unit inverse time-scale half-integer
Matern kernels. For a physical time increment dt use h=lambda*dt, and the
state uses derivatives with respect to the scaled time. Process noise is the
stationarity difference P-A P Aᵀ. Its PSD is an independent obligation for
Matern32/52; the OU case below includes PSD. -/
namespace AxiomGP.StateSpace.Stationary
open Linear

noncomputable def noiseFor {n : Nat} (p a : Mat ℝ n n) : Mat ℝ n n :=
  msub p (mm (mm a p) (transpose a))

noncomputable def transitionFor {n : Nat} (p a : Mat ℝ n n) : Transition ℝ n := ⟨a,vzero,noiseFor p a⟩

theorem stationary_covariance {n : Nat} (p a : Mat ℝ n n) (x : Vec ℝ n) :
    (predict (transitionFor p a) ⟨x,p⟩).covariance = p := by
  funext i j
  simp [predict,Moments.transform,transitionFor,noiseFor,madd,msub]

theorem stationary_compose {n : Nat} (p a b : Mat ℝ n n) :
    compose (transitionFor p a) (transitionFor p b) = transitionFor p (mm b a) := by
  have hm : (compose (transitionFor p a) (transitionFor p b)).matrix = (transitionFor p (mm b a)).matrix := rfl
  have ho : (compose (transitionFor p a) (transitionFor p b)).offset = (transitionFor p (mm b a)).offset := by
    simp [compose,transitionFor,mv_zero,Linear.vadd_zero]
  have hc : (compose (transitionFor p a) (transitionFor p b)).noise = (transitionFor p (mm b a)).noise := by
    simp only [compose,transitionFor,noiseFor,transpose_mm,mm_sub_left,mm_sub_right,mm_assoc]
    funext i j; simp [madd,msub] <;> ring
  cases h1 : compose (transitionFor p a) (transitionFor p b)
  cases h2 : transitionFor p (mm b a)
  simp_all

noncomputable def ouMatrix (h : ℝ) : Mat ℝ 1 1 := fun _ _ => Real.exp (-h)
noncomputable def ouCov (v : ℝ) : Mat ℝ 1 1 := fun _ _ => v
noncomputable def ou (v h : ℝ) : Transition ℝ 1 := transitionFor (ouCov v) (ouMatrix h)

theorem ou_noise_psd (v h : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) : IsPSD (ou v h).noise := by
  have he : Real.exp (-h) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have he0 := (Real.exp_pos (-h)).le
  have hn : 0 ≤ v * (1-(Real.exp (-h))^2) := mul_nonneg hv (by nlinarith [mul_nonneg he0 (sub_nonneg.mpr he)])
  refine ⟨?_,fun x => ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · have hq : quadratic (ou v h).noise x = v*(1-(Real.exp (-h))^2)*(x 0)^2 := by
      simp [ou,transitionFor,noiseFor,ouCov,ouMatrix,quadratic,mv,dot,mm,transpose,msub,Fin.sum_univ_succ]
      ring
    rw [hq]
    exact mul_nonneg hn (sq_nonneg _)

theorem ou_matrix_comp (h k : ℝ) : mm (ouMatrix k) (ouMatrix h) = ouMatrix (h+k) := by
  funext i j; fin_cases i <;> fin_cases j
  simp [ouMatrix,mm,← Real.exp_add]

/-- Dimensionless Matern 3/2 transition with state (f, df/ds). -/
noncomputable def m32Matrix (h : ℝ) : Mat ℝ 2 2 := fun i j => Real.exp (-h) *
  (if i.val=0 then (if j.val=0 then 1+h else h) else (if j.val=0 then -h else 1-h))
noncomputable def m32Cov (v : ℝ) : Mat ℝ 2 2 := mscale v eye
noncomputable def m32 (v h : ℝ) : Transition ℝ 2 := transitionFor (m32Cov v) (m32Matrix h)

theorem m32_matrix_comp (h k : ℝ) : mm (m32Matrix k) (m32Matrix h) = m32Matrix (h+k) := by
  have he : Real.exp (-(h+k)) = Real.exp (-k)*Real.exp (-h) := by rw [← Real.exp_add]; congr 1; ring
  have he' : Real.exp (-k-h) = Real.exp (-k)*Real.exp (-h) := by rw [← Real.exp_add] <;> congr 1 <;> ring
  funext i j; fin_cases i <;> fin_cases j <;> norm_num [m32Matrix,mm,Fin.sum_univ_succ,he,he'] <;> ring_nf <;> rw [he'] <;> ring

theorem m32_semigroup (v h k : ℝ) : compose (m32 v h) (m32 v k) = m32 v (h+k) := by
  unfold m32
  rw [stationary_compose,m32_matrix_comp]

theorem m32_prior_psd (v : ℝ) (hv : 0 ≤ v) : IsPSD (m32Cov v) :=
  psd_scale v hv (diag_psd (fun _ : Fin 2 => (1 : ℝ)) (fun _ => by norm_num))

theorem m32_kernel (v h : ℝ) : mm (m32Matrix h) (m32Cov v) 0 0 = v*(1+h)*Real.exp (-h) := by
  norm_num [mm,m32Matrix,m32Cov,mscale,eye,diag,Fin.sum_univ_succ]; ring

/-- Dimensionless Matern 5/2 transition in derivative state coordinates. -/
noncomputable def m52Matrix (h : ℝ) : Mat ℝ 3 3 := fun i j => Real.exp (-h) *
  (if i.val=0 then (if j.val=0 then 1+h+h^2/2 else if j.val=1 then h+h^2 else h^2/2)
   else if i.val=1 then (if j.val=0 then -h^2/2 else if j.val=1 then 1+h-h^2 else h-h^2/2)
   else (if j.val=0 then -h+h^2/2 else if j.val=1 then -3*h+h^2 else 1-2*h+h^2/2))

noncomputable def m52Cov (v : ℝ) : Mat ℝ 3 3 := fun i j => v *
  (if i=j then (if i.val=1 then 1/3 else 1) else if i.val+j.val=2 then -1/3 else 0)
noncomputable def m52 (v h : ℝ) : Transition ℝ 3 := transitionFor (m52Cov v) (m52Matrix h)

theorem m52_matrix_comp (h k : ℝ) : mm (m52Matrix k) (m52Matrix h) = m52Matrix (h+k) := by
  have he : Real.exp (-(h+k)) = Real.exp (-k)*Real.exp (-h) := by rw [← Real.exp_add]; congr 1; ring
  have he' : Real.exp (-k-h) = Real.exp (-k)*Real.exp (-h) := by rw [← Real.exp_add] <;> congr 1 <;> ring
  funext i j; fin_cases i <;> fin_cases j <;> norm_num [m52Matrix,mm,Fin.sum_univ_succ,he,he'] <;> ring_nf <;> rw [he'] <;> ring

theorem m52_semigroup (v h k : ℝ) : compose (m52 v h) (m52 v k) = m52 v (h+k) := by
  unfold m52
  rw [stationary_compose,m52_matrix_comp]

theorem m52_prior_psd (v : ℝ) (hv : 0 ≤ v) : IsPSD (m52Cov v) := by
  refine ⟨?_,fun x => ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [m52Cov]
  · have he : quadratic (m52Cov v) x = v*((x 0-x 2/3)^2+(x 1)^2/3+8*(x 2)^2/9) := by
      simp [m52Cov,quadratic,mv,dot,Fin.sum_univ_succ]; ring
    rw [he]
    apply mul_nonneg hv
    positivity

theorem m52_kernel (v h : ℝ) : mm (m52Matrix h) (m52Cov v) 0 0 = v*(1+h+h^2/3)*Real.exp (-h) := by
  norm_num [mm,m52Matrix,m52Cov,Fin.sum_univ_succ]; ring

end AxiomGP.StateSpace.Stationary
