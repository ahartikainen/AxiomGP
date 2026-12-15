import AxiomGP.Kernels.Core
import AxiomGP.Foundations.Pathwise
import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.JointCovariance

/-! A posterior kernel reusable at arbitrary query points. The training system
is factored once. Validity is proved on every finite query set, including
repeated and training points, rather than only the original Gram matrix. -/
namespace AxiomGP.Kernels.Posterior
open Linear BigOperators Conditioning
variable {X : Type} {m n : Nat}

def innovation (k : Kernel X ℚ) (train : Vec X m) (noise : QMat m m) : QMat m m :=
  madd (gram k train) noise

def gain (k : Kernel X ℚ) (train : Vec X m) (inv : QMat m m) (x : X) : QVec m :=
  mv (transpose inv) (fun j => k x (train j))

def covariance (k : Kernel X ℚ) (train : Vec X m) (g : X → QVec m) : Kernel X ℚ :=
  fun x y => k x y - dot (g x) (fun j => k y (train j))

def prepare (k : Kernel X ℚ) (train : Vec X m) (noise : QMat m m) : Option (Kernel X ℚ) := do
  let inv ← checkedInverse (innovation k train noise)
  pure (covariance k train (gain k train inv))

theorem gain_matrix (k : Kernel X ℚ) (train : Vec X m) (inv : QMat m m) (xs : Vec X n) :
    (fun i => gain k train inv (xs i)) = mm (crossGram k xs train) inv := by
  funext i j
  simp only [gain,mv,dot,transpose,mm,crossGram]
  apply Finset.sum_congr rfl; intro t _; ring

theorem prepare_sound (k : Kernel X ℚ) (train : Vec X m) (noise : QMat m m) (post : Kernel X ℚ)
    (h : prepare k train noise = some post) : ∃ inv, mm inv (innovation k train noise) = eye ∧
      post = covariance k train (gain k train inv) := by
  unfold prepare at h
  cases hi : checkedInverse (innovation k train noise) with
  | none => simp [hi] at h
  | some inv =>
    simp only [hi] at h
    injection h with hz; subst post
    exact ⟨inv,(checkedInverse_sound _ _ hi).2,rfl⟩

def joint (k : Kernel X ℚ) (train : Vec X m) (noise : QMat m m) (xs : Vec X n) : JointMoments ℚ n m :=
  ⟨⟨vzero,gram k xs⟩,⟨vzero,innovation k train noise⟩,crossGram k xs train⟩

theorem joint_psd (k : Kernel X ℚ) (train : Vec X m) (noise : QMat m m) (xs : Vec X n)
    (hk : Valid k) (hr : IsPSD noise) : IsPSD (jointCovariance (joint k train noise xs)) := by
  let all : Vec X (n+m) := Fin.addCases xs train
  let e : QMat (n+m) m := transpose (observedSelect : QMat m (n+m))
  have he : jointCovariance (joint k train noise xs) = madd (gram k all) (mm (mm e noise) (transpose e)) := by
    funext i j
    have hs := (hk (n+m) all).1
    have hn (a : Fin n) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd n b := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
    · simp [jointCovariance,joint,gram,all,e,observedSelect,select,transpose,mm,madd,hn]
    · simp [jointCovariance,joint,gram,crossGram,all,e,observedSelect,select,transpose,mm,madd,hn]
    · have hsym := hs (Fin.castAdd m j) (Fin.natAdd n i)
      simp [gram,all] at hsym
      simp [jointCovariance,joint,gram,crossGram,all,e,observedSelect,select,transpose,mm,madd,hn,hsym]
    · simp [jointCovariance,joint,innovation,gram,all,e,observedSelect,select,transpose,mm,madd,ite_mul,mul_ite]
  rw [he]
  exact psd_add (hk _ all) (congruence_psd hr e)

theorem covariance_gram (k : Kernel X ℚ) (train : Vec X m) (g : X → QVec m) (xs : Vec X n) :
    gram (covariance k train g) xs = msub (gram k xs) (mm (fun i => g (xs i)) (transpose (crossGram k xs train))) := rfl

theorem covariance_valid (k : Kernel X ℚ) (train : Vec X m) (noise : QMat m m) (g : X → QVec m)
    (hk : Valid k) (hr : IsPSD noise)
    (hg : ∀ (x : X) (j : Fin m), dot (g x) (fun i => innovation k train noise i j) = k x (train j)) :
    Valid (covariance k train g) := by
  intro n xs
  let x := joint k train noise xs
  let p := jointCovariance x
  let o : Pathwise.JointOperator ℚ (n+m) n m := ⟨targetSelect,observedSelect⟩
  let gainRows : QMat n m := fun i => g (xs i)
  have hp : IsPSD p := joint_psd _ _ _ _ hk hr
  have ha : Pathwise.cross p o.target o.target = gram k xs := joint_target x
  have hb : Pathwise.cross p o.observation o.observation = innovation k train noise := joint_observed x
  have hc : Pathwise.cross p o.target o.observation = crossGram k xs train := joint_cross x
  have hgain : mm gainRows (Pathwise.cross p o.observation o.observation) = Pathwise.cross p o.target o.observation := by
    rw [hb,hc]; funext i j; exact hg (xs i) j
  have he := Pathwise.residual_covariance p o gainRows hp.1 hgain
  rw [ha,hc] at he
  rw [covariance_gram,← he]
  exact Pathwise.residual_covariance_psd _ _ _ hp

theorem prepare_valid (k : Kernel X ℚ) (train : Vec X m) (noise : QMat m m) (post : Kernel X ℚ)
    (hk : Valid k) (hr : IsPSD noise) (h : prepare k train noise = some post) : Valid post := by
  obtain ⟨inv,hi,rfl⟩ := prepare_sound _ _ _ _ h
  apply covariance_valid _ _ noise _ hk hr
  intro x j
  have hm := gain_matrix k train inv (fun _ : Fin 1 => x)
  have he : mm (fun _ : Fin 1 => gain k train inv x) (innovation k train noise) = crossGram k (fun _ : Fin 1 => x) train := by
    rw [hm,mm_assoc,hi,mm_eye]
  exact congrFun (congrFun he 0) j

theorem prepare_interpolates (k : Kernel X ℚ) (train : Vec X m) (post : Kernel X ℚ)
    (h : prepare k train mzero = some post) (hk : Valid k) (x : X) (i : Fin m) : post x (train i) = 0 := by
  obtain ⟨inv,hi,rfl⟩ := prepare_sound _ _ _ _ h
  have hm := gain_matrix k train inv (fun _ : Fin 1 => x)
  have he : mm (fun _ : Fin 1 => gain k train inv x) (innovation k train mzero) = crossGram k (fun _ : Fin 1 => x) train := by
    rw [hm,mm_assoc,hi,mm_eye]
  have hv := congrFun (congrFun he 0) i
  change dot (gain k train inv x) (fun j => innovation k train mzero j i) = k x (train i) at hv
  have hs := (hk m train).1
  have ht : (fun j => innovation k train mzero j i) = fun j => k (train i) (train j) := by
    funext j
    simpa [innovation,madd,mzero,gram] using hs j i
  rw [ht] at hv
  simp [covariance,hv]

end AxiomGP.Kernels.Posterior
