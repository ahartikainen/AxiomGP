import AxiomGP.Kernels.Core
import AxiomGP.Foundations.Algebra

/-! Finite independent latent kernels with spatially varying output loadings.
Works over exact rationals as well as reals, and does not require the separate
latent kernels to have a shared feature basis. -/
namespace AxiomGP.Kernels.Coregionalization
open Linear BigOperators
variable {X Y R : Type} [CommRing R]

def weighted (load : X → R) (k : Kernel X R) : Kernel X R :=
  fun x y => load x * k x y * load y

theorem weighted_valid [LinearOrder R] [IsStrictOrderedRing R] (load : X → R) (k : Kernel X R) (h : Valid k) : Valid (weighted load k) := by
  intro n xs
  have he : gram (weighted load k) xs = mm (mm (diag (fun i => load (xs i))) (gram k xs))
      (transpose (diag (fun i => load (xs i)))) := by
    funext i j
    simp [gram,weighted,mm,diag,transpose,ite_mul,mul_ite]
  rw [he]
  exact congruence_psd (h n xs) _

def latentSum {I : Type} (s : Finset I) (ks : I → Kernel X R) : Kernel X R :=
  fun x y => ∑ i ∈ s, ks i x y

theorem latentSum_valid [LinearOrder R] [IsStrictOrderedRing R] {I : Type} (s : Finset I) (ks : I → Kernel X R)
    (h : ∀ i ∈ s, Valid (ks i)) : Valid (latentSum s ks) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n xs
    have he : gram (latentSum (∅ : Finset I) ks) xs = mzero := by funext i j; simp [gram,latentSum,mzero]
    rw [he]; exact psd_zero
  | insert i s hi ih =>
    have he : latentSum (insert i s) ks = sum (ks i) (latentSum s ks) := by
      funext x y; simp [latentSum,sum,Finset.sum_insert hi]
    rw [he]
    exact sum_valid (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Linear model of coregionalization with arbitrary input-dependent signed
loadings. Output labels may be repeated or missing. -/
def model {p : Nat} (warp : X → Y) (loading : X → Vec R p) (ks : Fin p → Kernel Y R) : Kernel X R :=
  latentSum Finset.univ (fun j => weighted (fun x => loading x j) (fun x y => ks j (warp x) (warp y)))

theorem model_valid [LinearOrder R] [IsStrictOrderedRing R] {p : Nat} (warp : X → Y) (loading : X → Vec R p) (ks : Fin p → Kernel Y R)
    (h : ∀ j, Valid (ks j)) : Valid (model warp loading ks) := by
  apply latentSum_valid
  intro j _
  apply weighted_valid
  intro n xs
  exact h j n (fun i => warp (xs i))

theorem model_diagonal {p : Nat} (warp : X → Y) (loading : X → Vec R p) (ks : Fin p → Kernel Y R)
    (x : X) : model warp loading ks x x = ∑ j, (loading x j)^2 * ks j (warp x) (warp x) := by
  simp only [model,latentSum,weighted]
  apply Finset.sum_congr rfl
  intro j _; ring

theorem model_zeroLoading {p : Nat} (warp : X → Y) (loading : X → Vec R p) (ks : Fin p → Kernel Y R)
    (x y : X) (h : loading x = vzero) : model warp loading ks x y = 0 := by
  simp [model,latentSum,weighted,h,vzero]

theorem model_commonKernel {p : Nat} (warp : X → Y) (loading : X → Vec R p) (k : Kernel Y R)
    (x y : X) : model warp loading (fun _ => k) x y = k (warp x) (warp y) * dot (loading x) (loading y) := by
  simp only [model,latentSum,weighted,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _; ring

end AxiomGP.Kernels.Coregionalization
