import AxiomGP.Kernels.Positive

/-! Weighted finite sums and separable products. A spectral mixture, additive
model, and tensor-product spatial kernel can all reuse these constructions. -/
namespace AxiomGP.Kernels
open BigOperators Linear

def finiteMixture {I X R : Type} [CommSemiring R] (s : Finset I) (w : I → R)
    (ks : I → Kernel X R) : Kernel X R := fun x y => ∑ i ∈ s, w i * ks i x y

theorem finiteMixture_valid {I X : Type} (s : Finset I) (w : I → ℝ)
    (ks : I → Kernel X ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hk : ∀ i ∈ s, Valid (ks i)) :
    Valid (finiteMixture s w ks) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : finiteMixture (∅ : Finset I) w ks = constant 0 := by
      funext x y; simp [finiteMixture, constant]
    rw [he]
    exact constant_valid 0 le_rfl
  | insert i s hi ih =>
    have hv := sum_valid (scale_valid (w i) (ks i) (hw i (Finset.mem_insert_self _ _))
      (hk i (Finset.mem_insert_self _ _)))
      (ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)) (fun j hj => hk j (Finset.mem_insert_of_mem hj)))
    have he : sum (scale (w i) (ks i)) (finiteMixture s w ks) = finiteMixture (insert i s) w ks := by
      funext x y
      simp [sum, scale, finiteMixture, Finset.sum_insert hi]
    rwa [he] at hv

def finiteProduct {I X R : Type} [CommMonoid R] (s : Finset I) (ks : I → Kernel X R) : Kernel X R :=
  fun x y => ∏ i ∈ s, ks i x y

theorem finiteProduct_valid {I X : Type} (s : Finset I) (ks : I → Kernel X ℝ)
    (hk : ∀ i ∈ s, Valid (ks i)) : Valid (finiteProduct s ks) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : finiteProduct (∅ : Finset I) ks = constant 1 := by
      funext x y; simp [finiteProduct, constant]
    rw [he]
    exact constant_valid 1 (by norm_num)
  | insert i s hi ih =>
    have h := product_valid (ks i) (finiteProduct s ks) (hk i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hk j (Finset.mem_insert_of_mem hj)))
    have he : product (ks i) (finiteProduct s ks) = finiteProduct (insert i s) ks := by
      funext x y; simp [product, finiteProduct, Finset.prod_insert hi]
    rwa [he] at h

/-- Products of one-dimensional kernels on separate coordinates. No claim is
made that substituting Euclidean distance into a 1D kernel preserves PSD. -/
def separable {R : Type} [CommMonoid R] {d : Nat} (ks : Fin d → Kernel R R) : Kernel (Vec R d) R :=
  finiteProduct Finset.univ (fun i => pullback (fun x : Vec R d => x i) (ks i))

theorem separable_valid {d : Nat} (ks : Fin d → Kernel ℝ ℝ) (hk : ∀ i, Valid (ks i)) : Valid (separable ks) :=
  finiteProduct_valid _ _ (fun i _ => pullback_valid _ _ (hk i))

end AxiomGP.Kernels
