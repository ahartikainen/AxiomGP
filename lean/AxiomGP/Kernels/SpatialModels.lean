import AxiomGP.Kernels.Parametric
import AxiomGP.Geostatistics.FiniteFields

/-! Independent-region covariance via the product with an input-indexed nugget.
This does not model continuous transitions across a partially permeable barrier. -/
namespace AxiomGP.Geostatistics.Fields
open AxiomGP.Kernels

theorem barrier_valid {X C : Type} [DecidableEq C] (region : X → C)
    (k : Kernel X ℝ) (hk : Valid k) : Valid (barrier region k) := by
  have h := product_valid k (pullback region (nugget 1)) hk
    (pullback_valid region _ (nugget_valid (X := C) 1 (by norm_num)))
  have he : product k (pullback region (nugget 1)) = barrier region k := by
    funext x y
    by_cases hxy : region x = region y <;> simp [product,pullback,nugget,barrier,hxy]
  rwa [he] at h

end AxiomGP.Geostatistics.Fields
