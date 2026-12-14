import AxiomGP.Foundations.Moments
import AxiomGP.Kernels.Core

/-! Validated finite-dimensional Gaussian model parameters. This is the parameter
specification, not a constructed probability measure. The Mathlib Gaussian-law
bridge and disintegration theorem are explicit later proof obligations. -/
namespace AxiomGP
open Linear
structure GaussianSpec (n : Nat) where
  moments : Moments ℝ n
  valid : IsPSD moments.covariance

namespace GaussianSpec

def transform {n m : Nat} (g : GaussianSpec n) (a : Mat ℝ m n) (b : Vec ℝ m)
    (q : Mat ℝ m m) (hq : IsPSD q) : GaussianSpec m :=
  ⟨Moments.transform g.moments a b q, Moments.transform_psd g.moments a b q g.valid hq⟩

end GaussianSpec

/-- A projectively intended Gaussian-process parameter specification. Consistency
and existence of the actual process law must still be established. -/
structure GaussianProcessSpec (X : Type) where
  mean : X → ℝ
  kernel : Kernels.Kernel X ℝ
  valid : Kernels.Valid kernel

namespace GaussianProcessSpec

def finiteMarginal {X : Type} {n : Nat} (s : GaussianProcessSpec X) (points : Vec X n) : GaussianSpec n :=
  ⟨⟨fun i => s.mean (points i), Kernels.gram s.kernel points⟩, s.valid n points⟩

end GaussianProcessSpec
end AxiomGP
