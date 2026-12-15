import AxiomGP.Kernels.FiniteCombinations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Round 017/021. Finite spectral and directional mixtures. These are valid
kernels for any specified directions/frequencies; approximation of a target
spectral density and stochastic simulation error are separate obligations. -/
namespace AxiomGP.Kernels
open Linear BigOperators

/-- Finite supplied sine/cosine features (also executable with rational input). -/
def pairedFeature {X R : Type} [CommSemiring R] (cosine sine : X → R) : Kernel X R :=
  feature (fun x (i : Fin 2) => if i = 0 then cosine x else sine x)

theorem pairedFeature_valid {X R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (cosine sine : X → R) : Valid (pairedFeature cosine sine) := feature_valid _

noncomputable def cosineMode {X : Type} (phase : X → ℝ) : Kernel X ℝ :=
  pairedFeature (fun x => Real.cos (phase x)) (fun x => Real.sin (phase x))

theorem cosineMode_valid {X : Type} (phase : X → ℝ) : Valid (cosineMode phase) := pairedFeature_valid _ _

theorem cosineMode_value {X : Type} (phase : X → ℝ) (x y : X) :
    cosineMode phase x y = Real.cos (phase x - phase y) := by
  simp [cosineMode, pairedFeature, feature, dot, Fin.sum_univ_succ, Real.cos_sub]

noncomputable def spectralMixture {I X : Type} (s : Finset I) (w : I → ℝ)
    (phase : I → X → ℝ) : Kernel X ℝ := finiteMixture s w (fun i => cosineMode (phase i))

theorem spectralMixture_valid {I X : Type} (s : Finset I) (w : I → ℝ)
    (phase : I → X → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) : Valid (spectralMixture s w phase) :=
  finiteMixture_valid _ _ _ hw (fun i _ => cosineMode_valid (phase i))

noncomputable def directionalMixture {I X : Type} (s : Finset I) (w : I → ℝ)
    (projection : I → X → ℝ) (k : I → Kernel ℝ ℝ) : Kernel X ℝ :=
  finiteMixture s w (fun i => pullback (projection i) (k i))

theorem directionalMixture_valid {I X : Type} (s : Finset I) (w : I → ℝ)
    (projection : I → X → ℝ) (k : I → Kernel ℝ ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hk : ∀ i ∈ s, Valid (k i)) : Valid (directionalMixture s w projection k) :=
  finiteMixture_valid _ _ _ hw (fun i hi => pullback_valid _ _ (hk i hi))

/-- Covariance tapering is a Schur product, not an arbitrary distance cutoff. -/
def taper {X R : Type} [Mul R] (k t : Kernel X R) : Kernel X R := product k t

theorem taper_valid {X : Type} (k t : Kernel X ℝ) (hk : Valid k) (ht : Valid t) : Valid (taper k t) :=
  product_valid _ _ hk ht

end AxiomGP.Kernels
