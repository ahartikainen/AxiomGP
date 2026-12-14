import AxiomGP.Interop.Differentiation
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Model-oracle contracts: distinguish executable rational algebra from real
Frechet derivative semantics. Finite smooth objectives do not cover log-zero
or nonsmooth boundaries; those require explicit domain conventions. -/
namespace AxiomGP.Interop
open Linear

structure SmoothObjective (n : Nat) where
  value : Vec ℝ n → ℝ
  domain : Vec ℝ n → Prop
  derivative : Vec ℝ n → (Vec ℝ n →L[ℝ] ℝ)
  derivative_sound : ∀ x, domain x → HasFDerivAt value (derivative x) x

def SmoothObjective.add {n : Nat} (a b : SmoothObjective n) : SmoothObjective n where
  value := fun x => a.value x + b.value x
  domain := fun x => a.domain x ∧ b.domain x
  derivative := fun x => a.derivative x + b.derivative x
  derivative_sound := fun x h => (a.derivative_sound x h.1).add (b.derivative_sound x h.2)

theorem smooth_add_derivative {n : Nat} (a b : SmoothObjective n) (x : Vec ℝ n)
    (ha : a.domain x) (hb : b.domain x) :
    HasFDerivAt (fun z => a.value z + b.value z) (a.derivative x + b.derivative x) x :=
  (a.add b).derivative_sound x ⟨ha,hb⟩

/-- Independent log-density contributions can be combined without an AD or
sampling implementation. Failure or missing derivative propagates. -/
def addObjective {n : Nat} (a b : Objective n) : Objective n where
  value := fun x => do
    let va ← a.value x
    let vb ← b.value x
    pure (va + vb)
  gradient := fun x => do
    let ga ← a.gradient x
    let gb ← b.gradient x
    pure (vadd ga gb)
  hessian := do
    let ha ← a.hessian
    let hb ← b.hessian
    pure (fun x => do
      let a ← ha x
      let b ← hb x
      pure (madd a b))

theorem addObjective_value {n : Nat} (a b : Objective n) (x : QVec n) (v : ℚ)
    (h : (addObjective a b).value x = some v) :
    ∃ va vb, a.value x = some va ∧ b.value x = some vb ∧ v = va + vb := by
  unfold addObjective at h
  dsimp only at h
  cases ha : a.value x with
  | none => simp [ha] at h
  | some va =>
    simp [ha] at h
    cases hb : b.value x with
    | none => simp [hb] at h
    | some vb => simp [hb] at h; exact ⟨va,vb,rfl,rfl,h.symm⟩

theorem addObjective_gradient {n : Nat} (a b : Objective n) (x g : QVec n)
    (h : (addObjective a b).gradient x = some g) :
    ∃ ga gb, a.gradient x = some ga ∧ b.gradient x = some gb ∧ g = vadd ga gb := by
  unfold addObjective at h
  dsimp only at h
  cases ha : a.gradient x with
  | none => simp [ha] at h
  | some ga =>
    simp [ha] at h
    cases hb : b.gradient x with
    | none => simp [hb] at h
    | some gb => simp [hb] at h; exact ⟨ga,gb,rfl,rfl,h.symm⟩

theorem addObjective_missing_hessian {n : Nat} (a b : Objective n)
    (h : a.hessian = none ∨ b.hessian = none) : (addObjective a b).hessian = none := by
  rcases h with ha | hb
  · simp [addObjective, ha]
  · cases hh : a.hessian <;> simp [addObjective, hh, hb]

/-- Query the inference-facing latent oracle at supplied parameters, then
validate the canonical reconstruction independently. -/
def reconstructAt (p : NumericalProvider) {n m : Nat} (model : LatentGaussianProvider n m)
    (theta : QVec n) : Option (Moments ℚ m) := do
  let g ← model.conditional theta
  reconstructCanonical p g

theorem reconstructAt_sound (p : NumericalProvider) {n m : Nat} (model : LatentGaussianProvider n m)
    (theta : QVec n) (z : Moments ℚ m) (h : reconstructAt p model theta = some z) :
    ∃ g, model.conditional theta = some g ∧ mv g.precision z.mean = g.information ∧
      mm g.precision z.covariance = eye ∧ mm z.covariance g.precision = eye ∧ IsPSD z.covariance := by
  unfold reconstructAt at h
  cases hg : model.conditional theta with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h
    exact ⟨g,rfl,reconstructCanonical_sound p g z h⟩

end AxiomGP.Interop
