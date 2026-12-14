import AxiomGP.Interop.Operators
import AxiomGP.Interop.Planner
import AxiomGP.Foundations.ConditioningIdentities
import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.Factorization

/-! Actual provider consumption in the rational GP/latent Gaussian reference.
Successful results are checked against the model equations, not provider labels. -/
namespace AxiomGP.Interop
open Linear

def checkedSolveVec (provider : NumericalProvider) {n : Nat} (a : QMat n n) (b : QVec n) : Option (QVec n) := do
  let x ← checkedSolve provider a (fun i (_ : Fin 1) => b i)
  pure (fun i => x i 0)

theorem checkedSolveVec_sound (provider : NumericalProvider) {n : Nat} (a : QMat n n)
    (b x : QVec n) (h : checkedSolveVec provider a b = some x) : mv a x = b := by
  unfold checkedSolveVec at h
  cases hs : checkedSolve provider a (fun i (_ : Fin 1) => b i) with
  | none => simp [hs] at h
  | some z =>
    simp [hs] at h
    subst x
    have he := checkedProvider_residual provider a _ z hs
    funext i
    exact congrFun (congrFun he i) 0

def providerGain (provider : NumericalProvider) {n m : Nat} (s : QMat m m) (c : QMat n m) :
    Option (QMat n m) := do
  let z ← checkedSolve provider (transpose s) (transpose c)
  pure (transpose z)

theorem providerGain_sound (provider : NumericalProvider) {n m : Nat} (s : QMat m m) (c g : QMat n m)
    (h : providerGain provider s c = some g) : mm g s = c := by
  unfold providerGain at h
  cases hs : checkedSolve provider (transpose s) (transpose c) with
  | none => simp [hs] at h
  | some z =>
    simp [hs] at h
    subst g
    have he := congrArg transpose (checkedProvider_residual provider _ _ z hs)
    simpa only [transpose_mm, transpose_transpose] using he

/-- Includes a support solve so a provider returning solutions to a singular
system cannot silently accept an incompatible observation. -/
def conditionWith (provider : NumericalProvider) {n m : Nat} (x : JointMoments ℚ n m) (y : QVec m) :
    Option (Conditioning.SupportedResult n m) := do
  let s := x.observed.covariance
  let d := vsub y x.observed.mean
  let w ← checkedSolveVec provider s d
  let g ← providerGain provider s x.cross
  pure ⟨⟨⟨vadd x.target.mean (mv g d), msub x.target.covariance (mm g (transpose x.cross))⟩,
    g, d, s⟩, w⟩

theorem conditionWith_sound (provider : NumericalProvider) {n m : Nat} (x : JointMoments ℚ n m)
    (y : QVec m) (z : Conditioning.SupportedResult n m) (h : conditionWith provider x y = some z) :
    mv x.observed.covariance z.supportWitness = vsub y x.observed.mean ∧
    mm z.result.gain x.observed.covariance = x.cross ∧
    z.result.posterior.mean = vadd x.target.mean (mv z.result.gain (vsub y x.observed.mean)) ∧
    z.result.posterior.covariance = msub x.target.covariance (mm z.result.gain (transpose x.cross)) := by
  unfold conditionWith at h
  cases hw : checkedSolveVec provider x.observed.covariance (vsub y x.observed.mean) with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    cases hg : providerGain provider x.observed.covariance x.cross with
    | none => simp [hg] at h
    | some g =>
      simp [hg] at h
      subst z
      exact ⟨checkedSolveVec_sound provider _ _ _ hw, providerGain_sound provider _ _ _ hg, rfl, rfl⟩

theorem conditionWith_provider_independent (p q : NumericalProvider) {n m : Nat} (x : JointMoments ℚ n m)
    (y : QVec m) (a b : Conditioning.SupportedResult n m) (hs : IsSymmetric x.observed.covariance)
    (ha : conditionWith p x y = some a) (hb : conditionWith q x y = some b) :
    a.result.posterior = b.result.posterior := by
  obtain ⟨hwa, hga, hma, hca⟩ := conditionWith_sound p x y a ha
  obtain ⟨_, hgb, hmb, hcb⟩ := conditionWith_sound q x y b hb
  have hm := Conditioning.supported_mean_invariant _ _ _ _ _ _ hga hgb hwa
  have hc := Conditioning.supported_covariance_invariant _ _ _ _ hs hga hgb
  cases hpa : a.result.posterior
  cases hpb : b.result.posterior
  simp_all

theorem conditionWith_linear_psd (p : NumericalProvider) {n m : Nat} (x : Moments ℚ n)
    (o : LinearObservation ℚ n m) (y : QVec m) (z : Conditioning.SupportedResult n m)
    (hp : IsPSD x.covariance) (hr : IsPSD o.noise)
    (h : conditionWith p (JointMoments.linear x o) y = some z) : IsPSD z.result.posterior.covariance := by
  obtain ⟨_, hg, _, hc⟩ := conditionWith_sound p _ y z h
  rw [hc]
  exact Conditioning.subtractive_psd x.covariance o.operator o.noise z.result.gain hp hr hg

/-- The AxiomInfer-facing canonical reconstruction uses a checked SPD factor,
checked mean residual and two-sided inverse. No posterior-law or RNG claim. -/
def reconstructCanonical (p : NumericalProvider) {n : Nat} (g : GMRF.Canonical n) : Option (Moments ℚ n) := do
  let _ ← ldl g.precision
  let x ← checkedSolveVec p g.precision g.information
  let raw ← checkedSolve p g.precision eye
  let c ← checkInverse g.precision raw
  pure ⟨x,c⟩

theorem reconstructCanonical_sound (p : NumericalProvider) {n : Nat} (g : GMRF.Canonical n)
    (z : Moments ℚ n) (h : reconstructCanonical p g = some z) :
    mv g.precision z.mean = g.information ∧ mm g.precision z.covariance = eye ∧
    mm z.covariance g.precision = eye ∧ IsPSD z.covariance := by
  unfold reconstructCanonical at h
  cases hf : ldl g.precision with
  | none => simp [hf] at h
  | some f =>
    simp [hf] at h
    cases hx : checkedSolveVec p g.precision g.information with
    | none => simp [hx] at h
    | some x =>
      simp [hx] at h
      cases hr : checkedSolve p g.precision eye with
      | none => simp [hr] at h
      | some raw =>
        simp [hr] at h
        cases hc : checkInverse g.precision raw with
        | none => simp [hc] at h
        | some c =>
          simp [hc] at h
          subst z
          obtain ⟨hab,hba⟩ := checkInverse_sound _ _ _ hc
          have hp := ldl_psd _ _ hf
          have ht := two_sided_inverse_symmetric _ _ hp.1 hab hba
          have hcov := congruence_psd hp c
          rw [hba, eye_mm, ht] at hcov
          exact ⟨checkedSolveVec_sound p _ _ _ hx, hab, hba, hcov⟩

end AxiomGP.Interop
