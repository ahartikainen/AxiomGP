import AxiomGP.Processes.HMM

/-! Forward/backward finite-state smoothing on supplied nonnegative observation
likelihoods. No state-space discretization or switching-Gaussian approximation. -/
namespace AxiomGP.Processes.HMM
open Linear BigOperators

def backwardStep {n : Nat} (k : MarkovKernel n) (likelihood next : QVec n) : QVec n :=
  mv k.transition (fun j => likelihood j * next j)

theorem backward_nonnegative {n : Nat} (k : MarkovKernel n) (likelihood next : QVec n)
    (hl : ∀ i, 0 ≤ likelihood i) (hn : ∀ i, 0 ≤ next i) : ∀ i, 0 ≤ backwardStep k likelihood next i := by
  intro i
  unfold backwardStep mv dot
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (k.nonnegative i j) (mul_nonneg (hl j) (hn j)))

def backward {n : Nat} (k : MarkovKernel n) (likelihoods : List (QVec n)) : QVec n :=
  likelihoods.foldr (backwardStep k) (fun _ => 1)

theorem backward_empty {n : Nat} (k : MarkovKernel n) : backward k [] = (fun _ => 1) := rfl

def smoothMass {n : Nat} (forwardMass backwardMass : QVec n) : Option (QVec n) :=
  if (∀ i, 0 ≤ forwardMass i) ∧ (∀ i, 0 ≤ backwardMass i) then
    normalize (fun i => forwardMass i * backwardMass i)
  else none

theorem smoothMass_valid {n : Nat} (forwardMass backwardMass p : QVec n)
    (h : smoothMass forwardMass backwardMass = some p) : (∑ i, p i) = 1 ∧ ∀ i, 0 ≤ p i := by
  unfold smoothMass at h
  split at h
  next _ => exact normalize_mass _ _ h
  next _ => contradiction

end AxiomGP.Processes.HMM
