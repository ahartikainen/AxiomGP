import AxiomGP.Foundations.Solve

/-! Finite partition plan for CPU/GPU batch dispatch, independent of actual
native execution. Every task has one typed owner; checked plans additionally
respect per-worker capacities. No runtime resource or scheduling optimality claim. -/
namespace AxiomGP.Interop.WorkPlan
open Linear BigOperators
variable {n w : Nat}
structure Plan (n w : Nat) where
  owner : Fin n → Fin w

def assigned (p : Plan n w) (worker : Fin w) : Finset (Fin n) := Finset.univ.filter (fun i => p.owner i = worker)

theorem assigned_iff (p : Plan n w) (j : Fin w) (i : Fin n) : i ∈ assigned p j ↔ p.owner i = j := by simp [assigned]

theorem assigned_unique (p : Plan n w) (i : Fin n) : ∃ j : Fin w, i ∈ assigned p j ∧
    ∀ k, i ∈ assigned p k → k=j := by
  refine ⟨p.owner i,(assigned_iff p _ _).2 rfl,?_⟩
  intro k hk; exact ((assigned_iff p _ _).1 hk).symm

def load (p : Plan n w) (bytes : Fin n → Nat) (j : Fin w) : Nat := ∑ i ∈ assigned p j, bytes i

def check (p : Plan n w) (bytes : Fin n → Nat) (capacity : Fin w → Nat) : Option (Plan n w) :=
  if ∀ j, load p bytes j ≤ capacity j then some p else none

theorem check_sound (p z : Plan n w) (bytes : Fin n → Nat) (capacity : Fin w → Nat)
    (h : check p bytes capacity = some z) : ∀ j, load z bytes j ≤ capacity j := by
  unfold check at h
  split at h
  next hv => injection h with hz; subst z; exact hv
  next _ => contradiction
end AxiomGP.Interop.WorkPlan
