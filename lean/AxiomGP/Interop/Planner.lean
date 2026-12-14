import AxiomGP.Interop.Providers
import AxiomGP.Foundations.RankSolve

/-! Model-exactness, memory and claimed-error budget gate. This is a policy
reference, not proof of an external provider's accuracy or memory estimator. -/
namespace AxiomGP.Interop
open Linear

def rankNumerics : NumericalProvider := ⟨"axiomgp-rank-reference", "1", fun _ _ => solveConsistent⟩

structure Request where
  strictModel : Bool
  maxBytes : Nat
  maxError : Option ℚ

structure Candidate where
  solver : SolverContract
  bytes : Nat
  errorBound : Option ℚ

/-- Missing numerical error information fails a requested numerical budget. -/
def fitsError (budget bound : Option ℚ) : Bool :=
  match budget, bound with
  | none, _ => true
  | some maxErr, some err => decide (0 ≤ err ∧ err ≤ maxErr)
  | some _, none => false

def eligible (r : Request) (c : Candidate) : Bool :=
  permitted r.strictModel c.solver && decide (c.bytes ≤ r.maxBytes) && fitsError r.maxError c.errorBound

def choose (r : Request) (candidates : List Candidate) : Option Candidate := candidates.find? (eligible r)

theorem choose_eligible (r : Request) (candidates : List Candidate) (c : Candidate)
    (h : choose r candidates = some c) : eligible r c = true := by
  exact List.find?_some h

theorem eligible_memory (r : Request) (c : Candidate) (h : eligible r c = true) : c.bytes ≤ r.maxBytes := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem eligible_error (r : Request) (c : Candidate) (b : ℚ)
    (hr : r.maxError = some b) (h : eligible r c = true) : ∃ e, c.errorBound = some e ∧ 0 ≤ e ∧ e ≤ b := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := h.2
  rw [hr] at he
  cases hc : c.errorBound with
  | none => simp [fitsError, hc] at he
  | some e =>
    refine ⟨e, rfl, ?_⟩
    simpa [fitsError, hc] using he

end AxiomGP.Interop
