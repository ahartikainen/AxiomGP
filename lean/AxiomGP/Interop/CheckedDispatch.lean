import AxiomGP.Interop.Compatibility
import AxiomGP.Interop.Providers

/-! Round 014: provider dispatch with independent exact residual checking.
An offered capability or proof level never bypasses checking returned results.
Provider identities are metadata; callers must authenticate actual backends. -/
namespace AxiomGP.Interop.CheckedDispatch
open Linear
variable {n m : Nat}

structure OfferedSolver where
  metadata : ProviderCandidate
  backend : NumericalProvider

/-- Match backend identity to advertised library and revision labels. -/
def eligible (r : ProviderRequest) (s : OfferedSolver) : Bool :=
  providerEligible r s.metadata && decide (s.metadata.identity.library = s.backend.name ∧
    s.metadata.identity.revision = s.backend.version)

structure Result (n m : Nat) where
  solution : QMat n m
  candidate : ProviderCandidate

/-- Try providers in preference order; a failing or inaccurate provider is skipped. -/
def dispatch (r : ProviderRequest) (a : QMat n n) (b : QMat n m) : List OfferedSolver → Option (Result n m)
  | [] => none
  | s::ss => if eligible r s then
      match checkedSolve s.backend a b with
      | some x => some ⟨x,s.metadata⟩
      | none => dispatch r a b ss
    else dispatch r a b ss

theorem dispatch_sound (r : ProviderRequest) (a : QMat n n) (b : QMat n m) (ss : List OfferedSolver)
    (z : Result n m) (h : dispatch r a b ss = some z) :
    mm a z.solution = b ∧ providerEligible r z.candidate = true := by
  induction ss with
  | nil => simp [dispatch] at h
  | cons s ss ih =>
    unfold dispatch at h
    split at h
    next he =>
      cases hs : checkedSolve s.backend a b with
      | none => simp only [hs] at h; exact ih h
      | some x =>
        simp only [hs] at h
        injection h with hz; subst z
        have hv : providerEligible r s.metadata = true := by
          simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at he
          exact he.1
        exact ⟨checkedProvider_residual _ _ _ _ hs,hv⟩
    next _ => exact ih h

end AxiomGP.Interop.CheckedDispatch
