import AxiomGP.Interop.Certificates
import AxiomGP.Interop.Planner

/-! Version, capability and provenance checks for future adapters. These are
fail-closed reference checks on supplied metadata; no cryptographic attestation,
proof replay, semantic versioning guarantee or native ABI verification. -/
namespace AxiomGP.Interop

inductive Capability where
  | solve | apply | adjoint | gradient | hessian | marginalObjective | latentReconstruction
  | meshConnectivity | barycentricWeights | randomWords | stridedRead
  deriving Repr, DecidableEq

structure ContractVersion where
  contractId : String
  major : Nat
  minor : Nat
  deriving Repr, DecidableEq

structure ContractOffer where
  version : ContractVersion
  capabilities : List Capability
  deriving Repr

structure ContractRequest where
  version : ContractVersion
  required : List Capability
  deriving Repr

/-- Exact contract identity/major, minimum minor and every requested feature.
Minor version compatibility is an explicit protocol convention, not a proof
that an arbitrary library follows that convention. -/
def compatible (req : ContractRequest) (offer : ContractOffer) : Bool :=
  decide (req.version.contractId = offer.version.contractId ∧ req.version.major = offer.version.major ∧
    req.version.minor ≤ offer.version.minor ∧ ∀ c ∈ req.required, c ∈ offer.capabilities)

theorem compatible_sound (req : ContractRequest) (offer : ContractOffer) (h : compatible req offer = true) :
    req.version.contractId = offer.version.contractId ∧ req.version.major = offer.version.major ∧
    req.version.minor ≤ offer.version.minor ∧ ∀ c ∈ req.required, c ∈ offer.capabilities := of_decide_eq_true h

structure ProviderIdentity where
  library : String
  revision : String
  buildFingerprint : String
  deriving Repr, DecidableEq

/-- Exact identity of a proof scope and its manifest, separate from a reported level. -/
structure EvidenceKey where
  provider : ProviderIdentity
  scope : String
  manifestFingerprint : String
  deriving Repr, DecidableEq

inductive ReportedLevel where
  | l0 | l1 | l2 | l3 | l4
  deriving Repr, DecidableEq

def ReportedLevel.rank : ReportedLevel → Nat
  | .l0 => 0 | .l1 => 1 | .l2 => 2 | .l3 => 3 | .l4 => 4

structure EvidenceReceipt where
  key : EvidenceKey
  level : ReportedLevel
  auditPassed : Bool
  deriving Repr

/-- Checks metadata equality and reported level only. Authenticating the
receipt and verifying its theorem set remain independent obligations. -/
def receiptMatches (expected : EvidenceKey) (minimum : ReportedLevel) (r : EvidenceReceipt) : Bool :=
  decide (r.key = expected ∧ minimum.rank ≤ r.level.rank) && r.auditPassed

theorem receiptMatches_sound (expected : EvidenceKey) (minimum : ReportedLevel) (r : EvidenceReceipt)
    (h : receiptMatches expected minimum r = true) :
    r.key = expected ∧ minimum.rank ≤ r.level.rank ∧ r.auditPassed = true := by
  simp only [receiptMatches, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

/-- Use a qualified error claim for policy negotiation, not a bare number.
It is still a declared bound until independently checked against the model. -/
structure DeclaredBound where
  metric : ErrorMetric
  radius : ℚ
  deriving Repr

structure ProviderCandidate where
  identity : ProviderIdentity
  offer : ContractOffer
  solver : SolverContract
  bytes : Nat
  error : Option DeclaredBound
  deriving Repr

structure ProviderRequest where
  contract : ContractRequest
  strictModel : Bool
  maxBytes : Nat
  errorBudget : Option DeclaredBound
  deriving Repr

def declaredFits (budget claim : Option DeclaredBound) : Bool :=
  match budget, claim with
  | none, _ => true
  | some b, some c => decide (c.metric = b.metric ∧ 0 ≤ c.radius ∧ c.radius ≤ b.radius)
  | some _, none => false

theorem declaredFits_sound (budget : DeclaredBound) (claim : Option DeclaredBound)
    (h : declaredFits (some budget) claim = true) :
    ∃ c, claim = some c ∧ c.metric = budget.metric ∧ 0 ≤ c.radius ∧ c.radius ≤ budget.radius := by
  cases claim with
  | none => simp [declaredFits] at h
  | some c => exact ⟨c,rfl,of_decide_eq_true h⟩

def providerEligible (r : ProviderRequest) (c : ProviderCandidate) : Bool :=
  compatible r.contract c.offer && permitted r.strictModel c.solver &&
    decide (c.bytes ≤ r.maxBytes) && declaredFits r.errorBudget c.error

def chooseProvider (r : ProviderRequest) (cs : List ProviderCandidate) : Option ProviderCandidate :=
  cs.find? (providerEligible r)

theorem chooseProvider_sound (r : ProviderRequest) (cs : List ProviderCandidate) (c : ProviderCandidate)
    (h : chooseProvider r cs = some c) :
    compatible r.contract c.offer = true ∧ permitted r.strictModel c.solver = true ∧
    c.bytes ≤ r.maxBytes ∧ declaredFits r.errorBudget c.error = true := by
  have he : providerEligible r c = true := List.find?_some h
  simp only [providerEligible, Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨he.1.1.1,he.1.1.2,he.1.2,he.2⟩

end AxiomGP.Interop
