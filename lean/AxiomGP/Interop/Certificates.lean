import AxiomGP.Interop.Operators
import Mathlib.Algebra.Order.Group.Abs

/-! Scoped deterministic error bounds. A metadata declaration is not a verified
bound. The exact-reference checker uses the actual endpoints and an absolute
componentwise (L-infinity) error criterion; statistical uncertainty, failure
probabilities and different norms are not conflated with this criterion. -/
namespace AxiomGP.Interop
open Linear

structure ErrorMetric where
  quantity : String
  unit : String
  deriving Repr, DecidableEq

inductive ErrorSource where
  | modelApproximation | discretization | iterativeSolve | floatingPoint | posteriorApproximation | composed
  deriving Repr, DecidableEq

structure VectorBound (n : Nat) where
  metric : ErrorMetric
  source : ErrorSource
  input : QVec n
  output : QVec n
  radius : ℚ

def VectorBound.Valid {n : Nat} (b : VectorBound n) : Prop :=
  0 ≤ b.radius ∧ ∀ i, |b.output i - b.input i| ≤ b.radius

instance {n : Nat} (b : VectorBound n) : Decidable b.Valid := by
  unfold VectorBound.Valid
  infer_instance

def checkBound {n : Nat} (b : VectorBound n) : Option (VectorBound n) :=
  if b.Valid then some b else none

theorem checkBound_sound {n : Nat} (b c : VectorBound n) (h : checkBound b = some c) : c = b ∧ c.Valid := by
  unfold checkBound at h
  split at h
  next hv => injection h with hz; subst c; exact ⟨rfl,hv⟩
  next _ => contradiction

/-- The two bounds must refer to the same quantity and units and to the same
intermediate numerical vector. The sum is a deterministic triangle bound.
The labels do not establish the physics or probability semantics of endpoints. -/
def combineBounds {n : Nat} (a b : VectorBound n) : Option (VectorBound n) :=
  if a.Valid ∧ b.Valid ∧ a.metric = b.metric ∧ (∀ i, a.output i = b.input i) then
    some ⟨a.metric, .composed, a.input, b.output, a.radius + b.radius⟩
  else none

theorem combineBounds_sound {n : Nat} (a b c : VectorBound n) (h : combineBounds a b = some c) :
    c.Valid ∧ c.metric = a.metric ∧ a.metric = b.metric ∧ c.input = a.input ∧ c.output = b.output ∧
    c.radius = a.radius + b.radius := by
  unfold combineBounds at h
  split at h
  next hv =>
    injection h with hz
    subst c
    refine ⟨⟨add_nonneg hv.1.1 hv.2.1.1, ?_⟩, rfl, hv.2.2.1, rfl, rfl, rfl⟩
    intro i
    change |b.output i - a.input i| ≤ a.radius + b.radius
    calc
      |b.output i - a.input i| ≤ |b.output i - b.input i| + |b.input i - a.input i| := abs_sub_le _ _ _
      _ ≤ b.radius + a.radius := by
        rw [← hv.2.2.2 i]
        exact add_le_add (by rw [hv.2.2.2 i]; exact hv.2.1.2 i) (hv.1.2 i)
      _ = a.radius + b.radius := add_comm _ _
  next _ => contradiction

/-- A request for a bound cannot be satisfied by a bound for another quantity
or unit, even if its numerical radius is smaller. -/
def boundFits {n : Nat} (metric : ErrorMetric) (budget : ℚ) (b : VectorBound n) : Bool :=
  decide (b.Valid ∧ b.metric = metric ∧ b.radius ≤ budget)

theorem boundFits_sound {n : Nat} (metric : ErrorMetric) (budget : ℚ) (b : VectorBound n)
    (h : boundFits metric budget b = true) :
    b.metric = metric ∧ 0 ≤ budget ∧ ∀ i, |b.output i - b.input i| ≤ budget := by
  have hv : b.Valid ∧ b.metric = metric ∧ b.radius ≤ budget := of_decide_eq_true h
  exact ⟨hv.2.1, le_trans hv.1.1 hv.2.2, fun i => le_trans (hv.1.2 i) hv.2.2⟩

end AxiomGP.Interop
