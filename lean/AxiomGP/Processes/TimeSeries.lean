import AxiomGP.Processes.FiniteDynamics
import Mathlib.Tactic.FieldSimp

/-! Exact supplied-innovation time series, fractional differencing and renewal
reference. The truncated coefficients do not assert ARFIMA stationarity. -/
namespace AxiomGP.Processes.TimeSeries
open Linear BigOperators
variable {n p q : Nat}

def arma (ar : QVec p) (ma : QVec q) (past : QVec p) (innovations : QVec q) (drift eps : ℚ) : ℚ :=
  drift + dot ar past + dot ma innovations + eps

theorem arma_no_history (drift eps : ℚ) : arma (fun (_ : Fin 0) => 0) (fun (_ : Fin 0) => 0)
    (fun _ => 0) (fun _ => 0) drift eps = drift+eps := by simp [arma,dot]

def fractionalCoeff (d : ℚ) : Nat → ℚ
  | 0 => 1
  | k+1 => fractionalCoeff d k * ((k:ℚ)-d)/((k:ℚ)+1)

theorem fractionalCoeff_zero (d : ℚ) : fractionalCoeff d 0 = 1 := rfl

theorem fractionalCoeff_recurrence (d : ℚ) (k : Nat) :
    fractionalCoeff d (k+1) * ((k:ℚ)+1) = fractionalCoeff d k * ((k:ℚ)-d) := by
  rw [fractionalCoeff]
  have h : (k:ℚ)+1 ≠ 0 := by positivity
  field_simp

def fractionalFilter (d : ℚ) (history : QVec n) : ℚ := ∑ i, fractionalCoeff d i.val * history i

def renewal (t : ℚ) : List ℚ → Option (List ℚ)
  | [] => some []
  | w::ws => if w <= 0 then none else do
      let rest ← renewal (t+w) ws
      pure ((t+w)::rest)

theorem renewal_length (t : ℚ) (ws out : List ℚ) (h : renewal t ws = some out) : out.length = ws.length := by
  induction ws generalizing t out with
  | nil => simp [renewal] at h; subst out; rfl
  | cons w ws ih =>
    simp only [renewal] at h
    split at h
    next _ => contradiction
    next _ =>
      cases hr : renewal (t+w) ws with
      | none => simp [hr] at h
      | some r =>
        simp only [hr] at h
        injection h with he; subst out
        simp [ih _ _ hr]

/-- Brownian bridge between fixed endpoints, with independent increment
variance rate. The reference returns conditional moments, not a random draw. -/
def bridge (left right elapsed total varianceRate : ℚ) : Option (ℚ × ℚ) :=
  if 0 < total ∧ 0 ≤ elapsed ∧ elapsed ≤ total ∧ 0 ≤ varianceRate then
    some (left+(right-left)*elapsed/total, varianceRate*elapsed*(total-elapsed)/total)
  else none

theorem bridge_variance (a b t h v : ℚ) (z : ℚ × ℚ) (hz : bridge a b t h v = some z) : 0 ≤ z.2 := by
  unfold bridge at hz
  split at hz
  next hv =>
    injection hz with he; subst z
    exact div_nonneg (mul_nonneg (mul_nonneg hv.2.2.2 hv.2.1) (sub_nonneg.mpr hv.2.2.1)) hv.1.le
  next _ => contradiction

theorem bridge_endpoints (a b h v : ℚ) (hh : 0 < h) (hv : 0 ≤ v) :
    bridge a b 0 h v = some (a,0) ∧ bridge a b h h v = some (b,0) := by
  constructor
  · simp [bridge,hh,hh.le,hv]
  · simp [bridge,hh,hh.le,hv,ne_of_gt hh]

/-- First-order conservative finite-state forward equation with CFL check. -/
def forwardEquation (q : FiniteDynamics.Generator n) (dt : ℚ) (mass : QVec n) : Option (QVec n) := do
  let k ← FiniteDynamics.eulerKernel q dt
  pure (propagate k mass)

theorem forwardEquation_mass (q : FiniteDynamics.Generator n) (dt : ℚ) (mass z : QVec n)
    (hp : ∀ i, 0 ≤ mass i) (h : forwardEquation q dt mass = some z) :
    (∑ i, z i) = (∑ i, mass i) ∧ ∀ i, 0 ≤ z i := by
  unfold forwardEquation at h
  cases hk : FiniteDynamics.eulerKernel q dt with
  | none => simp [hk] at h
  | some k =>
    simp only [hk] at h
    injection h with hz; subst z
    exact ⟨propagate_mass k mass,propagate_nonnegative k mass hp⟩
end AxiomGP.Processes.TimeSeries
