import AxiomGP.Processes.HMM
import AxiomGP.Foundations.Algebra
import Mathlib.Tactic.FieldSimp

/-! Round 011: finite-state generators, switching mixtures and conditional
variance recursions. CTMC Euler steps are discrete approximations, not exp(dtQ). -/
namespace AxiomGP.Processes.FiniteDynamics
open Linear BigOperators
variable {n : Nat}

structure Generator (n : Nat) where
  rates : QMat n n
  offDiagonal : ∀ i j, i ≠ j → 0 ≤ rates i j
  rowZero : ∀ i, ∑ j, rates i j = 0

def eulerMatrix (q : QMat n n) (dt : ℚ) : QMat n n := madd eye (mscale dt q)

theorem euler_rowMass (q : Generator n) (dt : ℚ) (i : Fin n) :
    ∑ j, eulerMatrix q.rates dt i j = 1 := by
  simp only [eulerMatrix, madd, mscale, Finset.sum_add_distrib, ← Finset.mul_sum, q.rowZero, mul_zero, add_zero]
  simp [eye, diag]

theorem euler_nonnegative (q : Generator n) (dt : ℚ) (hd : 0 ≤ dt)
    (hc : ∀ i, 0 ≤ 1 + dt * q.rates i i) : ∀ i j, 0 ≤ eulerMatrix q.rates dt i j := by
  intro i j
  by_cases hij : i = j
  · subst j; simpa [eulerMatrix, madd, mscale, eye, diag] using hc i
  · simpa [eulerMatrix, madd, mscale, eye, diag, hij] using mul_nonneg hd (q.offDiagonal i j hij)

def eulerKernel (q : Generator n) (dt : ℚ) : Option (MarkovKernel n) :=
  if h : 0 ≤ dt ∧ (∀ i, 0 ≤ 1 + dt * q.rates i i) then
    some ⟨eulerMatrix q.rates dt, euler_nonnegative q dt h.1 h.2, euler_rowMass q dt⟩
  else none

theorem eulerKernel_matrix (q : Generator n) (dt : ℚ) (k : MarkovKernel n)
    (h : eulerKernel q dt = some k) : k.transition = eulerMatrix q.rates dt := by
  unfold eulerKernel at h
  split at h
  next hv => injection h with hk; rw [← hk]
  next _ => contradiction

/-- GARCH(1,1) conditional variance and finite stationary moment. -/
def garch (omega alpha beta previous residual : ℚ) : ℚ := omega + alpha*residual^2 + beta*previous

theorem garch_nonnegative (omega alpha beta previous residual : ℚ) (hw : 0 ≤ omega)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hp : 0 ≤ previous) :
    0 ≤ garch omega alpha beta previous residual :=
  add_nonneg (add_nonneg hw (mul_nonneg ha (sq_nonneg _))) (mul_nonneg hb hp)

def garchStationary (omega alpha beta : ℚ) : Option ℚ :=
  if 0 ≤ omega ∧ 0 ≤ alpha ∧ 0 ≤ beta ∧ alpha+beta < 1 then some (omega/(1-alpha-beta)) else none

theorem garchStationary_balance (omega alpha beta v : ℚ) (h : garchStationary omega alpha beta = some v) :
    0 ≤ v ∧ v = omega + (alpha+beta)*v := by
  unfold garchStationary at h
  split at h
  next hv =>
    injection h with he; subst v
    have hd : 0 < 1-alpha-beta := by linarith [hv.2.2.2]
    refine ⟨div_nonneg hv.1 hd.le, ?_⟩
    field_simp [ne_of_gt hd]; ring
  next _ => contradiction

/-- Hawkes exponential-decay event intensity with a supplied nonnegative decay
factor. Transcendental evaluation and event-time simulation are separate. -/
def hawkesUpdate (baseline excitation decay old : ℚ) : ℚ := baseline + decay*(old-baseline) + excitation

theorem hawkes_aboveBaseline (baseline excitation decay old : ℚ) (he : 0 ≤ excitation)
    (hd : 0 ≤ decay) (ho : baseline ≤ old) : baseline ≤ hawkesUpdate baseline excitation decay old := by
  unfold hawkesUpdate
  linarith [mul_nonneg hd (sub_nonneg.mpr ho)]

end AxiomGP.Processes.FiniteDynamics
