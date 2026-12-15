import AxiomGP.Processes.FiniteDynamics

/-! Conservative finite-volume / finite-state forward equation for cell
masses. The row generator is supplied by the spatial discretization. The
explicit time step enforces the nonnegative-transition CFL condition. The
sensitivity is the exact discrete tangent, not a continuous PDE derivative
or a convergence/stability theorem for an arbitrary mesh. -/
namespace AxiomGP.Processes.FokkerPlanck
open Linear BigOperators
variable {n : Nat}

def rawStep (q : QMat n n) (dt : ℚ) (mass : QVec n) : QVec n :=
  mv (transpose (FiniteDynamics.eulerMatrix q dt)) mass

def step (q : FiniteDynamics.Generator n) (dt : ℚ) (mass : QVec n) : Option (QVec n) := do
  let k ← FiniteDynamics.eulerKernel q dt
  if ∀ i, 0 ≤ mass i then some (propagate k mass) else none

theorem step_sound (q : FiniteDynamics.Generator n) (dt : ℚ) (mass z : QVec n)
    (h : step q dt mass = some z) : z = rawStep q.rates dt mass ∧
      (∑ i, z i) = ∑ i, mass i ∧ ∀ i, 0 ≤ z i := by
  unfold step at h
  cases hk : FiniteDynamics.eulerKernel q dt with
  | none => simp [hk] at h
  | some k =>
    simp only [hk] at h
    split at h
    next hm =>
      injection h with hz; subst z
      have he := FiniteDynamics.eulerKernel_matrix q dt k hk
      exact ⟨by simp [propagate,rawStep,he],propagate_mass k mass,propagate_nonnegative k mass hm⟩
    next _ => contradiction

/-- Flux derivative with respect to a generator perturbation. -/
def flux (dq : QMat n n) (dt : ℚ) (mass : QVec n) : QVec n :=
  fun j => ∑ i, dt * dq i j * mass i

theorem flux_zero_mass (dq : QMat n n) (dt : ℚ) (mass : QVec n)
    (hr : ∀ i, ∑ j, dq i j = 0) : (∑ j, flux dq dt mass j) = 0 := by
  unfold flux
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_mul, ← Finset.mul_sum, hr i, mul_zero, zero_mul]

/-- Tangent of p' = (I+dt Q)^T p with fixed dt. -/
def tangent (q dq : QMat n n) (dt : ℚ) (mass sens : QVec n) : QVec n :=
  vadd (rawStep q dt sens) (flux dq dt mass)

theorem rawStep_mass (q : FiniteDynamics.Generator n) (dt : ℚ) (mass : QVec n) :
    (∑ j, rawStep q.rates dt mass j) = ∑ i, mass i := by
  simp only [rawStep,mv,dot,transpose]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul,FiniteDynamics.euler_rowMass q dt i,one_mul]

theorem tangent_mass (q : FiniteDynamics.Generator n) (dq : QMat n n) (dt : ℚ)
    (mass sens : QVec n) (hr : ∀ i, ∑ j, dq i j = 0) :
    (∑ j, tangent q.rates dq dt mass sens j) = ∑ i, sens i := by
  simp only [tangent,vadd,Finset.sum_add_distrib,rawStep_mass q dt sens,flux_zero_mass dq dt mass hr,add_zero]

/-- Exact first-order perturbation plus the explicit second-order term. This
is stronger than merely verifying an approximate finite-difference tangent. -/
theorem perturbation (q dq : QMat n n) (dt eps : ℚ) (mass sens : QVec n) :
    rawStep (madd q (mscale eps dq)) dt (vadd mass (vscale eps sens)) =
      vadd (rawStep q dt mass) (vadd (vscale eps (tangent q dq dt mass sens))
        (vscale (eps^2) (flux dq dt sens))) := by
  funext j
  simp only [rawStep,FiniteDynamics.eulerMatrix,mv,dot,transpose,madd,mscale,vadd,vscale,tangent,flux]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

/-- Executable validation of a raw conservative finite-volume generator. -/
def checkGenerator (q : QMat n n) : Option (FiniteDynamics.Generator n) :=
  if h : (∀ i j, i ≠ j → 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = 0) then
    some ⟨q,h.1,h.2⟩ else none

theorem checkGenerator_sound (q : QMat n n) (z : FiniteDynamics.Generator n)
    (h : checkGenerator q = some z) : z.rates = q := by
  unfold checkGenerator at h
  split at h
  next _ => injection h with hz; subst z; rfl
  next _ => contradiction

/-- Carry one discrete parameter sensitivity alongside the cell masses. -/
def stepTangent (q : FiniteDynamics.Generator n) (dq : QMat n n) (dt : ℚ)
    (mass sens : QVec n) : Option (QVec n × QVec n) := do
  let z ← step q dt mass
  if ∀ i, ∑ j, dq i j = 0 then some (z,tangent q.rates dq dt mass sens) else none

theorem stepTangent_sound (q : FiniteDynamics.Generator n) (dq : QMat n n) (dt : ℚ)
    (mass sens z dz : QVec n) (h : stepTangent q dq dt mass sens = some (z,dz)) :
    (∑ i,z i) = ∑ i,mass i ∧ (∀ i,0 ≤ z i) ∧ (∑ i,dz i) = ∑ i,sens i := by
  unfold stepTangent at h
  cases hs : step q dt mass with
  | none => simp [hs] at h
  | some out =>
    simp only [hs] at h
    split at h
    next hr =>
      injection h with hz
      have h1 := congrArg Prod.fst hz
      have h2 := congrArg Prod.snd hz
      dsimp at h1 h2
      subst z; subst dz
      obtain ⟨_,hm,hp⟩ := step_sound q dt mass out hs
      exact ⟨hm,hp,tangent_mass q dq dt mass sens hr⟩
    next _ => contradiction

/-- Repeat checked steps with potentially different generators and durations.
Failure is propagated instead of accepting an inadmissible intermediate. -/
def evolve (mass : QVec n) : List (FiniteDynamics.Generator n × ℚ) → Option (QVec n)
  | [] => if ∀ i,0 ≤ mass i then some mass else none
  | (q,dt)::rest => do
    let z ← step q dt mass
    evolve z rest

theorem evolve_sound (mass z : QVec n) (schedule : List (FiniteDynamics.Generator n × ℚ))
    (h : evolve mass schedule = some z) : (∑ i,z i) = ∑ i,mass i ∧ ∀ i,0 ≤ z i := by
  induction schedule generalizing mass z with
  | nil =>
    simp only [evolve] at h
    split at h
    next hm => injection h with hz; subst z; exact ⟨rfl,hm⟩
    next _ => contradiction
  | cons qdt rest ih =>
    obtain ⟨q,dt⟩ := qdt
    simp only [evolve] at h
    cases hs : step q dt mass with
    | none => simp [hs] at h
    | some out =>
      simp only [hs] at h
      obtain ⟨hm,hp⟩ := ih out z h
      exact ⟨hm.trans (step_sound q dt mass out hs).2.1,hp⟩

end AxiomGP.Processes.FokkerPlanck
