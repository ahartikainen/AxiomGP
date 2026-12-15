import AxiomGP.SDE.NoiseSplit
import AxiomGP.Foundations.Solve

/-! Round 022. A single adaptive step-doubling trial reuses the same total
Brownian increment and supplied bridge innovation. Rejection returns the
subincrements, not a resampled path. No strong/weak convergence claim. -/
namespace AxiomGP.SDE.Adaptive
open Linear
variable {n q : Nat}

structure Trial (n q : Nat) where
  coarse : QVec n
  fine : QVec n
  left : Increment ℚ q
  right : Increment ℚ q
  accepted : Bool

def errorSquared (x y : QVec n) : ℚ := dot (vsub x y) (vsub x y)

theorem errorSquared_nonnegative (x y : QVec n) : 0 ≤ errorSquared x y := by
  unfold errorSquared dot
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

def trial (f : Dynamics ℚ n q) (x : QVec n) (s : Increment ℚ q) (bridge : QVec q)
    (tolerance : ℚ) : Option (Trial n q) := do
  if tolerance < 0 ∨ s.dt ≤ 0 then none else
    let halves ← splitIncrement (s.dt/2) (s.dt/2) s.dw bridge
    let l : Increment ℚ q := ⟨s.time,s.dt/2,halves.left⟩
    let r : Increment ℚ q := ⟨s.time+s.dt/2,s.dt/2,halves.right⟩
    let c := eulerMaruyama f x s
    let z := eulerMaruyama f (eulerMaruyama f x l) r
    pure ⟨c,z,l,r,decide (errorSquared c z ≤ tolerance^2)⟩

theorem trial_sound (f : Dynamics ℚ n q) (x : QVec n) (s : Increment ℚ q) (bridge : QVec q)
    (tol : ℚ) (z : Trial n q) (h : trial f x s bridge tol = some z) :
    z.left.dt+z.right.dt = s.dt ∧ z.right.time = z.left.time+z.left.dt ∧
    vadd z.left.dw z.right.dw = s.dw ∧
    (z.accepted = true ↔ errorSquared z.coarse z.fine ≤ tol^2) := by
  unfold trial at h
  split at h
  next _ => contradiction
  next _ =>
    cases hs : splitIncrement (s.dt/2) (s.dt/2) s.dw bridge with
    | none => simp [hs] at h
    | some halves =>
      simp only [hs] at h
      injection h with he; subst z
      have hh := split_sound (s.dt/2) (s.dt/2) s.dw bridge halves hs
      refine ⟨by dsimp only; ring,rfl,hh.1,?_⟩
      simp

/-- With constant drift and diffusion, step subdivision has exactly zero
local discrepancy provided the increments add to the original path. -/
def constantDynamics (f : QVec n) (g : QMat n q) : Dynamics ℚ n q := ⟨fun _ _ => f,fun _ _ => g⟩

theorem constant_split (f : QVec n) (g : QMat n q) (x : QVec n) (s l r : Increment ℚ q)
    (ht : l.dt+r.dt = s.dt) (hw : vadd l.dw r.dw = s.dw) :
    eulerMaruyama (constantDynamics f g) (eulerMaruyama (constantDynamics f g) x l) r =
      eulerMaruyama (constantDynamics f g) x s := by
  unfold eulerMaruyama constantDynamics
  rw [← ht,← hw,mv_add]
  funext i
  simp [vadd,vscale]
  ring

end AxiomGP.SDE.Adaptive
