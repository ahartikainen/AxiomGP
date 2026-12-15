import AxiomGP.Solvers.ConjugateGradient
import AxiomGP.Foundations.Algebra
import Mathlib.Tactic.FieldSimp

/-! Round 013: matrix-free preconditioned CG, guarded curvature, and checked
residuals. SPD of the operator and preconditioner is a caller assumption;
no iteration-count or floating point convergence guarantee is asserted. -/
namespace AxiomGP.Solvers.PCG
open Linear
variable {n : Nat}

structure State (n : Nat) where
  x : QVec n
  residual : QVec n
  direction : QVec n
  rho : ℚ

def start (op precondition : QVec n → QVec n) (b x : QVec n) : State n :=
  let r := vsub b (op x)
  let z := precondition r
  ⟨x,r,z,dot r z⟩

def step (op precondition : QVec n → QVec n) (s : State n) : Option (State n) :=
  if ∀ i, s.residual i = 0 then some s else
  let ap := op s.direction
  let curvature := dot s.direction ap
  if s.rho ≤ 0 ∨ curvature ≤ 0 then none else
  let alpha := s.rho / curvature
  let x := vadd s.x (vscale alpha s.direction)
  let r := vsub s.residual (vscale alpha ap)
  let z := precondition r
  let rho := dot r z
  if rho < 0 then none else
    some ⟨x,r,vadd z (vscale (rho/s.rho) s.direction),rho⟩

def run (op precondition : QVec n → QVec n) : Nat → State n → Option (State n)
  | 0, s => some s
  | k+1, s => do
    let t ← step op precondition s
    run op precondition k t

def solve (op precondition : QVec n → QVec n) (b x0 : QVec n) (steps : Nat) : Option (QVec n) := do
  let s ← run op precondition steps (start op precondition b x0)
  CG.check op b s.x

theorem solve_residual (op precondition : QVec n → QVec n) (b x0 z : QVec n) (steps : Nat)
    (h : solve op precondition b x0 steps = some z) : op z = b := by
  unfold solve at h
  cases hs : run op precondition steps (start op precondition b x0) with
  | none => simp [hs] at h
  | some s => simp only [hs] at h; exact CG.check_sound _ _ _ _ h

def jacobi (diagonal : QVec n) (x : QVec n) : Option (QVec n) :=
  if ∀ i, 0 < diagonal i then some (fun i => x i/diagonal i) else none

theorem jacobi_residual (diagonal x z : QVec n) (h : jacobi diagonal x = some z) :
    mv (diag diagonal) z = x := by
  unfold jacobi at h
  split at h
  next hd =>
    injection h with hz; subst z
    rw [mv_diag]; funext i; field_simp [ne_of_gt (hd i)]
  next _ => contradiction

end AxiomGP.Solvers.PCG
