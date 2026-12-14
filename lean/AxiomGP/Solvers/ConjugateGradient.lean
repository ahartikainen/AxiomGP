import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Matrix-free exact rational CG reference. Finite iteration budget, guarded
curvature and explicit residual certificate. Convergence, preconditioners and
floating-point effects are not assumed. -/
namespace AxiomGP.Solvers.CG
open Linear

structure State (n : Nat) where
  x : QVec n
  residual : QVec n
  direction : QVec n

def start {n : Nat} (op : QVec n → QVec n) (b x : QVec n) : State n :=
  let r := vsub b (op x)
  ⟨x, r, r⟩

def squaredNorm {n : Nat} (x : QVec n) : ℚ := dot x x

theorem squaredNorm_nonneg {n : Nat} (x : QVec n) : 0 ≤ squaredNorm x := by
  unfold squaredNorm dot
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

def step {n : Nat} (op : QVec n → QVec n) (s : State n) : Option (State n) :=
  let rr := squaredNorm s.residual
  if rr = 0 then some s else
    let ap := op s.direction
    let curvature := dot s.direction ap
    if curvature ≤ 0 then none else
      let alpha := rr / curvature
      let x := vadd s.x (vscale alpha s.direction)
      let r := vsub s.residual (vscale alpha ap)
      let beta := squaredNorm r / rr
      some ⟨x, r, vadd r (vscale beta s.direction)⟩

def run {n : Nat} (op : QVec n → QVec n) (steps : Nat) (s : State n) : Option (State n) :=
  match steps with
  | 0 => some s
  | k+1 => do
    let t ← step op s
    run op k t

def check {n : Nat} (op : QVec n → QVec n) (b x : QVec n) : Option (QVec n) :=
  if ∀ i, op x i = b i then some x else none

theorem check_sound {n : Nat} (op : QVec n → QVec n) (b x z : QVec n)
    (h : check op b x = some z) : op z = b := by
  unfold check at h
  split at h
  next hx =>
    injection h with hz
    subst z
    exact funext hx
  next _ => contradiction

def solve {n : Nat} (op : QVec n → QVec n) (b x0 : QVec n) (steps : Nat) : Option (QVec n) := do
  let s ← run op steps (start op b x0)
  check op b s.x

theorem solve_residual {n : Nat} (op : QVec n → QVec n) (b x0 z : QVec n) (steps : Nat)
    (h : solve op b x0 steps = some z) : op z = b := by
  unfold solve at h
  cases hs : run op steps (start op b x0) with
  | none => simp [hs] at h
  | some s =>
    simp [hs] at h
    exact check_sound _ _ _ _ h

end AxiomGP.Solvers.CG
