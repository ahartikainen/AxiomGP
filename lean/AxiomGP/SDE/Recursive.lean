import AxiomGP.SDE.Adaptive

/-! Finite adaptive path recursion. Every node has its own supplied bridge
innovation. Rejection subdivides the retained increments; exhausted trees
fail instead of accepting an inaccurate step. -/
namespace AxiomGP.SDE.Recursive
open Linear BigOperators
variable {n q : Nat}
inductive Tree (q : Nat) where
  | terminal (bridge : QVec q)
  | branch (bridge : QVec q) (left right : Tree q)
structure Result (n q : Nat) where
  state : QVec n
  steps : List (Increment ℚ q)

def acceptedResult (z : Adaptive.Trial n q) : Result n q := ⟨z.fine,[z.left,z.right]⟩

def raw (f : Dynamics ℚ n q) (tol : ℚ) : Tree q → QVec n → Increment ℚ q → Option (Result n q)
  | .terminal bridge,x,s => do
    let z ← Adaptive.trial f x s bridge tol
    if z.accepted then some (acceptedResult z) else none
  | .branch bridge l r,x,s => do
    let z ← Adaptive.trial f x s bridge tol
    if z.accepted then some (acceptedResult z) else do
      let a ← raw f tol l x z.left
      let b ← raw f tol r a.state z.right
      pure ⟨b.state,a.steps ++ b.steps⟩

def totalTime (steps : List (Increment ℚ q)) : ℚ := (steps.map Increment.dt).sum
def totalNoise (steps : List (Increment ℚ q)) : QVec q := fun i => (steps.map (fun s => s.dw i)).sum

def contiguous (t : ℚ) : List (Increment ℚ q) → Bool
  | [] => true
  | s::ss => decide (s.time = t ∧ 0 < s.dt) && contiguous (t+s.dt) ss

def check (f : Dynamics ℚ n q) (x : QVec n) (s : Increment ℚ q) (z : Result n q) : Option (Result n q) :=
  if totalTime z.steps = s.dt ∧ (∀ i, totalNoise z.steps i = s.dw i) ∧
      contiguous s.time z.steps = true ∧ (∀ i, eulerPath f x z.steps i = z.state i) then some z else none

theorem check_sound (f : Dynamics ℚ n q) (x : QVec n) (s : Increment ℚ q) (candidate z : Result n q)
    (h : check f x s candidate = some z) : totalTime z.steps = s.dt ∧ totalNoise z.steps = s.dw ∧
      contiguous s.time z.steps = true ∧ eulerPath f x z.steps = z.state := by
  unfold check at h
  split at h
  next hv =>
    injection h with hz; subst z
    exact ⟨hv.1,funext hv.2.1,hv.2.2.1,funext hv.2.2.2⟩
  next _ => contradiction

def integrate (f : Dynamics ℚ n q) (tol : ℚ) (tree : Tree q) (x : QVec n) (s : Increment ℚ q) : Option (Result n q) := do
  let z ← raw f tol tree x s
  check f x s z

theorem integrate_sound (f : Dynamics ℚ n q) (tol : ℚ) (tree : Tree q) (x : QVec n) (s : Increment ℚ q) (z : Result n q)
    (h : integrate f tol tree x s = some z) : totalTime z.steps = s.dt ∧ totalNoise z.steps = s.dw ∧
      contiguous s.time z.steps = true ∧ eulerPath f x z.steps = z.state := by
  unfold integrate at h
  cases hr : raw f tol tree x s with
  | none => simp [hr] at h
  | some c => simp only [hr] at h; exact check_sound _ _ _ _ _ h

/-- Scalar Stratonovich-to-Ito drift correction with supplied derivative.
This is the local coefficient identity, not a stochastic integral theorem. -/
def itoDrift (stratonovich diffusion derivative : ℚ) : ℚ := stratonovich+diffusion*derivative/2

def stratonovichDrift (ito diffusion derivative : ℚ) : ℚ := ito-diffusion*derivative/2

theorem drift_roundtrip (f g dg : ℚ) : stratonovichDrift (itoDrift f g dg) g dg = f := by
  unfold stratonovichDrift itoDrift; ring

def jumpStep (x drift diffusion dt dw : ℚ) (jumps : List ℚ) : ℚ := x+drift*dt+diffusion*dw+jumps.sum

theorem jumpStep_append (x f g dt dw : ℚ) (a b : List ℚ) :
    jumpStep x f g dt dw (a++b) = jumpStep x f g dt dw a + b.sum := by
  simp [jumpStep,List.sum_append]; ring
end AxiomGP.SDE.Recursive
