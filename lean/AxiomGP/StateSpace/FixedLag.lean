import AxiomGP.StateSpace.BackwardKernel

/-! Bounded-lag RTS smoothing using the same ordered edge convention as the
full smoother. The output window contains at most lag+1 states. -/
namespace AxiomGP.StateSpace.FixedLag
open Linear
variable {n : Nat}

def lastEdges (lag : Nat) (edges : List (SmoothingEdge n)) : List (SmoothingEdge n) := edges.drop (edges.length-lag)

def run (lag : Nat) (last : Moments ℚ n) (edges : List (SmoothingEdge n)) : Option (List (Moments ℚ n)) :=
  smooth last (lastEdges lag edges)

theorem smooth_length (last : Moments ℚ n) (edges : List (SmoothingEdge n)) (out : List (Moments ℚ n))
    (h : smooth last edges = some out) : out.length = edges.length+1 := by
  induction edges generalizing out with
  | nil => simp [smooth] at h; subst out; rfl
  | cons e es ih =>
    simp only [smooth] at h
    cases hs : smooth last es with
    | none => simp [hs] at h
    | some later =>
      simp only [hs] at h
      change (do
        let next ← later.head?
        let x ← rtsOne e.filtered e.predictedNext next e.transition
        pure (x::later)) = some out at h
      cases hh : later.head? with
      | none => simp [hh] at h
      | some x =>
        simp only [hh] at h
        change (do
          let z ← rtsOne e.filtered e.predictedNext x e.transition
          pure (z::later)) = some out at h
        cases hr : rtsOne e.filtered e.predictedNext x e.transition with
        | none => simp [hr] at h
        | some z =>
          simp only [hr] at h
          injection h with he; subst out
          simp [ih later hs,Nat.add_assoc]

theorem run_length (lag : Nat) (last : Moments ℚ n) (edges : List (SmoothingEdge n)) (out : List (Moments ℚ n))
    (h : run lag last edges = some out) : out.length ≤ lag+1 := by
  rw [smooth_length last (lastEdges lag edges) out h]
  simp [lastEdges]
  omega

theorem run_full (lag : Nat) (last : Moments ℚ n) (edges : List (SmoothingEdge n)) (h : edges.length ≤ lag) :
    run lag last edges = smooth last edges := by simp [run,lastEdges,Nat.sub_eq_zero_of_le h]
end AxiomGP.StateSpace.FixedLag
