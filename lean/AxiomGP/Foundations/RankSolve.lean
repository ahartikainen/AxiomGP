import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Rank-aware exact elimination. Unlike the full-rank solver, skipped columns
are legal; nonpivot variables are set to zero. A residual check rejects inconsistent
right-hand sides. This is not a minimum-norm or pseudoinverse solver. -/
namespace AxiomGP.Linear
open BigOperators

structure RankState (n m : Nat) where
  a : QMat n n
  b : QMat n m
  pivots : List (Fin n × Fin n)

def rankStep {n m : Nat} (s : RankState n m) (col : Fin n) : RankState n m :=
  match (List.finRange n).find? (fun i => s.pivots.length ≤ i.val && s.a i col != 0) with
  | none => s
  | some p =>
    if hr : s.pivots.length < n then
      let row : Fin n := ⟨s.pivots.length, hr⟩
      let swap (i : Fin n) := if i = row then p else if i = p then row else i
      let a := fun i j => s.a (swap i) j
      let b := fun i j => s.b (swap i) j
      let d := a row col
      let ra := fun j => a row j / d
      let rb := fun j => b row j / d
      ⟨fun i j => if i = row then ra j else a i j - a i col * ra j,
       fun i j => if i = row then rb j else b i j - a i col * rb j,
       s.pivots ++ [(col,row)]⟩
    else s

def rankCandidate {n m : Nat} (a : QMat n n) (b : QMat n m) : QMat n m :=
  let s := (List.finRange n).foldl rankStep ⟨a,b,[]⟩
  fun i j => match s.pivots.find? (fun p => p.1 == i) with
    | none => 0
    | some p => s.b p.2 j

def solveConsistent {n m : Nat} (a : QMat n n) (b : QMat n m) : Option (QMat n m) :=
  checkSolution a b (rankCandidate a b)

theorem solveConsistent_residual {n m : Nat} (a : QMat n n) (b z : QMat n m)
    (h : solveConsistent a b = some z) : mm a z = b := checkSolution_sound _ _ _ _ h

def solveConsistentVec {n : Nat} (a : QMat n n) (b : QVec n) : Option (QVec n) := do
  let z ← solveConsistent a (fun i (_ : Fin 1) => b i)
  pure (fun i => z i 0)

theorem solveConsistentVec_residual {n : Nat} (a : QMat n n) (b z : QVec n)
    (h : solveConsistentVec a b = some z) : mv a z = b := by
  unfold solveConsistentVec at h
  cases hs : solveConsistent a (fun i (_ : Fin 1) => b i) with
  | none => simp [hs] at h
  | some w =>
    simp only [hs] at h
    change some (fun i => w i 0) = some z at h
    injection h with hz
    subst z
    funext i
    exact congrFun (congrFun (solveConsistent_residual _ _ _ hs) i) 0

end AxiomGP.Linear
