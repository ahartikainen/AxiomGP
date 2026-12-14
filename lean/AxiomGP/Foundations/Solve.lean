import AxiomGP.Foundations.Linear

/-! Exact Gauss-Jordan reference with row pivoting and an independently checked residual.
No claim of numerical stability or completeness is made. -/
namespace AxiomGP.Linear
abbrev QMat := Mat ℚ
abbrev QVec := Vec ℚ

private def swapIndex {n : Nat} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

def pivotStep {n m : Nat} (k : Fin n) (state : QMat n n × QMat n m) :
    Option (QMat n n × QMat n m) := do
  let (a, b) := state
  let p ← (List.finRange n).find? (fun i => k.val ≤ i.val && a i k != 0)
  let aa : QMat n n := fun i j => a (swapIndex k p i) j
  let bb : QMat n m := fun i j => b (swapIndex k p i) j
  let d := aa k k
  if d = 0 then none else
    let arow : QVec n := fun j => aa k j / d
    let brow : QVec m := fun j => bb k j / d
    some (fun i j => if i = k then arow j else aa i j - aa i k * arow j,
          fun i j => if i = k then brow j else bb i j - aa i k * brow j)

def solveRaw {n m : Nat} (a : QMat n n) (b : QMat n m) : Option (QMat n m) := do
  let (_, x) ← (List.finRange n).foldlM (fun s i => pivotStep i s) (a, b)
  pure x

def checkSolution {n m : Nat} (a : QMat n n) (b x : QMat n m) : Option (QMat n m) :=
  if ∀ i j, mm a x i j = b i j then some x else none

theorem checkSolution_sound {n m : Nat} (a : QMat n n) (b x z : QMat n m)
    (h : checkSolution a b x = some z) : mm a z = b := by
  unfold checkSolution at h
  split at h
  next hgood =>
    injection h with hz
    subst z
    funext i j
    exact hgood i j
  next _ => contradiction

def solve {n m : Nat} (a : QMat n n) (b : QMat n m) : Option (QMat n m) := do
  let x ← solveRaw a b
  checkSolution a b x

theorem solve_residual {n m : Nat} (a : QMat n n) (b z : QMat n m)
    (h : solve a b = some z) : mm a z = b := by
  unfold solve at h
  cases hr : solveRaw a b with
  | none => simp [hr] at h
  | some x =>
      simp only [hr] at h
      exact checkSolution_sound a b x z h

def solveVec {n : Nat} (a : QMat n n) (b : QVec n) : Option (QVec n) := do
  let x ← solve a (fun i (_ : Fin 1) => b i)
  pure (fun i => x i 0)

theorem solveVec_residual {n : Nat} (a : QMat n n) (b z : QVec n)
    (h : solveVec a b = some z) : mv a z = b := by
  unfold solveVec at h
  cases hs : solve a (fun i (_ : Fin 1) => b i) with
  | none => simp [hs] at h
  | some x =>
      simp only [hs] at h
      change some (fun i => x i 0) = some z at h
      injection h with hz
      subst z
      have he := solve_residual a (fun i (_ : Fin 1) => b i) x hs
      funext i
      exact congrFun (congrFun he i) 0

def inverse {n : Nat} (a : QMat n n) : Option (QMat n n) := solve a eye

end AxiomGP.Linear
