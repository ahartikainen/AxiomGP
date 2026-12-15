import AxiomGP.Structured.Semiseparable

/-! Generator-based semiseparable forward and backward substitution.
The recurrence itself avoids materializing a lower matrix. The exact
reference independently checks the final dense residual. -/
namespace AxiomGP.Structured
open Linear
variable {n p : Nat}
structure TriState (n p : Nat) where
  accumulated : QVec p
  values : QVec n

def forwardGen (v w : QMat n p) (b : QVec n) : QVec n :=
  ((List.finRange n).foldl (fun (s : TriState n p) i =>
    let zi := b i - dot (v i) s.accumulated
    ⟨vadd s.accumulated (vscale zi (w i)),fun j => if j=i then zi else s.values j⟩)
    ⟨vzero,vzero⟩).values

def backwardGen (v w : QMat n p) (b : QVec n) : QVec n :=
  ((List.finRange n).reverse.foldl (fun (s : TriState n p) i =>
    let zi := b i - dot (w i) s.accumulated
    ⟨vadd s.accumulated (vscale zi (v i)),fun j => if j=i then zi else s.values j⟩)
    ⟨vzero,vzero⟩).values

def generatorLower (v w : QMat n p) : QMat n n :=
  fun i j => if i=j then 1 else if j<i then dot (v i) (w j) else 0

def generatorSolve (d : QVec n) (u v : QMat n p) (b : QVec n) : Option (QVec n) := do
  let s ← (List.finRange n).foldlM (semiFactorStep d u v) (⟨mzero,mzero,vzero⟩ : SemiFactor n p)
  if ∀ i, 0 < s.diagonal i then
    let z := forwardGen v s.weights b
    let q := fun i => z i / s.diagonal i
    let x := backwardGen v s.weights q
    if ∀ i, semiApply d u v x i = b i then some x else none
  else none

theorem generatorSolve_residual (d : QVec n) (u v : QMat n p) (b x : QVec n)
    (h : generatorSolve d u v b = some x) : mv (semiseparable d u v) x = b := by
  unfold generatorSolve at h
  cases hs : (List.finRange n).foldlM (semiFactorStep d u v) (⟨mzero,mzero,vzero⟩ : SemiFactor n p) with
  | none => simp [hs] at h
  | some s =>
    simp only [hs] at h
    change (if (∀ i, 0 < s.diagonal i) then
      (if (∀ i, semiApply d u v (backwardGen v s.weights (fun j => forwardGen v s.weights b j / s.diagonal j)) i = b i) then
        some (backwardGen v s.weights (fun j => forwardGen v s.weights b j / s.diagonal j)) else none) else none) = some x at h
    split at h
    next _ =>
      split at h
      next he =>
        injection h with hz
        subst x
        rw [← semiApply_dense]
        exact funext he
      next _ => contradiction
    next _ => contradiction

end AxiomGP.Structured
