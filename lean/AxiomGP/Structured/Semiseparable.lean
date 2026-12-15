import AxiomGP.Structured.Operators
import AxiomGP.Foundations.Factorization
import AxiomGP.Foundations.Algebra

/-! Round 017. Semiseparable operator action using finite prefix/suffix
features. A native scan implementation can consume the same summaries.
This reference recomputes summaries and makes no complexity guarantee. -/
namespace AxiomGP.Structured
open Linear BigOperators
variable {n p : Nat}

def leftSummary (u : QMat n p) (x : QVec n) (i : Fin n) : QVec p :=
  fun k => ∑ j : Fin n, if j < i then u j k * x j else 0

def rightSummary (v : QMat n p) (x : QVec n) (i : Fin n) : QVec p :=
  fun k => ∑ j : Fin n, if i < j then v j k * x j else 0

def semiApply (d : QVec n) (u v : QMat n p) (x : QVec n) : QVec n :=
  fun i => d i*x i + dot (v i) (leftSummary u x i) + dot (u i) (rightSummary v x i)

theorem leftSummary_action (u v : QMat n p) (x : QVec n) (i : Fin n) :
    dot (v i) (leftSummary u x i) = ∑ j : Fin n, if j < i then dot (u j) (v i) * x j else 0 := by
  unfold dot leftSummary
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < i
  · simp only [hj, ite_true, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp [hj]

theorem rightSummary_action (u v : QMat n p) (x : QVec n) (i : Fin n) :
    dot (u i) (rightSummary v x i) = ∑ j : Fin n, if i < j then dot (u i) (v j) * x j else 0 := by
  unfold dot rightSummary
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : i < j
  · simp only [hj, ite_true, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp [hj]

theorem semiApply_dense (d : QVec n) (u v : QMat n p) (x : QVec n) :
    semiApply d u v x = mv (semiseparable d u v) x := by
  funext i
  unfold semiApply
  rw [leftSummary_action, rightSummary_action]
  have hd : d i*x i = ∑ j : Fin n, if i = j then d i*x i else 0 := by simp
  rw [hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold mv dot
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with hj | hj | hj
  · simp [semiseparable, dot, hj, ne_of_lt hj, ne_of_gt hj, not_lt_of_ge hj.le]
  · subst j; simp [semiseparable]
  · simp [semiseparable, dot, hj, ne_of_lt hj, ne_of_gt hj, not_lt_of_ge hj.le]

/-- The factor solver is still the exact dense reference; the residual is also
checked through the structured operator, rather than assuming it is correct. -/
def semiSolve (d : QVec n) (u v : QMat n p) (b : QVec n) : Option (QVec n) := do
  let x ← solveVec (semiseparable d u v) b
  if ∀ i, semiApply d u v x i = b i then some x else none

theorem semiSolve_residual (d : QVec n) (u v : QMat n p) (b x : QVec n)
    (h : semiSolve d u v b = some x) : semiApply d u v x = b := by
  unfold semiSolve at h
  cases hs : solveVec (semiseparable d u v) b with
  | none => simp [hs] at h
  | some z =>
    simp only [hs] at h
    change (if ∀ i, semiApply d u v z i = b i then some z else none) = some x at h
    split at h
    next hz => injection h with he; subst x; exact funext hz
    next _ => contradiction

/-- Running rank-space Gram accumulator for a symmetric semiseparable LDL
factor. For row i the strict lower entries have the form v_i dot w_j. -/
structure SemiFactor (n p : Nat) where
  accumulator : QMat p p
  weights : QMat n p
  diagonal : QVec n

def semiFactorStep (d : QVec n) (u v : QMat n p) (s : SemiFactor n p) (i : Fin n) : Option (SemiFactor n p) :=
  let pivot := d i - quadratic s.accumulator (v i)
  if pivot ≤ 0 then none else
    let w := vscale (1/pivot) (vsub (u i) (mv s.accumulator (v i)))
    some ⟨madd s.accumulator (mscale pivot (outer w w)),
      fun j k => if i = j then w k else s.weights j k,
      fun j => if i = j then pivot else s.diagonal j⟩

def semiFactorRaw (d : QVec n) (u v : QMat n p) : Option (LDL n) := do
  let s ← (List.finRange n).foldlM (semiFactorStep d u v) (⟨mzero,mzero,vzero⟩ : SemiFactor n p)
  pure ⟨fun i j => if i=j then 1 else if j<i then dot (v i) (s.weights j) else 0,s.diagonal⟩

def semiLDL (d : QVec n) (u v : QMat n p) : Option (LDL n) := do
  let f ← semiFactorRaw d u v
  checkLDL (semiseparable d u v) f

theorem semiLDL_sound (d : QVec n) (u v : QMat n p) (f : LDL n)
    (h : semiLDL d u v = some f) : f.Valid (semiseparable d u v) := by
  unfold semiLDL at h
  cases hr : semiFactorRaw d u v with
  | none => simp [hr] at h
  | some z => simp only [hr] at h; exact checkLDL_sound _ _ _ h

end AxiomGP.Structured
