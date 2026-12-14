import AxiomGP.Foundations.Algebra
import AxiomGP.Interop.Providers

/-! Typed linear-operator contracts. The finite matrix is the mathematical
reference, not a requirement to allocate a dense matrix in a native backend.
Proof fields are obligations, not claims about an arbitrary foreign callback. -/
namespace AxiomGP.Interop
open Linear

structure ExactOperator (R : Type) [CommSemiring R] (n m : Nat) where
  matrix : Mat R m n
  apply : Vec R n → Vec R m
  adjoint : Vec R m → Vec R n
  apply_sound : ∀ x, apply x = mv matrix x
  adjoint_sound : ∀ y, adjoint y = mv (transpose matrix) y

def ExactOperator.dense {R : Type} [CommSemiring R] {n m : Nat} (a : Mat R m n) :
    ExactOperator R n m := ⟨a, mv a, mv (transpose a), fun _ => rfl, fun _ => rfl⟩

def ExactOperator.compose {R : Type} [CommSemiring R] {n m k : Nat}
    (b : ExactOperator R m k) (a : ExactOperator R n m) : ExactOperator R n k where
  matrix := mm b.matrix a.matrix
  apply := fun x => b.apply (a.apply x)
  adjoint := fun y => a.adjoint (b.adjoint y)
  apply_sound := by intro x; rw [b.apply_sound, a.apply_sound, mv_mm]
  adjoint_sound := by intro y; rw [a.adjoint_sound, b.adjoint_sound, transpose_mm, mv_mm]

def ExactOperator.dual {R : Type} [CommSemiring R] {n m : Nat}
    (a : ExactOperator R n m) : ExactOperator R m n where
  matrix := transpose a.matrix
  apply := a.adjoint
  adjoint := a.apply
  apply_sound := a.adjoint_sound
  adjoint_sound := by intro x; rw [transpose_transpose]; exact a.apply_sound x

theorem operator_adjoint_pairing {R : Type} [CommSemiring R] {n m : Nat}
    (a : ExactOperator R n m) (x : Vec R n) (y : Vec R m) :
    dot y (a.apply x) = dot (a.adjoint y) x := by
  rw [a.apply_sound, a.adjoint_sound, dot_mv_transpose]

theorem operator_linear_add {R : Type} [CommSemiring R] {n m : Nat}
    (a : ExactOperator R n m) (x y : Vec R n) : a.apply (vadd x y) = vadd (a.apply x) (a.apply y) := by
  simp only [a.apply_sound, mv_add]

theorem operator_composed_apply {R : Type} [CommSemiring R] {n m k : Nat}
    (b : ExactOperator R m k) (a : ExactOperator R n m) (x : Vec R n) :
    (b.compose a).apply x = b.apply (a.apply x) := rfl

theorem operator_dual_apply {R : Type} [CommSemiring R] {n m : Nat}
    (a : ExactOperator R n m) (y : Vec R m) : a.dual.apply y = a.adjoint y := rfl

/-- Test a single external result against the explicit reference. This does not
establish global linearity or native code correspondence. -/
def checkVector {n : Nat} (expected candidate : QVec n) : Option (QVec n) :=
  if ∀ i, candidate i = expected i then some candidate else none

theorem checkVector_sound {n : Nat} (expected candidate out : QVec n)
    (h : checkVector expected candidate = some out) : out = expected := by
  unfold checkVector at h
  split at h
  next hv => injection h with hz; subst out; exact funext hv
  next _ => contradiction

def checkedApply {n m : Nat} (a : Mat ℚ m n) (apply : QVec n → Option (QVec m))
    (x : QVec n) : Option (QVec m) := do
  let y ← apply x
  checkVector (mv a x) y

theorem checkedApply_sound {n m : Nat} (a : Mat ℚ m n) (apply : QVec n → Option (QVec m))
    (x : QVec n) (y : QVec m) (h : checkedApply a apply x = some y) : y = mv a x := by
  unfold checkedApply at h
  cases ha : apply x with
  | none => simp [ha] at h
  | some z => simp only [ha] at h; exact checkVector_sound _ _ _ h

end AxiomGP.Interop
