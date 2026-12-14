import AxiomGP.Foundations.Linear

/-! Language-neutral logical array view for Python/R/Julia/Rust. Offsets and
strides are element counts, not bytes. Natural arithmetic cannot overflow;
checked machine-size conversion, alignment, lifetimes and mutable aliasing
are separate native obligations. Only nonnegative strides are supported here. -/
namespace AxiomGP.Interop

structure MatrixLayout where
  offset : Nat
  rowStride : Nat
  colStride : Nat
  deriving Repr, DecidableEq

def MatrixLayout.index (l : MatrixLayout) (i j : Nat) : Nat :=
  l.offset + i * l.rowStride + j * l.colStride

def rowMajor (cols : Nat) : MatrixLayout := ⟨0,cols,1⟩
def columnMajor (rows : Nat) : MatrixLayout := ⟨0,1,rows⟩

theorem rowMajor_index (cols i j : Nat) : (rowMajor cols).index i j = i*cols+j := by
  simp [rowMajor, MatrixLayout.index]

theorem columnMajor_index (rows i j : Nat) : (columnMajor rows).index i j = i+j*rows := by
  simp [columnMajor, MatrixLayout.index]

/-- A reference read-only view. Aliased reads (e.g. broadcast strides) are valid.
Mutable views require stronger nonaliasing evidence. -/
def layoutFits (l : MatrixLayout) (n m size : Nat) : Prop :=
  ∀ (i : Fin n) (j : Fin m), l.index i.val j.val < size

instance (l : MatrixLayout) (n m size : Nat) : Decidable (layoutFits l n m size) := by
  unfold layoutFits
  infer_instance

def readMatrix {R : Type} (n m : Nat) (xs : Array R) (l : MatrixLayout) : Option (Mat R n m) :=
  if h : layoutFits l n m xs.size then
    some (fun i j => xs[l.index i.val j.val]'(h i j))
  else none

theorem readMatrix_sound {R : Type} {n m : Nat} (xs : Array R) (l : MatrixLayout) (a : Mat R n m)
    (h : readMatrix n m xs l = some a) :
    layoutFits l n m xs.size ∧ ∀ i j, xs[l.index i.val j.val]? = some (a i j) := by
  unfold readMatrix at h
  split at h
  next hv =>
    injection h with hz
    subst a
    refine ⟨hv, ?_⟩
    intro i j
    exact getElem?_pos xs _ (hv i j)
  next _ => contradiction

theorem emptyRows_fit (l : MatrixLayout) (m size : Nat) : layoutFits l 0 m size := by
  intro i
  exact Fin.elim0 i

theorem emptyCols_fit (l : MatrixLayout) (n size : Nat) : layoutFits l n 0 size := by
  intro _ j
  exact Fin.elim0 j

/-- Logical equality for two read-only views of possibly different layouts. -/
def checkSameMatrix {n m : Nat} (a b : Mat ℚ n m) : Bool := decide (∀ i j, a i j = b i j)

theorem checkSameMatrix_sound {n m : Nat} (a b : Mat ℚ n m) (h : checkSameMatrix a b = true) : a = b := by
  have hv : ∀ i j, a i j = b i j := of_decide_eq_true h
  exact funext (fun i => funext (hv i))

end AxiomGP.Interop
