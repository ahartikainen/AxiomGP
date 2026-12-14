import AxiomGP.Approximation.Vecchia
import AxiomGP.Foundations.Algebra

/-! Full ordered conditional factor reference with a variable predecessor mask.
The row solve is deliberately dense; the representation is ready for sparse
neighbor lists. This does not claim that a truncated factor has small KL error. -/
namespace AxiomGP.Approximation.Vecchia
open Linear
variable {n : Nat}

abbrev Mask (n : Nat) := Fin n → Fin n → Bool

def active (mask : Mask n) (i j : Fin n) : Bool := mask i j && decide (j < i)

def rowMatrix (k : QMat n n) (mask : Mask n) (i : Fin n) : QMat n n := fun j l =>
  if active mask i j && active mask i l then k j l else if j = l then 1 else 0

def rowCross (k : QMat n n) (mask : Mask n) (i : Fin n) : QVec n := fun j =>
  if active mask i j then k j i else 0

structure Row (n : Nat) where
  weights : QVec n
  variance : ℚ

def fitRow (k : QMat n n) (mask : Mask n) (i : Fin n) : Option (Row n) := do
  let w ← solveVec (rowMatrix k mask i) (rowCross k mask i)
  let v := k i i - dot w (rowCross k mask i)
  if 0 < v ∧ (∀ j, active mask i j = false → w j = 0) then some ⟨w,v⟩ else none

theorem fitRow_valid (k : QMat n n) (mask : Mask n) (i : Fin n) (z : Row n)
    (h : fitRow k mask i = some z) :
    mv (rowMatrix k mask i) z.weights = rowCross k mask i ∧ 0 < z.variance ∧
      (∀ j, active mask i j = false → z.weights j = 0) := by
  unfold fitRow at h
  cases hw : solveVec (rowMatrix k mask i) (rowCross k mask i) with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    change (if 0 < k i i - dot w (rowCross k mask i) ∧ (∀ j, active mask i j = false → w j = 0)
      then some (⟨w, k i i - dot w (rowCross k mask i)⟩ : Row n) else none) = some z at h
    split at h
    next hv =>
      injection h with hz
      subst z
      exact ⟨solveVec_residual _ _ _ hw, hv.1, hv.2⟩
    next _ => contradiction

structure OrderedFactor (n : Nat) where
  residual : QMat n n
  variance : QVec n

def factorFromRows (rows : Vec (Row n) n) : OrderedFactor n :=
  ⟨fun i j => if i = j then 1 else if j < i then -(rows i).weights j else 0,
    fun i => (rows i).variance⟩

def factorPrecision (f : OrderedFactor n) : QMat n n := precision f.residual (fun i => 1 / f.variance i)

def ValidFactor (f : OrderedFactor n) : Prop :=
  (∀ i, f.residual i i = 1 ∧ 0 < f.variance i) ∧
  (∀ i j, i < j → f.residual i j = 0)

theorem factorFromRows_valid (rows : Vec (Row n) n) (h : ∀ i, 0 < (rows i).variance) :
    ValidFactor (factorFromRows rows) := by
  constructor
  · intro i
    exact ⟨by simp [factorFromRows], h i⟩
  · intro i j hij
    simp [factorFromRows, ne_of_lt hij, not_lt_of_ge hij.le]

def fit (k : QMat n n) (mask : Mask n) : Option (OrderedFactor n) :=
  let rows := fun i => fitRow k mask i
  if h : ∀ i, (rows i).isSome then some (factorFromRows (fun i => (rows i).get (h i))) else none

theorem fit_valid (k : QMat n n) (mask : Mask n) (f : OrderedFactor n) (h : fit k mask = some f) :
    ValidFactor f := by
  unfold fit at h
  dsimp only at h
  split at h
  next hs =>
    injection h with hf
    subst f
    apply factorFromRows_valid
    intro i
    have he : fitRow k mask i = some ((fitRow k mask i).get (hs i)) := by
      exact (Option.some_get (hs i)).symm
    exact (fitRow_valid _ _ _ _ he).2.1
  next _ => contradiction

theorem fit_precision_psd (k : QMat n n) (mask : Mask n) (f : OrderedFactor n) (h : fit k mask = some f) :
    IsPSD (factorPrecision f) := by
  have hv := fit_valid k mask f h
  exact precision_psd _ _ (fun i => div_nonneg zero_le_one (hv.1 i).2.le)

end AxiomGP.Approximation.Vecchia
