import AxiomGP.Foundations.Solve

namespace AxiomGP.Splines
open Linear

def firstDifference (n : Nat) : Mat ℚ n (n + 1) := fun i j =>
  if j.val = i.val then -1 else if j.val = i.val + 1 then 1 else 0

def secondDifference (n : Nat) : Mat ℚ n (n + 2) := fun i j =>
  if j.val = i.val then 1 else if j.val = i.val + 1 then -2 else if j.val = i.val + 2 then 1 else 0

def penalty {R : Type} [CommSemiring R] {n p : Nat} (d : Mat R p n) : Mat R n n := mm (transpose d) d

theorem penalty_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {n p : Nat}
    (d : Mat R p n) : IsPSD (penalty d) := by
  simpa only [penalty, transpose_transpose] using gram_psd (transpose d)

structure FitSpec (n p q : Nat) where
  design : Mat ℚ n p
  weight : Mat ℚ n n
  difference : Mat ℚ q p
  smoothing : ℚ
  data : Vec ℚ n

def normalMatrix {n p q : Nat} (s : FitSpec n p q) : Mat ℚ p p :=
  madd (mm (mm (transpose s.design) s.weight) s.design) (mscale s.smoothing (penalty s.difference))

def normalRhs {n p q : Nat} (s : FitSpec n p q) : Vec ℚ p := mv (transpose s.design) (mv s.weight s.data)

def fit {n p q : Nat} (s : FitSpec n p q) : Option (Vec ℚ p) :=
  if s.smoothing < 0 then none else solveVec (normalMatrix s) (normalRhs s)

theorem fit_residual {n p q : Nat} (s : FitSpec n p q) (b : Vec ℚ p) (h : fit s = some b) :
    mv (normalMatrix s) b = normalRhs s := by
  unfold fit at h
  split at h
  next _ => contradiction
  next _ => exact solveVec_residual _ _ _ h

end AxiomGP.Splines
