import AxiomGP.Approximation.VecchiaExact

namespace AxiomGPTests.Campaign0030Vecchia
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

def vc0 := mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]
#guard (match Approximation.Vecchia.fit vc0 Approximation.Vecchia.fullMask with | some z => eqMat (mm (mm z.residual vc0) (transpose z.residual)) (diag z.variance) | none => false)
#guard (match Approximation.Vecchia.fit vc0 Approximation.Vecchia.fullMask >>= Approximation.Vecchia.covariance with | some z => eqMat z vc0 | none => false)
#guard (match Approximation.Vecchia.fit vc0 (fun i j => decide (j.val+1=i.val)) >>= Approximation.Vecchia.covariance with | some z => eqMat z (mat 3 3 #[#[4,2,(6/5)],#[2,5,3],#[(6/5),3,6]]) | none => false)
def vc1 := mat 3 3 #[#[2,1,0],#[1,3,1],#[0,1,4]]
#guard (match Approximation.Vecchia.fit vc1 Approximation.Vecchia.fullMask with | some z => eqMat (mm (mm z.residual vc1) (transpose z.residual)) (diag z.variance) | none => false)
#guard (match Approximation.Vecchia.fit vc1 Approximation.Vecchia.fullMask >>= Approximation.Vecchia.covariance with | some z => eqMat z vc1 | none => false)
#guard (match Approximation.Vecchia.fit vc1 (fun i j => decide (j.val+1=i.val)) >>= Approximation.Vecchia.covariance with | some z => eqMat z (mat 3 3 #[#[2,1,(1/3)],#[1,3,1],#[(1/3),1,4]]) | none => false)
def vc2 := mat 4 4 #[#[4,1,1,0],#[1,4,1,1],#[1,1,4,1],#[0,1,1,4]]
#guard (match Approximation.Vecchia.fit vc2 Approximation.Vecchia.fullMask with | some z => eqMat (mm (mm z.residual vc2) (transpose z.residual)) (diag z.variance) | none => false)
#guard (match Approximation.Vecchia.fit vc2 Approximation.Vecchia.fullMask >>= Approximation.Vecchia.covariance with | some z => eqMat z vc2 | none => false)
#guard (match Approximation.Vecchia.fit vc2 (fun i j => decide (j.val+1=i.val)) >>= Approximation.Vecchia.covariance with | some z => eqMat z (mat 4 4 #[#[4,1,(1/4),(1/16)],#[1,4,1,(1/4)],#[(1/4),1,4,1],#[(1/16),(1/4),1,4]]) | none => false)
def vc3 := mat 2 2 #[#[1,0],#[0,1]]
#guard (match Approximation.Vecchia.fit vc3 Approximation.Vecchia.fullMask with | some z => eqMat (mm (mm z.residual vc3) (transpose z.residual)) (diag z.variance) | none => false)
#guard (match Approximation.Vecchia.fit vc3 Approximation.Vecchia.fullMask >>= Approximation.Vecchia.covariance with | some z => eqMat z vc3 | none => false)
#guard (match Approximation.Vecchia.fit vc3 (fun i j => decide (j.val+1=i.val)) >>= Approximation.Vecchia.covariance with | some z => eqMat z (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
def vc4 := mat 1 1 #[#[3]]
#guard (match Approximation.Vecchia.fit vc4 Approximation.Vecchia.fullMask with | some z => eqMat (mm (mm z.residual vc4) (transpose z.residual)) (diag z.variance) | none => false)
#guard (match Approximation.Vecchia.fit vc4 Approximation.Vecchia.fullMask >>= Approximation.Vecchia.covariance with | some z => eqMat z vc4 | none => false)
#guard (match Approximation.Vecchia.fit vc4 (fun i j => decide (j.val+1=i.val)) >>= Approximation.Vecchia.covariance with | some z => eqMat z (mat 1 1 #[#[3]]) | none => false)
#guard (Approximation.Vecchia.fit (mat 2 2 #[#[1,1],#[1,1]]) Approximation.Vecchia.fullMask).isNone

#guard (Approximation.Vecchia.fit (mat 2 2 #[#[1,2],#[2,1]]) Approximation.Vecchia.fullMask).isNone

end AxiomGPTests.Campaign0030Vecchia
