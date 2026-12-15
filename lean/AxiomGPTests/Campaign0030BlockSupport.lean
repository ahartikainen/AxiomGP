import AxiomGP.Kernels.BlockSupport

namespace AxiomGPTests.Campaign0030BlockSupport
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

#guard (match Kernels.BlockSupport.checkedBlock (mat 2 3 #[#[(1/2),(1/2),0],#[0,(1/3),(2/3)]]) (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) with | some z => eqMat z (mat 2 2 #[#[(13/4),(5/2)],#[(5/2),(41/9)]]) | none => false)
#guard (match Kernels.BlockSupport.checkedBlock (mat 3 3 #[#[1,0,0],#[0,1,0],#[0,0,1]]) (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) with | some z => eqMat z (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) | none => false)
#guard (match Kernels.BlockSupport.checkedBlock (mat 1 3 #[#[0,0,1]]) (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) with | some z => eqMat z (mat 1 1 #[#[6]]) | none => false)
#guard (match Kernels.BlockSupport.checkedBlock (mat 1 3 #[#[(1/3),(1/3),(1/3)]]) (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) with | some z => eqMat z (mat 1 1 #[#[3]]) | none => false)
#guard (Kernels.BlockSupport.checkedBlock (mat 1 2 #[#[2,-1]]) (eye : QMat 2 2)).isNone
#guard (Kernels.BlockSupport.checkedBlock (mat 1 2 #[#[1,1]]) (eye : QMat 2 2)).isNone
#guard (Kernels.BlockSupport.checkedBlock (mzero : QMat 1 0) mzero).isNone
#guard Kernels.BlockSupport.average (vec 3 #[1/4,1/4,1/2]) (vec 3 #[1,2,5]) == 13/4
#guard Kernels.BlockSupport.cross (vec 2 #[1/2,1/2]) (mat 2 2 #[#[4,1],#[1,2]]) (vec 2 #[1/4,3/4]) == 7/4

end AxiomGPTests.Campaign0030BlockSupport
