import AxiomGP.Kernels.Posterior

namespace AxiomGPTests.Campaign0030Posterior
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

def poly : Kernels.Kernel ℚ ℚ := fun x y => 1+x*y+x^2*y^2

#guard (match Kernels.Posterior.prepare poly (vec 2 #[0,1]) (mat 2 2 #[#[0,0],#[0,0]]) with | some z => eqMat (Kernels.gram z (vec 4 #[-1,0,1,2])) (mat 4 4 #[#[2,0,0,2],#[0,0,0,0],#[0,0,0,0],#[2,0,0,2]]) | none => false)
#guard (match Kernels.Posterior.prepare poly (vec 2 #[1,1]) (mat 2 2 #[#[1,0],#[0,1]]) with | some z => eqMat (Kernels.gram z (vec 3 #[0,1,2])) (mat 3 3 #[#[(5/7),(1/7),-1],#[(1/7),(3/7),1],#[-1,1,7]]) | none => false)
#guard (match Kernels.Posterior.prepare poly (vec 1 #[0]) (mat 1 1 #[#[0]]) with | some z => eqMat (Kernels.gram z (vec 3 #[0,1,-1])) (mat 3 3 #[#[0,0,0],#[0,2,0],#[0,0,2]]) | none => false)
#guard (match Kernels.Posterior.prepare poly (vec 3 #[0,1,2]) (mat 3 3 #[#[1,0,0],#[0,2,0],#[0,0,3]]) with | some z => eqMat (Kernels.gram z (vec 4 #[-1,0,1,2])) (mat 4 4 #[#[(282/127),(60/127),(-18/127),(48/127)],#[(60/127),(56/127),(34/127),(-6/127)],#[(-18/127),(34/127),(66/127),(78/127)],#[(48/127),(-6/127),(78/127),(300/127)]]) | none => false)
#guard (match Kernels.Posterior.prepare poly (vec 3 #[0,1,2]) (mat 3 3 #[#[0,0,0],#[0,0,0],#[0,0,0]]) with | some z => eqMat (Kernels.gram z (vec 4 #[-1,0,1,2])) (mat 4 4 #[#[0,0,0,0],#[0,0,0,0],#[0,0,0,0],#[0,0,0,0]]) | none => false)
#guard (Kernels.Posterior.prepare poly (vec 2 #[1,1]) mzero).isNone

#guard (match Kernels.Posterior.prepare poly (vzero : QVec 0) mzero with | some z => z 2 3 == poly 2 3 | none => false)

end AxiomGPTests.Campaign0030Posterior
