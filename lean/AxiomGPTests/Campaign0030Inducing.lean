import AxiomGP.Approximation.SupportedInducing

namespace AxiomGPTests.Campaign0030Inducing
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

def inducing0 := Approximation.SupportedInducing.split (mat 2 2 #[#[2,1],#[1,2]]) (mat 2 1 #[#[1],#[1]]) (mat 1 1 #[#[1]])
#guard (match inducing0 with | some z => eqMat z.low (mat 2 2 #[#[1,1],#[1,1]]) && eqMat z.residual (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
#guard (match inducing0 with | some z => eqMat (Approximation.SupportedInducing.fitc z (vec 2 #[(1/4),(1/2)])) (mat 2 2 #[#[(9/4),1],#[1,(5/2)]]) | none => false)
def inducing1 := Approximation.SupportedInducing.split (mat 2 2 #[#[2,1],#[1,3]]) (mat 2 2 #[#[1,1],#[1,1]]) (mat 2 2 #[#[1,1],#[1,1]])
#guard (match inducing1 with | some z => eqMat z.low (mat 2 2 #[#[1,1],#[1,1]]) && eqMat z.residual (mat 2 2 #[#[1,0],#[0,2]]) | none => false)
#guard (match inducing1 with | some z => eqMat (Approximation.SupportedInducing.fitc z (vec 2 #[(1/4),(1/2)])) (mat 2 2 #[#[(9/4),1],#[1,(7/2)]]) | none => false)
def inducing2 := Approximation.SupportedInducing.split (mat 2 2 #[#[1,0],#[0,1]]) (mat 2 1 #[#[0],#[0]]) (mat 1 1 #[#[0]])
#guard (match inducing2 with | some z => eqMat z.low (mat 2 2 #[#[0,0],#[0,0]]) && eqMat z.residual (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
#guard (match inducing2 with | some z => eqMat (Approximation.SupportedInducing.fitc z (vec 2 #[(1/4),(1/2)])) (mat 2 2 #[#[(5/4),0],#[0,(3/2)]]) | none => false)
def inducing3 := Approximation.SupportedInducing.split (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) (mat 3 2 #[#[4,2],#[2,5],#[1,3]]) (mat 2 2 #[#[4,2],#[2,5]])
#guard (match inducing3 with | some z => eqMat z.low (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,(29/16)]]) && eqMat z.residual (mat 3 3 #[#[0,0,0],#[0,0,0],#[0,0,(67/16)]]) | none => false)
#guard (match inducing3 with | some z => eqMat (Approximation.SupportedInducing.fitc z (vec 3 #[(1/4),(1/2),(3/4)])) (mat 3 3 #[#[(17/4),2,1],#[2,(11/2),3],#[1,3,(27/4)]]) | none => false)
def inducing4 := Approximation.SupportedInducing.split (mat 3 3 #[#[1,0,0],#[0,1,0],#[0,0,1]]) (mat 3 0 #[#[],#[],#[]]) (mat 0 0 #[])
#guard (match inducing4 with | some z => eqMat z.low (mat 3 3 #[#[0,0,0],#[0,0,0],#[0,0,0]]) && eqMat z.residual (mat 3 3 #[#[1,0,0],#[0,1,0],#[0,0,1]]) | none => false)
#guard (match inducing4 with | some z => eqMat (Approximation.SupportedInducing.fitc z (vec 3 #[(1/4),(1/2),(3/4)])) (mat 3 3 #[#[(5/4),0,0],#[0,(3/2),0],#[0,0,(7/4)]]) | none => false)
def inducing5 := Approximation.SupportedInducing.split (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]])
#guard (match inducing5 with | some z => eqMat z.low (mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]]) && eqMat z.residual (mat 3 3 #[#[0,0,0],#[0,0,0],#[0,0,0]]) | none => false)
#guard (match inducing5 with | some z => eqMat (Approximation.SupportedInducing.fitc z (vec 3 #[(1/4),(1/2),(3/4)])) (mat 3 3 #[#[(17/4),2,1],#[2,(11/2),3],#[1,3,(27/4)]]) | none => false)
#guard (Approximation.SupportedInducing.split (mat 1 1 #[#[1]]) (mat 1 1 #[#[2]]) (mat 1 1 #[#[1]])).isNone
#guard (Approximation.SupportedInducing.split (eye : QMat 2 2) (mzero : QMat 2 1) (mat 1 1 #[#[-1]])).isNone
#guard (Approximation.SupportedInducing.split (eye : QMat 2 2) (mat 2 1 #[#[1],#[0]]) (mat 1 1 #[#[0]])).isNone

end AxiomGPTests.Campaign0030Inducing
