import AxiomGP.Geostatistics.Intrinsic

namespace AxiomGPTests.Campaign0030Intrinsic
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

def intrinsic0 := Geostatistics.Intrinsic.fit (mat 2 2 #[#[0,1],#[1,0]]) (vec 2 #[(1/2),(1/2)])
#guard (match intrinsic0 with | some z => Geostatistics.Intrinsic.error (mat 2 2 #[#[0,1],#[1,0]]) (vec 2 #[(1/2),(1/2)]) z.primal == (1/2) | none => false)
#guard (match intrinsic0 with | some z => dot z.primal (fun _ => 1) == 1 | none => false)
def intrinsic1 := Geostatistics.Intrinsic.fit (mat 3 3 #[#[0,1,(5/2)],#[1,0,(3/2)],#[(5/2),(3/2),0]]) (vec 3 #[2,1,(1/2)])
#guard (match intrinsic1 with | some z => Geostatistics.Intrinsic.error (mat 3 3 #[#[0,1,(5/2)],#[1,0,(3/2)],#[(5/2),(3/2),0]]) (vec 3 #[2,1,(1/2)]) z.primal == (2/3) | none => false)
#guard (match intrinsic1 with | some z => dot z.primal (fun _ => 1) == 1 | none => false)
def intrinsic2 := Geostatistics.Intrinsic.fit (mat 4 4 #[#[0,(1/2),(1/2),2],#[(1/2),0,0,(3/2)],#[(1/2),0,0,(3/2)],#[2,(3/2),(3/2),0]]) (vec 4 #[(1/2),0,0,(3/2)])
#guard (match intrinsic2 with | some z => Geostatistics.Intrinsic.error (mat 4 4 #[#[0,(1/2),(1/2),2],#[(1/2),0,0,(3/2)],#[(1/2),0,0,(3/2)],#[2,(3/2),(3/2),0]]) (vec 4 #[(1/2),0,0,(3/2)]) z.primal == 0 | none => false)
#guard (match intrinsic2 with | some z => dot z.primal (fun _ => 1) == 1 | none => false)
def intrinsic3 := Geostatistics.Intrinsic.fit (mat 3 3 #[#[0,(1/2),2],#[(1/2),0,(3/2)],#[2,(3/2),0]]) (vec 3 #[3,(5/2),1])
#guard (match intrinsic3 with | some z => Geostatistics.Intrinsic.error (mat 3 3 #[#[0,(1/2),2],#[(1/2),0,(3/2)],#[2,(3/2),0]]) (vec 3 #[3,(5/2),1]) z.primal == 2 | none => false)
#guard (match intrinsic3 with | some z => dot z.primal (fun _ => 1) == 1 | none => false)
def intrinsic4 := Geostatistics.Intrinsic.fit (mat 3 3 #[#[0,(1/2),2],#[(1/2),0,(3/2)],#[2,(3/2),0]]) (vec 3 #[0,(1/2),2])
#guard (match intrinsic4 with | some z => Geostatistics.Intrinsic.error (mat 3 3 #[#[0,(1/2),2],#[(1/2),0,(3/2)],#[2,(3/2),0]]) (vec 3 #[0,(1/2),2]) z.primal == 0 | none => false)
#guard (match intrinsic4 with | some z => dot z.primal (fun _ => 1) == 1 | none => false)
#guard (Geostatistics.Intrinsic.fit (mzero : QMat 0 0) vzero).isNone
#guard (Geostatistics.Intrinsic.fit (mzero : QMat 2 2) (vec 2 #[1,2])).isNone

end AxiomGPTests.Campaign0030Intrinsic
