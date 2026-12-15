import AxiomGP.Geostatistics.HardDraw

namespace AxiomGPTests.Campaign0030HardDraw
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

def hd0 : Moments ℚ 2 := ⟨(vec 2 #[1,2]),(mat 2 2 #[#[1,0],#[0,1]])⟩
#guard (match Geostatistics.HardDraw.sample hd0 (mat 1 2 #[#[1,1]]) (vec 1 #[7]) (vec 2 #[3,5]) with | some r => eqVec r (vec 2 #[(5/2),(9/2)]) | none => false)
#guard (match Geostatistics.HardDraw.sample hd0 (mat 1 2 #[#[1,1]]) (vec 1 #[7]) (vec 2 #[3,5]) with | some r => eqVec (mv (mat 1 2 #[#[1,1]]) r) (vec 1 #[7]) | none => false)
def hd1 : Moments ℚ 2 := ⟨(vec 2 #[1,2]),(mat 2 2 #[#[1,1],#[1,1]])⟩
#guard (match Geostatistics.HardDraw.sample hd1 (mat 2 2 #[#[1,0],#[1,0]]) (vec 2 #[7,7]) (vec 2 #[3,4]) with | some r => eqVec r (vec 2 #[7,8]) | none => false)
#guard (match Geostatistics.HardDraw.sample hd1 (mat 2 2 #[#[1,0],#[1,0]]) (vec 2 #[7,7]) (vec 2 #[3,4]) with | some r => eqVec (mv (mat 2 2 #[#[1,0],#[1,0]]) r) (vec 2 #[7,7]) | none => false)
def hd2 : Moments ℚ 3 := ⟨(vec 3 #[1,2,3]),(mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]])⟩
#guard (match Geostatistics.HardDraw.sample hd2 (mat 2 3 #[#[1,1,0],#[0,1,1]]) (vec 2 #[2,3]) (vec 3 #[4,3,5]) with | some r => eqVec r (vec 3 #[(19/10),(1/10),(29/10)]) | none => false)
#guard (match Geostatistics.HardDraw.sample hd2 (mat 2 3 #[#[1,1,0],#[0,1,1]]) (vec 2 #[2,3]) (vec 3 #[4,3,5]) with | some r => eqVec (mv (mat 2 3 #[#[1,1,0],#[0,1,1]]) r) (vec 2 #[2,3]) | none => false)
def hd3 : Moments ℚ 2 := ⟨(vec 2 #[2,4]),(mat 2 2 #[#[2,0],#[0,0]])⟩
#guard (match Geostatistics.HardDraw.sample hd3 (mat 1 2 #[#[1,1]]) (vec 1 #[8]) (vec 2 #[0,4]) with | some r => eqVec r (vec 2 #[4,4]) | none => false)
#guard (match Geostatistics.HardDraw.sample hd3 (mat 1 2 #[#[1,1]]) (vec 1 #[8]) (vec 2 #[0,4]) with | some r => eqVec (mv (mat 1 2 #[#[1,1]]) r) (vec 1 #[8]) | none => false)
def hd4 : Moments ℚ 2 := ⟨(vec 2 #[1,2]),(mat 2 2 #[#[0,0],#[0,0]])⟩
#guard (match Geostatistics.HardDraw.sample hd4 (mat 2 2 #[#[1,0],#[0,1]]) (vec 2 #[1,2]) (vec 2 #[1,2]) with | some r => eqVec r (vec 2 #[1,2]) | none => false)
#guard (match Geostatistics.HardDraw.sample hd4 (mat 2 2 #[#[1,0],#[0,1]]) (vec 2 #[1,2]) (vec 2 #[1,2]) with | some r => eqVec (mv (mat 2 2 #[#[1,0],#[0,1]]) r) (vec 2 #[1,2]) | none => false)
#guard (Geostatistics.HardDraw.sample hd1 (mat 2 2 #[#[1,0],#[1,0]]) (vec 2 #[7,8]) (vec 2 #[3,4])).isNone
#guard (Geostatistics.HardDraw.sample hd1 (mat 1 2 #[#[1,0]]) (vec 1 #[7]) (vec 2 #[3,9])).isNone
#guard (Geostatistics.HardDraw.sample hd4 (mat 1 2 #[#[1,0]]) (vec 1 #[9]) (vec 2 #[1,2])).isNone

end AxiomGPTests.Campaign0030HardDraw
