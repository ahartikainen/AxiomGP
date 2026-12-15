import AxiomGP.Geostatistics.VariogramFit

namespace AxiomGPTests.Campaign0030Variogram
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

#guard (Geostatistics.VariogramFit.bin (vec 3 #[1,3,7]) [(0,1),(1,2),(0,2)]) == some (28/3)
#guard (Geostatistics.VariogramFit.bin (vec 3 #[1,3,7]) []) == none
#guard (Geostatistics.VariogramFit.bin (vec 3 #[1,3,7]) [(1,1)]) == some 0
#guard Geostatistics.VariogramFit.fit (vec 3 #[1,1,1]) (vec 3 #[1,2,3]) (vec 3 #[2,4,6]) == some 2
#guard Geostatistics.VariogramFit.fit (vec 3 #[2,1,3]) (vec 3 #[1,2,3]) (vec 3 #[1,5,7]) == some (25/11)
#guard Geostatistics.VariogramFit.fit (vec 2 #[1,0]) (vec 2 #[1,100]) (vec 2 #[2,0]) == some 2
#guard Geostatistics.VariogramFit.fit (vec 2 #[1,2]) (vec 2 #[1,2]) (vec 2 #[-1,-2]) == some 0
#guard Geostatistics.VariogramFit.fit (vec 2 #[1,1]) (vec 2 #[1,2]) (vec 2 #[0,0]) == some 0
#guard Geostatistics.VariogramFit.fit (vec 3 #[0,1,2]) (vec 3 #[0,1,3]) (vec 3 #[3,4,5]) == some (34/19)
#guard (Geostatistics.VariogramFit.fit (vec 2 #[1,-1]) (vec 2 #[2,1]) (vec 2 #[1,2])).isNone
#guard (Geostatistics.VariogramFit.fit (vec 2 #[0,0]) (vec 2 #[2,1]) (vec 2 #[1,2])).isNone
#guard (Geostatistics.VariogramFit.fit (vec 2 #[1,1]) (vec 2 #[0,0]) (vec 2 #[1,2])).isNone

end AxiomGPTests.Campaign0030Variogram
