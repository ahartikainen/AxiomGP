import AxiomGP.Geostatistics.FieldBank

namespace AxiomGPTests.Campaign0030FieldBank
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)


def fields : Fin 4 → Vec (Fin 2) 3 := fun i j =>
  if i=0 then (if j=2 then 1 else 0) else
  if i=1 then (if j=0 then 0 else 1) else
  if i=2 then (if j=1 then 0 else 1) else 1

def prior := vec 4 #[1/10,2/10,3/10,4/10]
#guard Geostatistics.FieldBank.evidence prior (Geostatistics.FieldBank.matchesField fields [(0,0)]) == 3/10
#guard (match Geostatistics.FieldBank.condition prior (Geostatistics.FieldBank.matchesField fields [(0,0)]) with | some z => eqVec z (vec 4 #[1/3,2/3,0,0]) | none => false)
#guard (match Geostatistics.FieldBank.condition prior (Geostatistics.FieldBank.matchesField fields [(0,0)]) >>= fun z => Geostatistics.FieldBank.condition z (Geostatistics.FieldBank.matchesField fields [(1,1)]) with | some z => eqVec z (vec 4 #[0,1,0,0]) | none => false)
#guard (match Geostatistics.FieldBank.condition prior (Geostatistics.FieldBank.matchesField fields [(0,0),(1,1)]) with | some z => eqVec z (vec 4 #[0,1,0,0]) | none => false)
#guard Geostatistics.FieldBank.draw fields prior [(0,0)] 0 == some 0
#guard Geostatistics.FieldBank.draw fields prior [(0,0)] (1/3) == some 1
#guard Geostatistics.FieldBank.draw fields prior [(0,0)] (99/100) == some 1
#guard Geostatistics.FieldBank.draw fields prior [(0,1)] 0 == some 2
#guard Geostatistics.FieldBank.draw fields prior [(0,1)] (3/7) == some 3
#guard (Geostatistics.FieldBank.draw fields prior [(0,0),(0,1)] 0).isNone
#guard (Geostatistics.FieldBank.draw fields prior [] 1).isNone
#guard (Geostatistics.FieldBank.draw fields prior [] (-1/10)).isNone
#guard (Geostatistics.FieldBank.draw fields (vec 4 #[1,1,1,1]) [] 0).isNone
#guard (Geostatistics.FieldBank.draw fields (vec 4 #[1,0,0,0]) [(0,1)] 0).isNone

end AxiomGPTests.Campaign0030FieldBank
