import AxiomGP.Approximation.VariationalGap

namespace AxiomGPTests.Campaign0029Variational
open AxiomGP AxiomGP.Linear

def p : QMat 2 2 := fun i j => if i = j then (if i = 0 then 4 else 3) else 1

def pinv : QMat 2 2 := fun i j => if i = j then (if i = 0 then 3/11 else 4/11) else -1/11

#guard (match ldl p with | some f => f.diagonal 0 == 4 && f.diagonal 1 == 11/4 | none => false)
#guard Approximation.VariationalGap.trace p == 7
#guard (match ldl p with
  | some f => let r := Approximation.VariationalGap.relative f eye
              r 0 0 == 17/16 && r 0 1 == 1/4 && r 1 0 == 1/4 && r 1 1 == 1
  | none => false)
#guard (match ldl p with
  | some f => match ldl (Approximation.VariationalGap.relative f eye) with
              | some g => g.diagonal 0 == 17/16 && g.diagonal 1 == 16/17
              | none => false
  | none => false)
#guard (match ldl p with
  | some f => match ldl (Approximation.VariationalGap.relative f eye) with
              | some g => f.diagonal 0*g.diagonal 0 + f.diagonal 1*g.diagonal 1 <= 7
              | none => false
  | none => false)
#guard (match ldl p with
  | some f => let r := Approximation.VariationalGap.relative f pinv
              r 0 0 == 1/4 && r 1 1 == 4/11 && r 0 1 == 0 && r 1 0 == 0
  | none => false)
#guard (match ldl p with
  | some f => match ldl (Approximation.VariationalGap.relative f pinv) with
              | some g => f.diagonal 0*g.diagonal 0 == 1 && f.diagonal 1*g.diagonal 1 == 1
              | none => false
  | none => false)
#guard (ldl (fun _ _ => 1 : QMat 2 2)).isNone
end AxiomGPTests.Campaign0029Variational
