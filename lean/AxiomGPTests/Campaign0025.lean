import AxiomGP.Approximation.Variational
import AxiomGP.Structured.Semiseparable
import AxiomGP.GMRF.SelectedInverse
import AxiomGP.StateSpace.BlockScan
import AxiomGP.Geostatistics.CategoricalSimulation
import AxiomGP.SDE.Adaptive
import AxiomGP.SPDE.ShiftedSolves
import AxiomGP.Likelihoods.ExpectationPropagation
import AxiomGP.ProbabilisticNumerics.Collocation

/-! Independent exact fixtures for the 0016-0025 campaign. -/
namespace AxiomGPTests.Campaign0025
open AxiomGP AxiomGP.Linear

def mat2 (a b c d : ℚ) : QMat 2 2 := fun i j =>
  if i.val = 0 then if j.val = 0 then a else b else if j.val = 0 then c else d

def vec2 (a b : ℚ) : QVec 2 := fun i => if i.val = 0 then a else b

def scalar (a : ℚ) : QMat 1 1 := fun _ _ => a

def one (a : ℚ) : QVec 1 := fun _ => a

def column (a b : ℚ) : QMat 2 1 := fun i _ => vec2 a b i

def m : Approximation.Variational.Model 2 1 := ⟨column 1 2,mat2 1 0 0 1,scalar 2,1,vec2 1 2⟩
def q : Moments ℚ 1 := ⟨one 1,scalar (1/2)⟩
#guard Approximation.Variational.expectedResidual m q == 9/2
#guard (match Approximation.Variational.statistics m q with
  | some s => s.squaredResidual == 9/2 && s.priorDet == 2 && s.variationalDet == 1/2 &&
      s.priorTrace == 1/4 && s.priorMeanQuadratic == 1/2 | none => false)
#guard (match Approximation.Variational.optimumMean m with | some v => v 0 == 10/11 | none => false)
#guard (Approximation.Variational.statistics {m with noise := 0} q).isNone
#guard (Approximation.Variational.statistics m {q with covariance := scalar 0}).isNone
#guard (Approximation.Variational.statistics {m with inducing := scalar (-2)} q).isNone

#guard Structured.semiApply (vec2 3 4) (column 1 2) (column 3 1) (vec2 2 1) 0 == 7
#guard Structured.semiApply (vec2 3 4) (column 1 2) (column 3 1) (vec2 2 1) 1 == 6
#guard (match Structured.semiSolve (vec2 3 4) (column 1 2) (column 3 1) (vec2 7 6) with
  | some x => x 0 == 2 && x 1 == 1 | none => false)
#guard (match Structured.semiLDL (vec2 3 4) (column 1 2) (column 3 1) with
  | some f => f.diagonal 0 == 3 && f.diagonal 1 == 11/3 && f.lower 1 0 == 1/3 | none => false)
#guard (Structured.semiLDL (vec2 1 1) (column 1 1) (column 1 1)).isNone
#guard (Structured.semiSolve (vec2 1 1) (column 1 1) (column 1 1) (vec2 1 2)).isNone
#guard Structured.semiApply (fun _ : Fin 3 => 2) (fun i (_ : Fin 1) => (i.val : ℚ)+1)
    (fun _ _ => 1) (fun _ => 1) 1 == 5

#guard (match GMRF.SelectedInverse.inverse (mat2 3 1 1 2) with
  | some z => z 0 0 == 2/5 && z 0 1 == -1/5 && z 1 0 == -1/5 && z 1 1 == 3/5 | none => false)
#guard (match GMRF.SelectedInverse.marginalVariances (mat2 3 1 1 2) with
  | some v => v 0 == 2/5 && v 1 == 3/5 | none => false)
#guard (GMRF.SelectedInverse.inverse (mat2 1 1 1 1)).isNone
#guard (GMRF.SelectedInverse.inverse (mat2 1 2 3 4)).isNone
#guard (match GMRF.SelectedInverse.inverse (fun (i j : Fin 3) => if i=j then 2 else
    if i.val+1=j.val || j.val+1=i.val then 1 else 0) with
  | some z => z 0 0 == 3/4 && z 1 1 == 1 && z 2 2 == 3/4 && z 0 2 == 1/4 && z 0 1 == -1/2
  | none => false)

-- Energies (x-y)^2 and (y-z)^2 in two-dimensional state space.
def seg : StateSpace.BlockScan.Segment 2 := ⟨eye,mscale (-1) eye,eye,vzero,vzero,0⟩
#guard (match StateSpace.BlockScan.middle seg seg (vec2 0 2) (vec2 4 6) with
  | some y => y 0 == 2 && y 1 == 4 | none => false)
#guard (match StateSpace.BlockScan.reduce seg seg with
  | some r => StateSpace.BlockScan.value r (vec2 0 2) (vec2 4 6) == 16 | none => false)
#guard (StateSpace.BlockScan.reduce {seg with c := mzero} {seg with a := mzero}).isNone

#guard Geostatistics.Categorical.cdf (vec2 (1/4) (3/4)) 1 == 1/4
#guard Geostatistics.Categorical.choose (vec2 (1/4) (3/4)) 0 == some 0
#guard Geostatistics.Categorical.choose (vec2 (1/4) (3/4)) (1/4) == some 1
#guard Geostatistics.Categorical.choose (vec2 0 1) 0 == some 1
#guard (Geostatistics.Categorical.choose (vec2 1 1) 0).isNone
#guard (Geostatistics.Categorical.choose (vec2 1 0) 1).isNone
#guard (Geostatistics.Categorical.choose (vec2 (-1) 2) 0).isNone
#guard Geostatistics.Categorical.pluri [0] [0,1] (fun i j => 10*i+j) 1 (1/2) == 11
#guard Geostatistics.Categorical.simulate (fun (_ : List (Fin 2)) => vec2 (1/4) (3/4)) [] [0,1/4,1/8] == some [0,1,0]
#guard (Geostatistics.Categorical.simulate (fun (_ : List (Fin 2)) => vec2 1 0) [] [0,1]).isNone

#guard (match SDE.Adaptive.trial (SDE.Adaptive.constantDynamics (one 2) (scalar 3)) (one 1)
    ⟨0,2,one 4⟩ (one 1) 0 with
  | some t => t.accepted && t.coarse 0 == 17 && t.fine 0 == 17 && t.left.dw 0 == 3 && t.right.dw 0 == 1
  | none => false)
#guard (match SDE.Adaptive.trial (⟨fun _ x => x,fun _ _ => scalar 0⟩ : SDE.Dynamics ℚ 1 1) (one 1)
    ⟨0,2,one 0⟩ (one 0) (1/2) with
  | some t => !t.accepted && t.coarse 0 == 3 && t.fine 0 == 4 | none => false)
#guard (SDE.Adaptive.trial (SDE.Adaptive.constantDynamics (one 2) (scalar 3)) (one 1) ⟨0,0,one 0⟩ (one 0) 1).isNone
#guard (SDE.Adaptive.trial (SDE.Adaptive.constantDynamics (one 2) (scalar 3)) (one 1) ⟨0,1,one 0⟩ (one 0) (-1)).isNone

#guard (match SPDE.Shifted.mixture (scalar 2) [(1,3),(2,2)] with | some z => z 0 0 == 3/2 | none => false)
#guard (match SPDE.Shifted.mixture (mat2 2 1 1 2) [(1,1)] with | some z => z 0 0 == 3/8 && z 0 1 == -1/8 | none => false)
#guard (SPDE.Shifted.mixture (scalar 2) [(0,1)]).isNone
#guard (SPDE.Shifted.mixture (scalar 2) [(1,-1)]).isNone
#guard SPDE.Shifted.coarse (mat2 2 0 0 2) (column 1 1) 0 0 == 4
#guard (match SPDE.Shifted.coarseSolve (mat2 2 0 0 2) (column 1 1) (vec2 1 3) with | some z => z 0 == 1 | none => false)
#guard (SPDE.Shifted.coarseSolve (mat2 2 0 0 2) (column 0 0) (vec2 1 3)).isNone

#guard (match Likelihoods.EP.cavity ⟨3,5⟩ ⟨1,2⟩ with | some c => c.precision == 2 && c.information == 3 | none => false)
#guard (Likelihoods.EP.cavity ⟨1,2⟩ ⟨1,1⟩).isNone
#guard Likelihoods.EP.meanVariance (vec2 0 2) (vec2 1 1) == some (1,1)
#guard Likelihoods.EP.meanVariance (vec2 0 2) (vec2 3 1) == some (1/2,3/4)
#guard (Likelihoods.EP.meanVariance (vec2 0 2) (vec2 0 0)).isNone
#guard (match Likelihoods.EP.newSite ⟨3,5⟩ ⟨1,2⟩ (vec2 0 2) (vec2 1 1) with
  | some s => s.precision == -1 && s.information == -2 | none => false)
#guard (Likelihoods.EP.newSite ⟨3,5⟩ ⟨1,2⟩ (vec2 1 1) (vec2 1 1)).isNone
#guard (Likelihoods.EP.damp ⟨1,2⟩ ⟨3,4⟩ (1/2)).precision == 2

-- Exact linear collocation of a two-component coefficient vector.
def prior : Moments ℚ 2 := ⟨vec2 0 0,mat2 2 0 0 2⟩
def obs : QMat 1 2 := fun _ _ => 1
#guard (match ProbabilisticNumerics.Collocation.solve prior obs (one 4) with
  | some z => z.result.posterior.mean 0 == 2 && z.result.posterior.mean 1 == 2 &&
    z.result.posterior.covariance 0 0 == 1 && z.result.posterior.covariance 0 1 == -1 | none => false)
#guard (ProbabilisticNumerics.Collocation.solve prior (fun (_ : Fin 1) _ => 0) (one 1)).isNone
#guard (match ProbabilisticNumerics.Collocation.solve prior (mat2 1 1 1 1) (vec2 4 4) with
  | some z => z.result.posterior.mean 0 == 2 | none => false)
#guard (ProbabilisticNumerics.Collocation.solve prior (mat2 1 1 1 1) (vec2 4 5)).isNone

end AxiomGPTests.Campaign0025
