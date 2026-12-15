import Mathlib.Tactic.FinCases
import AxiomGP.Approximation.StructuredUpdates
import AxiomGP.Structured.Probing
import AxiomGP.GMRF.SpatialPrecision
import AxiomGP.Geostatistics.FiniteFields
import AxiomGP.Processes.FiniteDynamics
import AxiomGP.SDE.Implicit
import AxiomGP.Likelihoods.FiniteBayes
import AxiomGP.ProbabilisticNumerics.Design
import AxiomGP.Solvers.Preconditioned
import AxiomGP.Interop.CheckedDispatch
import AxiomGP.Interop.Selection

/-! Independent exact regression fixtures for rounds 009-015. -/
namespace AxiomGPTests.Campaign0015
open AxiomGP AxiomGP.Linear

def mat2 (a b c d : ℚ) : QMat 2 2 := fun i j =>
  if i.val = 0 then if j.val = 0 then a else b else if j.val = 0 then c else d

def vec2 (a b : ℚ) : QVec 2 := fun i => if i.val = 0 then a else b

def scalar (a : ℚ) : QMat 1 1 := fun _ _ => a

def one (a : ℚ) : QVec 1 := fun _ => a

def column (a b : ℚ) : QMat 2 1 := fun i _ => vec2 a b i

open Approximation.StructuredUpdates
#guard ski (column 1 2) (scalar 3) 1 0 == 6
#guard mv (ski (column 1 2) (scalar 3)) (vec2 2 3) 1 == 48
#guard fitc (mat2 1 2 2 4) (vec2 3 2) (vec2 1 1) 0 0 == 5
#guard fitc (mat2 1 2 2 4) (vec2 3 2) (vec2 1 1) 0 1 == 2
#guard (match rankUpdate (mat2 2 0 0 3) (mat2 (1/2) 0 0 (1/3)) (column 1 2) with
  | some z => z 0 0 == 7/17 && z 0 1 == -2/17 && z 1 1 == 3/17 | none => false)
#guard (rankUpdate (mat2 2 0 0 3) eye (column 1 2)).isNone
#guard (rankUpdate (scalar (-1)) (scalar (-1)) (scalar 1)).isNone
#guard tracePenalty (mat2 2 1 1 4) 3 == some 1
#guard (tracePenalty (scalar 1) 0).isNone
#guard Structured.Probing.estimate (mat2 2 1 1 3) (mat2 1 1 1 (-1)) (vec2 (1/2) (1/2)) == 5
#guard Structured.Probing.probeMoment (mat2 1 1 1 (-1)) (vec2 (1/2) (1/2)) 0 1 == 0

def edges : Vec (SPDE.Edge 2) 1 := fun _ => ⟨0,1⟩
#guard GMRF.Spatial.properGraph edges (one 2) (vec2 1 3) 0 0 == 3
#guard GMRF.Spatial.properGraph edges (one 2) (vec2 1 3) 0 1 == -2
#guard mv (GMRF.Spatial.properGraph edges (one 2) (vec2 1 3)) (vec2 4 4) 1 == 12
#guard GMRF.Spatial.sarPrecision (mat2 0 1 1 0) (1/2) (vec2 1 1) 0 1 == -1
#guard GMRF.Spatial.massPrecision (mat2 1 (-1) 0 2) (vec2 2 3) 1 1 == 14
#guard (match GMRF.Spatial.selectedCovariance (mat2 3 1 1 2) (fun (_ : Fin 1) => (1 : Fin 2)) with
  | some z => z 0 0 == 3/5 | none => false)
#guard (GMRF.Spatial.selectedCovariance (mat2 1 1 1 1) (fun (_ : Fin 1) => (0 : Fin 2))).isNone
#guard Geostatistics.Fields.barrier (fun x : Nat => x / 2) (fun _ _ => (3 : ℚ)) 0 1 == 3
#guard Geostatistics.Fields.barrier (fun x : Nat => x / 2) (fun _ _ => (3 : ℚ)) 0 3 == 0
#guard Geostatistics.Fields.category [(-1),0,1] 0 == 2
#guard Geostatistics.Fields.category [] 2 == 0
#guard (match Geostatistics.Fields.composition (vec2 2 3) with
  | some z => z 0 == 2/5 && z 1 == 3/5 | none => false)
#guard (Geostatistics.Fields.composition (vec2 (-1) 3)).isNone

def generator : Processes.FiniteDynamics.Generator 2 := ⟨mat2 (-2) 2 3 (-3),by decide,by intro i; fin_cases i <;> norm_num [mat2, Fin.sum_univ_succ]⟩
#guard (match Processes.FiniteDynamics.eulerKernel generator (1/4) with
  | some k => k.transition 0 0 == 1/2 && k.transition 1 0 == 3/4 | none => false)
#guard (Processes.FiniteDynamics.eulerKernel generator 1).isNone
#guard (Processes.FiniteDynamics.eulerKernel generator (-1)).isNone
#guard Processes.FiniteDynamics.garch 1 (1/4) (1/2) 4 2 == 4
#guard Processes.FiniteDynamics.garchStationary 1 (1/4) (1/2) == some 4
#guard (Processes.FiniteDynamics.garchStationary 1 (1/2) (1/2)).isNone
#guard Processes.FiniteDynamics.hawkesUpdate 2 3 (1/2) 6 == 7
#guard (match SDE.implicitEuler (scalar (-2)) (one 1) (scalar 3) (one 4) 1 (one 2) with
  | some z => z 0 == 11/3 | none => false)
#guard (SDE.implicitEuler (scalar 1) (one 0) (scalar 0) (one 1) 1 (one 0)).isNone
#guard SDE.additiveHeun (fun _ x => x) (scalar 1) (one 2) ⟨0,1,one 1⟩ 0 == 13/2
#guard SDE.additiveHeun (fun _ x => x) (scalar 1) (one 2) ⟨0,0,one 0⟩ 0 == 2

#guard Likelihoods.FiniteBayes.bernoulli (1/4) true == some (1/4)
#guard Likelihoods.FiniteBayes.bernoulli (1/4) false == some (3/4)
#guard (Likelihoods.FiniteBayes.bernoulli (5/4) true).isNone
#guard Likelihoods.FiniteBayes.evidence (vec2 (1/3) (2/3)) (vec2 3 1) == 5/3
#guard (match Likelihoods.FiniteBayes.update (vec2 (1/3) (2/3)) (vec2 3 1) with
  | some z => z 0 == 3/5 && z 1 == 2/5 | none => false)
#guard (Likelihoods.FiniteBayes.update (vec2 1 1) (vec2 1 1)).isNone
#guard (Likelihoods.FiniteBayes.update (vec2 (1/2) (1/2)) (vec2 0 0)).isNone
#guard (match Likelihoods.FiniteBayes.laplace ⟨one 1,one 2,scalar 4⟩ with
  | some z => z.mean 0 == 3/2 && z.covariance 0 0 == 1/4 | none => false)
#guard (Likelihoods.FiniteBayes.laplace ⟨one 1,one 2,scalar 0⟩).isNone
#guard (Likelihoods.FiniteBayes.laplace ⟨one 1,one 2,scalar (-1)⟩).isNone
#guard ProbabilisticNumerics.Design.updatedVariance 3 2 2 == some 1
#guard (ProbabilisticNumerics.Design.updatedVariance 1 2 2).isNone
#guard (ProbabilisticNumerics.Design.reduction 2 0).isNone
#guard ProbabilisticNumerics.Design.average (vec2 1 3) == some 2
#guard (ProbabilisticNumerics.Design.average (fun (_ : Fin 0) => (0 : ℚ))).isNone
#guard ProbabilisticNumerics.Design.correction (vec2 1 3) (vec2 2 5) 1 == 2

#guard (match Solvers.PCG.solve (mv (mat2 2 0 0 3)) (fun x => vec2 (x 0/2) (x 1/3)) (vec2 4 9) (vec2 0 0) 1 with
  | some z => z 0 == 2 && z 1 == 3 | none => false)
#guard (Solvers.PCG.solve (mv (scalar (-1))) id (one 1) (one 0) 1).isNone
#guard (Solvers.PCG.solve (mv (scalar 1)) id (one 1) (one 0) 0).isNone
#guard (match Solvers.PCG.jacobi (vec2 2 3) (vec2 4 9) with
  | some z => z 0 == 2 && z 1 == 3 | none => false)
#guard (Solvers.PCG.jacobi (vec2 2 0) (vec2 4 9)).isNone

def version : Interop.ContractVersion := ⟨"linear-solve",1,0⟩
def offer : Interop.ContractOffer := ⟨version,[.solve]⟩
def request : Interop.ProviderRequest := ⟨⟨version,[.solve]⟩,true,100,none⟩
def makeCandidate (name ver : String) (bytes : Nat) : Interop.ProviderCandidate :=
  ⟨⟨name,ver,"fixture"⟩,offer,⟨name,.covariance,.exactModel,true,true⟩,bytes,none⟩
def good : Interop.CheckedDispatch.OfferedSolver := ⟨makeCandidate "axiomgp-reference" "1" 20,Interop.referenceNumerics⟩
def bad : Interop.CheckedDispatch.OfferedSolver := ⟨makeCandidate "bad" "1" 20,⟨"bad","1",fun _ _ _ _ => some mzero⟩⟩
#guard (match Interop.CheckedDispatch.dispatch request (scalar 2) (scalar 6) [bad,good] with
  | some z => z.solution 0 0 == 3 && z.candidate.identity.library == "axiomgp-reference" | none => false)
#guard (Interop.CheckedDispatch.dispatch request (scalar 2) (scalar 6) [bad]).isNone
#guard (Interop.CheckedDispatch.dispatch request (scalar 2) (scalar 6) [{good with metadata := makeCandidate "different" "1" 20}]).isNone
#guard (Interop.CheckedDispatch.dispatch request (scalar 2) (scalar 6) [{good with metadata := makeCandidate "axiomgp-reference" "1" 200}]).isNone
#guard (match Interop.Selection.best request [⟨good.metadata,10⟩,⟨makeCandidate "other" "1" 5,3⟩] with
  | some z => z.cost == 3 | none => false)
#guard (match Interop.Selection.best request [⟨makeCandidate "over" "1" 200,1⟩,⟨good.metadata,10⟩] with
  | some z => z.cost == 10 | none => false)
#guard (Interop.Selection.best request [⟨makeCandidate "over" "1" 200,1⟩]).isNone
#guard (Interop.Selection.best request []).isNone

end AxiomGPTests.Campaign0015
