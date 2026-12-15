import AxiomGP.Approximation.Multiresolution
import AxiomGP.Approximation.Online
import AxiomGP.Approximation.RankDowndates
import AxiomGP.Geostatistics.Empirical
import AxiomGP.Geostatistics.RankTransforms
import AxiomGP.Geostatistics.ScaleMixtures
import AxiomGP.Interop.WorkPlan
import AxiomGP.Kernels.FiniteModels
import AxiomGP.Likelihoods.Counts
import AxiomGP.ProbabilisticNumerics.Chaos
import AxiomGP.Processes.TimeSeries
import AxiomGP.SDE.Recursive
import AxiomGP.SPDE.SpaceTime
import AxiomGP.Splines.Curvature
import AxiomGP.Splines.TensorWavelet
import AxiomGP.StateSpace.ContinuousDiscrete
import AxiomGP.StateSpace.FixedLag
import AxiomGP.StateSpace.Robust
import AxiomGP.Structured.Blocks
import AxiomGP.Structured.FactorSolves

/-! Independent exact fixtures for the full-L2 closure campaign batch. -/
namespace AxiomGPTests.Campaign0026
open AxiomGP AxiomGP.Linear

def mat2 (a b c d : ℚ) : QMat 2 2 := fun i j =>
  if i.val=0 then if j.val=0 then a else b else if j.val=0 then c else d

def vec2 (a b : ℚ) : QVec 2 := fun i => if i.val=0 then a else b

def vec3 (a b c : ℚ) : QVec 3 := fun i => if i.val=0 then a else if i.val=1 then b else c

def scalar (a : ℚ) : QMat 1 1 := fun _ _ => a

def one (a : ℚ) : QVec 1 := fun _ => a

def column (a b : ℚ) : QMat 2 1 := fun i _ => vec2 a b i

def bank : List (Geostatistics.Empirical.Sample 1 3) := [⟨fun _ => 0,0⟩,⟨fun _ => 0,1⟩,⟨fun _ => 0,1⟩,⟨fun _ => 1,2⟩]
#guard (match Geostatistics.Empirical.conditional bank (fun _ => 0) with
  | some p => p 0 == 1/3 && p 1 == 2/3 && p 2 == 0 | none => false)
#guard (Geostatistics.Empirical.conditional bank (fun _ => 2)).isNone
#guard Geostatistics.Empirical.sample bank (fun _ => 0) (1/3) == some 1
#guard Geostatistics.Empirical.sample bank (fun _ => 1) 0 == some 2
#guard (Geostatistics.Empirical.sample bank (fun _ => 0) 1).isNone
#guard (Geostatistics.Empirical.excursion (vec3 1 2 3) 2).card == 2
#guard Geostatistics.Empirical.maximumCDF (vec2 (1/4) (3/4)) (mat2 1 2 3 4) 2 == 1/4
#guard Geostatistics.Empirical.maximumCDF (vec2 (1/4) (3/4)) (mat2 1 2 3 4) 4 == 1
#guard Geostatistics.Empirical.categoricalExpectation (vec2 (1/4) (3/4)) (vec2 2 6) == 5
#guard Geostatistics.RankTransforms.midrank [0,1,1,2] 1 == some (1/2)
#guard Geostatistics.RankTransforms.midrank [0,1,1,2] (-1) == some 0
#guard Geostatistics.RankTransforms.midrank [0,1,1,2] 3 == some 1
#guard (Geostatistics.RankTransforms.midrank [] 1).isNone

#guard Splines.TensorWavelet.tensor (vec2 (1/4) (3/4)) (vec2 (1/2) (1/2)) (1,0) == 3/8
#guard Splines.TensorWavelet.haar 2 6 == (4,-2)
#guard Splines.TensorWavelet.unhaar 4 (-2) == (2,6)
#guard Splines.TensorWavelet.unhaarLevel (Splines.TensorWavelet.haarLevel [(1,3),(4,7)]) == [(1,3),(4,7)]
#guard mv (Splines.TensorWavelet.additiveDesign (scalar 2) (scalar 3)) (vec2 4 5) 0 == 23
#guard Splines.Curvature.bending (scalar 1) (scalar 1) (scalar 1) 0 0 == 4
#guard (match Splines.Curvature.fit (scalar 1) (scalar 1) (scalar 1) (scalar 1) (scalar 1) 1 (one 10) with
  | some x => x 0 == 2 | none => false)
#guard (Splines.Curvature.fit (scalar 1) (scalar 1) (scalar 1) (scalar 1) (scalar 1) (-1) (one 10)).isNone

#guard StateSpace.Robust.studentPrecision 4 2 2 == some (5/6)
#guard (StateSpace.Robust.studentPrecision 0 1 2).isNone
#guard (StateSpace.Robust.studentNoise 3 0 1).isNone
#guard (match StateSpace.Robust.studentUpdate ⟨one 0,scalar 2⟩ (scalar 1) (one 0) (one 2) 4 2 with
  | some z => z.mean 0 == 10/11 && z.covariance 0 0 == 12/11 | none => false)
def signed : StateSpace.Nonlinear.WeightedPoints 1 3 := ⟨fun _ => vec3 (-1) 0 1,vec3 1 (-1) 1,vec3 1 (-1) 1⟩
#guard (match StateSpace.Robust.signedMoments signed with | some z => z.mean 0 == 0 && z.covariance 0 0 == 2 | none => false)
#guard (StateSpace.Robust.signedMoments {signed with covarianceWeights := vec3 (-1) 3 (-1)}).isNone
#guard (StateSpace.Robust.signedMoments {signed with meanWeights := vec3 1 1 1}).isNone

#guard (match Structured.generatorSolve (vec2 3 4) (column 1 2) (column 3 1) (vec2 7 6) with
  | some x => x 0 == 2 && x 1 == 1 | none => false)
#guard (Structured.generatorSolve (vec2 1 1) (column 1 1) (column 1 1) (vec2 1 2)).isNone
#guard (match Structured.generatorSolve (vec3 5 5 5) (fun i (_ : Fin 1) => (i.val:ℚ)+1) (fun _ _ => 1)
    (mv (Structured.semiseparable (vec3 5 5 5) (fun i (_ : Fin 1) => (i.val:ℚ)+1) (fun _ _ => 1)) (vec3 2 3 4)) with
  | some x => x 0 == 2 && x 1 == 3 && x 2 == 4 | none => false)
#guard Structured.Blocks.blockApply (scalar 3) (scalar 4) (scalar 1) (scalar 2) (one 2) (one 1) 0 == 8
#guard Structured.Blocks.blockApply (scalar 3) (scalar 4) (scalar 1) (scalar 2) (one 2) (one 1) 1 == 8
#guard Structured.Blocks.circularConvolution (vec3 1 2 3) (vec3 1 0 0) 2 == 3
#guard (match Structured.Blocks.shiftedSolve 1 1 (scalar 2) (one 1) (one 0) with
  | some x => x 0 == 1/2 && x 1 == 1/2 | none => false)
#guard (Structured.Blocks.shiftedSolve 2 0 (scalar 2) (one 1) (one 0)).isNone

#guard Processes.TimeSeries.arma (one (1/2)) (one (1/4)) (one 4) (one 8) 1 3 == 8
#guard Processes.TimeSeries.fractionalCoeff (1/2) 2 == -1/8
#guard Processes.TimeSeries.fractionalFilter 1 (vec3 3 2 1) == 1
#guard Processes.TimeSeries.renewal 2 [1,2,3] == some [3,5,8]
#guard (Processes.TimeSeries.renewal 0 [1,0,2]).isNone
#guard Processes.TimeSeries.bridge 0 4 1 2 3 == some (2,3/2)
#guard Processes.TimeSeries.bridge 0 4 2 2 3 == some (4,0)
#guard (Processes.TimeSeries.bridge 0 4 3 2 3).isNone

def generator : Processes.FiniteDynamics.Generator 2 := ⟨mat2 (-1) 1 2 (-2),by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [mat2],by intro i; fin_cases i <;> simp [mat2,Fin.sum_univ_two]⟩
#guard (match Processes.TimeSeries.forwardEquation generator (1/2) (vec2 1 0) with | some x => x 0 == 1/2 && x 1 == 1/2 | none => false)
#guard (Processes.TimeSeries.forwardEquation generator 1 (vec2 1 0)).isNone

#guard Kernels.FiniteModels.fidelityKernel 2 (scalar 2) (scalar 3) (false,one 1) (true,one 1) == 4
#guard Kernels.FiniteModels.fidelityKernel 2 (scalar 2) (scalar 3) (true,one 1) (true,one 1) == 11
#guard Kernels.FiniteModels.projected (fun (x : ℚ) => vec2 x (1-x)) (mat2 4 0 0 4) (1/2) (1/2) == 2
#guard (match Kernels.FiniteModels.graphCovariance (mat2 2 1 1 2) with | some x => x 0 0 == 2/3 && x 1 0 == -1/3 | none => false)
#guard (Kernels.FiniteModels.graphCovariance (mat2 1 1 1 1)).isNone
#guard Kernels.FiniteModels.physicsCovariance (column 1 (-1)) (scalar 2) 0 1 == -2

#guard (match SDE.Recursive.integrate (SDE.Adaptive.constantDynamics (one 2) (scalar 3)) 0
    (.terminal (one 1)) (one 1) ⟨0,2,one 4⟩ with
  | some z => z.state 0 == 17 && z.steps.length == 2 && SDE.Recursive.totalNoise z.steps 0 == 4 | none => false)
def growth : SDE.Dynamics ℚ 1 1 := ⟨fun _ x => x,fun _ _ => scalar 0⟩
#guard (SDE.Recursive.integrate growth 0 (.terminal (one 0)) (one 1) ⟨0,2,one 0⟩).isNone
#guard (match SDE.Recursive.integrate growth (3/4) (.branch (one 0) (.terminal (one 0)) (.terminal (one 0))) (one 1) ⟨0,2,one 0⟩ with
  | some z => z.steps.length == 4 && z.state 0 == 81/16 | none => false)
#guard SDE.Recursive.itoDrift 1 2 3 == 4
#guard SDE.Recursive.stratonovichDrift 4 2 3 == 1
#guard SDE.Recursive.jumpStep 1 2 3 1 2 [4,-1] == 12

#guard SPDE.SpaceTime.precision (fun (_ : Fin 1) j => vec2 (-1) 1 j) (fun (_ : Fin 1) j => vec2 (-1) 1 j)
  (vec2 1 1) (vec2 1 1) 1 0 0 == 3
#guard SPDE.SpaceTime.precision (fun (_ : Fin 1) j => vec2 (-1) 1 j) (fun (_ : Fin 1) j => vec2 (-1) 1 j)
  (vec2 1 1) (vec2 1 1) 1 0 3 == 0
#guard (match SPDE.SpaceTime.elementMass 6 with | some a => a 0 0 == 2 && a 0 1 == 1 | none => false)
#guard (match SPDE.SpaceTime.elementStiffness 2 with | some a => a 0 0 == 1/2 && a 0 1 == -1/2 | none => false)
#guard (SPDE.SpaceTime.elementStiffness 0).isNone

#guard (match ProbabilisticNumerics.Chaos.project (mat2 1 (-1) 1 1) (vec2 (1/2) (1/2)) (vec2 2 4) with
  | some c => c 0 == 3 && c 1 == 1 | none => false)
#guard ProbabilisticNumerics.Chaos.secondMoment (vec2 (1/2) (1/2)) (vec2 2 4) == 10
#guard (ProbabilisticNumerics.Chaos.project (mat2 1 0 1 0) (vec2 (1/2) (1/2)) (vec2 2 4)).isNone
#guard (ProbabilisticNumerics.Chaos.project (mat2 1 (-1) 1 1) (vec2 (-1) 2) (vec2 2 4)).isNone
#guard Likelihoods.Counts.poissonWeight 2 3 == 4/3
#guard (match Likelihoods.Counts.truncatedPoisson 3 2 with | some p => p 0 == 1/5 && p 1 == 2/5 && p 2 == 2/5 | none => false)
#guard (Likelihoods.Counts.truncatedPoisson 3 (-1)).isNone
#guard (Likelihoods.Counts.truncatedPoisson 0 1).isNone
#guard Likelihoods.Counts.censoredMass (vec3 (1/5) (2/5) (2/5)) 1 3 == 4/5

#guard (match StateSpace.ContinuousDiscrete.step (scalar 0) (scalar 0) (scalar 1) (scalar 1) ⟨one 0,scalar 1⟩ (one 1) (1/2) with
  | some z => z.mean 0 == 1 && z.covariance 0 0 == 1/2 | none => false)
#guard (StateSpace.ContinuousDiscrete.step (scalar 0) (scalar 0) (scalar 1) (scalar 1) ⟨one 0,scalar 1⟩ (one 1) 2).isNone
#guard (StateSpace.ContinuousDiscrete.step (scalar 0) (scalar 0) (scalar 1) (scalar 0) ⟨one 0,scalar 1⟩ (one 1) 1).isNone
#guard (match StateSpace.ContinuousDiscrete.ensembleTransform (fun (_ : Fin 1) => vec2 (-1) 1) eye ⟨one 3,scalar 1⟩ with
  | some a => a 0 0 == 2 && a 0 1 == 4 | none => false)
#guard (StateSpace.ContinuousDiscrete.ensembleTransform (fun (_ : Fin 1) => vec2 (-1) 1) eye ⟨one 3,scalar 2⟩).isNone

def batch : Approximation.Online.Batch 1 1 := ⟨⟨scalar 1,one 0,scalar 2⟩,one 4⟩
#guard (match Approximation.Online.assimilate ⟨scalar 1,one 0⟩ [batch,batch] with | some z => z.precision 0 0 == 2 && z.information 0 == 4 | none => false)
#guard (Approximation.Online.assimilate ⟨scalar 1,one 0⟩ [⟨ ⟨scalar 1,one 0,scalar 0⟩,one 1⟩]).isNone
#guard (match Approximation.Online.hybridCovariance (scalar 1) (scalar 2) ⟨scalar 1,one 1⟩ with | some c => c 0 0 == 3 | none => false)

#guard (match Approximation.RankDowndates.downdate (scalar 4) (scalar (1/4)) (scalar 1) with | some a => a 0 0 == 1/3 | none => false)
#guard (Approximation.RankDowndates.downdate (scalar 1) (scalar 1) (scalar 1)).isNone
#guard (Approximation.RankDowndates.downdate (scalar 4) (scalar 1) (scalar 1)).isNone
#guard (match Approximation.RankDowndates.pivotStep (mat2 4 2 2 3) 0 with | some a => a 0 0 == 0 && a 0 1 == 0 && a 1 1 == 2 | none => false)
#guard (match Approximation.RankDowndates.deflate (mat2 4 2 2 3) [0,1] with | some a => a 0 0 == 0 && a 1 1 == 0 | none => false)
#guard (Approximation.RankDowndates.deflate (mat2 4 2 2 3) [0,0]).isNone

def last : Moments ℚ 1 := ⟨one 1,scalar 2⟩
def edge : StateSpace.SmoothingEdge 1 := ⟨⟨one 1,scalar 1⟩,last,⟨scalar 1,one 0,scalar 1⟩⟩
#guard (match StateSpace.FixedLag.run 0 last [edge] with | some xs => xs.length == 1 | none => false)
#guard (match StateSpace.FixedLag.run 1 last [edge,edge] with | some xs => xs.length == 2 | none => false)
#guard (match StateSpace.FixedLag.run 3 last [edge,edge] with | some xs => xs.length == 3 | none => false)

def plan : Interop.WorkPlan.Plan 3 2 := ⟨fun i => if i.val=1 then 1 else 0⟩
#guard Interop.WorkPlan.load plan (fun _ => 2) 0 == 4
#guard Interop.WorkPlan.load plan (fun _ => 2) 1 == 2
#guard (Interop.WorkPlan.check plan (fun _ => 2) (fun _ => 4)).isSome
#guard (Interop.WorkPlan.check plan (fun _ => 2) (fun _ => 3)).isNone

def level : Approximation.Multiresolution.Level 2 := ⟨1,column 1 2,scalar 2⟩
#guard (match Approximation.Multiresolution.covariance level with | some a => a 0 0 == 1/2 && a 0 1 == 1 && a 1 1 == 2 | none => false)
#guard (match Approximation.Multiresolution.combine [level,level] with | some a => a 1 1 == 4 | none => false)
#guard (Approximation.Multiresolution.covariance {level with precision := scalar 0}).isNone
#guard Geostatistics.ScaleMixtures.scaleMean (vec2 (1/4) (3/4)) (vec2 1 3) == 5/2
#guard (match Geostatistics.ScaleMixtures.checked (vec2 (1/4) (3/4)) (vec2 1 3) (scalar 2) with | some a => a 0 0 == 5 | none => false)
#guard (Geostatistics.ScaleMixtures.checked (vec2 1 1) (vec2 1 3) (scalar 2)).isNone
#guard (Geostatistics.ScaleMixtures.checked (vec2 (1/4) (3/4)) (vec2 1 (-3)) (scalar 2)).isNone
end AxiomGPTests.Campaign0026
