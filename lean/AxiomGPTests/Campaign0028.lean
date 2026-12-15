import AxiomGP.Foundations.SemidefiniteLDL
import AxiomGP.Foundations.JointCovariance
import AxiomGP.StateSpace.Trace
import AxiomGP.StateSpace.SignedUnscented
import AxiomGP.StateSpace.InformationBridge
import AxiomGP.StateSpace.DirectUD
import AxiomGP.Geostatistics.SequentialConstraints
import AxiomGP.Processes.HMMTrace
import AxiomGP.Likelihoods.EPSweeps
import AxiomGP.StateSpace.SmoothingQueries
import AxiomGP.StateSpace.CanonicalUKF
import Mathlib.Tactic.FinCases

namespace AxiomGPTests.Campaign0028
open AxiomGP AxiomGP.Linear

def one (a : ℚ) : QVec 1 := fun _ => a
def scalar (a : ℚ) : QMat 1 1 := fun _ _ => a
def vec2 (a b : ℚ) : QVec 2 := fun i => if i.val=0 then a else b
def mat2 (a b c d : ℚ) : QMat 2 2 := fun i j => if i.val=0 then if j.val=0 then a else b else if j.val=0 then c else d
def moment (m v : ℚ) : Moments ℚ 1 := ⟨one m,scalar v⟩

-- Semidefinite LDL: zero leading/trailing pivots, bad zero column, symmetry.
#guard (match ldlPSD (mat2 1 1 1 1) with
  | some z => z.diagonal 0 == 1 && z.diagonal 1 == 0 && z.lower 1 0 == 1 | none => false)
#guard (match ldlPSD (mat2 0 0 0 2) with
  | some z => z.diagonal 0 == 0 && z.diagonal 1 == 2 | none => false)
#guard (ldlPSD (scalar 0)).isSome
#guard (ldlPSD (mat2 0 1 1 2)).isNone
#guard (ldlPSD (mat2 1 2 2 1)).isNone
#guard (ldlPSD (mat2 1 0 1 1)).isNone
#guard (ldlPSD (scalar (-1))).isNone
#guard (match covarianceFactor (⟨vec2 3 4,mat2 1 1 1 1⟩ : Moments ℚ 2) with
  | some z => z.moments.mean 1 == 4 && z.moments.covariance 0 1 == 1 && z.variance 1 == 0 | none => false)

-- Singular full joint certificates, observation support and cross covariance.
def joint (a b c : ℚ) : JointMoments ℚ 1 1 := ⟨moment 0 a,moment 0 b,scalar c⟩
#guard (match Conditioning.checkedJoint (joint 1 1 1) (one 3) with
  | some z => z.result.posterior.mean 0 == 3 && z.result.posterior.covariance 0 0 == 0 | none => false)
#guard (Conditioning.checkedJoint (joint 1 1 2) (one 0)).isNone
#guard (Conditioning.checkedJoint (joint 1 0 1) (one 0)).isNone
#guard (Conditioning.checkedJoint (joint 1 0 0) (one 1)).isNone
#guard (match Conditioning.checkedJoint (joint 1 0 0) (one 0) with
  | some z => z.result.posterior.covariance 0 0 == 1 | none => false)
#guard (match Conditioning.checkedJoint (joint 2 3 1) (one 6) with
  | some z => z.result.posterior.mean 0 == 2 && z.result.posterior.covariance 0 0 == 5/3 | none => false)

-- End-to-end filter, RTS smoothing and deterministic supplied-residual FFBS.
def transition (a b q : ℚ) : StateSpace.Transition ℚ 1 := ⟨scalar a,one b,scalar q⟩
def observation (h b r : ℚ) : LinearObservation ℚ 1 1 := ⟨scalar h,one b,scalar r⟩
def steps : List (StateSpace.Input 1 1) := [
  ⟨transition 1 0 1,observation 1 0 1,some (one 2)⟩,
  ⟨transition 1 0 1,observation 1 0 1,none⟩]
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => h.edges.length == 2 && h.terminal.mean 0 == 4/3 && h.terminal.covariance 0 0 == 5/3
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.smooth h.terminal h.edges with
    | some (z,xs) => z.mean 0 == 2/3 && z.covariance 0 0 == 2/3 && xs.length == 2 &&
      (xs.map (fun x => x.mean 0)) == [4/3,4/3]
    | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.sampleHistory h (one (4/3)) [one 0,one 0] with
    | some (x,xs) => x 0 == 2/3 && xs.map (fun x => x 0) == [4/3,4/3]
    | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => (StateSpace.Trace.sampleHistory h (one 0) [one 0]).isNone
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => (StateSpace.Trace.sampleHistory h (one 0) [one 0,one 0,one 0]).isNone
  | none => false)
def hard : StateSpace.Input 1 1 := ⟨transition 1 0 0,observation 1 0 0,some (one 2)⟩
#guard (match StateSpace.Trace.filter (moment 0 1) [hard] with
  | some h => h.terminal.mean 0 == 2 && h.terminal.covariance 0 0 == 0 | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) [hard] with
  | some h => match StateSpace.Trace.smooth h.terminal h.edges with
    | some (z,xs) => z.mean 0 == 2 && z.covariance 0 0 == 0 && xs.length == 1 | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) [hard] with
  | some h => match StateSpace.Trace.sampleHistory h (one 2) [one 0] with
    | some (z,xs) => z 0 == 2 && xs.map (fun x => x 0) == [2] | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) [hard] with
  | some h => (StateSpace.Trace.sampleHistory h (one 3) [one 0]).isNone | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) [hard] with
  | some h => (StateSpace.Trace.sampleHistory h (one 2) [one 1]).isNone | none => false)
#guard (StateSpace.Trace.filter (moment 1 0) [hard]).isNone
#guard (StateSpace.Trace.filter (moment 2 0) [hard,hard]).isSome
#guard (StateSpace.Trace.drawEdge (⟨moment 1 0,transition 1 0 0⟩ : StateSpace.Trace.Edge 1) (one 2) (one 0)).isNone
#guard (StateSpace.Trace.drawEdge (⟨moment 1 0,transition 1 0 0⟩ : StateSpace.Trace.Edge 1) (one 1) (one 0)).isSome
#guard (match StateSpace.Trace.filter (moment 3 2) ([] : List (StateSpace.Input 1 1)) with
  | some h => h.edges.isEmpty && h.terminal.mean 0 == 3 && h.terminal.covariance 0 0 == 2 | none => false)
#guard (match StateSpace.Trace.smooth (moment 3 2) [] with
  | some (z,xs) => xs.isEmpty && z.mean 0 == 3 && z.covariance 0 0 == 2 | none => false)

-- Signed sigma weights with a singular but valid posterior.
def f1 : FiniteGaussian.Factor ℚ 1 1 := ⟨one 0,scalar 1,one 1⟩
def sigma := StateSpace.Nonlinear.signedSigma f1 (1/2) 1
#guard sigma.meanWeights 0 == -3
#guard sigma.covarianceWeights 0 == -2
#guard StateSpace.Nonlinear.mean sigma 0 == 0
#guard StateSpace.Nonlinear.covariance sigma 0 0 == 1
#guard (StateSpace.Nonlinear.checkedSignedSigma f1 0 1).isNone
#guard (StateSpace.Nonlinear.checkedSignedSigma {f1 with variance := one (-1)} 1 1).isNone
#guard (StateSpace.Nonlinear.checkedSignedSigma f1 (1/2) 1).isSome
#guard (match StateSpace.Nonlinear.signedPredict sigma (fun x => one ((x 0)^2)) (scalar 0) with
  | some z => z.mean 0 == 1 && z.covariance 0 0 == 1/4 | none => false)
#guard (StateSpace.Nonlinear.signedPredict (StateSpace.Nonlinear.signedSigma f1 (1/2) 0)
  (fun x => one ((x 0)^2)) (scalar 0)).isNone
#guard (StateSpace.Nonlinear.signedPredict sigma id (scalar (-1))).isNone
#guard (match StateSpace.Nonlinear.signedUpdate sigma id (scalar 1) (one 2) with
  | some z => z.result.posterior.mean 0 == 1 && z.result.posterior.covariance 0 0 == 1/2 | none => false)
#guard (match StateSpace.Nonlinear.signedUpdate sigma id (scalar 0) (one 3) with
  | some z => z.result.posterior.mean 0 == 3 && z.result.posterior.covariance 0 0 == 0 | none => false)
#guard (StateSpace.Nonlinear.signedUpdate sigma id (scalar (-1)) (one 0)).isNone
#guard (StateSpace.Nonlinear.signedUpdate {sigma with meanWeights := fun _ => 0} id (scalar 1) (one 0)).isNone
#guard (StateSpace.Nonlinear.signedUpdate sigma (fun _ => one 0) (scalar 0) (one 1)).isNone
#guard (StateSpace.Nonlinear.signedUpdate sigma (fun _ => one 0) (scalar 0) (one 0)).isSome

-- Sequential Gaussian simulation retains earlier hard observations.
def simPrior : Moments ℚ 2 := ⟨vec2 0 0,mat2 1 1 1 1⟩
def sites : List (Geostatistics.Simulation.Site 2) := [⟨0,1,2⟩,⟨1,0,100⟩,⟨0,0,-100⟩]
#guard (match Geostatistics.Simulation.sequential simPrior sites with
  | some (vs,z) => vs == [2,2,2] && z.mean 0 == 2 && z.mean 1 == 2 && z.covariance 0 1 == 0 && z.covariance 1 1 == 0
  | none => false)
#guard (Geostatistics.Simulation.sequential simPrior [⟨0,1,2⟩,⟨1,1,0⟩]).isNone
#guard (Geostatistics.Simulation.sequential simPrior [⟨0,-1,2⟩]).isNone
#guard (match Geostatistics.Simulation.sequential (⟨vec2 0 0,mat2 1 (1/2) (1/2) (5/4)⟩ : Moments ℚ 2)
  [⟨0,1,2⟩,⟨1,1,3⟩] with
  | some (vs,z) => vs == [2,4] && z.mean 0 == 2 && z.mean 1 == 4 && z.covariance 0 0 == 0 && z.covariance 1 1 == 0
  | none => false)
#guard (match Geostatistics.Simulation.sequential simPrior [] with
  | some (vs,z) => vs.isEmpty && z.covariance 0 1 == 1 | none => false)

-- Finite-state smoothing and pair probabilities (including impossible evidence).
def kernel : Processes.MarkovKernel 2 := ⟨mat2 (3/4) (1/4) (1/4) (3/4),by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [mat2],by
  intro i; fin_cases i <;> norm_num [mat2,Fin.sum_univ_succ]⟩

def identityKernel : Processes.MarkovKernel 2 := ⟨mat2 1 0 0 1,by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [mat2],by
  intro i; fin_cases i <;> norm_num [mat2,Fin.sum_univ_succ]⟩
#guard (match Processes.HMM.scan kernel (vec2 1 1) [vec2 1 0] with
  | some z => z.head.posterior 0 == 3/4 && z.head.posterior 1 == 1/4 && z.tail.length == 1 &&
    z.tail.head?.map (fun a => a.posterior 0) == some 1 | none => false)
#guard (match Processes.HMM.scan identityKernel (vec2 1 1) [vec2 1 2,vec2 2 1] with
  | some z => z.head.posterior 0 == 1/2 && z.tail.length == 2 &&
    z.tail.map (fun a => a.posterior 0) == [1/2,1/2] && z.tail.map (fun a => a.forwardMass 0) == [1/3,1/2]
  | none => false)
#guard (Processes.HMM.scan kernel (vec2 1 1) [vec2 0 0]).isNone
#guard (Processes.HMM.scan kernel (vec2 1 1) [vec2 (-1) 1]).isNone
#guard (Processes.HMM.scan kernel (vec2 (-1) 2) []).isNone
#guard (Processes.HMM.scan identityKernel (vec2 1 0) [vec2 0 1]).isNone
#guard (match Processes.HMM.scan kernel (vec2 2 1) [] with
  | some z => z.head.posterior 0 == 2/3 && z.tail.isEmpty | none => false)
#guard (match Processes.HMM.pairPosterior kernel (vec2 (1/2) (1/2)) (vec2 1 0) (vec2 1 1) with
  | some p => p 0 0 == 3/4 && p 1 0 == 1/4 && p 0 1 == 0 && p 1 1 == 0 && Processes.HMM.pairTotal p == 1
  | none => false)
#guard (Processes.HMM.pairPosterior kernel (vec2 1 1) (vec2 0 0) (vec2 1 1)).isNone
#guard (Processes.HMM.pairPosterior kernel (vec2 1 1) (vec2 1 (-1)) (vec2 1 1)).isNone
#guard (Processes.HMM.pairPosterior kernel (vec2 1 1) (vec2 1 1) (vec2 (-1) 2)).isNone

-- Multiple-site EP, actual cavities, damping and rejection.
open Likelihoods.EP

def epFactor : Factor 2 := ⟨vec2 (-1/2) (1/2),fun _ => vec2 1 1,⟨0,0⟩⟩
#guard (match replaceSite ⟨1,0⟩ epFactor 1 with
  | some z => z.site.precision == 3 && z.site.information == 0 | none => false)
#guard (match replaceSite ⟨1,0⟩ epFactor (1/2) with
  | some z => z.site.precision == 3/2 | none => false)
#guard (replaceSite ⟨0,0⟩ epFactor 1).isNone
#guard (replaceSite ⟨1,0⟩ epFactor 2).isNone
#guard (replaceSite ⟨1,0⟩ epFactor (-1)).isNone
#guard (replaceSite ⟨1,0⟩ {epFactor with nodes := vec2 1 1} 1).isNone
#guard (replaceSite ⟨1,0⟩ {epFactor with tiltedMass := fun _ => vec2 0 0} 1).isNone
#guard (replaceSite ⟨1,0⟩ {epFactor with tiltedMass := fun _ => vec2 (-1) 2} 1).isNone
#guard (match sweep ⟨1,0⟩ 1 [epFactor,epFactor] with
  | some z => z.length == 2 && (posterior ⟨1,0⟩ z).precision == 4 && z.map (fun a => a.site.precision) == [3,0]
  | none => false)
#guard (match run ⟨1,0⟩ 1 3 [epFactor,epFactor] with
  | some z => (posterior ⟨1,0⟩ z).precision == 4 && z.map (fun a => a.site.precision) == [3,0] | none => false)
#guard (sweep ⟨1,0⟩ 1 [epFactor,{epFactor with tiltedMass := fun c => if c.precision == 1 then vec2 1 1 else vec2 0 0}]).isNone
#guard (run ⟨0,0⟩ 1 0 ([] : List (Factor 2))).isNone
#guard (run ⟨1,0⟩ 1 0 [epFactor]).isSome

-- Information and covariance reference agree with nonzero offsets.
#guard (match StateSpace.Information.update (moment 1 2) (observation 1 3 1) (one 7) with
  | some z => z.mean 0 == 3 && z.covariance 0 0 == 2/3 | none => false)
#guard (match Conditioning.linearSupported (moment 1 2) (observation 1 3 1) (one 7) with
  | some z => z.result.posterior.mean 0 == 3 && z.result.posterior.covariance 0 0 == 2/3 | none => false)
#guard (StateSpace.Information.update (moment 1 0) (observation 1 0 1) (one 1)).isNone
#guard (StateSpace.Information.update (moment 1 1) (observation 1 0 0) (one 1)).isNone
#guard (match StateSpace.Information.encode (moment 1 2) with
  | some c => match StateSpace.Information.predictCanonical c (transition 2 1 1) with
    | some z => match StateSpace.Information.decode z with
      | some x => x.mean 0 == 3 && x.covariance 0 0 == 9 | none => false
    | none => false
  | none => false)

-- Direct rectangular weighted row orthogonalization; no covariance factorization in candidate.
def load : QMat 2 3 := fun i j => if i.val=0 then (if j.val=0 then 1 else if j.val=1 then 2 else 0)
  else (if j.val=0 then 1 else if j.val=1 then 0 else 1)
#guard (match StateSpace.DirectUD.compress load (fun _ => 1) with
  | some z => z.diagonal 0 == 5 && z.diagonal 1 == 9/5 && z.lower 1 0 == 1/5 | none => false)
#guard (match StateSpace.DirectUD.compress (mat2 1 1 1 1) (vec2 1 1) with
  | some z => z.diagonal 0 == 2 && z.diagonal 1 == 0 | none => false)
#guard (match StateSpace.DirectUD.compress (mat2 1 0 0 1) (vec2 0 2) with
  | some z => z.diagonal 0 == 0 && z.diagonal 1 == 2 | none => false)
#guard (StateSpace.DirectUD.compress load (fun _ => -1)).isNone
#guard (match StateSpace.DirectUD.compressFactor (⟨vec2 3 4,load,fun _ => 1⟩ : FiniteGaussian.Factor ℚ 2 3) with
  | some z => z.moments.mean 1 == 4 && z.moments.covariance 0 0 == 5 && z.moments.covariance 0 1 == 1 &&
    z.moments.covariance 1 1 == 2 | none => false)
#guard (match StateSpace.DirectUD.predictCompressed {f1 with mean:=one 1,variance:=one 2} (scalar 2) (one 1) f1 with
  | some z => z.moments.mean 0 == 3 && z.moments.covariance 0 0 == 9 | none => false)
#guard (match StateSpace.DirectUD.updateCompressed f1 (scalar 1) f1 (one 0) (one 2) with
  | some z => z.moments.mean 0 == 1 && z.moments.covariance 0 0 == 1/2 | none => false)
#guard (match StateSpace.DirectUD.updateCompressed f1 (scalar 1) {f1 with variance:=one 0} (one 0) (one 2) with
  | some z => z.moments.mean 0 == 2 && z.moments.covariance 0 0 == 0 | none => false)
#guard (StateSpace.DirectUD.updateCompressed {f1 with variance:=one 0} (scalar 1) {f1 with variance:=one 0} (one 0) (one 2)).isNone
#guard (StateSpace.DirectUD.updateCompressed f1 (scalar 1) {f1 with variance:=one (-1)} (one 0) (one 0)).isNone


-- Query results agree with the corresponding complete smoothing suffix.
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.fixedPoint h 0 with
    | some z => z.mean 0 == 2/3 && z.covariance 0 0 == 2/3 | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.fixedPoint h 1 with
    | some z => z.mean 0 == 4/3 && z.covariance 0 0 == 2/3 | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.fixedPoint h 2 with
    | some z => z.mean 0 == 4/3 && z.covariance 0 0 == 5/3 | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => (StateSpace.Trace.fixedPoint h 3).isNone | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.fixedLag h 0 with
    | some (z,xs) => xs.isEmpty && z.covariance 0 0 == 5/3 | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.fixedLag h 1 with
    | some (z,xs) => xs.length == 1 && z.covariance 0 0 == 2/3 | none => false
  | none => false)
#guard (match StateSpace.Trace.filter (moment 0 1) steps with
  | some h => match StateSpace.Trace.fixedLag h 10 with
    | some (z,xs) => xs.length == 2 && z.mean 0 == 2/3 | none => false
  | none => false)

-- Canonical UKF scaling, exact roots and fresh measurement points.
def scaling : StateSpace.Nonlinear.Scaling := ⟨1/2,2,0,1/2⟩
#guard (match StateSpace.Nonlinear.canonicalRule f1 (one 1) scaling with
  | some z => z.meanWeights 0 == -3 && z.meanWeights 1 == 2 && z.covarianceWeights 0 == -1/4 &&
    StateSpace.Nonlinear.covariance z 0 0 == 1 | none => false)
#guard (match StateSpace.Nonlinear.canonicalRule {f1 with variance := one 4} (one 2) scaling with
  | some z => StateSpace.Nonlinear.covariance z 0 0 == 4 | none => false)
#guard (StateSpace.Nonlinear.canonicalRule f1 (one 2) scaling).isNone
#guard (StateSpace.Nonlinear.canonicalRule f1 (one (-1)) scaling).isNone
#guard (StateSpace.Nonlinear.canonicalRule f1 (one 1) {scaling with radius := 1}).isNone
#guard (StateSpace.Nonlinear.canonicalRule f1 (one 1) {scaling with alpha := 0}).isNone
#guard (StateSpace.Nonlinear.canonicalRule f1 (one 1) {scaling with kappa := -2}).isNone
#guard (match StateSpace.Nonlinear.canonicalStep (moment 0 1) id id (scalar 0) (scalar 1) (one 2) (one 1) (one 1) scaling with
  | some z => z.predicted.covariance 0 0 == 1 && z.filtered.mean 0 == 1 && z.filtered.covariance 0 0 == 1/2 | none => false)
#guard (match StateSpace.Nonlinear.canonicalStep (moment 0 1) id id (scalar 3) (scalar 1) (one 2) (one 1) (one 2) scaling with
  | some z => z.predicted.covariance 0 0 == 4 && z.filtered.mean 0 == 8/5 && z.filtered.covariance 0 0 == 4/5 | none => false)
#guard (StateSpace.Nonlinear.canonicalStep (moment 0 1) id id (scalar 3) (scalar 1) (one 2) (one 1) (one 1) scaling).isNone
#guard (StateSpace.Nonlinear.canonicalStep (moment 0 0) id id (scalar 0) (scalar 0) (one 0) (one 0) (one 0) scaling).isSome
#guard (StateSpace.Nonlinear.canonicalStep (moment 0 0) id id (scalar 0) (scalar 0) (one 1) (one 0) (one 0) scaling).isNone
#guard (StateSpace.Nonlinear.canonicalStep (moment 0 1) id id (scalar (-1)) (scalar 1) (one 2) (one 1) (one 0) scaling).isNone

end AxiomGPTests.Campaign0028
