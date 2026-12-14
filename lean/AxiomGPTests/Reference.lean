import AxiomGP.Reference
import AxiomGP.Kernels.Parametric
import AxiomGP.Kernels.Compact
import AxiomGP.Kernels.FiniteCombinations

/-! Exact regression fixtures; these are tests, not proofs of general algorithms. -/
namespace AxiomGPTests
open AxiomGP AxiomGP.Linear

def mat2 (a b c d : ℚ) : Mat ℚ 2 2 := fun i j =>
  if i.val = 0 then if j.val = 0 then a else b else if j.val = 0 then c else d

def vec2 (a b : ℚ) : Vec ℚ 2 := fun i => if i.val = 0 then a else b

def one (a : ℚ) : Vec ℚ 1 := fun _ => a

def scalar (a : ℚ) : Mat ℚ 1 1 := fun _ _ => a

def scalarMoments (m p : ℚ) : Moments ℚ 1 := ⟨one m, scalar p⟩
def scalarObs (h r : ℚ) : LinearObservation ℚ 1 1 := ⟨scalar h, one 0, scalar r⟩

-- LA001: a zero leading pivot must be swapped, not silently divided by zero.
#guard (match solveVec (mat2 0 2 1 3) (vec2 4 7) with
  | some x => x 0 == 1 && x 1 == 2 | none => false)
-- LA002: singular systems are rejected by this full-rank solver.
#guard (solveVec (mat2 1 2 2 4) (vec2 1 2)).isNone
-- LA003: zero-dimensional system is well-defined.
#guard (solveVec (n := 0) mzero vzero).isSome
-- LA004: an incorrect candidate is rejected even when supplied externally.
#guard (checkSolution (scalar 2) (scalar 4) (scalar 1)).isNone
-- LA005: exact LDL factors.
#guard (match ldl (mat2 4 2 2 3) with
  | some f => f.lower 1 0 == 1/2 && f.diagonal 0 == 4 && f.diagonal 1 == 2 | none => false)
-- LA006: indefinite covariance must not get a positive factor certificate.
#guard (ldl (mat2 1 2 2 1)).isNone
-- LA007: nonsymmetric matrix must not be accepted by factor reconstruction.
#guard (ldl (mat2 2 1 0 2)).isNone

-- GP001: one noisy observation, shared Gaussian/BLUP moment update.
def gp : GaussianProcesses.Model ℚ ℚ := ⟨fun _ => 0, Kernels.constant 1⟩
#guard (match GaussianProcesses.predict gp (one 0) (one 1) (scalar 1) (one 4) with
  | some z => z.posterior.mean 0 == 2 && z.posterior.covariance 0 0 == 1/2 && z.gain 0 0 == 1/2
  | none => false)
-- GP002: exact duplicate observations with singular observation covariance.
#guard (GaussianProcesses.predict gp (vec2 0 0) (one 1) mzero (vec2 4 4)).isNone
-- GP003: likelihood sufficient statistics; determinant is the LDL diagonal product.
#guard (match GaussianProcesses.likelihoodStats (scalarMoments 0 2) (one 4) with
  | some s => s.quadraticForm == 8 && s.determinant == 2 | none => false)
-- GP004: Matheron update from supplied draws.
#guard GaussianProcesses.conditionalDraw (scalar (1/2)) (one 1) (one 2) (one 4) 0 == 2
-- GP005: zero observations yield prior moments.
#guard (match GaussianProcesses.predict gp (n := 1) (m := 0) vzero (one 1) mzero vzero with
  | some z => z.posterior.mean 0 == 0 && z.posterior.covariance 0 0 == 1 | none => false)

-- KRI001: simple prediction normal equation.
#guard (match Geostatistics.simpleWeights (mat2 2 1 1 2) (vec2 1 1) with
  | some w => w 0 == 1/3 && w 1 == 1/3 | none => false)
-- KRI002: ordinary kriging enforces unit-sum weights.
#guard (match Geostatistics.ordinaryWeights (mat2 1 0 0 1) (vec2 0 0) with
  | some w => w 0 == 1/2 && w 1 == 1/2 | none => false)
-- KRI003: universal drift reproduces a linear trend at x=2.
def drift : Mat ℚ 2 2 := fun i j => if j.val = 0 then 1 else i.val
#guard (match Geostatistics.universalWeights (mat2 1 0 0 1) (vec2 0 0) drift (vec2 1 2) with
  | some w => w 0 == -1 && w 1 == 2 | none => false)
-- KRI004: rank-deficient drift is rejected.
#guard (Geostatistics.universalWeights (mat2 1 0 0 1) (vec2 0 0) (mat2 1 1 1 1) (vec2 1 1)).isNone

-- SS001: one Kalman update.
def rw : StateSpace.Transition ℚ 1 := Processes.randomWalk 1
#guard (match StateSpace.filterOne (scalarMoments 0 1) ⟨rw, scalarObs 1 1, some (one 3)⟩ with
  | some z => z.predicted.covariance 0 0 == 2 && z.filtered.mean 0 == 2 && z.filtered.covariance 0 0 == 2/3
  | none => false)
-- SS002: missing observation is prediction only.
#guard (match StateSpace.filterOne (scalarMoments 2 (2/3)) ⟨rw, scalarObs 1 1, none⟩ with
  | some z => z.filtered.mean 0 == 2 && z.filtered.covariance 0 0 == 5/3 | none => false)
-- SS003: full backward correction.
#guard (match StateSpace.rtsOne (scalarMoments 0 1) (scalarMoments 0 2) (scalarMoments 2 (2/3)) rw with
  | some z => z.mean 0 == 1 && z.covariance 0 0 == 2/3 | none => false)
-- SS004: factorized Joseph update.
#guard (match StateSpace.Factorized.update (scalarMoments 0 2) (scalarObs 1 1) (one 3) with
  | some z => z.mean 0 == 2 && z.covariance.diagonal 0 == 2/3 | none => false)
-- SS005: supplied-Jacobian EKF update agrees with linear model in the linear case.
#guard (match StateSpace.Nonlinear.ekfUpdate (scalarMoments 0 2) id (scalar 1) (scalar 1) (one 3) with
  | some z => z.posterior.mean 0 == 2 && z.posterior.covariance 0 0 == 2/3 | none => false)
-- SS006: weighted moments with two equally weighted points.
def cloud : StateSpace.Nonlinear.WeightedPoints 1 2 := ⟨fun _ j => if j.val = 0 then 1 else 3,
  vec2 (1/2) (1/2), vec2 (1/2) (1/2)⟩
#guard StateSpace.Nonlinear.mean cloud 0 == 2 && StateSpace.Nonlinear.covariance cloud 0 0 == 1

-- PR001: precision-space observation update and recovery.
#guard (match GMRF.observe (n := 1) ⟨scalar 2, one 0⟩ (scalarObs 1 1) (one 3) with
  | some z => match GMRF.mean z with
    | some m => z.precision 0 0 == 3 && z.information 0 == 3 && m 0 == 1 | none => false
  | none => false)
-- PR002: nonpositive diagonal cannot define a site conditional variance.
#guard (GMRF.siteConditional (n := 1) ⟨scalar 0, one 1⟩ 0 (one 0)).isNone
-- PR003: positive precision single-site conditional.
#guard (GMRF.siteConditional (n := 1) ⟨scalar 2, one 4⟩ 0 (one 0)) == some (2, 1/2)

-- SPL001: first difference penalty.
#guard Splines.penalty (Splines.firstDifference 1) 0 0 == 1 &&
  Splines.penalty (Splines.firstDifference 1) 0 1 == -1
-- SPL002: integrated Wiener covariance for h=2 and q=3.
#guard Splines.iwp2Cov 2 3 0 0 == 8 && Splines.iwp2Cov 2 3 0 1 == 6 && Splines.iwp2Cov 2 3 1 1 == 6
-- SPL003: first-difference penalized identity regression.
def fitSpec : Splines.FitSpec 2 2 1 := ⟨eye, eye, Splines.firstDifference 1, 1, vec2 0 3⟩
#guard (match Splines.fit fitSpec with | some x => x 0 == 1 && x 1 == 2 | none => false)

-- AP001: inducing decomposition.
#guard (match Approximation.inducing (scalar 3) (scalar 1) (scalar 2) with
  | some z => z.lowRank 0 0 == 1/2 && z.residual 0 0 == 5/2 | none => false)
-- AP002: exact local Vecchia conditional.
def neighbors : Approximation.Vecchia.Neighborhood 2 1 := ⟨1, fun _ => 0⟩
#guard (match Approximation.Vecchia.condition (mat2 2 1 1 2) neighbors with
  | some z => z.weights 0 == 1/2 && z.variance == 3/2 | none => false)
-- AP003: a target cannot be its own predecessor.
#guard (Approximation.Vecchia.condition (mat2 2 1 1 2) ⟨1, fun (_ : Fin 1) => 1⟩).isNone
-- AP004: duplicate predecessors are rejected.
#guard (Approximation.Vecchia.condition (mat2 2 1 1 2) ⟨1, fun (_ : Fin 2) => 0⟩).isNone
-- AP005: invalid conditional variance is rejected.
#guard (Approximation.Vecchia.condition (mat2 1 2 2 1) neighbors).isNone

-- ST001: Toeplitz entry construction.
#guard Structured.toeplitz (R := ℚ) (n := 3) (fun d => d) 0 2 == 2
-- ST002: Kronecker entry orientation.
#guard Structured.kronEntry (mat2 1 2 3 4) (mat2 5 6 7 8) (0, 1) (1, 0) == 14
-- ST003: semiseparable symmetric dense expansion.
#guard Structured.semiseparable (vec2 2 3) (fun i (_ : Fin 1) => i.val + 1)
  (fun j (_ : Fin 1) => j.val + 2 : Mat ℚ 2 1) 1 0 == 3

-- PROC001: finite HMM normalization.
#guard (match Processes.HMM.normalize (vec2 1 3) with
  | some p => p 0 == 1/4 && p 1 == 3/4 | none => false)
-- PROC002: zero or negative mass is rejected.
#guard (Processes.HMM.normalize (vec2 0 0)).isNone
#guard (Processes.HMM.normalize (vec2 (-1) 2)).isNone
-- PROC003: Brownian bridge endpoints.
#guard Processes.brownianBridge 0 1 2 == 0 && Processes.brownianBridge 2 1 2 == 0

-- SDE001: supplied rational Brownian increments (no RNG).
def dyn : SDE.Dynamics ℚ 1 1 := ⟨fun _ _ => one 1, fun _ _ => scalar 2⟩
#guard SDE.eulerMaruyama dyn (one 0) ⟨0, 1/2, one (1/4)⟩ 0 == 1
-- SDE002: Milstein with constant diffusion.
#guard SDE.milstein 0 1 2 0 (1/2) (1/4) == 1
-- SPDE001: shifted 1D operator squared.
#guard SPDE.discretePrecision 2 1 1 0 0 == 10 && SPDE.discretePrecision 2 1 1 0 1 == -6

-- PN001: supplied integrated-kernel moments use shared conditioning.
#guard (match ProbabilisticNumerics.integrate ⟨scalarMoments 0 2, 0, 1, one 1⟩ (one 4) with
  | some z => z.posterior.mean 0 == 2 && z.posterior.covariance 0 0 == 1/2 | none => false)
-- PN002: finite block linear observation.
#guard (ProbabilisticNumerics.blockMoments (scalarMoments 3 2) (scalar 2)).mean 0 == 6 &&
  (ProbabilisticNumerics.blockMoments (scalarMoments 3 2) (scalar 2)).covariance 0 0 == 8
-- LK001: local Newton direction.
#guard (match Likelihoods.step (n := 1) ⟨one 1, one 4, scalar 2⟩ with
  | some x => x 0 == 3 | none => false)
-- IO001: an adversarial adapter cannot obtain an exact residual certificate.
def badProvider : Interop.NumericalProvider := ⟨"bad", "0", fun _ _ _ _ => some mzero⟩
#guard (Interop.checkedSolve badProvider (scalar 2) (scalar 4)).isNone
-- IO002: an approximate solver is not permitted by a strict exact-model policy.
#guard !(Interop.permitted true ⟨"approx", .basis, .heuristic, false, false⟩)
-- IO003: strict policy accepts exact model representation, not an L4 promise.
#guard Interop.permitted true ⟨"dense", .covariance, .exactModel, true, true⟩

end AxiomGPTests

namespace AxiomGPTests
open AxiomGP AxiomGP.Linear

-- Round 0002: rank-aware solve, including consistent rank deficiency.
#guard (match solveConsistentVec (mat2 1 1 1 1) (vec2 3 3) with
  | some x => x 0 == 3 && x 1 == 0 | none => false)
#guard (solveConsistentVec (mat2 1 1 1 1) (vec2 3 4)).isNone
#guard (match solveConsistentVec (mat2 0 2 0 4) (vec2 6 12) with
  | some x => x 0 == 0 && x 1 == 3 | none => false)
#guard (solveConsistentVec (n := 2) mzero vzero).isSome
#guard (solveConsistentVec (n := 2) mzero (vec2 0 1)).isNone
#guard (solveConsistentVec (n := 0) mzero vzero).isSome

-- Degenerate conditioning: duplicate noiseless observations, conflicting data,
-- and incompatible cross covariance.
def duplicateJoint : JointMoments ℚ 1 2 := ⟨scalarMoments 0 1,
  ⟨vec2 0 0, mat2 1 1 1 1⟩, fun _ _ => 1⟩
#guard (match Conditioning.conditionSupported duplicateJoint (vec2 3 3) with
  | some z => z.result.posterior.mean 0 == 3 && z.result.posterior.covariance 0 0 == 0
  | none => false)
#guard (Conditioning.conditionSupported duplicateJoint (vec2 3 4)).isNone
#guard (Conditioning.conditionSupported {duplicateJoint with cross := fun _ j => if j.val == 0 then 1 else 0}
  (vec2 3 3)).isNone
#guard (match Conditioning.conditionSupported (JointMoments.linear (scalarMoments 1 0) (scalarObs 1 0)) (one 1) with
  | some z => z.result.posterior.mean 0 == 1 && z.result.posterior.covariance 0 0 == 0
  | none => false)

-- Singular covariance through a shared factor and repeated-coordinate selection.
def singularFactor : FiniteGaussian.Factor ℚ 2 1 := ⟨vec2 1 2, fun i _ => if i.val == 0 then 2 else 3, one 4⟩
#guard (match FiniteGaussian.checked singularFactor with
  | some z => z.covariance 0 0 == 16 && z.covariance 0 1 == 24 && z.covariance 1 1 == 36
  | none => false)
#guard (FiniteGaussian.checked {singularFactor with variance := one (-1)}).isNone
#guard (FiniteGaussian.marginal singularFactor.moments (fun (_ : Fin 2) => (1 : Fin 2))).covariance 0 1 == 36
#guard (FiniteGaussian.checked {singularFactor with variance := one 0}).isSome

-- Certified interval evaluation of real continuous kernel formulas.
#guard (match Kernels.Bounds.evaluate .rbf 8 3 2 1 1 with
  | some v => v.lower == 3 && v.upper == 3 | none => false)
#guard (match Kernels.Bounds.evaluate .exponential 1 1 1 0 1 with
  | some v => v.lower == 0 && v.upper == 1/2 | none => false)
#guard (match Kernels.Bounds.evaluate .rbf 8 1 1 0 1 with
  | some v => v.lower > 0 && v.lower < 60653/100000 && v.upper > 60653/100000 && v.upper < 1
  | none => false)
#guard (match Kernels.Bounds.evaluate .matern32 16 2 1 3 3 with
  | some v => v.lower == 2 && v.upper == 2 | none => false)
#guard (match Kernels.Bounds.evaluate .matern52 16 2 1 0 1 with
  | some v => 0 < v.lower && v.lower ≤ v.upper | none => false)
#guard (Kernels.Bounds.evaluate .rbf 0 1 1 0 0).isNone
#guard (Kernels.Bounds.evaluate .exponential 8 1 0 0 1).isNone
#guard (Kernels.Bounds.evaluate .matern32 1 1 1 0 1).isNone
#guard (Kernels.Bounds.evaluate .matern52 8 (-1) 1 0 1).isNone
#guard Kernels.scale (3 : ℚ) (Kernels.constant (X := ℚ) 2) 1 4 == 6
#guard Kernels.multiOutput (fun (x : ℚ) (_ : Fin 1) => x) (fun i (_ : Fin 1) => (i : ℚ)) (2,3) (4,5) == 120

-- Constrained precision mode and ordinary kriging with unequal noise variances.
def intrinsic : GMRF.IntrinsicReference 2 1 1 :=
  ⟨fun i _ => if i.val == 0 then 1 else -1, one 1, vec2 1 (-1), fun _ _ => 1, one 0⟩
#guard (match GMRF.intrinsicMode intrinsic with
  | some z => z.primal 0 == 1/2 && z.primal 1 == -1/2 && z.multiplier 0 == 0
  | none => false)
#guard (GMRF.intrinsicMode {intrinsic with weights := one (-1)}).isNone
#guard (GMRF.intrinsicMode {intrinsic with constraint := fun _ _ => 0}).isNone
#guard (match Geostatistics.universalOptimal (mat2 2 0 0 1) (vec2 0 0) (fun _ (_ : Fin 1) => 1) (one 1) with
  | some z => z.primal 0 == 1/3 && z.primal 1 == 2/3 | none => false)
#guard (match checkedInverse (mat2 2 1 1 2) with
  | some z => z 0 0 == 2/3 && z 0 1 == -1/3 && z 1 0 == -1/3 && z 1 1 == 2/3 | none => false)
#guard (checkInverse (mat2 2 1 1 2) (mat2 1 0 0 1)).isNone

-- Matrix-free conjugate gradients and global ordered factors.
#guard (match Solvers.CG.solve (mv (mat2 4 1 1 3)) (vec2 1 2) vzero 2 with
  | some z => z 0 == 1/11 && z 1 == 7/11 | none => false)
#guard (Solvers.CG.solve (mv (mat2 4 1 1 3)) (vec2 1 2) vzero 0).isNone
#guard (Solvers.CG.solve (mv (scalar (-1))) (one 1) vzero 3).isNone
#guard (Solvers.CG.solve (mv (mat2 4 1 1 3)) vzero vzero 2).isSome
#guard (match Approximation.Vecchia.fit (mat2 2 1 1 2) (fun _ _ => true) with
  | some z => z.residual 0 1 == 0 && z.residual 1 0 == -1/2 && z.variance 0 == 2 && z.variance 1 == 3/2 &&
      Approximation.Vecchia.factorPrecision z 0 0 == 2/3 && Approximation.Vecchia.factorPrecision z 0 1 == -1/3
  | none => false)
#guard (match Approximation.Vecchia.fit (mat2 2 1 1 2) (fun _ _ => false) with
  | some z => z.residual 1 0 == 0 && Approximation.Vecchia.factorPrecision z 0 1 == 0 && z.variance 1 == 2
  | none => false)
#guard (Approximation.Vecchia.fit (mat2 1 2 2 1) (fun _ _ => true)).isNone

-- Affine prediction composition, stationary AR, B-spline recursion.
#guard (StateSpace.compose (Processes.ar1 2 1 3) (Processes.ar1 3 2 4)).matrix 0 0 == 6 &&
  (StateSpace.compose (Processes.ar1 2 1 3) (Processes.ar1 3 2 4)).offset 0 == 5 &&
  (StateSpace.compose (Processes.ar1 2 1 3) (Processes.ar1 3 2 4)).noise 0 0 == 31
#guard (match Processes.stationaryAR (1/2) 4 8 with
  | some z => z.offset 0 == 2 && z.noise 0 0 == 6 | none => false)
#guard (Processes.stationaryAR 2 4 8).isNone
#guard Processes.incrementCovariance (vec2 2 3) 0 1 == 2 && Processes.incrementCovariance (vec2 2 3) 1 1 == 5
#guard Splines.bspline (fun i => (i : ℚ)) 0 0 1 == 0
#guard Splines.bspline (fun i => (i : ℚ)) 1 0 (1/2) == 1/2
#guard Splines.bspline (fun i => (i : ℚ)) 3 0 2 == 2/3
#guard Splines.bspline (fun i => ((i-1 : Nat) : ℚ)) 1 0 (1/2) == 1/2
#guard Splines.bspline (fun i => (i : ℚ)) 3 0 5 == 0
#guard Splines.normalObjective fitSpec (vec2 1 2) < Splines.normalObjective fitSpec (vec2 0 3)

-- Finite graph assembly, backward mass, and pathwise bridge splitting.
def graphEdge : Vec (SPDE.Edge 2) 1 := fun _ => ⟨0,1⟩
#guard SPDE.graphLaplacian graphEdge (one 2) 0 0 == 2 && SPDE.graphLaplacian graphEdge (one 2) 0 1 == -2
#guard mv (SPDE.graphLaplacian graphEdge (one 2)) (vec2 7 7) 0 == 0
#guard (match Processes.HMM.smoothMass (vec2 (1/2) (1/2)) (vec2 1 3) with
  | some p => p 0 == 1/4 && p 1 == 3/4 | none => false)
#guard (Processes.HMM.smoothMass (vec2 (-1) (-1)) (vec2 (-1) (-1))).isNone
#guard (Processes.HMM.smoothMass (vec2 0 1) (vec2 1 0)).isNone
#guard (match SDE.splitIncrement 1 3 (one 8) (one 1) with
  | some s => s.left 0 == 3 && s.right 0 == 5 && s.bridgeVariance == 3/4 | none => false)
#guard (SDE.splitIncrement 0 0 (one 1) (one 0)).isNone
#guard (SDE.splitIncrement (-1) 2 (one 1) (one 0)).isNone

-- Solver policy: unknown bound, too much memory, approximate model rejected.
def candidateExact : Interop.Candidate := ⟨⟨"dense", .covariance, .exactModel, true, true⟩, 100, some (1/100)⟩
#guard Interop.eligible ⟨true, 100, some (1/100)⟩ candidateExact
#guard !(Interop.eligible ⟨true, 99, none⟩ candidateExact)
#guard !(Interop.eligible ⟨true, 100, some (1/200)⟩ candidateExact)
#guard !(Interop.eligible ⟨true, 100, some (1/100)⟩ {candidateExact with errorBound := none})
#guard (Interop.choose ⟨true, 100, some (1/100)⟩ [{candidateExact with bytes := 200}, candidateExact]).isSome
#guard (Interop.checkedSolve Interop.rankNumerics (mat2 1 1 1 1) (fun _ (_ : Fin 1) => 3)).isSome

-- Interoperability: operator pairing and exact result checks.
def ioOperator := Interop.ExactOperator.dense (mat2 2 3 4 5)
#guard (ioOperator.apply (vec2 1 2)) 0 == 8 && (ioOperator.apply (vec2 1 2)) 1 == 14
#guard (ioOperator.adjoint (vec2 1 2)) 0 == 10 && (ioOperator.adjoint (vec2 1 2)) 1 == 13
#guard ((ioOperator.compose ioOperator).apply (vec2 1 2)) 0 == 58
#guard (Interop.checkedApply (mat2 2 3 4 5) (fun x => some (mv (mat2 2 3 4 5) x)) (vec2 1 2)).isSome
#guard (Interop.checkedApply (mat2 2 3 4 5) (fun _ => some vzero) (vec2 1 2)).isNone
#guard (Interop.checkedSolveVec badProvider (scalar 2) (one 4)).isNone
#guard (match Interop.conditionWith Interop.rankNumerics duplicateJoint (vec2 4 4) with
  | some z => z.result.posterior.mean 0 == 4 && z.result.posterior.covariance 0 0 == 0 | none => false)
#guard (Interop.conditionWith Interop.rankNumerics duplicateJoint (vec2 4 5)).isNone
#guard (Interop.conditionWith badProvider duplicateJoint (vec2 4 4)).isNone
#guard (match Interop.reconstructCanonical Interop.referenceNumerics (n := 2) ⟨mat2 2 1 1 2,vec2 3 0⟩ with
  | some z => z.mean 0 == 2 && z.mean 1 == -1 && z.covariance 0 0 == 2/3 && z.covariance 0 1 == -1/3 | none => false)
#guard (Interop.reconstructCanonical Interop.referenceNumerics (n := 1) ⟨scalar (-1),one 3⟩).isNone
#guard (Interop.reconstructCanonical badProvider (n := 1) ⟨scalar 2,one 3⟩).isNone

-- AxiomAD-facing directional equation and objective composition.
#guard (match Interop.solveTangent Interop.referenceNumerics (scalar 2) (scalar 3) (one 4) (one 5) with
  | some z => z 0 == -7/2 | none => false)
#guard (Interop.solveTangent badProvider (scalar 2) (scalar 3) (one 4) (one 5)).isNone
def objectiveA := Interop.quadraticProvider (scalar 2) (one 3)
def objectiveB := Interop.quadraticProvider (scalar 4) (one (-1))
def objectiveSum := Interop.addObjective objectiveA objectiveB
#guard objectiveSum.value (one 2) == some 16
#guard (match objectiveSum.gradient (one 2) with | some g => g 0 == 14 | none => false)
#guard (match objectiveSum.hessian with
  | some f => (match f (one 2) with | some h => h 0 0 == 6 | none => false)
  | none => false)
#guard ((Interop.quadraticProvider (mat2 1 2 0 1) vzero).gradient (vec2 1 2)).isNone
#guard ((Interop.addObjective {objectiveA with hessian := none} objectiveB).hessian).isNone
#guard ((Interop.addObjective {objectiveA with gradient := fun _ => none} objectiveB).gradient (one 2)).isNone
def ioLatent : Interop.LatentGaussianProvider 1 1 := ⟨objectiveA, fun theta => some ⟨scalar 2,theta⟩⟩
#guard (match Interop.reconstructAt Interop.referenceNumerics ioLatent (one 4) with
  | some z => z.mean 0 == 2 && z.covariance 0 0 == 1/2 | none => false)

-- AxiomGeo-facing finite observations and mesh checks.
def ioVertices : Vec (QVec 1) 2 := fun i => one (2 * i.val)
def ioDomain : Interop.SpatialDomain 2 1 := ⟨ioVertices,"local","m"⟩
def ioMesh : Interop.MeshView 2 1 1 2 := ⟨ioDomain,fun _ j => j⟩
#guard Interop.distinctCells ioMesh
#guard !(Interop.distinctCells ({ioMesh with connectivity := fun _ _ => 0} : Interop.MeshView 2 1 1 2))
#guard Interop.compatibleFrames ioDomain ioDomain
#guard !(Interop.compatibleFrames ioDomain {ioDomain with lengthUnit := "mm"})
#guard Interop.squaredDistance (vec2 1 3) (vec2 4 7) == 25
#guard (Interop.checkBarycentric ioVertices (one (1/2)) (vec2 (3/4) (1/4))).isSome
#guard (Interop.checkBarycentric ioVertices (one (1/2)) (vec2 (1/2) (1/2))).isNone
#guard (Interop.checkBarycentric ioVertices (one 4) (vec2 (-1) 2)).isNone
def ioWeights : QMat 1 2 := fun _ => vec2 (1/4) (3/4)
#guard (match Interop.aggregateMoments (⟨vec2 2 6,mat2 4 0 0 4⟩ : Moments ℚ 2) ioWeights with
  | some z => z.mean 0 == 5 && z.covariance 0 0 == 5/2 | none => false)
#guard (Interop.checkAverageRows (fun (_ : Fin 1) => vec2 (-1) 2)).isNone
#guard (Interop.checkAverageRows (fun (_ : Fin 1) => vec2 1 1)).isNone

-- Row/column-major and strided exchange; invalid views fail closed.
#guard (match Interop.readMatrix 2 2 (#[1,2,3,4] : Array ℚ) (Interop.rowMajor 2),
  Interop.readMatrix 2 2 (#[1,3,2,4] : Array ℚ) (Interop.columnMajor 2) with
  | some a,some b => Interop.checkSameMatrix a b && a 1 0 == 3 | _,_ => false)
#guard (match Interop.readMatrix 2 2 (#[0,1,2,0,3,4] : Array ℚ) ⟨1,3,1⟩ with
  | some a => a 0 1 == 2 && a 1 1 == 4 | none => false)
#guard (Interop.readMatrix 2 2 (#[1,2,3] : Array ℚ) (Interop.rowMajor 2)).isNone
#guard (Interop.readMatrix 0 5 (#[] : Array ℚ) ⟨99,100,2⟩).isSome
#guard (match Interop.readMatrix 3 2 (#[7] : Array ℚ) ⟨0,0,0⟩ with
  | some a => a 2 1 == 7 | none => false)

-- Random tape exhaustion and disjoint counter addresses.
def ioTape : Interop.RandomTape := ⟨[1,2,3]⟩
#guard (match Interop.drawBatch ioTape 2 with | some z => z.drawn == [1,2] && z.rest.words == [3] | none => false)
#guard (Interop.drawBatch ioTape 4).isNone
#guard (match Interop.drawBatch ioTape 0 with | some z => z.drawn.isEmpty && z.rest.words == ioTape.words | none => false)
def ioRange : Interop.CounterRange := ⟨⟨"counter-test",42,3⟩,10,20⟩
#guard (match Interop.splitRange ioRange 7 with | some (a,b) => a.stop == 17 && b.start == 17 && b.stop == 30 | none => false)
#guard (Interop.splitRange ioRange 21).isNone

-- Error bounds and provider compatibility: declarations are not certificates.
def ioMetric : Interop.ErrorMetric := ⟨"mean","m"⟩
def ioBoundA : Interop.VectorBound 1 := ⟨ioMetric,.discretization,one 0,one 1,1⟩
def ioBoundB : Interop.VectorBound 1 := ⟨ioMetric,.iterativeSolve,one 1,one 3,2⟩
#guard (Interop.checkBound ioBoundA).isSome
#guard (Interop.checkBound {ioBoundA with radius := 1/2}).isNone
#guard (match Interop.combineBounds ioBoundA ioBoundB with | some b => b.radius == 3 && Interop.boundFits ioMetric 3 b | none => false)
#guard (Interop.combineBounds ioBoundA {ioBoundB with metric := ⟨"mean","mm"⟩}).isNone
#guard (Interop.combineBounds ioBoundA {ioBoundB with input := one 2}).isNone
#guard !(Interop.boundFits ioMetric (1/2) ioBoundA)
def ioRequest : Interop.ContractRequest := ⟨⟨"solver",1,2⟩,[.solve,.apply]⟩
def ioOffer : Interop.ContractOffer := ⟨⟨"solver",1,3⟩,[.apply,.solve,.adjoint]⟩
#guard Interop.compatible ioRequest ioOffer
#guard !(Interop.compatible ioRequest {ioOffer with version := ⟨"solver",2,3⟩})
#guard !(Interop.compatible ioRequest {ioOffer with version := ⟨"solver",1,1⟩})
#guard !(Interop.compatible ioRequest {ioOffer with capabilities := [.solve]})
def ioIdentity : Interop.ProviderIdentity := ⟨"test-provider","revision","build"⟩
def ioKey : Interop.EvidenceKey := ⟨ioIdentity,"scope","manifest"⟩
def ioReceipt : Interop.EvidenceReceipt := ⟨ioKey,.l2,true⟩
#guard Interop.receiptMatches ioKey .l2 ioReceipt
#guard !(Interop.receiptMatches ioKey .l3 ioReceipt)
#guard !(Interop.receiptMatches {ioKey with manifestFingerprint := "other"} .l2 ioReceipt)
#guard !(Interop.receiptMatches ioKey .l2 {ioReceipt with auditPassed := false})
def ioCandidate : Interop.ProviderCandidate := ⟨ioIdentity,ioOffer,candidateExact.solver,100,some ⟨ioMetric,1/100⟩⟩
def ioPolicy : Interop.ProviderRequest := ⟨ioRequest,true,100,some ⟨ioMetric,1/100⟩⟩
#guard Interop.providerEligible ioPolicy ioCandidate
#guard !(Interop.providerEligible ioPolicy {ioCandidate with error := none})
#guard !(Interop.providerEligible ioPolicy {ioCandidate with error := some ⟨⟨"variance","m2"⟩,1/100⟩})
#guard !(Interop.providerEligible ioPolicy {ioCandidate with bytes := 101})
#guard !(Interop.providerEligible ioPolicy {ioCandidate with solver := {candidateExact.solver with exactness := .heuristic}})
#guard (match Interop.chooseProvider ioPolicy [{ioCandidate with bytes := 101},ioCandidate] with
  | some c => c.bytes == 100 | none => false)


-- Round 004: common pathwise updates, singular support, partial observations,
-- weighted observations and a moment-matching sigma rule.
def pwModel : Moments ℚ 2 := ⟨vec2 0 0, mat2 1 0 0 1⟩
def pwOperator : Pathwise.JointOperator ℚ 2 1 1 :=
  ⟨fun _ j => if j.val = 0 then 1 else 0, fun _ _ => 1⟩
#guard (match Pathwise.checkedDraw pwModel pwOperator (vec2 1 3) (one 6) with
  | some z => z 0 == 2 | none => false)
#guard (match Pathwise.checkedDraw pwModel pwOperator (vec2 1 3) (one 4) with
  | some z => z 0 == 1 | none => false)
#guard Pathwise.cross pwModel.covariance (Pathwise.residual pwOperator (scalar (1/2))) pwOperator.observation 0 0 == 0
#guard Pathwise.cross pwModel.covariance (Pathwise.residual pwOperator (scalar (1/2))) (Pathwise.residual pwOperator (scalar (1/2))) 0 0 == 1/2
#guard (Pathwise.checkedDraw {pwModel with covariance := mzero} pwOperator (vec2 0 0) (one 1)).isNone
#guard (match Pathwise.checkedDraw {pwModel with covariance := mzero} pwOperator (vec2 0 0) (one 0) with
  | some z => z 0 == 0 | none => false)

def maskTransition : StateSpace.Transition ℚ 1 := ⟨scalar 1, one 0, scalar 0⟩
def maskObservation : LinearObservation ℚ 1 2 :=
  ⟨fun i _ => if i.val = 0 then 1 else 2, vec2 0 0, mat2 2 1 1 3⟩
#guard (StateSpace.selectObservation maskObservation (fun _ : Fin 1 => (1 : Fin 2))).noise 0 0 == 3
#guard (StateSpace.selectObservation maskObservation (fun i : Fin 2 => if i.val = 0 then (1 : Fin 2) else 0)).noise 0 1 == 1
#guard (StateSpace.selectObservation maskObservation (fun i : Fin 2 => if i.val = 0 then (1 : Fin 2) else 0)).noise 0 0 == 3
#guard (match StateSpace.filterSelected (scalarMoments 0 1) maskTransition maskObservation (fun _ : Fin 1 => (1 : Fin 2)) (one 7) with
  | some z => z.filtered.mean 0 == 2 && z.filtered.covariance 0 0 == 3/7 | none => false)
#guard (match StateSpace.filterSelected (scalarMoments 0 1) maskTransition maskObservation (fun i : Fin 0 => Fin.elim0 i) vzero with
  | some z => z.filtered.mean 0 == 0 && z.filtered.covariance 0 0 == 1 | none => false)
-- Repeated observations produce a singular submatrix; the full-rank filter rejects it.
#guard (StateSpace.filterSelected (scalarMoments 0 1) maskTransition maskObservation (fun _ : Fin 2 => (1 : Fin 2)) (vec2 7 7)).isNone

def sigFactor : FiniteGaussian.Factor ℚ 2 2 := ⟨vec2 2 (-1), mat2 1 0 1 1, vec2 1 2⟩
#guard (match StateSpace.Nonlinear.checkedSigma sigFactor 2 with
  | some z => StateSpace.Nonlinear.mean z 0 == 2 && StateSpace.Nonlinear.mean z 1 == -1 | none => false)
#guard (match StateSpace.Nonlinear.checkedSigma sigFactor 2 with
  | some z => StateSpace.Nonlinear.covariance z 0 0 == 1 && StateSpace.Nonlinear.covariance z 0 1 == 1 && StateSpace.Nonlinear.covariance z 1 1 == 3 | none => false)
#guard (StateSpace.Nonlinear.checkedSigma sigFactor 0).isNone
#guard (StateSpace.Nonlinear.checkedSigma sigFactor 1).isNone
#guard (StateSpace.Nonlinear.checkedSigma {sigFactor with variance := vec2 1 (-2)} 2).isNone
#guard (match StateSpace.Nonlinear.checkedSigma {sigFactor with variance := vec2 0 0} 2 with
  | some z => StateSpace.Nonlinear.covariance z 0 0 == 0 && z.meanWeights 0 == 1 | none => false)
def sigScalar : FiniteGaussian.Factor ℚ 1 1 := ⟨one 0, scalar 1, one 1⟩
#guard (match StateSpace.Nonlinear.checkedSigma sigScalar 2 with
  | some z => z.meanWeights 0 == 3/4 && z.meanWeights 1 == 1/8 && z.meanWeights 2 == 1/8 | none => false)
#guard (match StateSpace.Nonlinear.checkedSigma sigScalar 2 with
  | some z => let q := StateSpace.Nonlinear.mapPoints z (fun x => one (x 0 ^ 2))
              StateSpace.Nonlinear.mean q 0 == 1 && StateSpace.Nonlinear.covariance q 0 0 == 3
  | none => false)
#guard (match StateSpace.Nonlinear.checkedSigma sigScalar 2 with
  | some z => let q := StateSpace.Nonlinear.mapPoints z (fun x => one (3*x 0 + 2))
              StateSpace.Nonlinear.mean q 0 == 2 && StateSpace.Nonlinear.covariance q 0 0 == 9
  | none => false)

def obsKernel : Kernels.Kernel ℚ ℚ := fun x y => x*y
def obsPoints : QVec 2 := vec2 2 3
def obsAverage : QMat 1 2 := fun _ _ => 1/2
def obsStencil : QMat 1 2 := fun _ j => if j.val = 0 then -1 else 1
#guard Kernels.observationGram obsKernel obsPoints obsAverage 0 0 == 25/4
#guard Kernels.observationGram obsKernel obsPoints obsStencil 0 0 == 1
#guard Kernels.observationCross obsKernel obsPoints obsAverage obsStencil 0 0 == 5/2
#guard Kernels.observationGram obsKernel obsPoints (mm (scalar 2) obsAverage) 0 0 == 25
#guard Kernels.observationGram obsKernel obsPoints (select (fun _ : Fin 1 => (1 : Fin 2))) 0 0 == 9

-- Round 005: executable integer-shape RQ and algebraic kernels.
#guard Kernels.checkedRationalQuadratic 1 1 (vec2 0 0) (vec2 1 2) == some (1/6)
#guard Kernels.checkedRationalQuadratic 2 1 (vec2 0 0) (vec2 1 2) == some (1/36)
#guard Kernels.checkedRationalQuadratic 2 3 (vec2 5 (-2)) (vec2 5 (-2)) == some 1
#guard Kernels.checkedRationalQuadratic 3 0 (vec2 0 0) (vec2 9 3) == some 1
#guard (Kernels.checkedRationalQuadratic 0 1 (one 1) (one 2)).isNone
#guard (Kernels.checkedRationalQuadratic 1 (-1) (one 1) (one 2)).isNone
#guard Kernels.checkedRationalQuadratic 2 (1/2) (vec2 2 4) (vec2 4 2) == some (1/25)
#guard Kernels.polynomialKernel 2 3 2 (vec2 1 2) (vec2 3 4) == 1225
#guard Kernels.polynomialKernel 1 1 3 (one (-3)) (one 2) == -125
#guard Kernels.polynomialKernel 0 0 0 (one 0) (one 0) == 1
#guard Kernels.nugget (7 : ℚ) (2 : ℚ) 2 == 7
#guard Kernels.nugget (7 : ℚ) (2 : ℚ) 3 == 0
#guard Kernels.gatedSum (fun x : ℚ => x) (Kernels.constant 2) (Kernels.constant 3) 1 0 == 0
#guard Kernels.gatedSum (fun x : ℚ => x) (Kernels.constant 2) (Kernels.constant 3) (1/2) (1/2) == 5/4
#guard Kernels.windowOverlap (2 : ℚ) 0 1 == 1
#guard Kernels.windowOverlap (2 : ℚ) 0 (-1) == 1
#guard Kernels.windowOverlap (2 : ℚ) 0 2 == 0
#guard Kernels.windowOverlap (2 : ℚ) 0 3 == 0
#guard Kernels.compactWindow (2 : ℚ) 10 10 == 1
#guard Kernels.compactWindow (2 : ℚ) 10 11 == 1/2
#guard Kernels.compactWindow (2 : ℚ) 10 8 == 0
#guard Kernels.finiteMixture ({0,1} : Finset Nat) (fun i => (i : ℚ)+1)
    (fun i => Kernels.constant (X := ℚ) ((i : ℚ)+2)) 0 1 == 8
#guard Kernels.finiteMixture (∅ : Finset Nat) (fun _ => (2 : ℚ)) (fun _ => Kernels.constant (X := ℚ) 3) 0 1 == 0
#guard Kernels.separable (fun _ : Fin 2 => Kernels.compactWindow (2 : ℚ)) (vec2 0 0) (vec2 1 1) == 1/4
#guard Kernels.separable (fun _ : Fin 2 => Kernels.compactWindow (2 : ℚ)) (vec2 0 0) (vec2 2 0) == 0
#guard Kernels.separable (fun _ : Fin 0 => Kernels.compactWindow (2 : ℚ)) vzero vzero == 1

-- Rounds 006-008: moment transforms, filter variants, constrained fields,
-- conditional simulation, observed-segment reduction and stochastic splines.
def batchPoint : StateSpace.Nonlinear.WeightedPoints 1 3 :=
  StateSpace.Nonlinear.symmetricSigma sigScalar 2
#guard (match StateSpace.Nonlinear.pointUpdate batchPoint (fun x => one (3*x 0+2)) (scalar 1) (one 8) with
  | some z => z.mean 0 == 9/5 && z.covariance 0 0 == 1/10 | none => false)
#guard (match StateSpace.Nonlinear.pointUpdate batchPoint (fun x => one (x 0^2)) (scalar 1) (one 7) with
  | some z => z.mean 0 == 0 && z.covariance 0 0 == 1 | none => false)
#guard (StateSpace.Nonlinear.pointUpdate {batchPoint with covarianceWeights := fun _ => -1} id (scalar 1) (one 1)).isNone
#guard (StateSpace.Nonlinear.pointPredict batchPoint (fun x => one (2*x 0+1)) (scalar 3)).covariance 0 0 == 7
#guard (match StateSpace.Nonlinear.checkedCubature sigScalar 1 with
  | some s => s.meanWeights 0 == 0 && s.meanWeights 1 == 1/2 && s.meanWeights 2 == 1/2 | none => false)
#guard (StateSpace.Nonlinear.checkedCubature sigScalar 2).isNone
#guard (match StateSpace.Nonlinear.withCentralCorrection batchPoint 2 with
  | some z => z.covarianceWeights 0 == 11/4 && z.meanWeights 0 == 3/4 | none => false)
#guard (StateSpace.Nonlinear.withCentralCorrection batchPoint (-1)).isNone
#guard (match StateSpace.Nonlinear.iterated (scalarMoments 0 1) (fun x => one (2*x 0+1))
  (fun _ => scalar 2) (scalar 1) (one 5) 3 (scalarMoments 0 1) with
  | some z => z.mean 0 == 8/5 && z.covariance 0 0 == 1/5 | none => false)
#guard (match StateSpace.Nonlinear.iterated (scalarMoments 0 1) (fun x => one (x 0^2))
  (fun x => scalar (2*x 0)) (scalar 1) (one 4) 0 (scalarMoments 2 3) with
  | some z => z.mean 0 == 2 && z.covariance 0 0 == 3 | none => false)
#guard (match StateSpace.Information.update (scalarMoments 1 2) (scalarObs 3 4) (one 7) with
  | some z => z.mean 0 == 23/11 && z.covariance 0 0 == 4/11 | none => false)
#guard (StateSpace.Information.update (scalarMoments 1 0) (scalarObs 1 1) (one 4)).isNone
#guard (StateSpace.Information.update (scalarMoments 1 1) (scalarObs 1 0) (one 4)).isNone
#guard (match StateSpace.Information.encode (scalarMoments 3 2) >>= StateSpace.Information.decode with
  | some z => z.mean 0 == 3 && z.covariance 0 0 == 2 | none => false)
def reverseT : StateSpace.Transition ℚ 1 := ⟨scalar 1,one 0,scalar 1⟩
#guard (match StateSpace.reverseKernel (scalarMoments 0 1) reverseT with
  | some z => z.matrix 0 0 == 1/2 && z.noise 0 0 == 1/2 && (StateSpace.predict z (scalarMoments 2 1)).covariance 0 0 == 3/4 | none => false)
#guard (match StateSpace.reverseKernel (scalarMoments 3 0) {reverseT with noise := scalar 0} with
  | some z => z.matrix 0 0 == 0 && z.offset 0 == 3 && z.noise 0 0 == 0 | none => false)
#guard StateSpace.backwardDraw reverseT (one 2) (one (-3)) 0 == -1

def factorPrior : FiniteGaussian.Factor ℚ 1 1 := ⟨one 0,scalar 2,one 1⟩
def factorNoise : FiniteGaussian.Factor ℚ 1 1 := ⟨one 0,scalar 1,one 1⟩
#guard (FiniteGaussian.josephFactor factorPrior (scalar 1) factorNoise (scalar (4/5)) (one 5) (one 0)).moments.covariance 0 0 == 4/5
#guard (FiniteGaussian.josephFactor factorPrior (scalar 1) factorNoise (scalar (4/5)) (one 5) (one 0)).mean 0 == 4
#guard (FiniteGaussian.transformFactor factorPrior (scalar 2) (one 3) factorNoise).moments.covariance 0 0 == 17
#guard (FiniteGaussian.transformFactor factorPrior (scalar 2) (one 3) factorNoise).mean 0 == 3

def scanEdge1 := StateSpace.ScalarScan.observedEdge 1 0 1 1 0 1 3
def scanEdge2 := StateSpace.ScalarScan.observedEdge 1 0 1 1 0 1 1
def scanEdge3 := StateSpace.ScalarScan.observedEdge 2 1 3 1 2 4 5
#guard StateSpace.ScalarScan.terminal scanEdge1 0 1 == some (2,2/3)
#guard (StateSpace.ScalarScan.checkedCombine scanEdge1 scanEdge2 >>= fun s => StateSpace.ScalarScan.terminal s 0 1) == some (11/8,5/8)
#guard StateSpace.ScalarScan.energy (StateSpace.ScalarScan.combine (StateSpace.ScalarScan.combine scanEdge1 scanEdge2) scanEdge3) 2 7 ==
  StateSpace.ScalarScan.energy (StateSpace.ScalarScan.combine scanEdge1 (StateSpace.ScalarScan.combine scanEdge2 scanEdge3)) 2 7
#guard StateSpace.ScalarScan.energy scanEdge3 2 7 == (16/3 : ℚ)
#guard (StateSpace.ScalarScan.checkedCombine ⟨0,0,0,0,0,0⟩ ⟨0,0,0,0,0,0⟩).isNone
#guard (StateSpace.ScalarScan.terminal scanEdge1 0 0).isNone

def inequalityProblem : Constrained.Problem ℚ 1 1 := ⟨scalar 1,one 2,scalar 1,one 1⟩
#guard (ConstrainedFields.check inequalityProblem ⟨one 1,one 1⟩).isSome
#guard (ConstrainedFields.check inequalityProblem ⟨one 2,one 0⟩).isNone
#guard (ConstrainedFields.check inequalityProblem ⟨one 0,one 2⟩).isNone
#guard (ConstrainedFields.check inequalityProblem ⟨one 1,one (-1)⟩).isNone
#guard (ConstrainedFields.check {inequalityProblem with linearTerm := one 0} ⟨one 0,one 0⟩).isSome

def hermiteRows : QMat 3 3 := fun i j => if i.val < 2 then (if i=j then 1 else 0) else 1
#guard (match Geostatistics.Hermite.interpolate hermiteRows (fun i => if i.val=0 then 1 else if i.val=1 then 2 else 6) with
  | some z => z 0 == 1 && z 1 == 2 && z 2 == 3 | none => false)
#guard (Geostatistics.Hermite.interpolate (fun (_ : Fin 2) (_ : Fin 1) => 1) (vec2 1 2)).isNone
#guard (match Geostatistics.Hermite.interpolate (fun (_ : Fin 2) (_ : Fin 1) => 1) (vec2 2 2) with
  | some z => z 0 == 2 | none => false)
#guard (match Geostatistics.Hermite.kernelInterpolate (mat2 1 0 0 1) (fun (_ : Fin 2) (_ : Fin 1) => 1) (vec2 1 3) with
  | some z => z.primal 0 == -1 && z.primal 1 == 1 && z.multiplier 0 == 2 | none => false)

def simPrior : Moments ℚ 2 := ⟨vec2 0 0,mat2 1 1 1 5⟩
#guard (match Geostatistics.Simulation.sequential simPrior [⟨0,1,2⟩,⟨1,2,-1⟩] with
  | some (vs,z) => vs == [2,0] && z.mean 0 == 2 && z.mean 1 == 0 && z.covariance 1 1 == 0 | none => false)
#guard (Geostatistics.Simulation.sequential simPrior [⟨0,2,1⟩]).isNone
#guard (Geostatistics.Simulation.sequential simPrior [⟨0,-1,1⟩]).isNone
#guard (match Geostatistics.Simulation.sequential simPrior [⟨0,1,2⟩,⟨0,0,7⟩] with
  | some (vs,_) => vs == [2,2] | none => false)
#guard (match Geostatistics.Simulation.sequential simPrior [] with
  | some (vs,z) => vs.isEmpty && z.covariance 1 1 == 5 | none => false)

#guard Splines.hermite 2 0 2 0 0 (1/2) == 1
#guard Splines.hermiteDt 2 0 2 0 0 (1/2) == 3
#guard Splines.hermite 2 1 5 2 2 (1/4) == 2
#guard Splines.iwp3Matrix 2 0 2 == 2
#guard Splines.iwp3Cov 1 1 0 0 == 1/20
#guard Splines.iwp3Cov 1 1 1 0 == 1/8
#guard Splines.iwp3Cov 2 3 2 2 == 6
#guard Splines.iwp3Cov 0 3 0 1 == 0
#guard (StateSpace.compose (Splines.iwp3 1 2) (Splines.iwp3 2 2)).noise 0 2 == 9
#guard (match Splines.bridge 2 1 (1/2) (vec2 0 0) (vec2 2 0) with
  | some z => z.mean 0 == 1 && z.mean 1 == 3/2 && z.covariance 0 0 == 1/24 && z.covariance 1 1 == 1/8 | none => false)
#guard (match Splines.bridge 2 1 0 (vec2 3 4) (vec2 7 9) with
  | some z => z.mean 0 == 3 && z.mean 1 == 4 && z.covariance 1 1 == 0 | none => false)
#guard (match Splines.bridge 2 1 1 (vec2 3 4) (vec2 7 9) with
  | some z => z.mean 0 == 7 && z.mean 1 == 9 && z.covariance 0 0 == 0 | none => false)
#guard (Splines.bridge 0 1 0 (vec2 0 0) (vec2 1 1)).isNone
#guard (Splines.bridge 2 0 1 (vec2 0 0) (vec2 1 1)).isNone
#guard (Splines.bridge 2 1 (3/2) (vec2 0 0) (vec2 1 1)).isNone

end AxiomGPTests
