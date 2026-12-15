import AxiomGP.Foundations.PseudoinverseConditioning
import AxiomGP.Foundations.Pseudoinverse
import AxiomGP.Solvers.Certificates
import AxiomGP.Solvers.Krylov
import AxiomGP.Solvers.Lanczos
import AxiomGP.Structured.SparseLDL
import AxiomGP.GMRF.SparseMarginals
import AxiomGP.Structured.TraceSplit
import AxiomGP.Structured.PivotedFactor
import AxiomGP.Approximation.VariationalCanonical

namespace AxiomGPTests.Campaign0029
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)
def scalar (x : ℚ) : QMat 1 1 := fun _ _ => x

def a2 := mat 2 2 #[#[4,1],#[1,3]]
def b2 := vec 2 #[1,2]

-- Independent rectangular and singular least-squares fixtures.
#guard (match Pseudoinverse.compute (mat 2 2 #[#[1,1],#[1,1]]) with
  | some z => eqMat z (mat 2 2 #[#[(1/4),(1/4)],#[(1/4),(1/4)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 2 2 #[#[1,1],#[1,1]]) (vec 2 #[1,2]) with
  | some z => eqVec z (vec 2 #[(3/4),(3/4)]) | none => false)
#guard (match Pseudoinverse.compute (mat 3 2 #[#[1,2],#[2,4],#[3,6]]) with
  | some z => eqMat z (mat 2 3 #[#[(1/70),(1/35),(3/70)],#[(1/35),(2/35),(3/35)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 3 2 #[#[1,2],#[2,4],#[3,6]]) (vec 3 #[1,2,3]) with
  | some z => eqVec z (vec 2 #[(1/5),(2/5)]) | none => false)
#guard (match Pseudoinverse.compute (mat 2 3 #[#[1,2,3],#[2,4,6]]) with
  | some z => eqMat z (mat 3 2 #[#[(1/70),(1/35)],#[(1/35),(2/35)],#[(3/70),(3/35)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 2 3 #[#[1,2,3],#[2,4,6]]) (vec 2 #[1,2]) with
  | some z => eqVec z (vec 3 #[(1/14),(1/7),(3/14)]) | none => false)
#guard (match Pseudoinverse.compute (mat 2 3 #[#[1,0,1],#[0,1,1]]) with
  | some z => eqMat z (mat 3 2 #[#[(2/3),(-1/3)],#[(-1/3),(2/3)],#[(1/3),(1/3)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 2 3 #[#[1,0,1],#[0,1,1]]) (vec 2 #[1,2]) with
  | some z => eqVec z (vec 3 #[0,1,1]) | none => false)
#guard (match Pseudoinverse.compute (mat 3 2 #[#[1,2],#[0,3],#[2,0]]) with
  | some z => eqMat z (mat 2 3 #[#[(9/61),(-6/61),(26/61)],#[(8/61),(15/61),(-4/61)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 3 2 #[#[1,2],#[0,3],#[2,0]]) (vec 3 #[1,2,3]) with
  | some z => eqVec z (vec 2 #[(75/61),(26/61)]) | none => false)
#guard (match Pseudoinverse.compute (mat 2 2 #[#[0,0],#[0,0]]) with
  | some z => eqMat z (mat 2 2 #[#[0,0],#[0,0]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 2 2 #[#[0,0],#[0,0]]) (vec 2 #[1,2]) with
  | some z => eqVec z (vec 2 #[0,0]) | none => false)
#guard (match Pseudoinverse.compute (mat 2 2 #[#[0,1],#[0,2]]) with
  | some z => eqMat z (mat 2 2 #[#[0,0],#[(1/5),(2/5)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 2 2 #[#[0,1],#[0,2]]) (vec 2 #[1,2]) with
  | some z => eqVec z (vec 2 #[0,1]) | none => false)
#guard (match Pseudoinverse.compute (mat 2 2 #[#[2,1],#[1,2]]) with
  | some z => eqMat z (mat 2 2 #[#[(2/3),(-1/3)],#[(-1/3),(2/3)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 2 2 #[#[2,1],#[1,2]]) (vec 2 #[1,2]) with
  | some z => eqVec z (vec 2 #[0,1]) | none => false)
#guard (match Pseudoinverse.compute (mat 3 3 #[#[1,2,0],#[0,0,0],#[2,4,0]]) with
  | some z => eqMat z (mat 3 3 #[#[(1/25),0,(2/25)],#[(2/25),0,(4/25)],#[0,0,0]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 3 3 #[#[1,2,0],#[0,0,0],#[2,4,0]]) (vec 3 #[1,2,3]) with
  | some z => eqVec z (vec 3 #[(7/25),(14/25),0]) | none => false)
#guard (match Pseudoinverse.compute (mat 2 2 #[#[(1/2),1],#[(3/2),3]]) with
  | some z => eqMat z (mat 2 2 #[#[(1/25),(3/25)],#[(2/25),(6/25)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 2 2 #[#[(1/2),1],#[(3/2),3]]) (vec 2 #[1,2]) with
  | some z => eqVec z (vec 2 #[(7/25),(14/25)]) | none => false)
#guard (match Pseudoinverse.compute (mat 1 3 #[#[0,1,0]]) with
  | some z => eqMat z (mat 3 1 #[#[0],#[1],#[0]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 1 3 #[#[0,1,0]]) (vec 1 #[1]) with
  | some z => eqVec z (vec 3 #[0,1,0]) | none => false)
#guard (match Pseudoinverse.compute (mat 3 1 #[#[1],#[2],#[3]]) with
  | some z => eqMat z (mat 1 3 #[#[(1/14),(1/7),(3/14)]]) | none => false)
#guard (match Pseudoinverse.leastSquares (mat 3 1 #[#[1],#[2],#[3]]) (vec 3 #[1,2,3]) with
  | some z => eqVec z (vec 1 #[1]) | none => false)
#guard (Pseudoinverse.check (mat 2 2 #[#[1,1],#[1,1]]) eye).isNone
#guard (Pseudoinverse.check (mat 2 2 #[#[0,0],#[0,0]]) eye).isNone
#guard (match Pseudoinverse.compute (mzero : QMat 0 2) with | some z => eqMat z mzero | none => false)
#guard (match Pseudoinverse.compute (mzero : QMat 2 0) with | some z => eqMat z mzero | none => false)

-- Exact Krylov optimizers and residual acceptance.
#guard (match Solvers.Krylov.gmres a2 b2 vzero 0 with | some x => eqVec x vzero | none => false)
#guard (match Solvers.Krylov.gmres a2 b2 vzero 1 with | some x => eqVec x (vec 2 #[4/17,8/17]) | none => false)
#guard (match Solvers.Krylov.gmres a2 b2 vzero 2 with | some x => eqVec x (vec 2 #[1/11,7/11]) | none => false)
#guard (match Solvers.Krylov.gmres (mat 2 2 #[#[2,1],#[0,1]]) (vec 2 #[3,1]) vzero 2 with | some x => eqVec x (vec 2 #[1,1]) | none => false)
#guard (match Solvers.Krylov.gmres (mat 2 2 #[#[1,1],#[1,1]]) (vec 2 #[2,0]) vzero 2 with | some x => eqVec (mv (mat 2 2 #[#[1,1],#[1,1]]) x) (vec 2 #[1,1]) | none => false)
#guard (match Solvers.Krylov.galerkin a2 (mat 2 1 #[#[1],#[0]]) b2 vzero with | some x => eqVec x (vec 2 #[1/4,0]) | none => false)
#guard (match Solvers.Krylov.galerkin a2 (mat 2 2 #[#[1,2],#[0,0]]) b2 vzero with | some x => eqVec x (vec 2 #[1/4,0]) | none => false)
#guard (match Solvers.Krylov.galerkin a2 eye b2 vzero with | some x => eqVec x (vec 2 #[1/11,7/11]) | none => false)
#guard (match Solvers.lineStep a2 b2 vzero b2 with | some x => eqVec x (vec 2 #[1/4,1/2]) | none => false)
#guard (Solvers.lineStep (mscale (-1) a2) b2 vzero b2).isNone
#guard (Solvers.lineStep a2 b2 vzero vzero).isNone
#guard (Solvers.boundedResidual a2 b2 (vec 2 #[1/11,7/11]) 0).isSome
#guard (Solvers.boundedResidual a2 b2 vzero 5).isSome
#guard (Solvers.boundedResidual a2 b2 vzero 4).isNone
#guard (Solvers.boundedResidual a2 b2 (vec 2 #[1/11,7/11]) (-1)).isNone

-- Sparse factorization and dependency-closed selected inversion.
def sparse0 := mat 4 4 #[#[4,1,0,0],#[1,4,1,0],#[0,1,4,1],#[0,0,1,4]]
#guard (match Structured.SparseLDL.automatic sparse0 with | some f => eqMat f.reconstruct sparse0 | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse0 with
  | some z => decide (∀ i j, Structured.SparseLDL.symbolic sparse0 i j = true → z i j = (mat 4 4 #[#[(56/209),(-15/209),(4/209),(-1/209)],#[(-15/209),(60/209),(-16/209),(4/209)],#[(4/209),(-16/209),(60/209),(-15/209)],#[(-1/209),(4/209),(-15/209),(56/209)]]) i j) | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse0 with
  | some z => decide (∀ i, z i i = (mat 4 4 #[#[(56/209),(-15/209),(4/209),(-1/209)],#[(-15/209),(60/209),(-16/209),(4/209)],#[(4/209),(-16/209),(60/209),(-15/209)],#[(-1/209),(4/209),(-15/209),(56/209)]]) i i) | none => false)
def sparse1 := mat 4 4 #[#[5,1,1,1],#[1,3,0,0],#[1,0,3,0],#[1,0,0,3]]
#guard (match Structured.SparseLDL.automatic sparse1 with | some f => eqMat f.reconstruct sparse1 | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse1 with
  | some z => decide (∀ i j, Structured.SparseLDL.symbolic sparse1 i j = true → z i j = (mat 4 4 #[#[(1/4),(-1/12),(-1/12),(-1/12)],#[(-1/12),(13/36),(1/36),(1/36)],#[(-1/12),(1/36),(13/36),(1/36)],#[(-1/12),(1/36),(1/36),(13/36)]]) i j) | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse1 with
  | some z => decide (∀ i, z i i = (mat 4 4 #[#[(1/4),(-1/12),(-1/12),(-1/12)],#[(-1/12),(13/36),(1/36),(1/36)],#[(-1/12),(1/36),(13/36),(1/36)],#[(-1/12),(1/36),(1/36),(13/36)]]) i i) | none => false)
def sparse2 := mat 3 3 #[#[2,0,0],#[0,3,0],#[0,0,4]]
#guard (match Structured.SparseLDL.automatic sparse2 with | some f => eqMat f.reconstruct sparse2 | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse2 with
  | some z => decide (∀ i j, Structured.SparseLDL.symbolic sparse2 i j = true → z i j = (mat 3 3 #[#[(1/2),0,0],#[0,(1/3),0],#[0,0,(1/4)]]) i j) | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse2 with
  | some z => decide (∀ i, z i i = (mat 3 3 #[#[(1/2),0,0],#[0,(1/3),0],#[0,0,(1/4)]]) i i) | none => false)
def sparse3 := mat 3 3 #[#[3,1,0],#[1,2,1],#[0,1,3]]
#guard (match Structured.SparseLDL.automatic sparse3 with | some f => eqMat f.reconstruct sparse3 | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse3 with
  | some z => decide (∀ i j, Structured.SparseLDL.symbolic sparse3 i j = true → z i j = (mat 3 3 #[#[(5/12),(-1/4),(1/12)],#[(-1/4),(3/4),(-1/4)],#[(1/12),(-1/4),(5/12)]]) i j) | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse3 with
  | some z => decide (∀ i, z i i = (mat 3 3 #[#[(5/12),(-1/4),(1/12)],#[(-1/4),(3/4),(-1/4)],#[(1/12),(-1/4),(5/12)]]) i i) | none => false)
def sparse4 := mat 4 4 #[#[4,0,1,0],#[0,4,0,1],#[1,0,4,1],#[0,1,1,4]]
#guard (match Structured.SparseLDL.automatic sparse4 with | some f => eqMat f.reconstruct sparse4 | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse4 with
  | some z => decide (∀ i j, Structured.SparseLDL.symbolic sparse4 i j = true → z i j = (mat 4 4 #[#[(56/209),(-1/209),(-15/209),(4/209)],#[(-1/209),(56/209),(4/209),(-15/209)],#[(-15/209),(4/209),(60/209),(-16/209)],#[(4/209),(-15/209),(-16/209),(60/209)]]) i j) | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse4 with
  | some z => decide (∀ i, z i i = (mat 4 4 #[#[(56/209),(-1/209),(-15/209),(4/209)],#[(-1/209),(56/209),(4/209),(-15/209)],#[(-15/209),(4/209),(60/209),(-16/209)],#[(4/209),(-15/209),(-16/209),(60/209)]]) i i) | none => false)
#guard Structured.SparseLDL.symbolic sparse1 1 2
#guard !(Structured.SparseLDL.original sparse1 1 2)
#guard !(Structured.SparseLDL.symbolic sparse0 0 3)
#guard (Structured.SparseLDL.factor sparse0 (fun i j => i == j)).isNone
#guard (Structured.SparseLDL.automatic (mat 2 2 #[#[1,2],#[2,1]])).isNone
#guard (Structured.SparseLDL.automatic (mat 2 2 #[#[2,0],#[1,2]])).isNone
#guard (Structured.SparseLDL.automatic (mat 2 2 #[#[1,1],#[1,1]])).isNone
#guard (match ldl sparse1 with | some f => (GMRF.SparseMarginals.selected f (Structured.SparseLDL.original sparse1)).isNone | none => false)
#guard (match ldl sparse0 with | some f => (GMRF.SparseMarginals.check f (Structured.SparseLDL.symbolic sparse0) mzero).isNone | none => false)
#guard (match GMRF.SparseMarginals.marginalEntries sparse0 with | some z => z 0 3 == 0 | none => false)

-- Gaussian natural-parameter fitting, independent rational posterior fixtures.
def sites0 : List (Approximation.VariationalCanonical.Site 1) := [⟨vec 1 #[1],1,2⟩]
#guard (match Approximation.VariationalCanonical.fit (mat 1 1 #[#[1]]) sites0 with
  | some z => eqVec z.moments.mean (vec 1 #[1]) && eqMat z.moments.covariance (mat 1 1 #[#[(1/2)]]) | none => false)
#guard (match Approximation.VariationalCanonical.fit (mat 1 1 #[#[1]]) sites0 with
  | some z => eqMat z.posteriorPrecision (mat 1 1 #[#[2]]) | none => false)
def sites1 : List (Approximation.VariationalCanonical.Site 1) := [⟨vec 1 #[2],3,1⟩,⟨vec 1 #[1],2,4⟩]
#guard (match Approximation.VariationalCanonical.fit (mat 1 1 #[#[2]]) sites1 with
  | some z => eqVec z.moments.mean (vec 1 #[(28/29)]) && eqMat z.moments.covariance (mat 1 1 #[#[(2/29)]]) | none => false)
#guard (match Approximation.VariationalCanonical.fit (mat 1 1 #[#[2]]) sites1 with
  | some z => eqMat z.posteriorPrecision (mat 1 1 #[#[(29/2)]]) | none => false)
def sites2 : List (Approximation.VariationalCanonical.Site 2) := [⟨vec 2 #[1,0],2,1⟩,⟨vec 2 #[0,1],3,2⟩]
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[2,1],#[1,3]]) sites2 with
  | some z => eqVec z.moments.mean (vec 2 #[(10/11),(20/11)]) && eqMat z.moments.covariance (mat 2 2 #[#[(17/44),(1/44)],#[(1/44),(13/44)]]) | none => false)
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[2,1],#[1,3]]) sites2 with
  | some z => eqMat z.posteriorPrecision (mat 2 2 #[#[(13/5),(-1/5)],#[(-1/5),(17/5)]]) | none => false)
def sites3 : List (Approximation.VariationalCanonical.Site 2) := [⟨vec 2 #[1,1],1,3⟩,⟨vec 2 #[2,-1],2,4⟩]
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[1,0],#[0,1]]) sites3 with
  | some z => eqVec z.moments.mean (vec 2 #[(61/31),(7/31)]) && eqMat z.moments.covariance (mat 2 2 #[#[(4/31),(3/31)],#[(3/31),(10/31)]]) | none => false)
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[1,0],#[0,1]]) sites3 with
  | some z => eqMat z.posteriorPrecision (mat 2 2 #[#[10,-3],#[-3,4]]) | none => false)
def sites4 : List (Approximation.VariationalCanonical.Site 2) := []
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[1,0],#[0,1]]) sites4 with
  | some z => eqVec z.moments.mean (vec 2 #[0,0]) && eqMat z.moments.covariance (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[1,0],#[0,1]]) sites4 with
  | some z => eqMat z.posteriorPrecision (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
def sites5 : List (Approximation.VariationalCanonical.Site 2) := [⟨vec 2 #[1,1],0,99⟩]
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[1,0],#[0,1]]) sites5 with
  | some z => eqVec z.moments.mean (vec 2 #[0,0]) && eqMat z.moments.covariance (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[1,0],#[0,1]]) sites5 with
  | some z => eqMat z.posteriorPrecision (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
#guard (Approximation.VariationalCanonical.fit (scalar 0) sites0).isNone
#guard (Approximation.VariationalCanonical.fit (scalar 1) [⟨vec 1 #[1],-1,2⟩]).isNone
#guard (Approximation.VariationalCanonical.fit (mat 2 2 #[#[1,1],#[1,1]]) sites2).isNone
#guard (Approximation.VariationalCanonical.loss (Approximation.VariationalCanonical.summarize sites2) (vec 2 #[0,0])) == 14
#guard (Approximation.VariationalCanonical.loss (Approximation.VariationalCanonical.summarize sites2) (vec 2 #[1,2])) == 0
#guard (match Approximation.VariationalCanonical.fit (mat 2 2 #[#[2,1],#[1,3]]) sites2,
  Approximation.VariationalCanonical.fit (mat 2 2 #[#[2,1],#[1,3]]) sites2.reverse with
  | some a,some b => eqMat a.moments.covariance b.moments.covariance && eqVec a.moments.mean b.moments.mean | _,_ => false)

-- Rational Lanczos recurrence and breakdown.
#guard (match Solvers.Lanczos.orthogonalize a2 vzero (vec 2 #[1,0]) with
  | some z => z.alpha == 4 && z.beta == 0 && eqVec z.next (vec 2 #[0,1]) | none => false)
#guard (match Solvers.Lanczos.orthogonalize a2 (vec 2 #[1,0]) (vec 2 #[0,1]) with
  | some z => z.alpha == 3 && z.beta == 1 && eqVec z.next vzero | none => false)
#guard (Solvers.Lanczos.orthogonalize a2 b2 b2).isNone
#guard (Solvers.Lanczos.orthogonalize a2 vzero vzero).isNone
#guard (match Solvers.Lanczos.run a2 10 ⟨vzero,vec 2 #[1,0],[]⟩ with
  | some z => z.steps.length == 2 && eqVec z.current vzero | none => false)

-- Trace splitting with rank-deficient sketches and deterministic probes.
#guard (match Structured.TraceSplit.projector (mat 2 2 #[#[1,2],#[0,0]]) with
  | some z => eqMat z (mat 2 2 #[#[1,0],#[0,0]]) | none => false)
#guard (Structured.TraceSplit.estimate a2 (mat 2 1 #[#[1],#[0]]) eye (vec 2 #[1,1])) == some 7
#guard (Structured.TraceSplit.estimate a2 (mat 2 2 #[#[1,2],#[0,0]]) eye (vec 2 #[1,1])) == some 7
#guard (Structured.TraceSplit.estimate a2 eye (mat 1 2 #[#[0,0]]) (vec 1 #[1])) == some 7
#guard (Structured.TraceSplit.estimate a2 (mat 2 1 #[#[0],#[0]]) eye (vec 2 #[1,1])) == some 7
#guard (Structured.TraceSplit.estimate a2 (mat 2 1 #[#[1],#[0]]) (mat 1 2 #[#[1,0]]) (vec 1 #[1])) == some 4
#guard (Structured.TraceSplit.estimate a2 (mat 2 1 #[#[1],#[1]]) eye (vec 2 #[1,1])) == some 7

-- Greedy weighted rank-one covariance factors and trace stopping.
#guard (Structured.PivotedFactor.choose a2) == some 0
#guard (Structured.PivotedFactor.choose (mzero : QMat 2 2)).isNone
#guard (match Structured.PivotedFactor.factor (mat 2 2 #[#[1,1],#[1,1]]) 0 1 with
  | some z => z.factors.length == 1 && eqMat z.residual mzero && eqMat (Structured.PivotedFactor.approximate z) (mat 2 2 #[#[1,1],#[1,1]]) | none => false)
#guard (match Structured.PivotedFactor.factor a2 0 2 with
  | some z => z.factors.length == 2 && eqMat z.residual mzero && eqMat (Structured.PivotedFactor.approximate z) a2 | none => false)
#guard (Structured.PivotedFactor.factor a2 0 1).isNone
#guard (match Structured.PivotedFactor.factor a2 3 1 with
  | some z => z.factors.length == 1 && z.residual 0 0 == 0 && z.residual 1 1 == 11/4 | none => false)
#guard (Structured.PivotedFactor.factor a2 2 1).isNone
#guard (match Structured.PivotedFactor.factor a2 7 0 with | some z => z.factors.isEmpty && eqMat z.residual a2 | none => false)
#guard (Structured.PivotedFactor.factor a2 (-1) 3).isNone
#guard (Structured.PivotedFactor.factor (mzero : QMat 2 2) 0 0).isSome

def duplicateJoint : JointMoments ℚ 1 2 :=
  ⟨⟨vec 1 #[0], scalar 2⟩, ⟨vec 2 #[0,0], mat 2 2 #[#[1,1],#[1,1]]⟩, mat 1 2 #[#[1,1]]⟩

#guard (match Conditioning.Pseudo.condition duplicateJoint (vec 2 #[3,3]) with
  | some z => eqVec z.supportWitness (vec 2 #[3/2,3/2]) | none => false)
#guard (match Conditioning.Pseudo.condition duplicateJoint (vec 2 #[3,3]) with
  | some z => eqMat z.result.gain (mat 1 2 #[#[1/2,1/2]]) | none => false)
#guard (match Conditioning.Pseudo.condition duplicateJoint (vec 2 #[3,3]) with
  | some z => z.result.posterior.mean 0 == 3 && z.result.posterior.covariance 0 0 == 1 | none => false)
#guard (Conditioning.Pseudo.condition duplicateJoint (vec 2 #[3,4])).isNone
#guard (Conditioning.Pseudo.condition {duplicateJoint with cross := mat 1 2 #[#[1,2]]} (vec 2 #[3,3])).isNone
#guard (match Conditioning.Pseudo.condition ({duplicateJoint with observed := ⟨vzero,mzero⟩, cross := mzero} : JointMoments ℚ 1 2) vzero with
  | some z => eqVec z.result.posterior.mean vzero && eqMat z.result.posterior.covariance (scalar 2) | none => false)
#guard (Conditioning.Pseudo.condition {duplicateJoint with observed := ⟨vzero,mzero⟩, cross := mzero} (vec 2 #[0,1])).isNone
#guard (match Conditioning.Pseudo.condition {duplicateJoint with observed := ⟨vzero,eye⟩} (vec 2 #[2,3]) with
  | some z => z.result.posterior.mean 0 == 5 && z.result.posterior.covariance 0 0 == 0 | none => false)

end AxiomGPTests.Campaign0029
