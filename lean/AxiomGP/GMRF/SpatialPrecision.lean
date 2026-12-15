import AxiomGP.SPDE.Assembly
import AxiomGP.Foundations.Inverse
import AxiomGP.Foundations.WeightedFactors

/-! Round 010: weighted graph precisions, finite SAR, and proper spatial
regularization. Intrinsic constraints and continuous spatial laws are separate. -/
namespace AxiomGP.GMRF.Spatial
open Linear
variable {n e : Nat}

def properGraph (edges : Vec (SPDE.Edge n) e) (weights : QVec e) (ridge : QVec n) : QMat n n :=
  madd (SPDE.graphLaplacian edges weights) (diag ridge)

theorem properGraph_psd (edges : Vec (SPDE.Edge n) e) (weights : QVec e) (ridge : QVec n)
    (hw : ∀ i, 0 ≤ weights i) (hr : ∀ i, 0 ≤ ridge i) : IsPSD (properGraph edges weights ridge) :=
  psd_add (SPDE.graphLaplacian_psd _ _ hw) (diag_psd _ hr)

theorem properGraph_constant (edges : Vec (SPDE.Edge n) e) (weights : QVec e) (ridge : QVec n) (c : ℚ) :
    mv (properGraph edges weights ridge) (fun _ => c) = fun i => ridge i * c := by
  funext i
  have h := congrFun (SPDE.graphLaplacian_constant edges weights c) i
  simp only [properGraph, mv, dot, madd, add_mul, Finset.sum_add_distrib]
  change mv (SPDE.graphLaplacian edges weights) (fun _ => c) i + mv (diag ridge) (fun _ => c) i = _
  rw [h, mv_diag]; simp [vzero]

/-- SAR precision Bᵀ D B, B = I - rho W. Positive diagonal D and invertible
B are needed for a proper law; the PSD claim does not assume invertibility. -/
def sarOperator (w : QMat n n) (rho : ℚ) : QMat n n := msub eye (mscale rho w)

def sarPrecision (w : QMat n n) (rho : ℚ) (weights : QVec n) : QMat n n :=
  SPDE.weightedAssembly (sarOperator w rho) weights

theorem sar_psd (w : QMat n n) (rho : ℚ) (weights : QVec n) (h : ∀ i, 0 ≤ weights i) :
    IsPSD (sarPrecision w rho weights) := SPDE.weightedAssembly_psd _ _ h

/-- Mass-weighted squared discrete operator; useful for alpha=2 SPDE models
with diagonal lumped mass. This is a finite model, not a PDE convergence proof. -/
def massPrecision (op : QMat e n) (inverseMass : QVec e) : QMat n n :=
  SPDE.weightedAssembly op inverseMass

theorem massPrecision_psd (op : QMat e n) (inverseMass : QVec e) (h : ∀ i, 0 ≤ inverseMass i) :
    IsPSD (massPrecision op inverseMass) := SPDE.weightedAssembly_psd _ _ h

/-- Selected inverse columns, without allocating an entire inverse output. -/
def selectedColumns {m : Nat} (q : QMat n n) (indices : Vec (Fin n) m) : Option (QMat n m) :=
  solve q (transpose (select indices))

theorem selectedColumns_residual {m : Nat} (q : QMat n n) (indices : Vec (Fin n) m) (x : QMat n m)
    (h : selectedColumns q indices = some x) : mm q x = transpose (select indices) :=
  solve_residual _ _ _ h

def selectedCovariance {m : Nat} (q : QMat n n) (indices : Vec (Fin n) m) : Option (QMat m m) := do
  let cols ← selectedColumns q indices
  pure (mm (select indices) cols)

end AxiomGP.GMRF.Spatial
