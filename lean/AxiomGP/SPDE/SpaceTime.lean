import AxiomGP.SPDE.Assembly
import AxiomGP.Foundations.Inverse

/-! Space-time precision on a finite product grid with separate local spatial
and temporal stencils. The product indexing is explicit and the proof is a
finite weighted-assembly theorem, not a continuum SPDE result. -/
namespace AxiomGP.SPDE.SpaceTime
open Linear BigOperators
variable {n s t r : Nat}

def spatialRows (a : QMat r n) : QMat (r*t) (n*t) := fun i j =>
  let ii := finProdFinEquiv.symm i
  let jj := finProdFinEquiv.symm j
  if ii.2 = jj.2 then a ii.1 jj.1 else 0

def temporalRows (b : QMat s t) : QMat (n*s) (n*t) := fun i j =>
  let ii := finProdFinEquiv.symm i
  let jj := finProdFinEquiv.symm j
  if ii.1 = jj.1 then b ii.2 jj.2 else 0

def precision (a : QMat r n) (b : QMat s t) (wa : QVec (r*t)) (wb : QVec (n*s)) (ridge : ℚ) : QMat (n*t) (n*t) :=
  madd (madd (weightedAssembly (spatialRows a) wa) (weightedAssembly (temporalRows b) wb)) (mscale ridge eye)

theorem precision_psd (a : QMat r n) (b : QMat s t) (wa : QVec (r*t)) (wb : QVec (n*s)) (ridge : ℚ)
    (ha : ∀ i, 0 ≤ wa i) (hb : ∀ i, 0 ≤ wb i) (hr : 0 ≤ ridge) : IsPSD (precision a b wa wb ridge) :=
  psd_add (psd_add (weightedAssembly_psd _ _ ha) (weightedAssembly_psd _ _ hb))
    (psd_scale _ hr (diag_psd (fun _ => 1) (fun _ => by norm_num)))

/-- Piecewise linear one-dimensional finite element on a positive-length edge.
Mass and stiffness are the analytic local integrals; assembly is separate. -/
def elementMass (h : ℚ) : Option (QMat 2 2) :=
  if 0 < h then some (fun i j => if i=j then h/3 else h/6) else none

def elementStiffness (h : ℚ) : Option (QMat 2 2) :=
  if 0 < h then some (fun i j => if i=j then 1/h else -1/h) else none

theorem elementStiffness_psd (h : ℚ) (a : QMat 2 2) (ha : elementStiffness h = some a) : IsPSD a := by
  unfold elementStiffness at ha
  split at ha
  next hp =>
    injection ha with he; subst a
    have heq : (fun (i j : Fin 2) => if i=j then 1/h else -1/h) =
        mscale (1/h) (outer (fun (i : Fin 2) => if i=0 then (1:ℚ) else -1) (fun i => if i=0 then 1 else -1)) := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mscale,outer] <;> ring
    rw [heq]
    exact psd_scale _ (div_nonneg (by norm_num) hp.le) (by
      have hg := gram_psd (fun (i : Fin 2) (_ : Fin 1) => if i=0 then (1:ℚ) else -1)
      have hf : mm (fun (i : Fin 2) (_ : Fin 1) => if i=0 then (1:ℚ) else -1) (transpose (fun (i : Fin 2) (_ : Fin 1) => if i=0 then (1:ℚ) else -1)) = outer (fun (i : Fin 2) => if i=0 then (1:ℚ) else -1) (fun i => if i=0 then 1 else -1) := by
        funext i j; simp [mm,transpose,outer,Fin.sum_univ_one]
      rwa [hf] at hg)
  next _ => contradiction
end AxiomGP.SPDE.SpaceTime
