import AxiomGP.Interop.Operators
import AxiomGP.ProbabilisticNumerics.Quadrature
import AxiomGP.SPDE.Assembly

/-! Geometry-neutral, dimension-indexed exchange data. AxiomGeo can provide
mesh connectivity, locations and local functionals; AxiomGP consumes their
mathematical semantics. No triangulation, CRS or mesh quality claims. -/
namespace AxiomGP.Interop
open Linear BigOperators

structure SpatialDomain (vertices dimension : Nat) where
  coordinates : Vec (Vec ℚ dimension) vertices
  coordinateFrame : String
  lengthUnit : String

structure MeshView (vertices dimension cells arity : Nat) where
  domain : SpatialDomain vertices dimension
  connectivity : Vec (Vec (Fin vertices) arity) cells

/-- Connectivity is in range by construction, but does not establish a valid mesh.
Repeated vertex indices can be rejected without a geometry engine. -/
def distinctCells {n d c a : Nat} (mesh : MeshView n d c a) : Bool :=
  decide (∀ i j k, j ≠ k → mesh.connectivity i j ≠ mesh.connectivity i k)

theorem distinctCells_sound {n d c a : Nat} (mesh : MeshView n d c a)
    (h : distinctCells mesh = true) : ∀ i j k, j ≠ k → mesh.connectivity i j ≠ mesh.connectivity i k :=
  of_decide_eq_true h

def squaredDistance {d : Nat} (x y : QVec d) : ℚ := dot (vsub x y) (vsub x y)

theorem squaredDistance_nonneg {d : Nat} (x y : QVec d) : 0 ≤ squaredDistance x y := by
  unfold squaredDistance dot
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem squaredDistance_symmetric {d : Nat} (x y : QVec d) : squaredDistance x y = squaredDistance y x := by
  unfold squaredDistance dot vsub
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Squared Euclidean distance is not claimed to be a metric (it need not satisfy
triangle inequality). Coordinate units and frames must agree before use. -/
def compatibleFrames {n m d : Nat} (x : SpatialDomain n d) (y : SpatialDomain m d) : Bool :=
  x.coordinateFrame == y.coordinateFrame && x.lengthUnit == y.lengthUnit

theorem compatibleFrames_sound {n m d : Nat} (x : SpatialDomain n d) (y : SpatialDomain m d)
    (h : compatibleFrames x y = true) : x.coordinateFrame = y.coordinateFrame ∧ x.lengthUnit = y.lengthUnit := by
  simpa [compatibleFrames] using h

/-- Nonnegative normalized finite block weights. A signed linear functional
(e.g. a derivative or contrast) uses ExactOperator instead. -/
def AverageRows {n m : Nat} (a : QMat m n) : Prop :=
  (∀ i j, 0 ≤ a i j) ∧ (∀ i, ∑ j, a i j = 1)

instance {n m : Nat} (a : QMat m n) : Decidable (AverageRows a) := by
  unfold AverageRows
  infer_instance

def checkAverageRows {n m : Nat} (a : QMat m n) : Option (QMat m n) :=
  if AverageRows a then some a else none

theorem checkAverageRows_sound {n m : Nat} (a z : QMat m n) (h : checkAverageRows a = some z) :
    z = a ∧ AverageRows z := by
  unfold checkAverageRows at h
  split at h
  next hv => injection h with hz; subst z; exact ⟨rfl,hv⟩
  next _ => contradiction

theorem average_preserves_constant {n m : Nat} (a : QMat m n) (ha : AverageRows a) (c : ℚ) :
    mv a (fun _ => c) = fun _ => c := by
  funext i
  simp only [mv, dot, ← Finset.sum_mul, ha.2 i, one_mul]

theorem average_preserves_bounds {n m : Nat} (a : QMat m n) (ha : AverageRows a)
    (x : QVec n) (lo hi : ℚ) (hx : ∀ i, lo ≤ x i ∧ x i ≤ hi) :
    ∀ i, lo ≤ mv a x i ∧ mv a x i ≤ hi := by
  intro i
  have hlo : (∑ j, a i j * lo) = lo := by rw [← Finset.sum_mul, ha.2 i, one_mul]
  have hhi : (∑ j, a i j * hi) = hi := by rw [← Finset.sum_mul, ha.2 i, one_mul]
  constructor
  · rw [← hlo]; exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hx j).1 (ha.1 i j))
  · rw [← hhi]; exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hx j).2 (ha.1 i j))

theorem average_compose {n m k : Nat} (a : QMat m n) (b : QMat k m)
    (ha : AverageRows a) (hb : AverageRows b) : AverageRows (mm b a) := by
  refine ⟨?_, ?_⟩
  · intro i j
    exact Finset.sum_nonneg (fun t _ => mul_nonneg (hb.1 i t) (ha.1 t j))
  · intro i
    simp only [mm]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ha.2, mul_one, hb.2]

/-- Finite change of support with known quadrature/aggregation weights. Their
continuous-space integration error is not certified by this reference. -/
def aggregateMoments {n m : Nat} (x : Moments ℚ n) (weights : QMat m n) : Option (Moments ℚ m) := do
  let w ← checkAverageRows weights
  pure (ProbabilisticNumerics.blockMoments x w)

theorem aggregateMoments_psd {n m : Nat} (x : Moments ℚ n) (w : QMat m n) (z : Moments ℚ m)
    (hp : IsPSD x.covariance) (h : aggregateMoments x w = some z) : IsPSD z.covariance := by
  unfold aggregateMoments at h
  cases hw : checkAverageRows w with
  | none => simp [hw] at h
  | some a => simp [hw] at h; subst z; exact ProbabilisticNumerics.block_psd x a hp

/-- Check barycentric reconstruction supplied by a geometry provider, rather
than embedding a triangulation or point-location algorithm in AxiomGP. -/
def checkBarycentric {n d : Nat} (vertices : Vec (QVec d) n) (point : QVec d) (w : QVec n) : Option (QVec n) :=
  if (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ j, ∑ i, w i * vertices i j = point j) then some w else none

theorem checkBarycentric_sound {n d : Nat} (vertices : Vec (QVec d) n) (point : QVec d) (w z : QVec n)
    (h : checkBarycentric vertices point w = some z) :
    (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1) ∧ (∀ j, ∑ i, z i * vertices i j = point j) := by
  unfold checkBarycentric at h
  split at h
  next hv => injection h with hz; subst z; exact hv
  next _ => contradiction

end AxiomGP.Interop
