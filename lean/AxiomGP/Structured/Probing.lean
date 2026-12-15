import AxiomGP.Foundations.Algebra
import AxiomGP.Foundations.Solve

/-! Round 009: exact trace probing and selected inverse columns. A set of
weighted probes with identity second moment yields the exact trace. Random
probe sampling, concentration and variance reduction are separate obligations. -/
namespace AxiomGP.Structured.Probing
open Linear BigOperators
variable {n r : Nat}

def probeMoment (v : QMat r n) (w : QVec r) : QMat n n :=
  fun i j => ∑ k, w k * v k i * v k j

def estimate (a : QMat n n) (v : QMat r n) (w : QVec r) : ℚ :=
  ∑ k, w k * quadratic a (v k)

theorem estimate_contract (a : QMat n n) (v : QMat r n) (w : QVec r) :
    estimate a v w = ∑ i, ∑ j, a i j * probeMoment v w i j := by
  unfold estimate quadratic dot mv probeMoment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem estimate_exact (a : QMat n n) (v : QMat r n) (w : QVec r)
    (h : probeMoment v w = eye) : estimate a v w = ∑ i, a i i := by
  rw [estimate_contract, h]
  simp [eye, diag, mul_ite]

end AxiomGP.Structured.Probing
