import AxiomGP.StateSpace.MaternBounds

/-! Certified rational enclosure fixtures, separate from the other reference tests. -/
namespace AxiomGPTests.Campaign0025Matern
open AxiomGP AxiomGP.Linear AxiomGP.StateSpace.Stationary.Bounds

#guard (match evaluate32 16 2 0 with
  | some z => (z.matrix 0 0).lower == 1 && (z.matrix 0 0).upper == 1 &&
    (z.matrix 0 1).lower == 0 && (z.noise 0 0).lower == 0 && (z.noise 1 1).upper == 0 | none => false)
#guard (match evaluate52 16 3 0 with
  | some z => (z.matrix 1 1).lower == 1 && (z.matrix 2 0).upper == 0 &&
    (z.noise 0 0).lower == 0 && (z.noise 0 2).upper == 0 | none => false)
#guard (match evaluate32 16 1 1 with
  | some z => (z.matrix 1 0).lower < 0 && (z.matrix 1 0).lower ≤ (z.matrix 1 0).upper &&
    (z.matrix 0 0).lower < (z.matrix 0 0).upper && (z.noise 0 0).lower ≤ (z.noise 0 0).upper | none => false)
#guard (evaluate32 0 1 0).isNone
#guard (evaluate52 16 (-1) 1).isNone
#guard (evaluate52 16 1 (-1)).isNone
#guard (evaluate32 1 1 1).isNone
#guard (affine 1 (-2) ⟨1,3⟩).lower == -5
#guard (affine 1 (-2) ⟨1,3⟩).upper == -1
#guard (affine 1 2 ⟨1,3⟩).lower == 3
#guard (affine 1 2 ⟨1,3⟩).upper == 7

#guard (match evaluateOU 16 2 0 with
  | some z => (z.matrix 0 0).lower == 1 && (z.noise 0 0).upper == 0 | none => false)
#guard (evaluateOU 16 (-1) 0).isNone

end AxiomGPTests.Campaign0025Matern
