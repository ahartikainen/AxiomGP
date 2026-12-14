import AxiomGP.Foundations.Linear
import Mathlib.Tactic.FieldSimp

/-! Measurement-inclusive scalar Gaussian segment elimination. A segment stores
an unnormalized negative twice log density (quadratic energy). Gaussian integration
adds an endpoint-independent log normalizer not tracked here. The exact associative
energy proof permits tree reduction/prefix scan for scalar state-space inference;
multivariate blocks and marginal likelihood normalizers are separate obligations. -/
namespace AxiomGP.StateSpace.ScalarScan

structure Segment where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  k : ℚ
  deriving Repr

def energy (s : Segment) (x y : ℚ) : ℚ := s.a*x^2 + 2*s.b*x*y + s.c*y^2 - 2*s.d*x - 2*s.e*y + s.k

def pivot (s t : Segment) : ℚ := s.c + t.a

def middle (s t : Segment) (x z : ℚ) : ℚ := (s.e+t.d-s.b*x-t.b*z) / pivot s t

def combine (s t : Segment) : Segment :=
  let p := pivot s t
  let f := s.e+t.d
  ⟨s.a-s.b^2/p, -s.b*t.b/p, t.c-t.b^2/p,
   s.d-f*s.b/p,t.e-f*t.b/p,s.k+t.k-f^2/p⟩

def checkedCombine (s t : Segment) : Option Segment := if 0 < pivot s t then some (combine s t) else none

theorem eliminate_identity (s t : Segment) (x y z : ℚ) (hp : pivot s t ≠ 0) :
    energy s x y + energy t y z = energy (combine s t) x z + pivot s t * (y-middle s t x z)^2 := by
  unfold energy combine middle
  dsimp only
  field_simp
  unfold pivot
  ring

theorem eliminate_minimum (s t : Segment) (x y z : ℚ) (hp : 0 < pivot s t) :
    energy (combine s t) x z ≤ energy s x y + energy t y z := by
  rw [eliminate_identity s t x y z hp.ne']
  exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))

theorem eliminate_attains (s t : Segment) (x z : ℚ) (hp : 0 < pivot s t) :
    energy s x (middle s t x z) + energy t (middle s t x z) z = energy (combine s t) x z := by
  rw [eliminate_identity s t x _ z hp.ne']
  simp

theorem checkedCombine_sound (s t u : Segment) (h : checkedCombine s t = some u) :
    0 < pivot s t ∧ u = combine s t := by
  unfold checkedCombine at h
  split at h
  next hp => injection h with he; exact ⟨hp,he.symm⟩
  next _ => contradiction

/-- The two reduction orders yield the same endpoint energy, provided all
four eliminated pivots are positive. This proves semantic associativity, not
bitwise equality of floating-point execution. -/
theorem combine_assoc_energy (s t u : Segment) (x w : ℚ)
    (hst : 0 < pivot s t) (htu : 0 < pivot t u)
    (hl : 0 < pivot (combine s t) u) (hr : 0 < pivot s (combine t u)) :
    energy (combine (combine s t) u) x w = energy (combine s (combine t u)) x w := by
  let y := middle s (combine t u) x w
  let z := middle t u y w
  have h1 := eliminate_minimum s t x y z hst
  have h2 := eliminate_minimum (combine s t) u x z w hl
  have h3 := eliminate_attains t u y w htu
  have h4 := eliminate_attains s (combine t u) x w hr
  let z' := middle (combine s t) u x w
  let y' := middle s t x z'
  have h5 := eliminate_minimum t u y' z' w htu
  have h6 := eliminate_minimum s (combine t u) x y' w hr
  have h7 := eliminate_attains s t x z' hst
  have h8 := eliminate_attains (combine s t) u x w hl
  apply le_antisymm
  · change energy s x y + energy (combine t u) y w = _ at h4
    change energy t y z + energy u z w = _ at h3
    linarith
  · change energy s x y' + energy t y' z' = _ at h7
    change energy (combine s t) x z' + energy u z' w = _ at h8
    linarith

/-- Segment for a transition with one scalar observation of the next state.
Process and measurement noise must be strictly positive. -/
def observedEdge (f offset q h bias r y : ℚ) : Segment :=
  ⟨f^2/q,-f/q,1/q+h^2/r,-f*offset/q,offset/q+h*(y-bias)/r,
   offset^2/q+(y-bias)^2/r⟩

theorem observedEdge_energy (f offset q h bias r y x z : ℚ) (hq : q ≠ 0) (hr : r ≠ 0) :
    energy (observedEdge f offset q h bias r y) x z = (z-f*x-offset)^2/q + (y-h*z-bias)^2/r := by
  unfold observedEdge energy
  dsimp only
  field_simp
  ring

/-- Attach a scalar Gaussian prior and eliminate the first endpoint. Return
(mean, variance) of the terminal state if both pivots are strictly positive. -/
def terminal (s : Segment) (mean variance : ℚ) : Option (ℚ × ℚ) :=
  if variance ≤ 0 then none else
  let p := 1/variance+s.a
  if p ≤ 0 then none else
  let q := s.c-s.b^2/p
  let d := s.e-s.b*(s.d+mean/variance)/p
  if q ≤ 0 then none else some (d/q,1/q)

end AxiomGP.StateSpace.ScalarScan
