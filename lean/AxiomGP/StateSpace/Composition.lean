import AxiomGP.StateSpace.Linear
import AxiomGP.Foundations.Algebra

/-! Affine Gaussian moment transition semigroup, suitable for an associative scan
of *prediction* steps. This is not a parallel measurement-update algorithm. -/
namespace AxiomGP.StateSpace
open Linear
variable {R : Type} {n : Nat}

/-- `compose a b` applies a first, then b. -/
def compose [CommRing R] (a b : Transition R n) : Transition R n :=
  ⟨mm b.matrix a.matrix, vadd (mv b.matrix a.offset) b.offset,
    madd (mm (mm b.matrix a.noise) (transpose b.matrix)) b.noise⟩

theorem compose_noise_psd [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : Transition R n) (ha : IsPSD a.noise) (hb : IsPSD b.noise) : IsPSD (compose a b).noise :=
  psd_add (congruence_psd ha b.matrix) hb

theorem compose_assoc [CommRing R] (a b c : Transition R n) :
    compose (compose a b) c = compose a (compose b c) := by
  have hm : (compose (compose a b) c).matrix = (compose a (compose b c)).matrix := by
    simp only [compose, mm_assoc]
  have hb : (compose (compose a b) c).offset = (compose a (compose b c)).offset := by
    simp only [compose, mv_add, mv_mm]
    funext i
    simp only [vadd]
    ring
  have hq : (compose (compose a b) c).noise = (compose a (compose b c)).noise := by
    simp only [compose, mm_add_right, mm_add_left, transpose_mm, mm_assoc]
    funext i j
    simp only [madd]
    ring
  cases h1 : compose (compose a b) c
  cases h2 : compose a (compose b c)
  simp_all

theorem predict_compose [CommRing R] (a b : Transition R n) (x : Moments R n) :
    predict (compose a b) x = predict b (predict a x) := by
  have hm : (predict (compose a b) x).mean = (predict b (predict a x)).mean := by
    simp only [predict, Moments.transform, compose, mv_mm, mv_add]
    funext i
    simp only [vadd]
    ring
  have hp : (predict (compose a b) x).covariance = (predict b (predict a x)).covariance := by
    simp only [predict, Moments.transform, compose, transpose_mm, mm_add_right, mm_add_left, mm_assoc]
    funext i j
    simp only [madd]
    ring
  cases h1 : predict (compose a b) x
  cases h2 : predict b (predict a x)
  simp_all

end AxiomGP.StateSpace
