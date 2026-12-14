import AxiomGP.Foundations.Moments

/-! Optimal linear prediction uses only second moments, not Gaussianity. -/
namespace AxiomGP.Geostatistics
open Linear BigOperators
variable {n p : Nat}

def predictionError {R : Type} [CommRing R] (s : Mat R n n) (c : Vec R n) (v : R) (w : Vec R n) : R :=
  v - 2 * dot w c + quadratic s w

/-- Difference-of-errors identity at a solution of the normal equations. -/
theorem error_difference {R : Type} [CommRing R] (s : Mat R n n) (c : Vec R n) (v : R)
    (w0 delta : Vec R n) (hs : IsSymmetric s) (hn : mv s w0 = c) :
    predictionError s c v (vadd w0 delta) - predictionError s c v w0 = quadratic s delta := by
  unfold predictionError
  rw [dot_add_left, quadratic_add hs, dot_mv_symmetric hs w0 delta, hn]
  ring

theorem blup_optimal {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Mat R n n) (c : Vec R n) (v : R) (w0 w : Vec R n) (hs : IsPSD s) (hn : mv s w0 = c) :
    predictionError s c v w0 ≤ predictionError s c v w := by
  let delta := vsub w w0
  have hw : vadd w0 delta = w := by
    funext i
    simp only [vadd, vsub, delta]
    ring
  have he := error_difference s c v w0 delta hs.1 hn
  rw [hw] at he
  have hnon := hs.2 delta
  rw [← he] at hnon
  exact sub_nonneg.mp hnon

def simpleWeights (s : Mat ℚ n n) (c : Vec ℚ n) : Option (Vec ℚ n) := solveVec s c

theorem simple_normal (s : Mat ℚ n n) (c w : Vec ℚ n) (h : simpleWeights s c = some w) : mv s w = c :=
  solveVec_residual s c w h

/-- The drift matrix has one row per observation and one column per coefficient.
The implementation uses a GLS Schur complement and explicitly checks the drift constraint. -/
def checkDrift (f : Mat ℚ n p) (fstar : Vec ℚ p) (w : Vec ℚ n) : Option (Vec ℚ n) :=
  if ∀ i, mv (transpose f) w i = fstar i then some w else none

theorem checkDrift_sound (f : Mat ℚ n p) (fstar : Vec ℚ p) (w z : Vec ℚ n)
    (h : checkDrift f fstar w = some z) : mv (transpose f) z = fstar := by
  unfold checkDrift at h
  split at h
  next hc =>
    injection h with hz
    subst z
    funext i
    exact hc i
  next _ => contradiction

def universalWeights (s : Mat ℚ n n) (c : Vec ℚ n) (f : Mat ℚ n p) (fstar : Vec ℚ p) :
    Option (Vec ℚ n) := do
  let base ← solveVec s c
  let u ← solve s f
  let correction ← solveVec (mm (transpose f) u) (vsub fstar (mv (transpose f) base))
  checkDrift f fstar (vadd base (mv u correction))

theorem universal_drift (s : Mat ℚ n n) (c : Vec ℚ n) (f : Mat ℚ n p) (fstar : Vec ℚ p)
    (w : Vec ℚ n) (h : universalWeights s c f fstar = some w) : mv (transpose f) w = fstar := by
  unfold universalWeights at h
  cases hb : solveVec s c with
  | none => simp [hb] at h
  | some base =>
    simp [hb] at h
    cases hu : solve s f with
    | none => simp [hu] at h
    | some u =>
      simp [hu] at h
      cases hc : solveVec (mm (transpose f) u) (vsub fstar (mv (transpose f) base)) with
      | none => simp [hc] at h
      | some corr =>
        simp [hc] at h
        exact checkDrift_sound f fstar (vadd base (mv u corr)) w h

def ordinaryWeights (s : Mat ℚ n n) (c : Vec ℚ n) : Option (Vec ℚ n) :=
  universalWeights s c (fun _ (_ : Fin 1) => 1) (fun _ => 1)

theorem ordinary_weights_sum (s : Mat ℚ n n) (c w : Vec ℚ n)
    (h : ordinaryWeights s c = some w) : (∑ i, w i) = 1 := by
  have he := universal_drift s c (fun _ (_ : Fin 1) => 1) (fun _ => 1) w h
  have h0 := congrFun he 0
  simpa [mv, dot, transpose] using h0

def predict (weights observations : Vec ℚ n) : ℚ := dot weights observations

end AxiomGP.Geostatistics
