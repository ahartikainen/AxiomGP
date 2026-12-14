import AxiomGP.Foundations.Moments

namespace AxiomGP.StateSpace
open Linear
structure Transition (R : Type) (n : Nat) where
  matrix : Mat R n n
  offset : Vec R n
  noise : Mat R n n

def predict {R : Type} [CommRing R] {n : Nat} (t : Transition R n) (x : Moments R n) : Moments R n :=
  Moments.transform x t.matrix t.offset t.noise

theorem predict_psd {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : Nat} (t : Transition R n) (x : Moments R n)
    (hp : IsPSD x.covariance) (hq : IsPSD t.noise) : IsPSD (predict t x).covariance :=
  Moments.transform_psd x t.matrix t.offset t.noise hp hq

structure Input (n m : Nat) where
  transition : Transition ℚ n
  observation : LinearObservation ℚ n m
  measurement : Option (Vec ℚ m)

structure Filtered (n : Nat) where
  predicted : Moments ℚ n
  filtered : Moments ℚ n

def filterOne {n m : Nat} (x : Moments ℚ n) (s : Input n m) : Option (Filtered n) := do
  let p := predict s.transition x
  match s.measurement with
  | none => pure ⟨p, p⟩
  | some y =>
    let z ← Conditioning.condition p s.observation y
    pure ⟨p, z.posterior⟩

theorem filter_missing {n m : Nat} (x : Moments ℚ n) (t : Transition ℚ n)
    (o : LinearObservation ℚ n m) : filterOne x ⟨t, o, none⟩ = some ⟨predict t x, predict t x⟩ := rfl

/-- A batch is an ordered sequence of the same streaming update; missingness is explicit. -/
def filter {n m : Nat} (x : Moments ℚ n) (steps : List (Input n m)) : Option (List (Filtered n)) :=
  match steps with
  | [] => some []
  | s :: ss => do
    let z ← filterOne x s
    let tail ← filter z.filtered ss
    pure (z :: tail)

def smootherGain {n : Nat} (x predicted : Moments ℚ n) (t : Transition ℚ n) : Option (Mat ℚ n n) :=
  Conditioning.gain predicted.covariance (mm x.covariance (transpose t.matrix))

def smoothWithGain {n : Nat} (x predicted next : Moments ℚ n) (g : Mat ℚ n n) : Moments ℚ n :=
  ⟨vadd x.mean (mv g (vsub next.mean predicted.mean)),
   madd x.covariance (mm (mm g (msub next.covariance predicted.covariance)) (transpose g))⟩

def rtsOne {n : Nat} (x predicted next : Moments ℚ n) (t : Transition ℚ n) : Option (Moments ℚ n) := do
  let g ← smootherGain x predicted t
  pure (smoothWithGain x predicted next g)

theorem rts_gain_residual {n : Nat} (x predicted : Moments ℚ n) (t : Transition ℚ n) (g : Mat ℚ n n)
    (h : smootherGain x predicted t = some g) :
    mm g predicted.covariance = mm x.covariance (transpose t.matrix) :=
  Conditioning.gain_residual _ _ _ h

theorem smooth_no_correction {n : Nat} (x predicted : Moments ℚ n) (g : Mat ℚ n n) :
    smoothWithGain x predicted predicted g = x := by
  cases x
  simp [smoothWithGain, vsub_self, msub_self, mv_zero, Linear.vadd_zero, mm_zero_right, mm_zero_left, madd_zero]

/-- Backward smoother over explicitly supplied prediction edges (no implicit time indexing). -/
structure SmoothingEdge (n : Nat) where
  filtered : Moments ℚ n
  predictedNext : Moments ℚ n
  transition : Transition ℚ n

def smooth {n : Nat} (last : Moments ℚ n) (edges : List (SmoothingEdge n)) : Option (List (Moments ℚ n)) :=
  match edges with
  | [] => some [last]
  | e :: es => do
    let later ← smooth last es
    let next ← later.head?
    let x ← rtsOne e.filtered e.predictedNext next e.transition
    pure (x :: later)

end AxiomGP.StateSpace
