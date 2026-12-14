import AxiomGP.Foundations.Linear

/-! A covariance kernel is specified by its finite Gram matrices. This interface also
supports non-Gaussian second-order models; no probability law is assumed. -/
namespace AxiomGP.Kernels
open Linear
abbrev Kernel (X R : Type) := X → X → R

def gram {X R : Type} {n : Nat} (k : Kernel X R) (xs : Vec X n) : Mat R n n :=
  fun i j => k (xs i) (xs j)

def crossGram {X R : Type} {n m : Nat} (k : Kernel X R) (xs : Vec X n) (ys : Vec X m) : Mat R n m :=
  fun i j => k (xs i) (ys j)

def Valid {X R : Type} [CommRing R] [LE R] (k : Kernel X R) : Prop :=
  ∀ (n : Nat) (xs : Vec X n), IsPSD (gram k xs)

def feature {X R : Type} [CommSemiring R] {p : Nat} (phi : X → Vec R p) : Kernel X R :=
  fun x y => dot (phi x) (phi y)

theorem feature_valid {X R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : Nat} (phi : X → Vec R p) : Valid (feature phi) := by
  intro n xs
  exact gram_psd (fun (i : Fin n) (j : Fin p) => phi (xs i) j)

def sum {X R : Type} [Add R] (k l : Kernel X R) : Kernel X R := fun x y => k x y + l x y

theorem sum_valid {X R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {k l : Kernel X R} (hk : Valid k) (hl : Valid l) : Valid (sum k l) := by
  intro n xs
  exact psd_add (hk n xs) (hl n xs)

def linear {R : Type} [CommSemiring R] {p : Nat} : Kernel (Vec R p) R := feature id

def constant {X R : Type} (c : R) : Kernel X R := fun _ _ => c

def brownian : Kernel ℚ ℚ := fun t s => min t s

/-- Half the increment variance, not restricted to stationary covariance. -/
def semivariogram {X R : Type} [Field R] (k : Kernel X R) (x y : X) : R :=
  (k x x + k y y - k x y - k y x) / 2

theorem semivariogram_symm {X R : Type} [Field R] (k : Kernel X R) (x y : X) :
    semivariogram k x y = semivariogram k y x := by
  unfold semivariogram
  ring

theorem semivariogram_stationary {X : Type} (k : Kernel X ℝ) (x y : X)
    (hv : k x x = k y y) (hs : k x y = k y x) : semivariogram k x y = k x x - k x y := by
  unfold semivariogram
  rw [← hv, ← hs]
  ring

end AxiomGP.Kernels
