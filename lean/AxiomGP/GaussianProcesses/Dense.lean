import AxiomGP.Foundations.Moments
import AxiomGP.Kernels.Core

namespace AxiomGP.GaussianProcesses
open Linear Kernels

structure Model (X R : Type) where
  mean : X → R
  kernel : Kernel X R

def joint {X R : Type} [Add R] {n m : Nat} (model : Model X R)
    (train : Vec X m) (target : Vec X n) (noise : Mat R m m) : JointMoments R n m :=
  ⟨⟨fun i => model.mean (target i), gram model.kernel target⟩,
   ⟨fun i => model.mean (train i), madd (gram model.kernel train) noise⟩,
   crossGram model.kernel target train⟩

def predict {X : Type} {n m : Nat} (model : Model X ℚ) (train : Vec X m)
    (target : Vec X n) (noise : Mat ℚ m m) (y : Vec ℚ m) : Option (ConditioningResult n m) :=
  Conditioning.conditionJoint (joint model train target noise) y

theorem joint_cross {X R : Type} [Add R] {n m : Nat} (model : Model X R)
    (train : Vec X m) (target : Vec X n) (noise : Mat R m m) :
    (joint model train target noise).cross = crossGram model.kernel target train := rfl

theorem observation_psd {X R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n m : Nat} (model : Model X R) (train : Vec X m) (target : Vec X n) (noise : Mat R m m)
    (hk : Valid model.kernel) (hr : IsPSD noise) :
    IsPSD (joint model train target noise).observed.covariance := psd_add (hk m train) hr

end AxiomGP.GaussianProcesses
