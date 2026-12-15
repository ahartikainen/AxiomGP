import AxiomGP.Geostatistics.JointKriging

namespace AxiomGPTests.Campaign0030Joint
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

def joint0 : JointMoments ℚ 3 2 := ⟨⟨vzero,(mat 3 3 #[#[4,1,2],#[1,3,(3/2)],#[2,(3/2),(11/4)]])⟩,⟨vzero,(mat 2 2 #[#[3,1],#[1,2]])⟩,(mat 3 2 #[#[3,1],#[1,2],#[2,(3/2)]])⟩
def jointfit0 := Geostatistics.JointKriging.fit joint0.observed.covariance joint0.cross (mat 2 1 #[#[1],#[1]]) (mat 3 1 #[#[1],#[1],#[1]])
#guard (match jointfit0 with | some z => eqMat (Geostatistics.JointKriging.errorCov joint0 z.weights) (mat 3 3 #[#[1,0,0],#[0,1,0],#[0,0,1]]) | none => false)
#guard (match jointfit0 with | some z => eqMat (mm z.weights (mat 2 1 #[#[1],#[1]])) (mat 3 1 #[#[1],#[1],#[1]]) | none => false)
#guard (match jointfit0 with | some z => eqMat z.weights (mat 3 2 #[#[1,0],#[0,1],#[(1/2),(1/2)]]) | none => false)
def joint1 : JointMoments ℚ 2 3 := ⟨⟨vzero,(mat 2 2 #[#[33,19],#[19,18]])⟩,⟨vzero,(mat 3 3 #[#[4,2,1],#[2,5,3],#[1,3,6]])⟩,(mat 2 3 #[#[8,12,7],#[3,8,9]])⟩
def jointfit1 := Geostatistics.JointKriging.fit joint1.observed.covariance joint1.cross (mat 3 2 #[#[1,0],#[1,1],#[1,2]]) (mat 2 2 #[#[1,(1/2)],#[1,(3/2)]])
#guard (match jointfit1 with | some z => eqMat (Geostatistics.JointKriging.errorCov joint1 z.weights) (mat 2 2 #[#[(73/6),(67/12)],#[(67/12),(59/12)]]) | none => false)
#guard (match jointfit1 with | some z => eqMat (mm z.weights (mat 3 2 #[#[1,0],#[1,1],#[1,2]])) (mat 2 2 #[#[1,(1/2)],#[1,(3/2)]]) | none => false)
#guard (match jointfit1 with | some z => eqMat z.weights (mat 2 3 #[#[(-1/12),(5/3),(-7/12)],#[(-1/6),(5/6),(1/3)]]) | none => false)
def joint2 : JointMoments ℚ 2 2 := ⟨⟨vzero,(mat 2 2 #[#[2,1],#[1,2]])⟩,⟨vzero,(mat 2 2 #[#[1,1],#[1,1]])⟩,(mat 2 2 #[#[1,1],#[1,1]])⟩
def jointfit2 := Geostatistics.JointKriging.fit joint2.observed.covariance joint2.cross (mat 2 1 #[#[1],#[1]]) (mat 2 1 #[#[1],#[1]])
#guard (match jointfit2 with | some z => eqMat (Geostatistics.JointKriging.errorCov joint2 z.weights) (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
#guard (match jointfit2 with | some z => eqMat (mm z.weights (mat 2 1 #[#[1],#[1]])) (mat 2 1 #[#[1],#[1]]) | none => false)
def joint3 : JointMoments ℚ 2 3 := ⟨⟨vzero,(mat 2 2 #[#[3,0],#[0,2]])⟩,⟨vzero,(mat 3 3 #[#[1,0,0],#[0,1,0],#[0,0,1]])⟩,(mat 2 3 #[#[1,1,0],#[0,0,1]])⟩
def jointfit3 := Geostatistics.JointKriging.fit joint3.observed.covariance joint3.cross (mat 3 0 #[#[],#[],#[]]) (mat 2 0 #[#[],#[]])
#guard (match jointfit3 with | some z => eqMat (Geostatistics.JointKriging.errorCov joint3 z.weights) (mat 2 2 #[#[1,0],#[0,1]]) | none => false)
#guard (match jointfit3 with | some z => eqMat (mm z.weights (mat 3 0 #[#[],#[],#[]])) (mat 2 0 #[#[],#[]]) | none => false)
#guard (match jointfit3 with | some z => eqMat z.weights (mat 2 3 #[#[1,1,0],#[0,0,1]]) | none => false)
#guard (Geostatistics.JointKriging.fit (eye : QMat 2 2) (mzero : QMat 1 2) (mzero : QMat 2 1) (mat 1 1 #[#[1]])).isNone

end AxiomGPTests.Campaign0030Joint
