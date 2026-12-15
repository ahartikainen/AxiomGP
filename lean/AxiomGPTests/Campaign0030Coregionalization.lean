import AxiomGP.Kernels.Coregionalization
import AxiomGP.Foundations.Solve

namespace AxiomGPTests.Campaign0030Coregionalization
open AxiomGP AxiomGP.Linear

def mat (n m : Nat) (rows : Array (Array ℚ)) : QMat n m := fun i j =>
  ((rows[i.val]?.getD #[])[j.val]?).getD 0

def vec (n : Nat) (xs : Array ℚ) : QVec n := fun i => xs[i.val]?.getD 0

def eqMat {n m : Nat} (a b : QMat n m) : Bool := decide (∀ i j, a i j = b i j)
def eqVec {n : Nat} (a b : QVec n) : Bool := decide (∀ i, a i = b i)

def poly : Kernels.Kernel ℚ ℚ := fun x y => 1+x*y+x^2*y^2


def load : Fin 3 → QVec 2 := mat 3 2 #[#[1,2],#[-1,1],#[0,0]]
def latent : Fin 2 → Kernels.Kernel ℚ ℚ := fun i x y => if i=0 then x*y else 2

def coreg : Kernels.Kernel (Fin 3) ℚ := Kernels.Coregionalization.model (fun i => (i.val:ℚ)+1) load latent
#guard eqMat (Kernels.gram coreg (fun i : Fin 3 => i)) (mat 3 3 #[#[9,2,0],#[2,6,0],#[0,0,0]])
#guard coreg 0 1 == coreg 1 0
#guard coreg 0 2 == 0
#guard Kernels.Coregionalization.model (fun x : ℚ => x) (fun _ => vec 2 #[1,-1]) (fun _ => poly) 1 2 == 14
#guard Kernels.Coregionalization.model (fun x : ℚ => x) (fun _ : ℚ => (vzero : QVec 0)) (fun _ => poly) 1 2 == 0

end AxiomGPTests.Campaign0030Coregionalization
