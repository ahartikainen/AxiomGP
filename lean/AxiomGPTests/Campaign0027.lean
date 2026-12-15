import AxiomGP.Geostatistics.Disjunctive
import AxiomGP.Geostatistics.RankKriging
import AxiomGP.Kernels.RationalSpectrum
import AxiomGP.Processes.FokkerPlanck
import AxiomGP.Interop.Lifecycle
import AxiomGP.Splines.MultilevelHaar

namespace AxiomGPTests.Campaign0027
open AxiomGP AxiomGP.Linear

def mat2 (a b c d : ℚ) : QMat 2 2 := fun i j =>
  if i.val=0 then if j.val=0 then a else b else if j.val=0 then c else d

def vec2 (a b : ℚ) : QVec 2 := fun i => if i.val=0 then a else b

def one (a : ℚ) : QVec 1 := fun _ => a

def scalar (a : ℚ) : QMat 1 1 := fun _ _ => a

-- A finite orthonormal basis {1, sign}, target indicator {0,1}.
def basis : QMat 2 2 := mat2 1 (-1) 1 1
#guard (match Geostatistics.Disjunctive.fit basis (vec2 (1/2) (1/2)) (vec2 0 1) with
  | some z => z 0 == 1/2 && z 1 == 1/2 | none => false)
#guard (Geostatistics.Disjunctive.fit basis (vec2 1 1) (vec2 0 1)).isNone
#guard (Geostatistics.Disjunctive.fit basis (vec2 (-1) 2) (vec2 0 1)).isNone
#guard (Geostatistics.Disjunctive.fit (mat2 1 1 1 1) (vec2 (1/2) (1/2)) (vec2 0 1)).isNone
#guard (match Geostatistics.Disjunctive.weights (fun _ : Fin 2 => scalar 2) (fun _ _ => 1) with
  | some w => w 0 0 == 1/2 && w 1 0 == 1/2 | none => false)
#guard Geostatistics.Disjunctive.predict basis (vec2 (1/2) (1/2)) (vec2 0 1)
  (fun _ => scalar 1) (fun _ _ => 1) (fun k _ => if k.val=0 then 0 else 1) (vec2 1 0) == some 1
#guard Geostatistics.Disjunctive.predict basis (vec2 (1/2) (1/2)) (vec2 0 1)
  (fun _ => scalar 2) (fun _ _ => 1) (fun k _ => if k.val=0 then 0 else 1) (vec2 1 0) == some (3/4)
#guard (Geostatistics.Disjunctive.predict basis (vec2 (1/2) (1/2)) (vec2 0 1)
  (fun _ => scalar 0) (fun _ _ => 1) (fun _ _ => 1) (vec2 1 0)).isNone

#guard Geostatistics.Disjunctive.predict basis (vec2 (1/2) (1/2)) (vec2 0 1)
  (fun k => scalar (if k.val=0 then 0 else 1)) (fun k _ => if k.val=0 then 0 else 1)
  (fun k _ => if k.val=0 then 0 else 1) (vec2 1 0) == some 1

#guard (match Geostatistics.ordinaryRankAware (mat2 1 0 0 1) (vec2 0 0) with
  | some z => z.primal 0 == 1/2 && z.primal 1 == 1/2 && z.multiplier 0 == -1/2 | none => false)
#guard (match Geostatistics.ordinaryRankAware (mat2 1 1 1 1) (vec2 1 1) with
  | some z => z.primal 0 + z.primal 1 == 1 && Geostatistics.predictionError (mat2 1 1 1 1) (vec2 1 1) 1 z.primal == 0
  | none => false)
#guard (Geostatistics.ordinaryRankAware (mat2 1 1 1 1) (vec2 1 2)).isNone
#guard (match Geostatistics.universalRankAware (mat2 1 0 0 1) (vec2 0 0) (mat2 1 0 1 1) (vec2 1 (1/4)) with
  | some z => z.primal 0 == 3/4 && z.primal 1 == 1/4 | none => false)
#guard (match Geostatistics.ordinaryRankAware (mat2 1 0 0 1) (vec2 0 0) with
  | some z => Geostatistics.predictionError (mat2 1 0 0 1) (vec2 0 0) 1 z.primal == 3/2
  | none => false)
#guard (Geostatistics.universalRankAware (scalar 1) (one 0) (scalar 0) (one 1)).isNone

#guard Kernels.RationalSpectrum.denominator 2 3 1 == 169
#guard Kernels.RationalSpectrum.density 2 4 0 1 == 1/4
#guard Kernels.RationalSpectrum.density 1 2 (-2) 2 == 2/125
#guard (Kernels.RationalSpectrum.weights 0 1 1 (one 1) (one 1)).isNone
#guard (Kernels.RationalSpectrum.weights (-1) 1 1 (one 1) (one 1)).isNone
#guard (Kernels.RationalSpectrum.weights 1 (-1) 1 (one 1) (one 1)).isNone
#guard (Kernels.RationalSpectrum.weights 1 1 1 (one 1) (one (-1))).isNone
#guard (match Kernels.RationalSpectrum.build 1 2 1 (one 1) (one 1)
  (fun i (_ : Fin 1) => vec2 1 0 i) (fun i _ => vec2 0 1 i) with
  | some a => a 0 0 == 1/2 && a 1 1 == 1/2 && a 0 1 == 0 && a 1 0 == 0 | none => false)

-- Two conservative cells: rates 1 and 2, CFL dt <= 1/2.
def gen : Processes.FiniteDynamics.Generator 2 := ⟨mat2 (-1) 1 2 (-2), by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
  have he : (i.val=0 ∧ j.val=1) ∨ (i.val=1 ∧ j.val=0) := by omega
  rcases he with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> norm_num [mat2,hi,hj], by
  intro i; by_cases h : i.val=0 <;> norm_num [mat2,h,Fin.sum_univ_succ]⟩
#guard (match Processes.FokkerPlanck.step gen (1/4) (vec2 1 0) with
  | some z => z 0 == 3/4 && z 1 == 1/4 | none => false)
#guard (match Processes.FokkerPlanck.step gen (1/2) (vec2 0 1) with
  | some z => z 0 == 1 && z 1 == 0 | none => false)
#guard (Processes.FokkerPlanck.step gen (3/4) (vec2 1 0)).isNone
#guard (Processes.FokkerPlanck.step gen (-1) (vec2 1 0)).isNone
#guard (Processes.FokkerPlanck.step gen (1/4) (vec2 (-1) 2)).isNone
#guard (match Processes.FokkerPlanck.step gen 0 (vec2 2 3) with
  | some z => z 0 == 2 && z 1 == 3 | none => false)
def dq : QMat 2 2 := mat2 (-1) 1 0 0
#guard Processes.FokkerPlanck.tangent gen.rates dq (1/4) (vec2 1 0) (vec2 0 0) 0 == -1/4
#guard Processes.FokkerPlanck.tangent gen.rates dq (1/4) (vec2 1 0) (vec2 0 0) 1 == 1/4
#guard Processes.FokkerPlanck.tangent gen.rates dq (1/4) (vec2 1 0) (vec2 2 (-2)) 0 == 1/4
#guard Processes.FokkerPlanck.tangent gen.rates dq (1/4) (vec2 1 0) (vec2 2 (-2)) 1 == -1/4

#guard (Processes.FokkerPlanck.checkGenerator (mat2 (-1) 1 2 (-2))).isSome
#guard (Processes.FokkerPlanck.checkGenerator (mat2 1 (-1) 2 (-2))).isNone
#guard (Processes.FokkerPlanck.checkGenerator (mat2 (-1) 2 2 (-2))).isNone
#guard (match Processes.FokkerPlanck.stepTangent gen dq (1/4) (vec2 1 0) (vec2 0 0) with
  | some (p,dp) => p 0 == 3/4 && dp 0 == -1/4 && dp 1 == 1/4 | none => false)
#guard (Processes.FokkerPlanck.stepTangent gen (mat2 1 0 0 0) (1/4) (vec2 1 0) (vec2 0 0)).isNone
#guard (match Processes.FokkerPlanck.evolve (vec2 1 0) [(gen,1/4),(gen,1/4)] with
  | some p => p 0 == 11/16 && p 1 == 5/16 | none => false)
#guard (Processes.FokkerPlanck.evolve (vec2 1 0) [(gen,1/4),(gen,3/4)]).isNone
#guard (Processes.FokkerPlanck.evolve (vec2 (-1) 2) []).isNone

open AxiomGP.Interop.Lifecycle

def env1 : Envelope := ⟨1,[4,5,6]⟩
def env2 : Envelope := ⟨2,[7]⟩
def h1 : Handle := ⟨42,0,9⟩
def live1 : Slot := ⟨42,0,some ⟨9,env1⟩⟩
#guard (match allocate (emptySlot 42) 9 1 env1 with | .ok (s,h) => decide (s=live1 ∧ h=h1) | .error _ => false)
#guard (match allocate live1 9 1 env1 with | .error .busy => true | _ => false)
#guard (match allocate (emptySlot 42) 9 2 env1 with | .error .wrongSchema => true | _ => false)
#guard (match inspect live1 h1 9 1 with | .ok x => decide (x=env1) | _ => false)
#guard (match inspect live1 h1 8 1 with | .error .wrongOwner => true | _ => false)
#guard (match inspect live1 h1 9 2 with | .error .wrongSchema => true | _ => false)
#guard (match inspect live1 ⟨41,0,9⟩ 9 1 with | .error .stale => true | _ => false)
#guard (match inspect (emptySlot 42) h1 9 1 with | .error .vacant => true | _ => false)
#guard (match release live1 h1 9 1 with | .ok x => decide (x=⟨42,1,none⟩) | _ => false)
#guard (match release live1 h1 8 1 with | .error .wrongOwner => true | _ => false)
#guard (match release live1 h1 9 1 with
  | .ok z => match release z h1 9 1 with | .error .stale => true | _ => false
  | _ => false)
#guard (match release live1 h1 9 1 with
  | .ok z => match allocate z 9 2 env2 with
    | .ok (s,h) => match inspect s h1 9 2, inspect s h 9 2 with
      | .error .stale,.ok d => decide (d=env2 ∧ h.generation=1)
      | _,_ => false
    | _ => false
  | _ => false)

open AxiomGP.Splines.MultilevelHaar

def signal4 : Signal 2 := (((1,3),(5,7)) : (ℚ × ℚ) × (ℚ × ℚ))
#guard (analyze 2 signal4).1 == 4
#guard (analyze 2 signal4).2.1 == -2
#guard (analyze 2 signal4).2.2.1.1 == -1
#guard (analyze 2 signal4).2.2.2.1 == -1
#guard (let z : (ℚ × ℚ) × (ℚ × ℚ) := synthesize 2 (analyze 2 signal4); (z.1.1 == 1) && (z.1.2 == 3) && (z.2.1 == 5) && (z.2.2 == 7))
#guard mean 3 ((((1,2),(3,4)),((5,6),(7,8))) : ((ℚ × ℚ) × (ℚ × ℚ)) × ((ℚ × ℚ) × (ℚ × ℚ))) == 9/2

end AxiomGPTests.Campaign0027
