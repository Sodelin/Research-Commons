import CompoundingRectangle0400
import CompletedAffineMeshScale0300
set_option autoImplicit false
namespace CoefficientPole.CompoundingPowers0400
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open LogPositivity0335 (interval)
open RelationalTail (Family Late Supply Cauchy)
open AdjacentSplice (Same)
open NamedGraph (Agree)
open EndpointMotion (add)
open PiecewiseMesh (pair)
open CompletedAffineMeshScale0300 (scale scaleLate)
local notation "M" => RealLinear.mul

/-- Positive powers, indexed from the first application, without needing
    a zero-exponent path at log height zero. -/
def power (x : Value) : Nat → Value
  | 0 => x
  | m+1 => M x (power x m)

def weight (m : Nat) : Value := atom (Int.ofNat (m+1))

private theorem linearStep (m : Nat) {F : Family} (S : Supply F) (C : Cauchy F) :
    Agree (scale (weight (m+1)) F) (pair F (scale (weight m) F)) := by
  have CR := (CompletedAffineMeshScale0300.complete (weight m) S C).2
  apply CompletedAffineMeshScale0300.fromCofinal _ S C (PiecewiseMesh.close C CR)
  intro i
  obtain ⟨w,W⟩ := S i
  refine ⟨w,add w (M (weight m) w),W,PiecewiseMesh.assemble W
    (scaleLate.mpr ⟨w,W,rfl⟩),?_⟩
  simp only [Same,weight,atom,RealLinear.mul,add,AdjacentSplice.plus,Int.one_mul]
  have E : Int.ofNat (m+1+1)=Int.ofNat (m+1)+1 := rfl
  rw [E]
  simp only [Int.add_mul,Int.mul_one,Int.one_mul]
  rw [Int.add_comm (Int.ofNat (m+1)*w.v*(w.d*w.d))]
  ac_rfl

theorem aboveOne {x : Value} (X : lt (atom 1) x) (m : Nat) : lt (atom 1) (power x m) := by
  induction m with
  | zero => exact X
  | succ m I =>
    change 1*(power x m).d < (power x m).v*1 at I
    change 1*x.d < x.v*1 at X
    change 1*(x.d*(power x m).d) < (x.v*(power x m).v)*1
    simp only [Int.one_mul,Int.mul_one] at X I ⊢
    have T := Int.mul_lt_mul_of_pos_left I x.pos
    have Y := Int.mul_lt_mul_of_pos_right X (Int.lt_trans (power x m).pos I)
    exact Int.lt_trans T Y

/-- Repeated gain of the same actual-log increment gives exactly the
    logarithm of the finite compound. Independent meshes are allowed. -/
theorem powerLog {x : Value} (X : lt (atom 1) x) (m : Nat) :
    Agree (scale (weight m) (interval (atom 1) x)) (interval (atom 1) (power x m)) := by
  have O : 0<(atom 1).v := by decide
  obtain ⟨S,C⟩ := ReciprocalIntegrable0335.ready O X
  induction m with
  | zero =>
    apply CompletedAffineMeshScale0300.fromCofinal _ S C C
    intro i
    obtain ⟨w,W⟩ := S i
    exact ⟨w,w,W,W,by simp [Same,weight,atom,RealLinear.mul]⟩
  | succ m I =>
    let F := interval (atom 1) x
    have Z := aboveOne X m
    obtain ⟨T,CT⟩ := ReciprocalIntegrable0335.ready O Z
    have C0 := (CompletedAffineMeshScale0300.complete (weight m) S C).1
    have A := linearStep m S C
    have B := DirectedWindowCalculus.pair_agree (show Agree F F from ⟨C,C⟩) I
    have D := LogMultiplication0335.fromOne X Z
    exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨S,C0⟩) A
      (NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨S,T⟩) B D)

#print axioms aboveOne
#print axioms powerLog
end CoefficientPole.CompoundingPowers0400

