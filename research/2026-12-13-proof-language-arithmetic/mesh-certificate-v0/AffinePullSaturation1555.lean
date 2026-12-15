import CanonicalAffineGraphComposition1550
set_option autoImplicit false
namespace AffinePullSaturation
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same Sat same_trans)
open EndpointMotion (add)
open RealLinear (mul)
open PolynomialAffineCompiler (affine)
open CanonicalAffinePull (pull)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)
open SignedOrderCore PairArithmetic
variable {r s t x w u : Value} {G H : Graph} {a b : Value}

private theorem carried_input (h : Same t x) : Same (affine r s t) (affine r s x) :=
  GaugeReplay.carryAdd (show Same r r from rfl) (QuadraticTiltFTC.cm h s)

theorem aliases (h : Same t x) (j : Same w u) :
    pull r s G t w → pull r s G x u := by
  rintro ⟨v,y,g,p,q⟩
  exact ⟨v,y,g,same_trans p (carried_input h),same_trans j.symm q⟩

theorem source_sat : Sat (pull r s G) t w ↔ pull r s G t w :=
  ⟨fun ⟨_,_,g,p,q⟩=>aliases p q g,fun e=>⟨t,w,e,rfl,rfl⟩⟩

theorem target_sat : pull r s (Sat G) t w ↔ pull r s G t w := by
  constructor
  · rintro ⟨v,y,⟨z,u,g,p,q⟩,h,j⟩
    exact ⟨u,z,g,same_trans p h,same_trans j (QuadraticTiltFTC.cm q.symm s)⟩
  · rintro ⟨v,y,g,h,j⟩
    exact ⟨v,y,⟨y,v,g,rfl,rfl⟩,h,j⟩

theorem saturation_model (p : ∀ x v,Sat G x v ↔ Sat H x v) :
    pull r s G t w ↔ pull r s H t w :=
  target_sat.symm.trans <|
    (show pull r s (Sat G) t w ↔ pull r s (Sat H) t w from
      ⟨fun ⟨v,y,h,a,b⟩=>⟨v,y,(p y v).mp h,a,b⟩,
       fun ⟨v,y,h,a,b⟩=>⟨v,y,(p y v).mpr h,a,b⟩⟩).trans target_sat

theorem integral_model (p : ∀ x v,Sat G x v ↔ Sat H x v) (h : Integrates (pull r s G) a b) :
    Integrates (pull r s H) a b ∧ Agree (ordinary (pull r s G) a b) (ordinary (pull r s H) a b) :=
  CanonicalAffineGraphComposition.window_congr (fun _ _=>saturation_model p) h

private theorem mul_right_alias (x : Value) {s v : Value} (h : Same s v) :
    Same (mul x s) (mul x v) := by
  dsimp only [Same, mul] at h ⊢
  have a := congrArg (fun n : Int => x.v*x.d*n) h
  simp only [timesComm,slide,switch] at a ⊢
  exact a

theorem parameters {u v : Value} (h : Same r u) (j : Same s v) :
    pull r s G t w ↔ pull u v G t w := by
  have o := GaugeReplay.carryAdd h (mul_right_alias t j)
  constructor
  · rintro ⟨a,b,g,x,y⟩
    exact ⟨a,b,g,same_trans x o,same_trans y (mul_right_alias a j)⟩
  · rintro ⟨a,b,g,x,y⟩
    exact ⟨a,b,g,same_trans x o.symm,same_trans y (mul_right_alias a j).symm⟩

open MovingWindow (atom)
private theorem times_one (x : Value) : Same (mul x (atom 1)) x := by
  dsimp only [Same,mul,atom]
  rw [timesComm x.v 1, Int.one_mul, timesComm x.d 1, Int.one_mul]

private theorem identity_site (x : Value) : Same (affine (atom 0) (atom 1) x) x := by
  have g : Same (add (atom 0) x) x := by
    dsimp only [Same,add,AdjacentSplice.plus,atom]
    rw [zeroTimes,comm 0,Int.add_zero,timesComm x.v 1, Int.one_mul,Int.one_mul]
  exact same_trans (GaugeReplay.carryAdd (show Same (atom 0) (atom 0) from rfl) (times_one x)) g

theorem identity : pull (atom 0) (atom 1) G t w ↔ Sat G t w := by
  constructor
  · rintro ⟨v,z,g,p,q⟩
    exact ⟨z,v,g,same_trans p (identity_site t),(same_trans q (times_one v)).symm⟩
  · rintro ⟨z,v,g,p,q⟩
    exact ⟨v,z,g,same_trans p (identity_site t).symm,same_trans q.symm (times_one v).symm⟩

#print axioms parameters
#print axioms identity
#print axioms aliases
#print axioms source_sat
#print axioms target_sat
#print axioms saturation_model
#print axioms integral_model
end AffinePullSaturation
