import ExpReflectedDerivative0435
set_option autoImplicit false
namespace CoefficientPole.ReflectedRangeFTC0435
open ModulusZone (Value)
open CutHost (Point less)
open OrientedCut (neg reverse)
open RelationalTail (Family Late)
open NamedGraph (Agree)
open AdjacentSplice (Same)
open EndpointMotion (add)
open WindowSlope (area)
open MetricChart (Close)
open RealGrid (guess)
open RealTagTree0420 (Graph)
open GenericUniformFTC0430 (UniformDerivative secant)
open ExpReflectedDerivative0435 (reflect reflectName reverseClose reverseRoundtrip)
local notation "rate" => SignedQuotient.rate

private theorem areaNeg (x y z : Value) : area x y (neg z) = neg (area x y z) := by
  simp only [area,neg,Int.mul_neg]

private theorem outputNeg (f g : Value) : add (neg g) (neg (neg f)) = neg (add g (neg f)) := by
  cases f; cases g
  simp only [add,AdjacentSplice.plus,neg,Int.neg_neg,Int.neg_mul,Int.neg_add]

private theorem sameNeg {x y : Value} (H : Same x y) : Same (neg x) (neg y) := by
  simpa only [Same,neg,Int.neg_mul] using congrArg (fun t : Int => -t) H

theorem reflectedLate {X F Y G : Family} {i : Nat} {z : Value} :
    Late (rate X (reverse F) Y (reverse G)) i z ↔ Late (reverse (rate X F Y G)) i z := by
  rw [SignedQuotient.late,OrientedCut.late]
  constructor
  · rintro ⟨x,f,y,g,X,F,Y,G,H,E⟩
    obtain ⟨a,A,rfl⟩ := OrientedCut.late.mp F
    obtain ⟨b,B,rfl⟩ := OrientedCut.late.mp G
    refine ⟨neg z,SignedQuotient.late.mpr ⟨x,a,y,b,X,A,Y,B,H,?_⟩,(OrientedCut.involution z).symm⟩
    rw [areaNeg]
    have H := sameNeg E
    rwa [outputNeg,OrientedCut.involution] at H
  · rintro ⟨w,W,rfl⟩
    obtain ⟨x,f,y,g,X,F,Y,G,H,E⟩ := SignedQuotient.late.mp W
    exact ⟨x,neg f,y,neg g,X,OrientedCut.late.mpr ⟨f,F,rfl⟩,Y,OrientedCut.late.mpr ⟨g,G,rfl⟩,
      H,by rw [areaNeg,outputNeg]; exact sameNeg E⟩

def reflectedGraph (G : Graph) (T V : Point) : Prop := ∃ W, G T W ∧ V = reflect W
def reflectedPrimitive (P : Point → Point) (T : Point) : Point := reflect (P T)

theorem recode (P : Point → Point) {A B : Point} (AB : less A B) :
    Agree (secant (reflectedPrimitive P) A B) (reverse (secant P A B)) := by
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  have FA := RealGrid.ready (P A)
  have FB := RealGrid.ready (P B)
  have XA := RealGrid.ready (reflect (P A))
  have XB := RealGrid.ready (reflect (P B))
  have EA := reflectName (P A)
  have EB := reflectName (P B)
  have E := SignedSecantRecode0415.positive RA XA RB XB RA
    ⟨OrientedCut.supply FA.1,OrientedCut.cauchy FA.2⟩ RB
    ⟨OrientedCut.supply FB.1,OrientedCut.cauchy FB.2⟩ (WindowRate.wide AB)
    ⟨RA.2,RA.2⟩ ⟨EA.2,EA.1⟩ ⟨RB.2,RB.2⟩ ⟨EB.2,EB.1⟩
  constructor
  · intro k K
    obtain ⟨n,N⟩ := E.1 k K
    exact ⟨n,fun x y X Y => N x y X (reflectedLate.mpr Y)⟩
  · intro k K
    obtain ⟨n,N⟩ := E.2 k K
    exact ⟨n,fun x y X Y => N x y (reflectedLate.mpr X) Y⟩

theorem uniform {G : Graph} {P : Point → Point} {l u : Value}
    (D : UniformDerivative G P l u) : UniformDerivative (reflectedGraph G) (reflectedPrimitive P) l u := by
  intro j J
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
  obtain ⟨m,M,E⟩ := D _ J4
  refine ⟨m,M,fun T A B V HT HA HB AB ⟨W,HW,HV⟩ N1 N2 => ?_⟩
  subst V
  have C := reverseClose (E T A B W HT HA HB AB HW N1 N2)
  have K := NamedContinuity.join (OrientedCut.supply (RealGrid.supply W))
    (NamedContinuity.reverse (NamedContinuity.close_of_agree (reflectName W) J4)) C
  have R := recode P AB
  have S := ProductSecant0430.readyRate (RealGrid.ready A) (RealGrid.ready (P A))
    (RealGrid.ready B) (RealGrid.ready (P B)) (.inl (WindowRate.wide AB))
  exact NamedContinuity.join (OrientedCut.supply S.1) K
    (NamedContinuity.close_of_agree ⟨R.2,R.1⟩ J2)

#print axioms reflectedLate
#print axioms recode
#print axioms uniform
end CoefficientPole.ReflectedRangeFTC0435
