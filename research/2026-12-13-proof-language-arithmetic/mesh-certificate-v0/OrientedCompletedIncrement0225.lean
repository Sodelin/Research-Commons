import CofinalSameAgreement0215
import PrimitiveIncrement
set_option autoImplicit false
namespace CoefficientPole.OrientedCompletedIncrement0225
open ModulusZone (Value)
open RelationalTail (Family Cauchy Supply Late)
open NamedGraph (Agree constant)
open PrimitiveIncrement (difference)
open OrientedCut (neg reverse)
open MovingWindow (atom)
open EndpointMotion (add)
open AdjacentSplice (Same)

theorem reverseAgree {F G : Family} (E : Agree F G) : Agree (reverse F) (reverse G) := by
  constructor
  · intro i I
    obtain ⟨n,N⟩ := E.2 i I
    refine ⟨n,fun u v U V H => ?_⟩
    obtain ⟨x,X,rfl⟩ := OrientedCut.late.mp U
    obtain ⟨y,Y,rfl⟩ := OrientedCut.late.mp V
    exact N _ _ Y X (OrientedCut.reflected.mp H)
  · intro i I
    obtain ⟨n,N⟩ := E.1 i I
    refine ⟨n,fun u v U V H => ?_⟩
    obtain ⟨x,X,rfl⟩ := OrientedCut.late.mp U
    obtain ⟨y,Y,rfl⟩ := OrientedCut.late.mp V
    exact N _ _ Y X (OrientedCut.reflected.mp H)

theorem opposite {F G : Family}
    (SF : Supply F) (SG : Supply G) (CF : Cauchy F) (CG : Cauchy G) :
    Agree (reverse (difference F G)) (difference G F) := by
  apply CofinalSameAgreement0215.agree (OrientedCut.cauchy (PrimitiveIncrement.below CF CG))
    (PrimitiveIncrement.below CG CF)
  intro i
  obtain ⟨x,X⟩ := SF i
  obtain ⟨y,Y⟩ := SG i
  refine ⟨_,_,OrientedCut.late.mpr ⟨_,PrimitiveIncrement.late.mpr ⟨x,y,X,Y,rfl⟩,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩,?_⟩
  simp only [Same,add,AdjacentSplice.plus,neg,Int.neg_add,Int.neg_neg,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_comm]

theorem zero {F G : Family} (SF : Supply F) (CF : Cauchy F) (E : Agree F G) :
    Agree (constant (atom 0)) (difference G F) := by
  let A := atom 0
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=A) (b:=A) (x:=A)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have T : Agree (constant A) (difference F F) := by
    apply CofinalSameAgreement0215.agree Z.2.1 (PrimitiveIncrement.below CF CF)
    intro i
    obtain ⟨x,X⟩ := SF i
    exact ⟨A,_,⟨i,Nat.le_refl _,rfl⟩,PrimitiveIncrement.late.mpr ⟨x,x,X,X,rfl⟩,
      by simp [A,atom,Same,add,AdjacentSplice.plus,neg,Int.neg_mul,Int.add_right_neg]⟩
  exact NamedGraph.trans (PrimitiveIncrement.supply SF SF) T (PrimitiveIncrement.congr E ⟨CF,CF⟩)

theorem reverseIntegral {I F G : Family}
    (SF : Supply F) (SG : Supply G) (CF : Cauchy F) (CG : Cauchy G)
    (E : Agree I (difference F G)) : Agree (reverse I) (difference G F) :=
  NamedGraph.trans (OrientedCut.supply (PrimitiveIncrement.supply SF SG))
    (reverseAgree E) (opposite SF SG CF CG)

#print axioms reverseIntegral
#print axioms zero
end CoefficientPole.OrientedCompletedIncrement0225
