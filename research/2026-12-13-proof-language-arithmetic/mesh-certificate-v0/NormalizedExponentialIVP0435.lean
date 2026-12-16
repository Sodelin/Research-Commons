import IntegratingFactor0435
import ExponentialIVP0425
import ExpReflectedDerivative0435
set_option autoImplicit false
namespace CoefficientPole.NormalizedExponentialIVP0435
open CutHost (Point rat name sub Same)
open ModulusZone (Value)
open RealGrid (guess)
open MovingWindow (atom)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open GenericUniformFTC0430 (UniformDerivative)
open ZeroDerivativeUniform0430 (zeroGraph)
open ExpUniform0420 (HeightWindow)
open CompletedDeductiveExp0400 (exp)
open ProductPoint0405 (point samples)

theorem subZero (X : Point) : sub X (rat (atom 0)) = X := by
  have R := CutHost.name_exact X
  have C := CutHost.name_exact (rat (atom 0))
  have D := ExponentialQuotient0410.heightDifference X (rat (atom 0))
  have G : Agree (difference (name X) (name (rat (atom 0))))
      (difference (name X) (NamedGraph.constant (atom 0))) :=
    PrimitiveIncrement.congr ⟨R.2.1,R.2.1⟩
      ⟨(ExponentialNegation0410.constRat (atom 0)).2,(ExponentialNegation0410.constRat (atom 0)).1⟩
  have DS : RelationalTail.Supply (NamedGraph.constant (atom 0)) :=
    fun n => ⟨_,n,Nat.le_refl _,rfl⟩
  have DC : RelationalTail.Cauchy (NamedGraph.constant (atom 0)) := by
    intro j J
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ H
    exact Int.lt_irrefl _ (RelationalTail.pos J H)
  have E : Agree (difference (name X) (NamedGraph.constant (atom 0))) (name X) := by
    apply CofinalSameAgreement0215.agree (PrimitiveIncrement.below R.2.1 DC) R.2.1
    intro n
    obtain ⟨x,T⟩ := R.1 n
    refine ⟨_,x,PrimitiveIncrement.late.mpr ⟨x,atom 0,T,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,T,?_⟩
    simp [AdjacentSplice.Same,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,atom]
  have Z := NamedGraph.trans (PrimitiveIncrement.supply R.1 C.1) ⟨D.2,D.1⟩
    (NamedGraph.trans (PrimitiveIncrement.supply R.1 DS) G E)
  have P := CutHost.name_exact (sub X (rat (atom 0)))
  apply CutHost.extensional
  intro p
  have Q := FixedSorted.both P.1 R.1 Z p
  exact ⟨((P.2.2 p).1.symm.trans Q.1).trans (R.2.2 p).1,
    ((P.2.2 p).2.symm.trans Q.2).trans (R.2.2 p).2⟩

theorem oneRight (A : Point) : point A (rat (atom 1)) = A := by
  have R := RealGrid.ready A
  have P := ProductPoint0405.ready A (rat (atom 1))
  have E : Agree (samples A (rat (atom 1))) (guess A) := by
    apply CofinalSameAgreement0215.agree P.2 R.2
    intro n
    obtain ⟨v,V⟩ := R.1 n
    exact ⟨_,v,ProductPoint0405.fromCoordinates V (RealGrid.fixed (atom 1) n),V,by
      simp only [AdjacentSplice.Same,RealLinear.mul,atom,Int.mul_one]⟩
  have G := ProductPoint0405.nameAgree A (rat (atom 1))
  exact IntegratingFactor0435.eqOfAgree (NamedGraph.trans P.1 ⟨G.2,G.1⟩ E)

/-- Explicit endpoint characterization for the normalized homogeneous
    first-order equation once the actual integrating factor derivative
    has been verified uniformly on the window. -/
theorem uniqueFromNormalized {F : Point → Point} {l u : Value} {T : Point}
    (D : UniformDerivative zeroGraph (fun t => point (ExpReflectedDerivative0435.reflectedExp t) (F t)) l u)
    (H0 : HeightWindow l u (rat (atom 0))) (HT : HeightWindow l u T)
    (I : Same (F (rat (atom 0))) (rat (atom 1))) : F T = exp T := by
  have Q := IntegratingFactor0435.flow (phase:=id) D H0 HT
  change F T = point (exp (sub T (rat (atom 0)))) (F (rat (atom 0))) at Q
  rw [subZero,CutHost.extensional _ _ I,oneRight] at Q
  exact Q

#print axioms subZero
#print axioms uniqueFromNormalized
end CoefficientPole.NormalizedExponentialIVP0435
