import RelationalPrimitive0430
import ZeroDerivativeUniform0430
set_option autoImplicit false
namespace CoefficientPole.RelationalOutputUnique0430
open CutHost (Point less)
open ModulusZone (Value)
open ExpUniform0420 (HeightWindow)
open RealTagTree0420 (Graph)
open NamedGraph (Agree constant)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
open RelationalTail (Family)
open RelationalPrimitive0430 (read UniformRelation Supported)
open GenericUniformFTC0430 (RationalSupport)
open RealGrid (guess)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)

private theorem zeroFamily {F : Family} (R : RateGate.Ready F) :
    Agree (difference F F) (constant (atom 0)) := by
  have c0 : RelationalTail.Cauchy (constant (atom 0)) := by
    intro j J
    refine ⟨0,?_⟩
    rintro a b ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ H
    exact Int.lt_irrefl _ (RelationalTail.pos J H)
  apply CofinalSameAgreement0215.agree (PrimitiveIncrement.below R.2 R.2) c0
  intro n
  obtain ⟨x,X⟩ := R.1 n
  refine ⟨add x (neg x),atom 0,PrimitiveIncrement.late.mpr ⟨x,x,X,X,rfl⟩,⟨n,Nat.le_refl _,rfl⟩,?_⟩
  simp [AdjacentSplice.Same,add,AdjacentSplice.plus,neg,atom,Int.mul_neg,Int.mul_comm]
  omega

theorem leftCancel {A B W : Family} (a : RateGate.Ready A) (b : RateGate.Ready B)
    (w : RateGate.Ready W) (H : Agree (difference W A) (difference W B)) : Agree A B := by
  have h := DirectedWindowCalculus.pair_agree H
    (show Agree (difference B W) (difference B W) from
      ⟨PrimitiveIncrement.below b.2 w.2,PrimitiveIncrement.below b.2 w.2⟩)
  have E := DirectedWindowCalculus.cocycle_names a w b
  have F := DirectedWindowCalculus.cocycle_names b w b
  have S := PiecewiseMesh.supply.mpr
    ⟨PrimitiveIncrement.supply w.1 a.1,PrimitiveIncrement.supply b.1 w.1⟩
  have T := PiecewiseMesh.supply.mpr
    ⟨PrimitiveIncrement.supply w.1 b.1,PrimitiveIncrement.supply b.1 w.1⟩
  have Z := NamedGraph.trans S ⟨E.2,E.1⟩ (NamedGraph.trans T h F)
  exact ZeroDerivativeUniform0430.cancel (NamedGraph.trans (PrimitiveIncrement.supply b.1 b.1) Z (zeroFamily b))

/-- A common strictly later anchor forces uniqueness of the earlier
    primitive output, though the input relation declares none. -/
theorem sameWithLaterAnchor {G R : Graph} {l u : Value} {X Y U V W : Point}
    (D : UniformRelation G R l u) (RS : Supported R l u) (HX : HeightWindow l u X)
    (HY : HeightWindow l u Y) (XY : less X Y) (S : RationalSupport G X Y)
    (XU : R X U) (XV : R X V) (YW : R Y W) : CutHost.Same U V := by
  have P := RelationalPrimitive0430.ready D RS HX HY XY S XU YW
  have Q := RelationalPrimitive0430.ready D RS HX HY XY S XV YW
  have F := leftCancel (RealGrid.ready U) (RealGrid.ready V) (RealGrid.ready W)
    (NamedGraph.trans P.1.1 ⟨P.2.2,P.2.1⟩ Q.2)
  intro p
  have B := FixedSorted.both (RealGrid.supply U) (RealGrid.supply V) F p
  exact ⟨((RealGrid.tests U p).1.symm.trans B.1).trans (RealGrid.tests V p).1,
    ((RealGrid.tests U p).2.symm.trans B.2).trans (RealGrid.tests V p).2⟩

theorem rightCancel {A B W : Family} (a : RateGate.Ready A) (b : RateGate.Ready B)
    (w : RateGate.Ready W) (H : Agree (difference A W) (difference B W)) : Agree A B := by
  have h := DirectedWindowCalculus.pair_agree
    (show Agree (difference W A) (difference W A) from
      ⟨PrimitiveIncrement.below w.2 a.2,PrimitiveIncrement.below w.2 a.2⟩) H
  have E := DirectedWindowCalculus.cocycle_names a w a
  have F := DirectedWindowCalculus.cocycle_names a w b
  have T := PiecewiseMesh.supply.mpr
    ⟨PrimitiveIncrement.supply w.1 a.1,PrimitiveIncrement.supply b.1 w.1⟩
  have S := PiecewiseMesh.supply.mpr
    ⟨PrimitiveIncrement.supply w.1 a.1,PrimitiveIncrement.supply a.1 w.1⟩
  have Z := NamedGraph.trans T ⟨F.2,F.1⟩ (NamedGraph.trans S ⟨h.2,h.1⟩ E)
  exact ZeroDerivativeUniform0430.cancel (NamedGraph.trans (PrimitiveIncrement.supply a.1 a.1) Z (zeroFamily a))

theorem sameWithEarlierAnchor {G R : Graph} {l u : Value} {X Y U V W : Point}
    (D : UniformRelation G R l u) (RS : Supported R l u) (HX : HeightWindow l u X)
    (HY : HeightWindow l u Y) (XY : less Y X) (S : RationalSupport G Y X)
    (XU : R X U) (XV : R X V) (YW : R Y W) : CutHost.Same U V := by
  have P := RelationalPrimitive0430.ready D RS HY HX XY S YW XU
  have Q := RelationalPrimitive0430.ready D RS HY HX XY S YW XV
  have F := rightCancel (RealGrid.ready U) (RealGrid.ready V) (RealGrid.ready W)
    (NamedGraph.trans P.1.1 ⟨P.2.2,P.2.1⟩ Q.2)
  intro p
  have B := FixedSorted.both (RealGrid.supply U) (RealGrid.supply V) F p
  exact ⟨((RealGrid.tests U p).1.symm.trans B.1).trans (RealGrid.tests V p).1,
    ((RealGrid.tests U p).2.symm.trans B.2).trans (RealGrid.tests V p).2⟩

/-- On a nondegenerate window with supplies, even the primitive relation
    is single-valued. Its input need not be a function. -/
theorem singleValued {G R : Graph} {l u : Value} {X U V : Point}
    (D : UniformRelation G R l u) (RS : Supported R l u)
    (G0 : Supported G l u) (LU : less (CutHost.rat l) (CutHost.rat u))
    (HX : HeightWindow l u X) (XU : R X U) (XV : R X V) : CutHost.Same U V := by
  have H {A B : Point} (HA : HeightWindow l u A) (HB : HeightWindow l u B) :
      RationalSupport G A B :=
    fun t AP PB => G0 (CutHost.rat t)
      ⟨fun L => HA.1 (CutHost.trans AP L),fun W => HB.2 (CutHost.trans W PB)⟩
  rcases CutHost.cotrans LU X with L|P
  · have LL : HeightWindow l u (CutHost.rat l) :=
      ⟨fun C => CutHost.asymm C C,CutHost.asymm LU⟩
    obtain ⟨W,W0⟩ := RS _ LL
    exact sameWithEarlierAnchor D RS HX LL L (H LL HX) XU XV W0
  · have UU : HeightWindow l u (CutHost.rat u) :=
      ⟨CutHost.asymm LU,fun C => CutHost.asymm C C⟩
    obtain ⟨W,W0⟩ := RS _ UU
    exact sameWithLaterAnchor D RS HX UU P (H HX UU) XU XV W0

#print axioms leftCancel
#print axioms rightCancel
#print axioms sameWithLaterAnchor
#print axioms singleValued
end CoefficientPole.RelationalOutputUnique0430
