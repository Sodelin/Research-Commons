import OrderFreeValueCocycle0255
set_option autoImplicit false
namespace CoefficientPole.OrderFreeFoldSeams0315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open DerivativeSeriesChart0155 (Chart)
open WindowSlope (le)
open CompletedQuotientMesh0245 (increment)
open OrientedValueIntegral0250 (finiteReady)
open OrderFreeValueIntegral0255 (integral complete agreesOriented)
open PiecewiseMesh (pair)

theorem recode (p q : Row) (l k : Nat) {a b : Value} {X X' U U' V V' : Family}
    {s P N s' P' N' : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (C' : Chart p q l k a b X' s' P' N')
    (HU : Center a b U) (HU' : Center a b U') (HV : Center a b V) (HV' : Center a b V')
    (AX : Agree X X') (AU : Agree U U') (AV : Agree V V') :
    Agree (integral p q l k a b X U V) (integral p q l k a b X' U' V') := by
  have F := (complete p q l k O C HU HV).2.2
  have G := (complete p q l k O C' HU' HV').2.2
  have SU (m : Nat) : Supply (increment p q l k m a b X U V) :=
    PrimitiveIncrement.supply (finiteReady p q l k m O C HV).1 (finiteReady p q l k m O C HU).1
  have H (m : Nat) : Agree (increment p q l k m a b X' U' V') (increment p q l k m a b X U V) := by
    have E := CompletedTaylorCleared0055.evalControl (IntegratedTaylorJet0245.rowControl p q l k m C)
      CompletedTaylorCleared0055.dispControl
    exact PrimitiveIncrement.congr
      (NamedBivariatePolynomial0030.congr E C'.1.1 C.1.1 HV'.1 HV.1 ⟨AX.2,AX.1⟩ ⟨AV.2,AV.1⟩)
      (NamedBivariatePolynomial0030.congr E C'.1.1 C.1.1 HU'.1 HU.1 ⟨AX.2,AX.1⟩ ⟨AU.2,AU.1⟩)
  exact CofinalCompletedLimitUnique0120.unique
    (fun m => ⟨m,Nat.le_refl _,PrimitiveIncrement.supply
      (finiteReady p q l k m O C' HV').1 (finiteReady p q l k m O C' HU').1⟩)
    (CompletedQuotientMeshSeams0245.changeSource SU H F) G

theorem pairAgree {A B C D : Family} (AS : Supply A) (BS : Supply B) (CS : Supply C) (DS : Supply D)
    (AC : Cauchy A) (BC : Cauchy B) (CC : Cauchy C) (DC : Cauchy D)
    (E : Agree A C) (F : Agree B D) : Agree (pair A B) (pair C D) := by
  have U := PiecewiseMesh.supply.mpr ⟨AS,BS⟩
  have V := PiecewiseMesh.supply.mpr ⟨CS,DS⟩
  have P := PiecewiseMesh.close AC BC
  have Q := PiecewiseMesh.close CC DC
  apply (RelationalTail.same_iff U V P Q).mpr
  intro w
  rw [(PiecewiseMesh.addition U P w).1,(PiecewiseMesh.addition V Q w).1]
  have L := fun x => (FixedSorted.both AS CS E x).1
  have R := fun x => (FixedSorted.both BS DS F x).1
  constructor <;> rintro ⟨x,y,X,Y,Z⟩
  · exact ⟨x,y,(L x).mp X,(R y).mp Y,Z⟩
  · exact ⟨x,y,(L x).mpr X,(R y).mpr Y,Z⟩

/-- Once two source segments are compared to their image integrals in the
    same guarded chart, the seam may overshoot both endpoints. No order,
    separation, or injectivity on the image path is needed for gluing. -/
theorem glue (p q : Row) (l k : Nat) {a b : Value} {X U V W A B : Family}
    {s P N : Int} (O : le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (HW : Center a b W)
    (AS : Supply A) (AC : Cauchy A) (BS : Supply B) (BC : Cauchy B)
    (E : Agree A (integral p q l k a b X U V)) (F : Agree B (integral p q l k a b X V W)) :
    Agree (pair A B) (integral p q l k a b X U W) := by
  obtain ⟨LS,LC,_⟩ := complete p q l k O C HU HV
  obtain ⟨RS,RC,_⟩ := complete p q l k O C HV HW
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨LS,RS⟩)
    (pairAgree AS BS LS RS AC BC LC RC E F)
    (OrderFreeValueCocycle0255.seam p q l k O C HU HV HW).1

theorem fold (p q : Row) (l k : Nat) {a b : Value} {X U V W A B : Family}
    {s P N : Int} (O : le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (HW : Center a b W)
    (AS : Supply A) (AC : Cauchy A) (BS : Supply B) (BC : Cauchy B)
    (E : Agree A (integral p q l k a b X U V)) (F : Agree B (integral p q l k a b X V W))
    (K : Agree U W) : Agree (pair A B) (constant (MovingWindow.atom 0)) :=
  NamedGraph.trans (complete p q l k O C HU HW).1 (glue p q l k O C HU HV HW AS AC BS BC E F)
    (agreesOriented p q l k O C HU HW (.zero K))

#print axioms recode
#print axioms pairAgree
#print axioms glue
#print axioms fold
end CoefficientPole.OrderFreeFoldSeams0315
