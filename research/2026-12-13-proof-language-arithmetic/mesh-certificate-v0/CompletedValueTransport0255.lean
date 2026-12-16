import OrientedValueCocycle0250
import TubeUniqueness
set_option autoImplicit false
namespace CoefficientPole.CompletedValueTransport0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open OrientedJointQuotientFTC0225 (Orientation)
open OrientedValueIntegral0250 (read ready finiteReady)
open CompletedQuotientMesh0245 (increment)
open CompletedConvergenceAlias0110 (Converges)

theorem converges (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (D : Orientation U V) :
    Converges (fun m => increment p q l k m a b X U V) (read p q l k a b X D) := by
  intro j J
  obtain ⟨d,L⟩ := OrientedValueIntegral0250.uniform p q l k O C J
  exact ⟨d,fun m M => L m M U V HU HV D⟩

/-- The two chart centers and both endpoints may be independently recoded.
    Agreement of input families, not equality of raw samples, is enough. -/
theorem recode (p q : Row) (l k : Nat) {a b : Value} {X X' U U' V V' : Family}
    {s P N s' P' N' : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (C' : Chart p q l k a b X' s' P' N')
    (HU : Center a b U) (HU' : Center a b U') (HV : Center a b V) (HV' : Center a b V')
    (AX : Agree X X') (AU : Agree U U') (AV : Agree V V')
    (D : Orientation U V) (D' : Orientation U' V') :
    Agree (read p q l k a b X D) (read p q l k a b X' D') := by
  have F := converges p q l k O C HU HV D
  have G := converges p q l k O C' HU' HV' D'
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

/-- A shift of anchor changes primitive readings by one constant, but every
    two-point increment remains the same underlying interval integral. -/
theorem anchorDifference (p q : Row) (l k : Nat) {a b : Value} {X A U V : Family}
    {s P N : Int} (O : le a b) (C : Chart p q l k a b X s P N)
    (HA : Center a b A) (HU : Center a b U) (HV : Center a b V)
    (AU : Orientation A U) (AV : Orientation A V) (UV : Orientation U V) :
    Agree (PrimitiveIncrement.difference (read p q l k a b X AV) (read p q l k a b X AU))
      (read p q l k a b X UV) :=
  TubeSlope.subtract (ready p q l k O C HA HU AU) (ready p q l k O C HU HV UV)
    (ready p q l k O C HA HV AV)
    (fun t => ((OrientedValueCocycle0250.seam p q l k O C HA HU HV AU UV AV).2 t).1)

/-- Even independently represented centers and endpoints give the same
    increments after changing both the absolute anchor and raw names. -/
theorem anchorRecode (p q : Row) (l k : Nat) {a b : Value}
    {X X' A A' U U' V V' : Family} {s P N s' P' N' : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (C' : Chart p q l k a b X' s' P' N')
    (HA : Center a b A) (HA' : Center a b A') (HU : Center a b U) (HU' : Center a b U')
    (HV : Center a b V) (HV' : Center a b V')
    (HX : Agree X X') (HUU' : Agree U U') (HVV' : Agree V V')
    (AU : Orientation A U) (AV : Orientation A V) (UV : Orientation U V)
    (AU' : Orientation A' U') (AV' : Orientation A' V') (UV' : Orientation U' V') :
    Agree (PrimitiveIncrement.difference (read p q l k a b X AV) (read p q l k a b X AU))
      (PrimitiveIncrement.difference (read p q l k a b X' AV') (read p q l k a b X' AU')) := by
  have F := anchorDifference p q l k O C HA HU HV AU AV UV
  have G := anchorDifference p q l k O C' HA' HU' HV' AU' AV' UV'
  have H := recode p q l k O C C' HU HU' HV HV' HX HUU' HVV' UV UV'
  exact NamedGraph.trans (ready p q l k O C HU HV UV).1 F
    (NamedGraph.trans (ready p q l k O C' HU' HV' UV').1 H ⟨G.2,G.1⟩)

#print axioms recode
#print axioms anchorDifference
#print axioms anchorRecode
end CoefficientPole.CompletedValueTransport0255
