import TernaryRationalCell0220
import RationalDerivativeFTC0220
import WidthRemainderFTC
set_option autoImplicit false
namespace CoefficientPole.TernaryRationalLocalWidth0220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open DerivativeSeriesChart0155 (Chart)
open AdjacentSplice (Same same_trans)
open GaugeLedger (unit)
open OrientedCut (neg)
open EndpointMotion (add)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open OffCenterQuotientSecant0200 (read)
open CompletedActualDerivative0200 (actual)
open RationalDerivativeFTC0220 (graph)
open GaugeReplay (carryArea carryAdd carryLe)

theorem dense (p q : Row) (l k : Nat) (x a b : Value) :
    RationalDensity.Dense (graph p q l k x) a b := by
  intro t l' u' AT TB LT TU
  exact ⟨t,actual p q l k x t,AT,TB,LT,TU,rfl⟩

/-- The exact secant and width-scaled tag error give the two LocalWidth
    brackets on any subinterval of the original chart. -/
theorem onWindow (p q : Row) (l k : Nat) {a b c d : Value}
    {X : Family} {s P N : Int} (H : Chart p q l k a b X s P N)
    (x : Value) (WX : InWindow x a b) (AC : le a c) (DB : le d b) :
    WidthRemainderFTC.LocalWidth (quotient (suffix p l) (suffix q k) x) (graph p q l k x) c d := by
  intro e E
  obtain ⟨m,M,T⟩ := TernaryRationalCell0220.cell p q l k H E
  refine ⟨m,M,fun y z t w CY ZD YZ F YT TZ GW => ?_⟩
  have Y0 := Spike.Stack.transV AC CY
  have Z1 := Spike.Stack.transV ZD DB
  have YZ' := SignedOrderCore.weak YZ
  have WY : InWindow y a b := ⟨Y0,Spike.Stack.transV YZ' Z1⟩
  have WZ : InWindow z a b := ⟨Spike.Stack.transV Y0 YZ',Z1⟩
  let A := area y z (actual p q l k x t)
  let C := area y z (add (read p q l k x y z) (neg (actual p q l k x t)))
  let W := area y z (unit E)
  let I := CompletedPacket.increment (quotient (suffix p l) (suffix q k) x) y z
  obtain ⟨⟨L,R⟩,J⟩ := T x y z t WX WY WZ YZ YT TZ F
  have J' : Same (add I (neg C)) A := by
    apply same_trans (carryAdd J.symm rfl)
    change Same (add (add A C) (neg C)) A
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  have RW : Same A (area y z w) := carryArea rfl rfl GW
  have W0 : W = area y z (LengthWeightedGrid.inverse_rank e E) := rfl
  rw [←W0]
  exact ⟨carryLe (same_trans J' RW) rfl (Spike.Stack.monotone I R),
    carryLe J (carryAdd RW rfl) (Spike.Stack.monotone A L)⟩

theorem localWidth (p q : Row) (l k : Nat) {a b : Value}
    {X : Family} {s P N : Int} (H : Chart p q l k a b X s P N)
    (x : Value) (WX : InWindow x a b) :
    WidthRemainderFTC.LocalWidth (quotient (suffix p l) (suffix q k) x) (graph p q l k x) a b :=
  onWindow p q l k H x WX (SignedOrderCore.refl _) (SignedOrderCore.refl _)

#print axioms dense
#print axioms onWindow
#print axioms localWidth
end CoefficientPole.TernaryRationalLocalWidth0220
