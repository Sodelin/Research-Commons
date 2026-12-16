import TernarySecantGuard0215
import QuotientMeshResult
set_option autoImplicit false
namespace CoefficientPole.RationalDerivativeFTC0220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedGraph (Agree constant)
open DerivativeSeriesChart0155 (Chart)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots evalSlots)
open FiniteHornerDerivative (derivative)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open WindowSlope (le)
open EndpointMotion (add)
open OrientedCut (neg)
open FreeSeam (Block)
open SignedOrderCore (oneRep)
local notation "M" => RealLinear.mul

private theorem dispSame {x u v : Value} (E : Same u v) : Same (disp x u) (disp x v) :=
  carryAdd E rfl

private theorem quotientSame (p q : Row) (l k : Nat) (x : Value) {u v : Value}
    (E : Same u v) : Same (quotient (suffix p l) (suffix q k) x u) (quotient (suffix p l) (suffix q k) x v) := by
  have F (r : Row) (i : Nat) : Same (suffix r i x u) (suffix r i x v) :=
    same_trans (evalSlots r i x u).symm
      (same_trans (HornerRecentering1130.eval_respects (dispSame (x:=x) E) _) (evalSlots r i x v))
  exact prod (F p l) (WindowPacket.inv_same (F q k))

private theorem diagonalSame (p q : Row) (l k : Nat) (x : Value) {u v : Value}
    (E : Same u v) : Same (OffCenterQuotientSecant0200.read p q l k x u u)
      (OffCenterQuotientSecant0200.read p q l k x v v) := by
  refine same_trans (OffCenterQuotientSecant0200.diagonal p q l k x u)
    (same_trans ?_ (OffCenterQuotientSecant0200.diagonal p q l k x v).symm)
  change Same (HornerQuotientSecant0200.deriv (slots p l x) (slots q k x) (disp x u))
    (HornerQuotientSecant0200.deriv (slots p l x) (slots q k x) (disp x v))
  have F (A : List Value) := HornerRecentering1130.eval_respects (dispSame (x:=x) E) A
  exact prod (carryAdd (prod (F _) (F _)) (WindowPacket.neg_same (prod (F _) (F _))))
    (WindowPacket.inv_same (prod (F _) (F _)))

/-- The rational local packet uses the actual quotient read and secant;
    mesh precision follows from the independently compiled ternary modulus. -/
def packet (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b) :
    WindowPacket.Packet a b where
  val := quotient (suffix p l) (suffix q k) x
  sec := OffCenterQuotientSecant0200.read p q l k x
  respect := quotientSame p q l k x
  diagonal := diagonalSame p q l k x
  change := fun y z Y Z => TernarySecantGuard0215.exactFromChart p q l k H x y z WX Y Z
  modulus := by
    intro j J
    obtain ⟨i,I,T⟩ := (TernarySecantGuard0215.secantControl p q l k H).near j J
    obtain ⟨m,Me⟩ := oneRep I
    change i=Int.ofNat m+1 at Me
    refine ⟨m,fun y z v w Y Z V W HY HZ => ?_⟩
    rw [←Me] at HY HZ
    exact T x y z x v w WX Y Z WX V W (CanonicalSecant.same_near I rfl) HY HZ

def graph (p q : Row) (l k : Nat) (x y v : Value) : Prop :=
  Same (CompletedActualDerivative0200.actual p q l k x y) v

theorem graphEq (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b) :
    WindowPacket.G (packet p q l k H x WX) = graph p q l k x := by
  funext y v
  apply propext
  have E := OffCenterQuotientSecant0200.diagonal p q l k x y
  exact ⟨same_trans E.symm,same_trans E⟩

/-- Every sufficiently fine mesh of the rational derivative gives its
    exact endpoint increment to the requested tolerance. -/
theorem uniform (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b) (t : Int) (T : 0<t) :
    ∃ e : Int, 0<e ∧ ∀ i, e≤i → ∀ u v z, le a u → le v b →
      Block (graph p q l k x) a b i u v z →
      Near t z (add (quotient (suffix p l) (suffix q k) x v) (neg (quotient (suffix p l) (suffix q k) x u))) := by
  have E := PacketMeshExact.uniform (packet p q l k H x WX) t T
  rwa [graphEq p q l k H x WX] at E

theorem ordinary (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b) :
    Agree (OrdinaryTag.ordinary (graph p q l k x) a b)
      (constant (add (quotient (suffix p l) (suffix q k) x b) (neg (quotient (suffix p l) (suffix q k) x a)))) := by
  have E := QuotientMeshResult.ordinary (packet p q l k H x WX)
  rwa [graphEq p q l k H x WX] at E

#print axioms packet
#print axioms uniform
#print axioms ordinary
theorem dense (p q : Row) (l k : Nat) (x a b : Value) :
    RationalDensity.Dense (graph p q l k x) a b :=
  fun t _ _ AT TB L U => ⟨t,CompletedActualDerivative0200.actual p q l k x t,AT,TB,L,U,rfl⟩

/-- Nonvacuity: on every positive-width chart interval actual rational
    derivative tags supply an ordinary sum at every precision. -/
theorem ordinarySupply (p q : Row) (l k : Nat) (x : Value) {a b : Value}
    (AB : CutAudit.lt a b) : Supply (OrdinaryTag.ordinary (graph p q l k x) a b) :=
  OrdinaryTag.supply.mpr ⟨AB,dense p q l k x a b⟩

/-- Includes zero-width charts in the existing all-width formulation. -/
theorem allWidth (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b) (AB : le a b) :
    GaugeOrdinary.Conclusion (WindowPacket.P (packet p q l k H x WX)) (graph p q l k x) a b := by
  have E := WindowPacket.ordinary (packet p q l k H x WX) AB
  rwa [graphEq p q l k H x WX] at E

#print axioms ordinarySupply
#print axioms allWidth
end CoefficientPole.RationalDerivativeFTC0220
