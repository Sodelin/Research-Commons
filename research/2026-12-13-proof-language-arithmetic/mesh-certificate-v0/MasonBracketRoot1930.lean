import MasonRepresentedZero1930
set_option autoImplicit false
namespace CoefficientPole.MasonBracketRoot
open ModulusZone (Value)
open MovingWindow (Near)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (readPacket coefficients)
open MasonSquarefreeSupport (support)
open MasonRawMultiplicityBasis (Basis)
open BracketRootInterface (Packet Name)
open RelationalTail (Late)
open GaugeReplay (carrySep)

theorem localContinuity (p : Row) (a b : Value) (k : Int) (K : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ x y : Value,
      WindowOscillation.InWindow x a b → WindowOscillation.InWindow y a b →
      Near m x y → Near k (read p x) (read p y) := by
  obtain ⟨M,MP,B⟩ := CubicTiltFTC.major a b
  obtain ⟨P,W⟩ := FiniteHornerModulus.continuity MP (coefficients p) K
  refine ⟨_,P,fun x y X Y N=>?_⟩
  have H := W x y (B x X) (B y Y) N
  have A := (readPacket p x).symm
  have D := (readPacket p y).symm
  exact ⟨fun e=>H.1 (carrySep A D e),fun e=>H.2 (carrySep D A e)⟩

theorem actual {p : Row} (B : Basis p.num) (P : Packet (read (support B))) :
    CutShape.IsCut (Name P) ∧ MasonRepresentedZero.IsZero (read p) (Name P) := by
  have H := LocalBracketRoot.root_on P
    (localContinuity (support B) (P.lo 0) (P.hi 0))
  exact MasonRepresentedZero.sameRepresentedRoot B
    (a:=P.lo 0) (b:=P.hi 0)
    ⟨0,fun _ X=>BracketRootInterface.late_bounds X⟩ H.1 H.2

#print axioms localContinuity
#print axioms actual
end CoefficientPole.MasonBracketRoot
