import SquareListGuard1955
import SquareListMargin2000
import EquivalentGuard1955
import EvenTail1955
set_option autoImplicit false

namespace CoefficientPole.StructuralOrdinary
open ModulusZone (Value)
open WindowSlope (le)
open AdjacentSplice (Same)
open RationalProgram (Form Tree eval)
open MovingWindow (atom)

theorem fromAlias {a b : Value} {tested : Form} {k : Int} (cs ds : List Value)
    (ab : le a b) (S : RationalProgram.Safe a b (.recip k tested))
    (E : ∀ x, Same (eval tested x) (eval (QuotientPacket.expression ds) x)) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs ds) (QuotientPacket.slope cs ds) a b := by
  apply QuotientPacket.ordinary cs ds ab S.2.1
  intro x hx
  rw [←QuotientPacket.expression_eval]
  exact SquarefreeGuardTransfer.same_away S.2.1 (E x) (S.2.2 x hx)

theorem treeAlias {a b : Value} {k : Int} (cs ds : List Value) (ab : le a b)
    (C : EquivalentGuard.Certificate a b (QuotientPacket.expression ds) k) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs ds) (QuotientPacket.slope cs ds) a b :=
  fromAlias cs ds ab (RationalProgram.sound C.accepts) C.agrees

theorem checkedSquares {a b c : Value} {fs : List Form} {s : Tree} (cs ds : List Value)
    (ab : le a b) (H : SquareListGuard.check a b c fs s = true)
    (E : ∀ x, Same (eval (SquareListGuard.denom c fs) x)
      (eval (QuotientPacket.expression ds) x)) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs ds) (QuotientPacket.slope cs ds) a b :=
  fromAlias cs ds ab (SquareListGuard.sound H) E

theorem fromNumericSquares {a b c : Value} {k : Int} {fs : List Form} (cs ds : List Value)
    (ab : le a b) (K : 0<k) (H : SquareListMargin.check c k = true)
    (E : ∀ x, Same (eval (SquareListGuard.denom c fs) x)
      (eval (QuotientPacket.expression ds) x)) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs ds) (QuotientPacket.slope cs ds) a b := by
  apply QuotientPacket.ordinary cs ds ab K
  intro x _
  rw [←QuotientPacket.expression_eval]
  exact SquarefreeGuardTransfer.same_away K (E x) (SquareListMargin.sound H x fs)

theorem quadratic (cs : List Value) {a b : Value} (ab : le a b) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs [atom 1,atom 0,atom 1])
      (QuotientPacket.slope cs [atom 1,atom 0,atom 1]) a b :=
  checkedSquares cs _ ab (c:=atom 1) (fs:=[.input]) (s:=.leaf) (by rfl)
    CompactQuadraticAlias.exact

theorem evenNoMesh (a b c : Value) (cs ds : List Value)
    (ab : le a b) (C : 0<c.v) (H : ∀ d ∈ ds, 0≤d.v) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (c::EvenTail.tail ds))
      (QuotientPacket.slope cs (c::EvenTail.tail ds)) a b :=
  QuotientPacket.ordinary cs _ ab c.pos (fun x _ => EvenTail.margin x c ds C H)

example (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs [atom 1,atom 0,atom 1])
      (QuotientPacket.slope cs [atom 1,atom 0,atom 1]) (atom (-2)) (atom 2) :=
  quadratic cs (by decide)

#eval SquareListGuard.check (atom (-2)) (atom 2) (atom 1) [.input] .leaf
#print axioms fromAlias
#print axioms checkedSquares
#print axioms fromNumericSquares
#print axioms quadratic
#print axioms evenNoMesh
end CoefficientPole.StructuralOrdinary
