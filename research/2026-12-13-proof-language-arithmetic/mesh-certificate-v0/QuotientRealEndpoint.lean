import NamedWindowTransfer
import QuotientMeshResult
import CleanQuotientNamedCut
set_option autoImplicit false
namespace QuotientRealEndpoint
open ModulusZone (Value)
open CutHost (Point)
open CutAudit (lt)
open RelationalTail (Family Lower Upper Supply Cauchy)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open RealGrid (guess)
open RealWindow (Span readings)
open RationalProgram (Away)
open FiniteHornerModulus (eval)
open SignedOrderCore PairArithmetic
variable {a b : Value} {X Y : Point} {n : Int}

def change (a b : Value) (cs ds : List Value) (X Y : Point) : Family :=
  PrimitiveIncrement.difference (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess Y))
    (NamedQuotient.name a b (QuotientPacket.val cs ds) (guess X))

theorem centers (s : Span a b X Y) : Center a b (guess X) ∧ Center a b (guess Y) :=
  ⟨⟨(RealGrid.ready X).1,(RealGrid.ready X).2,fun q hq => RealGrid.lower (s.1 q hq),
      fun q hq => RealGrid.upper (CutHost.right.mp (CutHost.trans s.2.1 (CutHost.right.mpr (s.2.2 q hq))))⟩,
   ⟨(RealGrid.ready Y).1,(RealGrid.ready Y).2,
      fun q hq => RealGrid.lower (CutHost.left.mp (CutHost.trans (CutHost.left.mpr (s.1 q hq)) s.2.1)),
      fun q hq => RealGrid.upper (s.2.2 q hq)⟩⟩

theorem endpoint (cs ds : List Value) (ab : lt a b) (hn : 0<n)
    (h : ∀ x, InWindow x a b → Away n (eval x ds)) (s : Span a b X Y) (q : Value) :
    (Lower (readings (QuotientPacket.slope cs ds) a b X Y) q ↔ Lower (change a b cs ds X Y) q) ∧
    (Upper (readings (QuotientPacket.slope cs ds) a b X Y) q ↔ Upper (change a b cs ds X Y) q) := by
  have r := (QuotientMeshResult.result cs ds ab hn h).2.2.1 X Y s
  have c := centers s
  have sx := NamedQuotient.supply (weak ab) c.1 (QuotientPacket.val cs ds)
  have sy := NamedQuotient.supply (weak ab) c.2 (QuotientPacket.val cs ds)
  exact QuotientNamedCut.same_cuts r.1 (PrimitiveIncrement.supply sy sx)
    (NamedWindowTransfer.completed_quotient cs ds hn h s) q

theorem checked (cs ds : List Value) (ab : lt a b) {s : RationalProgram.Tree}
    (ok : RationalProgram.verify a b s (.recip n (QuotientPacket.expression ds)) = true) :
    RationalProgram.Result (QuotientPacket.slope cs ds) a b ∧
    ∀ X Y, Span a b X Y → ∀ q : Value,
      (Lower (readings (QuotientPacket.slope cs ds) a b X Y) q ↔ Lower (change a b cs ds X Y) q) ∧
      (Upper (readings (QuotientPacket.slope cs ds) a b X Y) q ↔ Upper (change a b cs ds X Y) q) := by
  obtain ⟨_,hp,p⟩ := RationalProgram.sound ok
  have h (x : Value) (hx : InWindow x a b) : Away n (eval x ds) := by
    rw [←QuotientPacket.expression_eval]
    exact p x hx
  exact ⟨QuotientMeshResult.result cs ds ab hp h,fun _ _ span q => endpoint cs ds ab hp h span q⟩

#print axioms centers
#print axioms endpoint
#print axioms checked
end QuotientRealEndpoint
