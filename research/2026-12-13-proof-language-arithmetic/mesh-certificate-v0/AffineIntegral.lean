import WindowComplete
import AffineGraph
set_option autoImplicit false
namespace AffineIntegral
open ModulusZone RelationalTail WindowAddition

theorem input (s t : Int) (a b : Value) :
    WindowComplete.InnerSupply (AffineGraph.graph s t) a b := by
  intro x _ _
  obtain ⟨y,h⟩ := AffineGraph.supply s t x
  exact ⟨y,AdjacentSplice.includes h⟩

theorem cut (s t : Int) (a b : Value) (ab : a.v*b.d≤b.v*a.d) :
    CutShape.IsCut (window (AffineGraph.graph s t) a b) :=
  WindowComplete.window_cut (AffineGraph.lip s t) ab (input s t a b)

theorem adjacent (s t : Int) (a b c p : Value)
    (ab : a.v*b.d≤b.v*a.d) (bc : b.v*c.d≤c.v*b.d) :
    let G := AffineGraph.graph s t
    (Lower (window G a c) p ↔ ∃ q r, Lower (window G a b) q ∧
      Lower (window G b c) r ∧ RelationalTail.lt p (plus q r)) ∧
    (Upper (window G a c) p ↔ ∃ q r, Upper (window G a b) q ∧
      Upper (window G b c) r ∧ RelationalTail.lt (plus q r) p) :=
  WindowComplete.adjacent (AffineGraph.lip s t) ab bc (input s t a b) (input s t b c) p

#print axioms input
#print axioms cut
#print axioms adjacent
end AffineIntegral
