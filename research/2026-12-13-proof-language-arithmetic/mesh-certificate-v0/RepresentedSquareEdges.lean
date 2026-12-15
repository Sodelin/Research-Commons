import RepresentedSquarePoint
set_option autoImplicit false
namespace RepresentedSquareEdges
open ModulusZone (Value)
open CutHost (Point less)
open RealGrid (guess)
open RelationalTail (Late)
open SquareTaggedTransport (sq)
open RepresentedSquarePoint (point InUnit bounded)
open MovingWindow (atom)
open RealWindow (Span)
open NamedWindowTransfer (from_late)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
variable {X Y : Point}

theorem eventually (h : InUnit X) (n : Nat) :
    ∃ m, ∀ u, Late (guess X) m u → bounded u → Late (guess (point X h)) n (sq u) := by
  obtain ⟨m,e⟩ := RepresentedAffinePullCut.eventually_guess
    (RepresentedSquarePoint.ready h).1 (RepresentedSquarePoint.guess_exact h) n
  exact ⟨m,fun x p q=>e _ (RepresentedSquarePoint.late.mpr ⟨x,from_late p q,rfl⟩)⟩

theorem membership (p : Span (atom 1) (atom 2) X Y) : InUnit X ∧ InUnit Y := by
  have t := p.2.1
  constructor
  · refine ⟨p.1,fun q b=>?_⟩
    exact CutHost.right.mp (CutHost.trans t (CutHost.right.mpr (p.2.2 q b)))
  · refine ⟨fun q a=>?_,p.2.2⟩
    exact CutHost.left.mp (CutHost.trans (CutHost.left.mpr (p.1 q a)) t)

theorem span (h : InUnit X) (b : InUnit Y) (e : less X Y) :
    Span (atom 1) (atom 4) (point X h) (point Y b) :=
  ⟨(RepresentedSquarePoint.inside h).1,RepresentedSquarePoint.preserves h b e,
    (RepresentedSquarePoint.inside b).2⟩

#print axioms eventually
#print axioms membership
#print axioms span
end RepresentedSquareEdges
