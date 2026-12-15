import RepresentedWindowPadding
set_option autoImplicit false
namespace RepresentedPaddingCriterion
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Late Supply Cauchy Below Sep lower_cutoff)
open NamedGraph (Agree constant)
open PiecewiseMesh (pair assemble)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic
open OrdinaryFreeSeam (Integrates)
open MovingWindow (atom)
open AdjacentSplice (Same)
variable {a b : Value} {H : Graph} {W X Y Z : Point}
private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))


theorem cancel_zero {F P : Family} (s : Supply F) (h : Below F (pair F P)) :
    Below (constant (atom 0)) P := by
  intro j hj
  obtain ⟨n,p⟩ := h j hj
  obtain ⟨x,l⟩ := s n
  refine ⟨n,?_⟩
  rintro _ y ⟨_,_,rfl⟩ q b
  have sx : Same (add (atom 0) x) x := by
    dsimp only [Same,add,AdjacentSplice.plus,atom]
    rw [timesComm x.v 1,Int.one_mul,zeroTimes,comm 0,Int.add_zero,Int.one_mul]
  have e := GaugeReplay.carrySep (show Same (add y x) (add y x) from rfl) sx
    ((FamilyFTC.shiftSep _ _ _ _).mpr b)
  rw [Spike.Stack.symV y x] at e
  exact p x (add x y) l (assemble l q) e

theorem exact (h : Integrates H a b) (p : Span a b W X) (c : Span a b X Y) (q : Span a b Y Z) :
    Below (readings H a b X Y) (readings H a b W Z) ↔
      Below (constant (atom 0)) (pair (readings H a b W X) (readings H a b Y Z)) := by
  constructor
  · intro b'
    have w : Span a b W Z := ⟨p.1,CutHost.trans p.2.1 (CutHost.trans c.2.1 q.2.1),q.2.2⟩
    have e := RepresentedWindowPadding.exact_padding h p c q
    exact cancel_zero (RealWindow.restriction h.1 h.2 c).1
      (chain (RealWindow.restriction h.1 h.2 w).1 b' e.2)
  · intro b'
    exact RepresentedWindowPadding.nested h h p c q
      (fun x y a' b' c'=>MixedCriterion.law (IntrinsicNamedAddition.restrict h a' b' c').1.2) b'

#print axioms cancel_zero
#print axioms exact
end RepresentedPaddingCriterion
