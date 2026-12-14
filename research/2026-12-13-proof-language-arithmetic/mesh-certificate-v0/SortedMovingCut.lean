import CompletedMovingWindow
import SortedEndpointNames
set_option autoImplicit false
namespace SortedMovingCut
open ModulusZone RelationalTail

def name (D : Value → Prop) (G : Value → Value → Prop) (A B : Family) : Family :=
  OrderedNames.readout D (MovingWindow.witness G) A B

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int} {A B C E : Family}

private theorem available {F : Family} (s : OrderedNames.Available D F) : Supply F :=
  fun n => let ⟨x,h,_⟩ := s n; ⟨x,h⟩

theorem supply (r : MovingWindow.Regular D G M)
    (a : OrderedNames.Available D A) (b : OrderedNames.Available D B) :
    Supply (name D G A B) := by
  apply OrderedNames.supply a b
  intro x y dx dy ord n
  obtain ⟨s,c,_⟩ := r x y dx dy ord
  obtain ⟨z,h⟩ := MovingWindow.supply s c n
  exact ⟨z,n,Nat.le_refl _,h⟩

theorem cut (r : MovingWindow.Regular D G M) (hm : 0<M)
    (a : OrderedNames.Available D A) (b : OrderedNames.Available D B)
    (ca : Cauchy A) (cb : Cauchy B) (ab : Below A B) : CutShape.IsCut (name D G A B) :=
  CutShape.cut (supply r a b) (OrderedNames.cauchy (MovingWindow.envelope r hm)
    ca cb ab (available a) (available b))

theorem agree (r : MovingWindow.Regular D G M) (hm : 0<M)
    (a : OrderedNames.Available D A) (b : OrderedNames.Available D B)
    (c : OrderedNames.Available D C) (d : OrderedNames.Available D E)
    (ca : Cauchy A) (cb : Cauchy B) (cc : Cauchy C) (cd : Cauchy E) (ab : Below A B) (ce : Below C E)
    (ac : NamedGraph.Agree A C) (bd : NamedGraph.Agree B E) :
    NamedGraph.Agree (name D G A B) (name D G C E) :=
  OrderedNames.congr (MovingWindow.envelope r hm) ca cb cc cd ab ce
    (available a) (available b) (available c) (available d) ac bd

#print axioms supply
#print axioms cut
#print axioms agree
end SortedMovingCut
