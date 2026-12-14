import OrientedCut
set_option autoImplicit false
namespace NamedOrientation
open ModulusZone RelationalTail

def backward (D : Value → Prop) (G : Value → Value → Prop) (A B : Family) :=
  OrientedCut.reverse (SortedMovingCut.name D G B A)

theorem backward_cut {D : Value → Prop} {G : Value → Value → Prop}
    {M : Int} {A B : Family} (r : MovingWindow.Regular D G M) (hm : 0<M)
    (a : OrderedNames.Available D A) (b : OrderedNames.Available D B)
    (ca : Cauchy A) (cb : Cauchy B) (ba : Below B A) : CutShape.IsCut (backward D G A B) := by
  have k := OrderedNames.cauchy (MovingWindow.envelope r hm) cb ca ba
    (fun n => let ⟨x,h,_⟩ := b n; ⟨x,h⟩) (fun n => let ⟨x,h,_⟩ := a n; ⟨x,h⟩)
  exact CutShape.cut (OrientedCut.supply (SortedMovingCut.supply r b a))
    (OrientedCut.cauchy k)

#print axioms backward_cut
end NamedOrientation
