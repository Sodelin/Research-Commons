import FixedWindow
import SortedMovingCut
set_option autoImplicit false
namespace FixedSorted
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic
open WindowAddition MovingWindow NamedGraph OrderedNames

variable {G : Value → Value → Prop} {D : Value → Prop} {a b : Value}
variable {F H A B : Family} {M : Int}

private theorem upper_move {p : Value} (s : Supply F) (h : Below H F) (a : Upper F p) :
    Upper H p := by
  obtain ⟨k,t,n,f⟩ := a
  obtain ⟨m,g⟩ := h (2*k) (mulPos (positive 1) t)
  obtain ⟨x,w⟩ := s (n+m)
  exact ⟨2*k,mulPos (positive 1) t,m,fun y z =>
    (RelationalTail.split (f x (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_left
      (g y x z (lower_cutoff (Nat.le_add_left _ _) w))⟩

theorem both (s : Supply F) (t : Supply H) (h : Agree F H) (p : Value) :
    (Lower F p ↔ Lower H p) ∧ (Upper F p ↔ Upper H p) :=
  ⟨⟨lower_transfer s h.1,lower_transfer t h.2⟩,⟨upper_move s h.2,upper_move t h.1⟩⟩

private theorem avail (t : Available D F) : Supply F := by
  intro n
  obtain ⟨x,h,_⟩ := t n
  exact ⟨x,h⟩

theorem restrict (r : Regular D G M) (hm : 0<M)
    (da : D a) (db : D b) (ab : le a b)
    (sa : Available D A) (sb : Available D B)
    (ca : Cauchy A) (cb : Cauchy B) (ord : Below A B)
    (l : Agree A (constant a)) (u : Agree B (constant b)) (p : Value) :
    (Lower (SortedMovingCut.name D G A B) p ↔ Lower (window G a b) p) ∧
    (Upper (SortedMovingCut.name D G A B) p ↔ Upper (window G a b) p) := by
  obtain ⟨s,c,_⟩ := r a b da db ab
  have i := NamedGraph.trans (avail sa) (low_same ca ord) l
  have j := NamedGraph.trans (avail sb) (high_same cb ord) u
  have h := CompletedMovingWindow.agree r hm i j
  have t := FixedWindow.inhabited da db ab s c
  exact both (SortedMovingCut.supply r sa sb) s
    (NamedGraph.trans t h (FixedWindow.agreement s c)) p

#print axioms both
#print axioms restrict
end FixedSorted
