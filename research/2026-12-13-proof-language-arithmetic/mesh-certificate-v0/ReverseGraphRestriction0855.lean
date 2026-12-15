import ReverseWindow
import RelationalIncrementFTC
import RepresentedEditFTC
set_option autoImplicit false
namespace ReverseGraphRestriction0855
open ModulusZone (Value)
open RelationalTail WindowAddition ReverseWindow
open CoordinateStocks ArbitraryTag AdjacentSplice
variable {G H : Value → Value → Prop} {a b : Value} {F : Family}

def Included (G H : Value → Value → Prop) := ∀ x y, G x y → H x y

private theorem sat (inc : Included G H) : Included (Sat G) (Sat H) := by
  rintro x y ⟨v,w,h,p,q⟩
  exact ⟨v,w,inc v w h,p,q⟩

def table (inc : Included G H) {p : Native} (A : Table (Sat G) p) :
    Table (Sat H) p :=
  ⟨A.S,A.pos,A.h,A.tag,A.val,A.inside,A.mesh,fun i hi => sat inc _ _ (A.valid i hi)⟩

theorem remainder (inc : Included G H) (r : Remainder H a b F) :
    Remainder G a b F := by
  intro j hj
  obtain ⟨n,h⟩ := r j hj
  exact ⟨n,fun p pa pb A fine m => h p pa pb (table inc A) fine m⟩

theorem late (inc : Included G H) {n : Nat} {v : Value} (p : Late (window G a b) n v) :
    Late (window H a b) n v := by
  obtain ⟨i,ni,S,l,r,A,f,e⟩ := p
  exact ⟨i,ni,S,l,r,table inc A,f,e⟩

/-- A small reference graph supplies the reverse FTC certificate. Added
    readings need only preserve Cauchy convergence, not any local remainder law. -/
theorem recover (inc : Included G H) (ab : WindowSlope.le a b)
    (r : Remainder G a b F) (c : Cauchy F)
    (s : Supply (window G a b)) (h : Cauchy (window H a b)) :
    NamedGraph.Agree (window H a b) F := by
  have sg : Cauchy (window G a b) := by
    intro k hk
    obtain ⟨n,p⟩ := h k hk
    exact ⟨n,fun u v hu hv => p u v (late inc hu) (late inc hv)⟩
  have sh : Supply (window H a b) := by
    intro n
    obtain ⟨v,p⟩ := s n
    exact ⟨v,late inc p⟩
  have e := RepresentedEditFTC.matching ⟨s,sg⟩ ⟨sh,h⟩ (fun _ _ => late inc)
  exact NamedGraph.trans s ⟨e.2,e.1⟩ (agree ab r c)

theorem recover_cut (inc : Included G H) (ab : WindowSlope.le a b)
    (r : Remainder G a b F) (c : Cauchy F)
    (s : Supply (window G a b)) (h : Cauchy (window H a b)) :
    CutShape.IsCut (window H a b) ∧
      ∀ p, (Lower (window H a b) p ↔ Lower F p) ∧
        (Upper (window H a b) p ↔ Upper F p) := by
  have sh : Supply (window H a b) := by
    intro n
    obtain ⟨v,p⟩ := s n
    exact ⟨v,late inc p⟩
  exact ⟨CleanCut.cut sh h, FixedSorted.both sh (RelationalIncrementFTC.increment_supply r s) (recover inc ab r c s h)⟩

#print axioms recover_cut
#print axioms remainder
#print axioms late
#print axioms recover
end ReverseGraphRestriction0855
