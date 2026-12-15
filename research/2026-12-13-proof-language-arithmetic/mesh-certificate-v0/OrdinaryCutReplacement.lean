import OrdinaryFreeSeam
set_option autoImplicit false
namespace OrdinaryCutReplacement
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Lower Upper Supply)
open CutShape (IsCut)

def SameTests (G H : Graph) (a b : Value) :=
  ∀ p, (Lower (ordinary G a b) p ↔ Lower (ordinary H a b) p) ∧
    (Upper (ordinary G a b) p ↔ Upper (ordinary H a b) p)

theorem transfer {G H : Graph} {a b : Value} (e : SameTests G H a b)
    (g : Integrates G a b) (h : Supply (ordinary H a b)) : Integrates H a b := by
  let x := g.2
  refine ⟨h, ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨p,l⟩ := x.inhabited_lower
    exact ⟨p,(e p).1.mp l⟩
  · obtain ⟨p,u⟩ := x.inhabited_upper
    exact ⟨p,(e p).2.mp u⟩
  · intro p q o l
    exact (e p).1.mp (x.closed_lower p q o ((e q).1.mpr l))
  · intro p q o u
    exact (e q).2.mp (x.closed_upper p q o ((e p).2.mpr u))
  · intro p l
    obtain ⟨q,o,l⟩ := x.rounded_lower p ((e p).1.mpr l)
    exact ⟨q,o,(e q).1.mp l⟩
  · intro p u
    obtain ⟨q,o,u⟩ := x.rounded_upper p ((e p).2.mpr u)
    exact ⟨q,o,(e q).2.mp u⟩
  · intro p q l u
    exact x.separated p q ((e p).1.mpr l) ((e q).2.mpr u)
  · intro p q o
    exact (x.located p q o).imp (e p).1.mp (e q).2.mp

theorem paired {a b c : Value} {G H J K : Graph} (ab : lt a b) (bc : lt b c)
    (g : Integrates G a b) (h : Integrates H a b)
    (j : Integrates J b c) (k : Integrates K b c)
    (e : SameTests G H a b) (f : SameTests J K b c) :
    SameTests (FreeSeam.glue b G J) (FreeSeam.glue b H K) a c := by
  intro p
  have l := OrdinaryFreeSeam.exact ab bc g j p
  have r := OrdinaryFreeSeam.exact ab bc h k p
  constructor
  · apply l.1.trans
    apply Iff.trans _ r.1.symm
    constructor
    · rintro ⟨x,y,px,py,o⟩
      exact ⟨x,y,(e x).1.mp px,(f y).1.mp py,o⟩
    · rintro ⟨x,y,px,py,o⟩
      exact ⟨x,y,(e x).1.mpr px,(f y).1.mpr py,o⟩
  · apply l.2.trans
    apply Iff.trans _ r.2.symm
    constructor
    · rintro ⟨x,y,px,py,o⟩
      exact ⟨x,y,(e x).2.mp px,(f y).2.mp py,o⟩
    · rintro ⟨x,y,px,py,o⟩
      exact ⟨x,y,(e x).2.mpr px,(f y).2.mpr py,o⟩

/-- Any exact local replacement, on a common finite subdivision, is a global
    replacement. Pointwise agreement of either graph is not required. -/
inductive Replacement : Graph → Graph → Value → Value → Prop
  | leaf {G H : Graph} {a b : Value} : lt a b →
    Integrates G a b → Supply (ordinary H a b) → SameTests G H a b → Replacement G H a b
  | join {G H J K : Graph} {a b c : Value} : Replacement G H a b → Replacement J K b c →
    Replacement (FreeSeam.glue b G J) (FreeSeam.glue b H K) a c

theorem finite {G H : Graph} {a b : Value} (r : Replacement G H a b) :
    lt a b ∧ Integrates G a b ∧ Integrates H a b ∧ SameTests G H a b := by
  induction r with
  | leaf ab g h s => exact ⟨ab,g,transfer s g h,s⟩
  | join _ _ l r =>
    obtain ⟨ab,g,h,e⟩ := l
    obtain ⟨bc,j,k,f⟩ := r
    have u := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨g,j⟩
    have v := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨h,k⟩
    exact ⟨(OrdinaryTag.supply.mp u.1).1,u,v,paired ab bc g h j k e f⟩

#print axioms transfer
#print axioms paired
#print axioms finite
end OrdinaryCutReplacement
