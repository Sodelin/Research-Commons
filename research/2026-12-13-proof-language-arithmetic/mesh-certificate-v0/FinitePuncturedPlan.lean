import PuncturedSeam
import OrdinaryCutReplacement
set_option autoImplicit false
namespace FinitePuncturedPlan
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)

/-- Positive rational windows, with independent bounded replacements at
    any seams of the finite subdivision. Empty replacements are allowed. -/
inductive Plan : Graph → Graph → Value → Value → Prop
  | leaf {G : Graph} {a b : Value} : lt a b → Integrates G a b → Plan G G a b
  | join {G H J K : Graph} {a b c : Value} (B : Value → Prop) :
      Plan G H a b → Plan J K b c → SeamSpike.Bounded B →
      Plan (FreeSeam.glue b G J) (PuncturedSeam.altered b H K B) a c

theorem exact {G H : Graph} {a b : Value} (p : Plan G H a b) :
    lt a b ∧ Integrates G a b ∧ Integrates H a b ∧ SameTests G H a b := by
  induction p with
  | leaf ab g => exact ⟨ab,g,g,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  | join B _ _ e l r =>
    obtain ⟨ab,g,h,u⟩ := l
    obtain ⟨bc,j,k,v⟩ := r
    have x := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨g,j⟩
    have y := OrdinaryCutReplacement.paired ab bc g h j k u v
    have h' := PuncturedSeam.replacement (B:=B) ab bc h k e
    refine ⟨(OrdinaryTag.supply.mp x.1).1,x,h'.1,fun p => ?_⟩
    exact ⟨(y p).1.trans (h'.2 p).1.symm,(y p).2.trans (h'.2 p).2.symm⟩

#print axioms exact
end FinitePuncturedPlan
