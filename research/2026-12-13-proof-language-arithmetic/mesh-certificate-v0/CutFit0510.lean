import CutHost
import FitRefutation0510
set_option autoImplicit false
namespace CutFit0510
open CutHost (Point less Same)
theorem sameNoSeparator {X Y : Point} :
    Same X Y ↔ (¬less X Y) ∧ (¬less Y X) :=
  ⟨fun h => ⟨fun ⟨p,u,l⟩ => X.core.apart p ((h p).1.mpr l) u,
     fun ⟨p,u,l⟩ => X.core.apart p l ((h p).2.mpr u)⟩,
   fun ⟨l,r⟩ => CutHost.tight l r⟩
theorem stableSame {X Y : Point} (h : ¬¬ Same X Y) : Same X Y :=
  sameNoSeparator.mpr
    ⟨fun l => h (fun s => (sameNoSeparator.mp s).1 l),
     fun r => h (fun s => (sameNoSeparator.mp s).2 r)⟩
theorem fittedSame {W : Type} {Fits : W → Prop} {X Y : W → Point} :
    (¬ ∃ w, Fits w ∧ ¬ Same (X w) (Y w)) ↔ ∀ w, Fits w → Same (X w) (Y w) :=
  FitRefutation0510.forceStable (fun _ _ => stableSame)
theorem fittedEqual {W : Type} {Fits : W → Prop} {X Y : W → Point}
    (no : ¬ ∃ w, Fits w ∧ (less (X w) (Y w) ∨ less (Y w) (X w))) :
    ∀ w, Fits w → X w = Y w :=
  fun w c => CutHost.extensional _ _ (sameNoSeparator.mpr
      ⟨fun l => no ⟨w,c,.inl l⟩,fun r => no ⟨w,c,.inr r⟩⟩)
#print axioms sameNoSeparator
#print axioms fittedSame
#print axioms fittedEqual
end CutFit0510
