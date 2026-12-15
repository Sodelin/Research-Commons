import CompletedReadoutModulus1800
import ClosureEndpoint
set_option autoImplicit false
namespace SharedGraphClosure
open ModulusZone (Value)
open WindowSlope (le)
open CutHost (Point Same)
open ClosureTag (Inside Adheres)
open RationalDensity (Graph Dense InDomain Thin)
open UniformTagReplacement (CrossMod)
open CrossModulusComposition (joint)
variable {a b : Value} {A B C : Graph} {X Y Z : Point}

theorem mono (S : ∀ x y,A x y→B x y)
    (H : Adheres A a b X Y) : Adheres B a b X Y := by
  intro p q l u P Q L U
  obtain ⟨t,v,at',tb,J,pt,tq,lv,vu⟩ := H p q l u P Q L U
  exact ⟨t,v,at',tb,S _ _ J,pt,tq,lv,vu⟩

theorem recode (E : Same Y Z) (H : Adheres A a b X Y) : Adheres A a b X Z :=
  fun p q l u P Q L U=>H p q l u P Q ((E l).1.mpr L) ((E u).2.mpr U)

theorem dense_joint (D : Dense A a b) : Dense (joint A B) a b := by
  intro t p q at' tb pt tq
  obtain ⟨x,y,ax,xb,px,xq,H⟩ := D t p q at' tb pt tq
  exact ⟨x,y,ax,xb,px,xq,.inl H⟩

/-- The common graph point is an actual joint-rectangle closure point
    of BOTH sparse graphs, not just of their union or of their separate
    horizontally and vertically projected sets. -/
theorem common (ab : le a b) (DA : Dense A a b) (DB : Dense B a b)
    (C : CrossMod A B a b) (I : Inside a b X) :
    ∃ Y,Adheres A a b X Y ∧ Adheres B a b X Y ∧
      ∀ Z, (Adheres A a b X Z ∨ Adheres B a b X Z) → Same Y Z := by
  have R := UniformTagReplacement.reverse C
  have AA := CrossModulusComposition.compose DB C R
  have BB := CrossModulusComposition.compose DA R C
  have TJ := UniformOrdinateCompletion.thin ab (dense_joint (B:=B) DA)
    (CrossModulusComposition.common_envelope DA DB C)
  obtain ⟨U,U'⟩ := ClosureEndpoint.total ab DA (UniformOrdinateCompletion.thin ab DA AA) I
  obtain ⟨V,V'⟩ := ClosureEndpoint.total ab DB (UniformOrdinateCompletion.thin ab DB BB) I
  have ju := mono (B:=joint A B) (fun _ _ H=>.inl H) U'
  have jv := mono (B:=joint A B) (fun _ _ H=>.inr H) V'
  have vu : Same V U := ClosureEndpoint.unique TJ I jv ju
  refine ⟨U,U',recode vu V',?_⟩
  intro Z H
  apply ClosureEndpoint.unique TJ I ju
  rcases H with H|H
  · exact mono (fun _ _ W=>.inl W) H
  · exact mono (fun _ _ W=>.inr W) H

#print axioms mono
#print axioms recode
#print axioms common
end SharedGraphClosure
