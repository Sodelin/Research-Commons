import PellCompletedEvenRoot1910
set_option autoImplicit false
namespace PellSideCompletion
open RelationalTail (Supply)
open NamedGraph (Agree)
open PellAudit (Pell sideFamily both)

theorem side_agrees (s : Int) : Agree (sideFamily s) Pell := by
  have C := PellAudit.input_cauchy
  constructor
  · intro k hk
    obtain ⟨n,H⟩ := C k hk
    refine ⟨n,?_⟩
    rintro x y ⟨i,I,X,E⟩ Y
    exact H x y ⟨i,I,X⟩ Y
  · intro k hk
    obtain ⟨n,H⟩ := C k hk
    refine ⟨n,?_⟩
    rintro x y X ⟨i,I,Y,E⟩
    exact H x y X ⟨i,I,Y⟩

theorem inhabited_sides : Supply (sideFamily (-1)) ∧ Supply (sideFamily 1) := by
  constructor
  · intro n
    obtain ⟨x,P,E⟩ := (both n).1
    exact ⟨x,n,Nat.le_refl _,P,E⟩
  · intro n
    obtain ⟨x,P,E⟩ := (both n).2
    exact ⟨x,n,Nat.le_refl _,P,E⟩

theorem shared_root :
    CutShape.IsCut (sideFamily (-1)) ∧ CutShape.IsCut (sideFamily 1) ∧
      Agree (sideFamily (-1)) Pell ∧ Agree (sideFamily 1) Pell := by
  have C (s : Int) : RelationalTail.Cauchy (sideFamily s) :=
    (NamedGraph.trans PellAudit.supply (side_agrees s) ⟨(side_agrees s).2,(side_agrees s).1⟩).1
  exact ⟨CleanCut.cut inhabited_sides.1 (C (-1)),CleanCut.cut inhabited_sides.2 (C 1),
    side_agrees (-1),side_agrees 1⟩
#print axioms shared_root
end PellSideCompletion
