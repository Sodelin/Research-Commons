import NamedRate
import RationalLocalFTC
set_option autoImplicit false
namespace CleanIntegral
open ModulusZone RelationalTail
open OrderedNames (Available)
open MovingWindow (Regular)

theorem named {D : Value → Prop} {G : Value → Value → Prop} {M : Int} {A B : Family}
    (r : Regular D G M) (hm : 0<M) (a : Available D A) (b : Available D B)
    (ca : Cauchy A) (cb : Cauchy B) (ab : Below A B) :
    CutShape.IsCut (SortedMovingCut.name D G A B) := by
  have sa : Supply A := fun n => let ⟨x,h,_⟩ := a n; ⟨x,h⟩
  have sb : Supply B := fun n => let ⟨x,h,_⟩ := b n; ⟨x,h⟩
  exact CleanCut.cut (SortedMovingCut.supply r a b)
    (OrderedNames.cauchy (MovingWindow.envelope r hm) ca cb ab sa sb)

theorem rational {G : Value → Value → Prop} {a b : Value} {L : Int} (lip : ArbitraryTag.Lip G L)
    (ab : a.v*b.d≤b.v*a.d) (s : WindowComplete.InnerSupply G a b) :
    CutShape.IsCut (WindowAddition.window G a b) :=
  CleanCut.cut (WindowAddition.supplied (WindowSupply.every ab s)) (WindowCauchy.cauchy lip a b)

theorem local_rational {G : Value → Value → Prop} {x y l u : Value}
    (loc : WindowSlope.Local G x y) (lo : RelationalTail.lt l y) (hi : RelationalTail.lt y u) :
    ∃ r s, RelationalTail.lt r x ∧ RelationalTail.lt x s ∧
      ∀ a b, WindowSlope.le r a → RelationalTail.lt a b → WindowSlope.le b s →
        Supply (WindowAddition.window G a b) → Cauchy (WindowAddition.window G a b) →
        CutShape.IsCut (WindowAddition.window G a b) ∧
        Lower (WindowAddition.window G a b) (WindowSlope.area a b l) ∧
        Upper (WindowAddition.window G a b) (WindowSlope.area a b u) := by
  obtain ⟨r,s,rx,xs,h⟩ := WindowSlope.all_secants loc lo hi
  exact ⟨r,s,rx,xs,fun a b ra ab bs q c => ⟨CleanCut.cut q c,(h a b ra ab bs).2⟩⟩

#print axioms named
#print axioms rational
#print axioms local_rational
end CleanIntegral
