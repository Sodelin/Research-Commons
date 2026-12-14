import ReverseLocal
import SecantAudit
set_option autoImplicit false
namespace RightSupply
open ModulusZone (Value)
open RelationalTail WindowAddition SignedOrderCore
open ReverseLocal (Local atPoint)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}
variable {F L R : Family}

theorem supplied_remainder (u : ReverseWindow.Remainder G a b F)
    (s : Supply (window G a b)) : Supply F := by
  obtain ⟨n,h⟩ := u 1 (positive 0)
  obtain ⟨_,z⟩ := s n
  obtain ⟨p,pa,pb,A,fine,_⟩ := at_cutoff z
  intro m
  obtain ⟨_,_,_,_,y,e,_⟩ := h p pa pb A fine m
  exact ⟨y,e⟩

theorem endpoints (u : ReverseWindow.Remainder G a b (PrimitiveIncrement.difference R L))
    (s : Supply (window G a b)) : Supply L ∧ Supply R := by
  have t := supplied_remainder u s
  constructor <;> intro m <;> obtain ⟨_,e⟩ := t m <;>
    obtain ⟨y,x,hy,hx,_⟩ := PrimitiveIncrement.late.mp e
  · exact ⟨x,hx⟩
  · exact ⟨y,hy⟩

theorem right (h : Local P G a b) (l : Supply (atPoint P a))
    (s : Supply (window G a b)) : Supply (atPoint P b) :=
  (endpoints (ReverseLocal.ledger h l) s).2

theorem reverse (h : Local P G a b) (l : Supply (atPoint P a))
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (s : Supply (window G a b)) :
    Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ p, (Lower (window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) := by
  obtain ⟨_,z⟩ := s 0
  exact ReverseWindow.reverse (SecantAudit.ordered (at_cutoff z))
    (ReverseLocal.ledger h l) l (right h l s) cl cr s

#print axioms supplied_remainder
#print axioms endpoints
#print axioms right
#print axioms reverse
end RightSupply
