import NegativeExpRepresented0350
set_option autoImplicit false
namespace CoefficientPole.ExpEveryRational0350
open ModulusZone (Value)
open MovingWindow (atom)
open NamedGraph (Agree constant)
open CutHost (Point rat)
open ClosureTag (Inside)
open CutAudit (lt)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open SignedRationalExp0350 (exp)

def HasHeight (h : Value) (X : Point) : Prop :=
  ∃ a b : Value, 0<a.v ∧ lt a b ∧ ∃ (O : Inside a b (rat (atom 1))) (Y : Inside a b X),
    Agree (intrinsic graph O Y) (constant h)

theorem every (h : Value) : HasHeight h (exp h) := by
  unfold exp
  split
  · rename_i H
    exact ⟨atom 1,DeductiveExp0350.right h,by decide,DeductiveExp0350.rightPositive h H,
      DeductiveExp0350.origin h H,DeductiveExp0350.endpoint h H,DeductiveExp0350.value h H⟩
  split
  · rename_i H
    exact ⟨NegativeExpRepresented0350.left h,atom 1,NegativeExpRepresented0350.leftPositive h H,
      NegativeExpRepresented0350.leftLt h H,NegativeExpRepresented0350.origin h H,
      NegativeExpRepresented0350.endpoint h H,NegativeExpRepresented0350.value h H⟩
  · rename_i P N
    have E : h.v=0 := by omega
    let O : Inside (atom 1) (atom 2) (rat (atom 1)) :=
      ChartFreeDirectedFTC.inside_rat (SignedOrderCore.refl _) (by decide)
    have V := LogChartIndependence0350.zero (by decide : 0<(atom 1).v)
      (by decide : lt (atom 1) (atom 2)) O
    have C : Agree (constant (atom 0)) (constant h) := by
      constructor <;> intro k K <;> refine ⟨0,?_⟩
      · rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ T
        have J := RelationalTail.pos K T
        simp [lt,atom,E] at J
      · rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ T
        have J := RelationalTail.pos K T
        simp [lt,atom,E] at J
    have S : RelationalTail.Supply (constant (atom 0)) := fun n => ⟨atom 0,n,Nat.le_refl _,rfl⟩
    exact ⟨atom 1,atom 2,by decide,by decide,O,O,
      NamedGraph.trans S V C⟩

#print axioms every
end CoefficientPole.ExpEveryRational0350
