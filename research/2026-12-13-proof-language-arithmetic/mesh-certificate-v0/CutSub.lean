import CutHost
import RationalAnchor
set_option autoImplicit false
namespace CutHost
open ModulusZone (Value)
open SignedOrderCore
open RelationalTail (Family Supply Cauchy Lower Upper)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open NamedGraph (constant Agree)
open ReverseLocal (atPoint)
open WindowAddition (window)
variable {X Y : Point} {F G : Family}

def Represents (F : Family) (X : Point) :=
  ∀ p, (Lower F p ↔ X.L p) ∧ (Upper F p ↔ X.U p)

def sub (X Y : Point) : Point :=
  value (CleanCut.cut (PrimitiveIncrement.supply (name_exact X).1 (name_exact Y).1)
    (PrimitiveIncrement.below (name_exact X).2.1 (name_exact Y).2.1))

theorem agree (s : Supply F) (h : Represents F X) : Agree F (name X) := by
  obtain ⟨_,l⟩ := X.left
  obtain ⟨_,u⟩ := X.right
  exact CanonicalCut.agree X.core l u s (fun p => (h p).1.mpr) (fun p => (h p).2.mpr)

theorem sub_rep (s : Supply F) (t : Supply G) (h : Represents F X) (g : Represents G Y) :
    Represents (difference F G) (sub X Y) :=
  FixedSorted.both (PrimitiveIncrement.supply s t)
    (PrimitiveIncrement.supply (name_exact X).1 (name_exact Y).1)
    (PrimitiveIncrement.congr (agree s h) (agree t g))

private theorem fixed (p : Value) :
    Supply (constant p) ∧ Cauchy (constant p) ∧ Represents (constant p) (rat p) := by
  have c : Cauchy (constant p) := by
    intro k hk
    refine ⟨0,?_⟩
    rintro x y ⟨_,_,hx⟩ ⟨_,_,hy⟩ h
    change x=p at hx
    change y=p at hy
    subst x y
    exact noLt (refl _) (RelationalTail.pos hk h)
  exact ⟨fun i => ⟨_,i,Nat.le_refl _,rfl⟩,c,
    RationalAnchor.strict (q:=p) (fun i => ⟨p,⟨i,Nat.le_refl _,rfl⟩,rfl⟩) c⟩

theorem rat_sub (p q : Value) : Same (rat (add p (neg q))) (sub (rat p) (rat q)) := by
  obtain ⟨s,c,h⟩ := fixed p
  obtain ⟨t,d,g⟩ := fixed q
  have r := sub_rep s t h g
  have exactAt : RationalAnchor.ExactOften (difference (constant p) (constant q)) (add p (neg q)) :=
    fun i => ⟨_,PrimitiveIncrement.late.mpr ⟨p,q,⟨i,Nat.le_refl _,rfl⟩,⟨i,Nat.le_refl _,rfl⟩,rfl⟩,rfl⟩
  have w := RationalAnchor.strict exactAt (PrimitiveIncrement.below c d)
  exact fun z => ⟨(w z).1.symm.trans (r z).1,(w z).2.symm.trans (r z).2⟩

theorem reverse {P : Value → Family} {H : Value → Value → Prop} {a b : Value}
    (c : GaugeOrdinary.Conclusion P H a b)
    (s : Supply (atPoint P a)) (t : Supply (atPoint P b))
    (h : Represents (atPoint P a) X) (g : Represents (atPoint P b) Y) :
    Same (value c.2.1) (sub Y X) := by
  have r := sub_rep t s g h
  exact fun z => ⟨(c.2.2 z).1.trans (r z).1,(c.2.2 z).2.trans (r z).2⟩

#print axioms sub
#print axioms agree
#print axioms sub_rep
#print axioms rat_sub
#print axioms reverse
end CutHost
