import PositiveAnchor
import PointCoherence
set_option autoImplicit false
namespace PositiveOrdinary
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Lower)
open NamedGraph (constant Agree)
open ReverseLocal (atPoint)
open WindowSlope (le)
open CutAudit (lt Core)
open PositiveAnchor (Derivative)
variable {a b x : Value} {P : Value → Family} {G : Value → Value → Prop}

theorem primitive (h : Derivative P G a b) (ax : le a x) (xb : le x b) :
    Cauchy (atPoint P x) := by
  obtain ⟨L,U,q,lo,hi⟩ := PointCoherence.rational x
  have left (t : Value) (e : lt t a) : L t := by
    apply (lo t).mpr
    have z := ltScale x.pos e
    have w := scale t.pos ax
    apply ltUnscale a.pos
    simp only [slide,timesComm,switch] at z w ⊢
    exact tri z w
  have right (t : Value) (e : lt b t) : U t := by
    apply (hi t).mpr
    have z := ltScale x.pos e
    have w := scale t.pos xb
    apply ltUnscale b.pos
    simp only [slide,timesComm,switch] at z w ⊢
    exact weakStrict w z
  obtain ⟨X,M,_,_,sx,cx,e,sm,_,_,_,_,_,cons,_⟩ := h L U q left right
  have s : Supply (constant x) := fun n => ⟨x,n,Nat.le_refl _,rfl⟩
  have c : Cauchy (constant x) := by
    intro k hk
    refine ⟨0,?_⟩
    rintro y z ⟨_,_,a⟩ ⟨_,_,b⟩ h'
    change y=x at a
    change z=x at b
    subst y z
    exact noLt (refl _) (RelationalTail.pos hk h')
  have f := RationalAnchor.strict (F:=constant x) (q:=x)
    (fun n => ⟨x,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) c
  have same : Agree (constant x) X := (RelationalTail.same_iff s sx c cx).mpr
    (fun r => (f r).1.trans ((lo r).symm.trans (e r).1.symm))
  have z := cons x ax xb same
  exact WeakAnchored.through sm z.1 z.2

theorem ordinary (ab : lt a b) (dense : DenseGauge.Dense G a b)
    (h : Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → GaugeBar.Bar x y) :
    GaugeOrdinary.Conclusion P G a b :=
  PositiveAnchor.ordinary ab dense h s bars (fun _ => primitive h)
#print axioms primitive
#print axioms ordinary
end PositiveOrdinary
