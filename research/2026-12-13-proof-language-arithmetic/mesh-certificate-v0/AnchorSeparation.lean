import AnchorSpikes
import RationalAnchor
import SecantBand
set_option autoImplicit false
namespace AnchorSeparation
open ModulusZone (Value)
open SignedOrderCore PairArithmetic RelationalTail AnchorSpikes
open AdjacentSplice (Same)
open ReverseLocal (atPoint)

theorem anchored_test {x : Value} (pos : 0<x.v) {k : Int}
    (hk : 0<k) (small : k*x.v<x.d) :
    let W := PrimitiveIncrement.difference (atPoint P x) (atPoint P zero)
    Lower W (EndpointTest.low x.pos (positive 0) hk x.v 0) ∧
    Upper W (EndpointTest.high x.pos (positive 0) hk x.v 0) := by
  obtain ⟨y,hy⟩ := (total x).1 0
  have ex : RationalAnchor.ExactOften
      (PrimitiveIncrement.difference (atPoint P x) (atPoint P zero)) y := by
    intro n
    have h : Late (atPoint P x) n y := ⟨n,Nat.le_refl _,x,rfl,readout hy⟩
    have g : Late (atPoint P zero) n zero := by
      refine ⟨n,Nat.le_refl _,zero,rfl,.inr ⟨?_,rfl⟩⟩
      rintro ⟨m,_,e⟩
      change m*0=1 at e
      rw [Int.mul_zero] at e
      cases e
    refine ⟨_,PrimitiveIncrement.late.mpr ⟨y,zero,h,g,rfl⟩,?_⟩
    change (y.v*1+ -0*y.d)*y.d=y.v*(y.d*1)
    rw [Int.neg_zero,zeroTimes,Int.add_zero,slide,timesComm (1:Int)]
  have w := RationalAnchor.strict ex (PrimitiveIncrement.below (total x).2 (total zero).2)
  obtain ⟨l,u⟩ := anchored hy pos hk small
  refine ⟨(w _).1.mpr ?_,(w _).2.mpr ?_⟩
  · change (k*(x.v*0)-x.v*1)*y.d<y.v*(k*(x.d*1))
    rw [Int.mul_zero,Int.mul_zero,Int.sub_eq_add_neg,comm (0:Int),Int.add_zero,
      timesComm x.v 1,Int.one_mul,timesComm _ y.d,timesNeg,timesComm x.d 1,Int.one_mul]
    have s := negOrder (show 1≤y.d*x.v from mulPos y.pos pos)
    have t := rightScale (mulPos hk x.pos) l
    rw [zeroTimes] at t
    have m := orderJoin s (refl 1)
    rw [comm (-1),inverse] at m
    exact tri m t
  change y.v*(k*(x.d*1)) < (k*(x.v*0)+x.v*1)*y.d
  rw [Int.mul_zero,Int.mul_zero,comm 0,Int.add_zero,timesComm x.v 1,Int.one_mul,
    timesComm x.d 1,Int.one_mul,switch y.v,←slide]
  exact u

theorem not_strict : ¬StrictGauge.Strict P G zero one := by
  let A : Family := fun _ x => x=zero
  have s : Supply A := fun n => ⟨zero,n,Nat.le_refl _,rfl⟩
  have c : Cauchy A := by
    intro k hk
    refine ⟨0,?_⟩
    rintro x y ⟨_,_,hx⟩ ⟨_,_,hy⟩ e
    change x=zero at hx
    change y=zero at hy
    rw [hx,hy] at e
    exact noLt (refl _) (RelationalTail.pos hk e)
  have cuts := CleanCut.cut s c
  have core : CutAudit.Core (Lower A) (Upper A) :=
    ⟨fun _ => disjoint s,cuts.located,cuts.rounded_lower,cuts.rounded_upper⟩
  have anchor := RationalAnchor.strict (F:=A) (q:=zero)
    (fun n => ⟨zero,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) c
  have lo : ∀ x, CutAudit.lt x zero → Lower A x := fun x => (anchor x).1.mpr
  have hi : ∀ y, CutAudit.lt one y → Upper A y := by
    intro y h
    apply (anchor y).2.mpr
    change 1*y.d<y.v*1 at h
    change 0*y.d<y.v*1
    rw [zeroTimes]
    rw [Int.one_mul] at h
    exact weakStrict (weak y.pos) h
  intro strict
  obtain ⟨p,q,l,r,t⟩ := strict _ (positive 0) _ _ core lo hi
  exact fails ((anchor p).1.mp l) ((anchor q).2.mp r) t

theorem not_common : ¬SecantBand.Common P G zero one :=
  fun c => not_strict (SecantBand.strict c)

#print axioms anchored_test
#print axioms not_strict
#print axioms not_common
end AnchorSeparation
