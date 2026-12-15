import LedgerOverlayImbalance
set_option autoImplicit false
namespace LedgerOverlayCocycle
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (read plus Same same_trans)
open ArbitraryTag (Table)
open LedgerOverlayImbalance (imbalance exact_cross)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic

def cross (x y : Value) := x.v*y.d-y.v*x.d

theorem cross_law (x y z : Value) :
    y.d*cross x z=z.d*cross x y+x.d*cross y z := by
  unfold cross
  rw [timesSub,timesSub,timesSub]
  have e : y.d*(x.v*z.d)=z.d*(x.v*y.d) := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  have f : y.d*(z.v*x.d)=x.d*(z.v*y.d) := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  have g : z.d*(y.v*x.d)=x.d*(y.v*z.d) := by
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [e,f,g,comm,close]

variable {G H J : Value → Value → Prop} {p q r : Native}

theorem span_compose (pq : SameInterval p q) (qr : SameInterval q r) : SameInterval p r := by
  constructor
  · exact same_trans (x:=WindowAddition.left p) (y:=WindowAddition.left q) (z:=WindowAddition.left r) pq.1 qr.1
  exact same_trans (x:=WindowAddition.right p) (y:=WindowAddition.right q) (z:=WindowAddition.right r) pq.2 qr.2

theorem signed_law (pq : SameInterval p q) (qr : SameInterval q r) (pr : SameInterval p r)
    (A : Table G p) (B : Table H q) (C : Table J r) :
    (read B).d*imbalance pr A C=
      (read C).d*imbalance pq A B+(read A).d*imbalance qr B C := by
  rw [exact_cross,exact_cross,exact_cross]
  exact cross_law _ _ _

def Allow (x y v : Value) :=
  v.d*cross x y≤v.v*(x.d*y.d) ∧ v.d*(-cross x y)≤v.v*(x.d*y.d)

private theorem plus_bound {D E F I L R : Int} (dp : 0<D) (ep : 0<E) (fp : 0<F)
    {u v : Value} (h : E*I=F*L+D*R)
    (p : u.d*L≤u.v*(D*E)) (q : v.d*R≤v.v*(E*F)) :
    (plus u v).d*I≤(plus u v).v*(D*F) := by
  have a := orderJoin (scale (mulPos v.pos fp) p) (scale (mulPos u.pos dp) q)
  dsimp only [plus]
  apply unscale ep
  have lhs : E*(u.d*v.d*I)=(v.d*F)*(u.d*L)+(u.d*D)*(v.d*R) := by
    rw [switch E, h, distribute]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  have rhs : E*((u.v*v.d+v.v*u.d)*(D*F)) =
      (v.d*F)*(u.v*(D*E))+(u.d*D)*(v.v*(E*F)) := by
    rw [distributeLeft,distribute]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  rw [lhs,rhs]
  exact a

theorem allow_compose {x y z u v : Value} (p : Allow x y u) (q : Allow y z v) :
    Allow x z (plus u v) := by
  have e := cross_law x y z
  have f : y.d*(-cross x z)=z.d*(-cross x y)+x.d*(-cross y z) := by
    rw [timesNeg,timesNeg,timesNeg,e,flipSum]
  exact ⟨plus_bound x.pos y.pos z.pos e p.1 q.1,plus_bound x.pos y.pos z.pos f p.2 q.2⟩

def Budget (s : SameInterval p q) (A : Table G p) (B : Table H q) (u : Value) :=
  u.d*imbalance s A B≤u.v*((read A).d*(read B).d) ∧
    u.d*(-imbalance s A B)≤u.v*((read A).d*(read B).d)

theorem budget_compose (pq : SameInterval p q) (qr : SameInterval q r)
    (A : Table G p) (B : Table H q) (C : Table J r) (u v : Value)
    (h : Budget pq A B u) (g : Budget qr B C v) : Budget (span_compose pq qr) A C (plus u v) := by
  unfold Budget at h g ⊢
  rw [exact_cross] at h g ⊢
  exact allow_compose h g

theorem exact_compose (pq : SameInterval p q) (qr : SameInterval q r) (pr : SameInterval p r)
    (A : Table G p) (B : Table H q) (C : Table J r)
    (h : imbalance pq A B=0) (g : imbalance qr B C=0) : imbalance pr A C=0 := by
  have e := signed_law pq qr pr A B C
  rw [h,g,Int.mul_zero,Int.mul_zero,Int.add_zero] at e
  apply anti
  · apply unscale (read B).pos
    rw [e,Int.mul_zero]
    exact refl _
  apply unscale (read B).pos
  rw [e,Int.mul_zero]
  exact refl _

#print axioms span_compose
#print axioms cross_law
#print axioms signed_law
#print axioms allow_compose
#print axioms budget_compose
#print axioms exact_compose
end LedgerOverlayCocycle
