import SpikeStraddle
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

-- Two independently observed tags strictly between rational guards.
theorem duo (d : Rich F (rat a) (rat b)) (au : lt a u) (uv : lt u v) (vb : lt v b) :
    ∃ X Y A B : Point, X.L u ∧ Y.U v ∧ Span a b X Y ∧ F X A ∧ F Y B := by
  obtain ⟨r,ur,rv⟩ := (rat v).core.left _ uv
  obtain ⟨X,A,xu,xr,f⟩ := d u r au ur (TubePatch.smaller rv (weak vb))
  obtain ⟨Y,B,yr,yv,g⟩ := d r v (TubePatch.smaller au (weak ur)) rv vb
  exact ⟨X,Y,A,B,xu,yv,⟨fun _ h => CutAudit.down X.core (transV (weak h) (weak au)) xu,
    ⟨_,xr,yr⟩,fun _ h => CutAudit.up Y.core (transV (weak vb) (weak h)) yv⟩,f,g⟩

-- Close scores enclosing the two sampled ordinates force these ordinates close.
theorem pinch (hk : 0<k) (o : ¬less B A) (l : Dom L (guess A))
    (r : Dom (guess B) R) (f : Close k L R) : Radius A B (unit hk) := by
  have e : le (atom 0) (unit hk) := by
    change 0*k ≤ 1*1
    rw [zeroTimes,Int.one_mul]
    exact weak (positive 0)
  refine from_corners e (fun _ _ i j =>
    transV (weak (CutAudit.separated B.core (pass o i) j)) (rightward _ e)) ?_
  intro p q i j
  obtain ⟨k₁,h₁,a,t⟩ := Dom.upper l (RealGrid.upper j)
  obtain ⟨k₂,h₂,b,s⟩ := RelationalTail.lower_transfer r.lo.1 r.bound (RealGrid.lower i)
  obtain ⟨n,nf⟩ := f
  obtain ⟨x,hx⟩ := l.lo.1 (n+a)
  obtain ⟨y,hy⟩ := r.hi.1 (n+b)
  have u := RelationalTail.pos h₁ (t _ (lower_cutoff (Nat.le_add_left _ _) hx))
  have v := RelationalTail.pos h₂ (s _ (lower_cutoff (Nat.le_add_left _ _) hy))
  have g : ¬Sep k q p := fun h => (nf x y
    (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) hy)).1
    (CutMesh.left hk (weak u) (CutMesh.right hk (weak v) h))
  have h := order (fun a => g (weak a))
  unfold le
  dsimp only [add,AdjacentSplice.plus,unit]
  rw [timesSub] at h
  have z := orderJoin h (refl (k*(q.v*p.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at z
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,SignedOrderCore.switch] at z ⊢
  rw [comm]
  exact z

theorem necessary (w : Ready (ordinary F (rat a) (rat b))) (g : Rising F (rat a) (rat b))
    (ta : T.L a) (tb : T.U b) (h : StrictDerivative F a b T Z) : Straddle F a b T := by
  have d := (available.mp w.1).2
  intro k hk
  obtain ⟨m,hm,c⟩ := h _ (mulPos (positive 1) hk)
  obtain ⟨p,q,i,j,e⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  have ip := (RealGrid.tests T p).1.mp i
  have jq := (RealGrid.tests T q).2.mp j
  have near (X : Point) (l : X.L p) (r : X.U q) : Close m (guess T) (guess X) :=
    e _ (RealGrid.lower l) (RealGrid.upper r)
  have at' := CutHost.left.mpr ta
  have tb' := CutHost.right.mpr tb
  obtain ⟨u,v,au,pu,uv,_,tv⟩ := slit at' (last at') ip jq
  obtain ⟨x,y,tx,_,xy,yq,yb⟩ := slit tb' (first tb') ip jq
  obtain ⟨C,X,M,A,cu,xv,z,f₁,f₂⟩ := duo d au uv (CutAudit.separated T.core tv tb)
  obtain ⟨Y,D,B,N,yx,dy,z',f₃,f₄⟩ := duo d (CutAudit.separated T.core ta tx) xy yb
  have xt : less X T := ⟨_,xv,tv⟩
  have ty : less T Y := ⟨_,tx,yx⟩
  have cp := CutAudit.down C.core pu cu
  have dq := CutAudit.up D.core yq dy
  have xq := to_right xt jq
  have yp := to_left ty ip
  have i₁ := (c C X z (near C cp (to_right z.2.1 xq)) (near X (to_left z.2.1 cp) xq)).2.1
  have i₂ := (c Y D z' (near Y yp (to_right z'.2.1 dq)) (near D (to_left z'.2.1 yp) dq)).2.1
  have h₁ := (Path.endpoints z).2
  have h₂ := (Path.endpoints z').1
  exact ⟨X,Y,A,B,h₁,h₂,f₂,f₃,xt,ty,pinch hk
    (g _ _ _ _ h₁ h₂ f₂ f₃ (CutHost.trans xt ty))
    (sides w g z f₁ f₂).2 (sides w g z' f₃ f₄).1
    (NamedContinuity.join (RealGrid.supply Z) (NamedContinuity.reverse i₁) i₂)⟩


theorem exact_test (w : Ready (ordinary F (rat a) (rat b))) (g : Rising F (rat a) (rat b))
    (ta : T.L a) (tb : T.U b) :
    (∃ Z, StrictDerivative F a b T Z) ↔ Straddle F a b T := by
  constructor
  · rintro ⟨Z,z⟩
    exact necessary w g ta tb z
  intro s
  have t : Inside a b T := ⟨fun _ p => CutAudit.down T.core (weak p) ta,
    fun _ p => CutAudit.up T.core (weak p) tb⟩
  exact ⟨_, differential w (fun _ _ e => e) w.1 t (squeeze g s)⟩

theorem monotone_test (g : Rising F (rat a) (rat b)) (c : Boxed F (rat a) (rat b) l u)
    (d : Rich F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    (∃ Z, StrictDerivative F a b T Z) ↔ Straddle F a b T :=
  exact_test ((monotone_iff g c).mpr
    ⟨CutHost.embed.mpr (CutAudit.separated T.core ta tb),d⟩) g ta tb

theorem oscillation_test (w : Ready (ordinary F (rat a) (rat b))) (g : Rising F (rat a) (rat b))
    (ta : T.L a) (tb : T.U b) : Small F a b T ↔ Straddle F a b T := by
  have t : Inside a b T := ⟨fun _ p => CutAudit.down T.core (weak p) ta,
    fun _ p => CutAudit.up T.core (weak p) tb⟩
  exact ⟨fun h => necessary w g ta tb (differential w (fun _ _ e => e) w.1 t h), squeeze g⟩

#print axioms exact_test
#print axioms monotone_test
#print axioms oscillation_test
#print axioms duo
#print axioms pinch
#print axioms necessary
end Stair
end Twin
end Spike.Stack
