import IntrinsicSlope
import RateGate
set_option autoImplicit false
namespace IntrinsicSlope
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Lower Upper Late lower_cutoff Sep)
open WindowSlope (le area)
open AdjacentSplice (delta Same)
open NamedGraph (constant)
open CutAudit (lt Core)
open IntrinsicGauge (Assignment)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open IntrinsicSeam (point)
open GaugeCauchy (Integrable)
open CutHost (name_exact)
open PrimitiveIncrement (difference)
open RateGate (Ready)
open SignedQuotient (rate)
open MetricChart (Close)
variable {a b x y z l u : Value} {k : Int} {D : Assignment} {X Y F G : Family}
private theorem fixed (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,e⟩ ⟨_,_,d⟩ h
  change y=x at e
  change z=x at d
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)



private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

private theorem apart (h : lt x y) : SignedQuotient.Apart (constant x) (constant y) := by
  refine ⟨_,mulPos x.pos y.pos,?_⟩
  rintro ⟨n,w⟩
  exact (w x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩).1 (gapSep h)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem weakSame (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]
  exact refl _

private theorem divide (xy : lt x y) (t : le (area x y l) (area x y u)) : le l u := by
  have d : 0<delta y x := (gap _ _).mp xy
  dsimp only [le,area] at t
  rw [slide (delta y x) l.v,slide (delta y x) u.v,switch l.v,switch u.v] at t
  exact unscale (mulPos y.pos x.pos) (unscale d t)

theorem quotient (xy : lt x y) (hk : 0<k)
    (lo : Lower (difference G F) (area x y l)) (hi : Upper (difference G F) (area x y u))
    (yl : Lower Y l) (yu : Upper Y u) (w : ¬Sep k l u) :
    Close k Y (rate (constant x) F (constant y) G) := by
  obtain ⟨_,p,i,r⟩ := lo
  obtain ⟨_,q,j,t⟩ := hi
  obtain ⟨_,d,m,v⟩ := yl
  obtain ⟨_,e,n,g⟩ := yu
  refine ⟨i+j+(m+n),?_⟩
  intro h z a' b'
  have late := lower_cutoff (Nat.le_add_left _ _) a'
  have lhb : le l h := weak (RelationalTail.pos d (v _ (lower_cutoff (Nat.le_add_right _ _) late)))
  have hub : le h u := weak (RelationalTail.pos e (g _ (lower_cutoff (Nat.le_add_left _ _) late)))
  obtain ⟨_,f,_,o,⟨_,_,hx⟩,hf,⟨_,_,hy⟩,ho,_,eq⟩ :=
    SignedQuotient.late.mp (lower_cutoff (Nat.le_add_right _ _) b')
  change _=x at hx
  change _=y at hy
  rw [hx,hy] at eq
  have hfo : Late (difference G F) (i+j) (EndpointMotion.add o (OrientedCut.neg f)) :=
    PrimitiveIncrement.late.mpr ⟨o,f,ho,hf,rfl⟩
  have lz := divide (l:=l) (u:=z) xy
    (trans (weak (RelationalTail.pos p (r _ (lower_cutoff (Nat.le_add_right _ _) hfo))))
      (weakSame (show Same _ _ from eq.symm)))
  have zu := divide (l:=z) (u:=u) xy
    (trans (weakSame eq)
      (weak (RelationalTail.pos q (t _ (lower_cutoff (Nat.le_add_left _ _) hfo)))))
  exact ⟨fun bad => w (CutMesh.left hk lhb (CutMesh.right hk zu bad)),
    fun bad => w (CutMesh.left hk lz (CutMesh.right hk hub bad))⟩

-- Independent, moving rational endpoints; the inner quotient cutoff
-- may depend on their separation. The outer metric radius does not.
theorem metric (h : Continuous D a b X Y) (sx : Supply X) (sy : Supply Y)
    (cy : Cauchy Y) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ x y, le a x → le y b → lt x y →
    Close m X (constant x) → Close m X (constant y) →
    Bar a x → Bar x y → Ordered D D a x → Ordered D D x y →
    ∀ i : Integrable D a x, Integrable D x y → ∀ j : Integrable D a y,
      let Q := rate (constant x) (value i) (constant y) (value j)
      Ready Q ∧ Close k Y Q ∧ Close k Y (rate (constant y) (value j) (constant x) (value i)) := by
  obtain ⟨⟨_,v⟩,⟨_,w⟩⟩ := CleanCut.inhabited sy cy
  obtain ⟨l,u,yl,yu,narrow⟩ := CutMesh.narrow (MetricChart.core sy cy) v w hk
  obtain ⟨p,q,lp,uq,g⟩ := forward h sy cy yl yu
  obtain ⟨m,hm,f⟩ := MetricChart.inside sx lp uq
  refine ⟨m,hm,?_⟩
  intro x y ax yb xy cx cy' ba bx oa ox i t j
  obtain ⟨lo,hi⟩ := g x y ax yb (f x cx).1 xy (f y cy').2 ba bx oa ox i t j
  have close := quotient xy hk lo hi yl yu narrow
  have ready {z} (e : Integrable D a z) : Ready (value e) :=
    ⟨(name_exact (point e)).1,(name_exact (point e)).2.1⟩
  exact ⟨RateGate.quotient (fixed x) (ready i) (fixed y) (ready j) (apart xy),
    close,SignedQuotient.change_side.mp close⟩

#print axioms quotient
#print axioms metric
end IntrinsicSlope
