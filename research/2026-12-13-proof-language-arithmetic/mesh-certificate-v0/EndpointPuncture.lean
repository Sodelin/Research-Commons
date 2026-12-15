import PuncturedSeam
import OrdinaryPointEdit
import CanonicalSecant
import OrdinaryCutReplacement
import CutSub
set_option autoImplicit false
namespace EndpointPuncture
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open RationalDensity (Graph Dense)
open RelationalTail (Supply Cauchy Late Lower Upper lower_cutoff)
open OrdinaryTag (ordinary Sum)
open MixedMesh (Read base)
open FreeSeam (glue)
open NamedGraph (Agree)
open EndpointMotion (add)
open MovingWindow (atom Near)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
variable {a b c x y z : Value} {G H : Graph} {B : Value → Prop}
private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


private theorem tl (q : le x y) (r : lt y z) : lt x z := by
  have f := scale z.pos q
  have g := ltScale x.pos r
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (q : lt x y) (r : le y z) : lt x z := by
  have f := ltScale z.pos q
  have g := scale x.pos r
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g


def zeroG (_ v : Value) : Prop := Same v (atom 0)

theorem zero_regular (ab : lt a b) : FreePlan.Regular zeroG a b := by
  apply FreePlan.continuous ab
  · exact fun x _ _ ax xb l r => ⟨x,atom 0,ax,xb,l,r,rfl⟩
  intro j hj
  refine ⟨1,positive 0,?_⟩
  intro x y u v _ _ _ _ hu hv e
  exact CanonicalSecant.same_near hj (AdjacentSplice.same_trans hu hv.symm)

private theorem neutral (x : Value) : Same (add (atom 0) x) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [zeroTimes,timesComm x.v,Int.one_mul,comm 0 x.v,Int.add_zero,Int.one_mul]

private theorem zero_read {k : Int} {g : StepMesh.Grid k x y}
    (r : Read zeroG a b g z) : Same z (atom 0) := by
  induction r with
  | @leaf x y v _ _ s =>
    obtain ⟨_,_,_,e,_⟩ := s
    refine AdjacentSplice.same_trans (GaugeReplay.carryArea rfl rfl e) ?_
    dsimp only [Same,area,atom]
    rw [timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]
  | join _ _ e f => exact AdjacentSplice.same_trans (GaugeReplay.carryAdd e f) (neutral _)

theorem zero_late {n : Nat} (h : Late (base zeroG a b) n z) : Same z (atom 0) := by
  obtain ⟨_,_,_,r⟩ := h
  exact zero_read r

private theorem close_pair {F H : RelationalTail.Family} (f : Cauchy F) (h : Cauchy H)
    (e : ∀ n, ∃ x y, Late F n x ∧ Late H n y ∧ Same x y) : Agree F H := by
  have ne (j : Int) (hj : 0<j) : MetricChart.Close j F H := by
    have h2 := mulPos (show (0:Int)<2 from positive 1) hj
    obtain ⟨n,u⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨f,f⟩) h2
    obtain ⟨m,v⟩ := NamedContinuity.close_of_agree (show Agree H H from ⟨h,h⟩) h2
    obtain ⟨s,t,hs,ht,k⟩ := e (n+m)
    refine ⟨n+m,fun x y hx hy=>?_⟩
    have l := u _ _ (lower_cutoff (Nat.le_add_right n m) hx) (lower_cutoff (Nat.le_add_right n m) hs)
    have r := v _ _ (lower_cutoff (Nat.le_add_left m n) ht) (lower_cutoff (Nat.le_add_left m n) hy)
    exact TubeAtlas.near_join l ⟨fun e=>r.1 (GaugeReplay.carrySep k rfl e),fun e=>r.2 (GaugeReplay.carrySep rfl k e)⟩
  constructor <;> intro j hj <;> obtain ⟨n,t⟩ := ne j hj
  · exact ⟨n,fun x y hx hy => (t x y hx hy).2⟩
  exact ⟨n,fun y x hy hx => (t x y hx hy).1⟩

theorem padding_left (ab : lt a b) (bc : lt b c) (h : Integrates G b c)
    (zr : FreePlan.Regular H a b) (zh : ∀ x v, H x v → zeroG x v) :
    ∀ v, (Lower (ordinary (glue b H G) a c) v ↔ Lower (ordinary G b c) v) ∧
      (Upper (ordinary (glue b H G) a c) v ↔ Upper (ordinary G b c) v) := by
  have j := (OrdinarySqueeze.criterion ab).mpr ⟨zr.2.1,CleanCut.cut zr.2.1 zr.2.2.1⟩
  have k := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨j,h⟩
  have ac := tt ab (weak bc)
  obtain ⟨s,cf⟩ := (OrdinarySqueeze.criterion ac).mp k
  obtain ⟨t,ch⟩ := (OrdinarySqueeze.criterion bc).mp h
  have e := FreeAddition.exact (weak ab) (weak bc) (MixedCriterion.support zr.2.1).2
    (MixedCriterion.support t).2
  have a := close_pair (MixedCriterion.law cf) (MixedCriterion.law ch) (fun n => by
    obtain ⟨x,y,hx,hy,hz⟩ := e n
    exact ⟨_,y,hz,hy,AdjacentSplice.same_trans (GaugeReplay.carryAdd (zero_late (PuncturedSeam.sub_base (fun t v _ _ p=>zh t v p) x hx)) rfl) (neutral y)⟩)
  intro v
  have pr := OrdinarySqueeze.agreement k.1 k.2 v
  have rr := OrdinarySqueeze.agreement h.1 h.2 v
  have ae := FixedSorted.both s t a v
  exact ⟨pr.1.trans (ae.1.trans rr.1.symm),pr.2.trans (ae.2.trans rr.2.symm)⟩

theorem padding_right (ab : lt a b) (bc : lt b c) (h : Integrates G a b)
    (zr : FreePlan.Regular H b c) (zh : ∀ x v, H x v → zeroG x v) :
    ∀ v, (Lower (ordinary (glue b G H) a c) v ↔ Lower (ordinary G a b) v) ∧
      (Upper (ordinary (glue b G H) a c) v ↔ Upper (ordinary G a b) v) := by
  have j := (OrdinarySqueeze.criterion bc).mpr ⟨zr.2.1,CleanCut.cut zr.2.1 zr.2.2.1⟩
  have k := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨h,j⟩
  have ac := tt ab (weak bc)
  obtain ⟨s,cf⟩ := (OrdinarySqueeze.criterion ac).mp k
  obtain ⟨t,ch⟩ := (OrdinarySqueeze.criterion ab).mp h
  have e := FreeAddition.exact (weak ab) (weak bc) (MixedCriterion.support t).2
    (MixedCriterion.support zr.2.1).2
  have a := close_pair (MixedCriterion.law cf) (MixedCriterion.law ch) (fun n => by
    obtain ⟨x,y,hx,hy,hz⟩ := e n
    have q := GaugeReplay.carryAdd (show Same x x from rfl) (zero_late (PuncturedSeam.sub_base (fun t v _ _ p=>zh t v p) y hy))
    rw [Spike.Stack.symV x (atom 0)] at q
    exact ⟨_,x,hz,hx,AdjacentSplice.same_trans q (neutral x)⟩)
  intro v
  have pr := OrdinarySqueeze.agreement k.1 k.2 v
  have rr := OrdinarySqueeze.agreement h.1 h.2 v
  have ae := FixedSorted.both s t a v
  exact ⟨pr.1.trans (ae.1.trans rr.1.symm),pr.2.trans (ae.2.trans rr.2.symm)⟩

#print axioms zero_regular
#print axioms zero_late
#print axioms padding_left
#print axioms padding_right

private theorem padL (x : Value) : ∃ l, lt l x := by
  refine ⟨⟨x.v-1,x.d,x.pos⟩,?_⟩
  change (x.v-1)*x.d<x.v*x.d
  rw [timesComm (x.v-1),timesComm x.v]
  have e : x.v-(x.v-1)=1 := by
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,←asc,inverse,comm 0,Int.add_zero]
  exact ltScale x.pos ((gap _ _).mpr (e.symm ▸ (show (0:Int)<1 from positive 0)))

private theorem padR (x : Value) : ∃ r, lt x r := by
  refine ⟨⟨x.v+1,x.d,x.pos⟩,?_⟩
  change x.v*x.d<(x.v+1)*x.d
  rw [timesComm x.v,timesComm (x.v+1)]
  have e : x.v+1-x.v=1 := by rw [Int.sub_eq_add_neg,comm x.v,asc,inverse,Int.add_zero]
  exact ltScale x.pos ((gap _ _).mpr (e.symm ▸ (show (0:Int)<1 from positive 0)))

open OrdinaryPointEdit (edit)
open PuncturedSeam (LP RP altered)

private theorem strict_of {x y : Value} (p : le x y) (q : ¬Same x y) : lt x y := by
  by_cases h : x.v*y.d<y.v*x.d
  · exact h
  exact False.elim (q (anti p (order h)))

private theorem not_same {x y : Value} (p : lt x y) : ¬Same x y := by
  intro h
  exact noLt (GaugeReplay.carryLe h rfl (show le x x from refl _)) p

private theorem two_le {x y : Value} (p : Same x y) : le x y ∧ le y x := by
  exact ⟨GaugeReplay.carryLe rfl p (show le x x from refl _),
    GaugeReplay.carryLe p rfl (show le x x from refl _)⟩

theorem left_shape (s x v : Value) :
    altered s (LP s zeroG) G B x v ↔ glue s (LP s zeroG) (edit s G B) x v := by
  constructor
  · rintro (⟨p,q⟩|⟨p,q⟩|⟨p,q⟩)
    · exact .inl ⟨weak p,q⟩
    · exact .inr ⟨weak p,.inl ⟨fun e=>not_same p e.symm,q⟩⟩
    exact .inr ⟨(two_le p).2,.inr ⟨p,q⟩⟩
  rintro (⟨_,q⟩|⟨p,⟨n,q⟩|⟨q,r⟩⟩)
  · exact .inl ⟨q.1,q⟩
  · exact .inr (.inl ⟨strict_of p (fun e=>n e.symm),q⟩)
  exact .inr (.inr ⟨q,r⟩)

theorem right_shape (s x v : Value) :
    altered s G (RP s zeroG) B x v ↔ glue s (edit s G B) (RP s zeroG) x v := by
  constructor
  · rintro (⟨p,q⟩|⟨p,q⟩|⟨p,q⟩)
    · exact .inl ⟨weak p,.inl ⟨not_same p,q⟩⟩
    · exact .inr ⟨weak p,q⟩
    exact .inl ⟨(two_le p).1,.inr ⟨p,q⟩⟩
  rintro (⟨p,⟨n,q⟩|⟨q,r⟩⟩|⟨_,q⟩)
  · exact .inl ⟨strict_of p n,q⟩
  · exact .inr (.inr ⟨q,r⟩)
  exact .inr (.inl ⟨q.1,q⟩)

theorem left_replacement (ab : lt a b) (g : Integrates G a b) (h : SeamSpike.Bounded B) :
    Integrates (edit a G B) a b ∧ SameTests G (edit a G B) a b := by
  obtain ⟨l,la⟩ := padL a
  have r := zero_regular (a:=l) la
  obtain ⟨s,c,_⟩ := PuncturedSeam.ready_sub la (PuncturedSeam.denseL la (MixedCriterion.support r.2.1).2)
    r.2.2.1 (fun _ _ _ _ e=>e.2)
  have z : FreePlan.Regular (LP a zeroG) l a := FixedBox.regular.mpr ⟨la,s,c⟩
  have iz := (OrdinarySqueeze.criterion la).mpr ⟨s,CleanCut.cut s c⟩
  obtain ⟨j,t⟩ := PuncturedSeam.replacement la ab iz g h
  have ihe := (OrdinaryPointEdit.congr (left_shape (G:=G) (B:=B) a)).mp j
  have ig := ((OrdinaryFreeSeam.criterion la ab).mp ihe).2
  refine ⟨ig,fun v=>?_⟩
  have p := padding_left la ab g z (fun _ _ e=>e.2) v
  have q := padding_left la ab ig z (fun _ _ e=>e.2) v
  have r := OrdinaryPointEdit.pointwise (a:=l) (b:=b) (left_shape (G:=G) (B:=B) a) v
  exact ⟨p.1.symm.trans ((t v).1.symm.trans (r.1.trans q.1)),
    p.2.symm.trans ((t v).2.symm.trans (r.2.trans q.2))⟩

theorem right_replacement (ab : lt a b) (g : Integrates G a b) (h : SeamSpike.Bounded B) :
    Integrates (edit b G B) a b ∧ SameTests G (edit b G B) a b := by
  obtain ⟨r,br⟩ := padR b
  have z := zero_regular (b:=r) br
  obtain ⟨s,c,_⟩ := PuncturedSeam.ready_sub br (PuncturedSeam.denseR br (MixedCriterion.support z.2.1).2)
    z.2.2.1 (fun _ _ _ _ e=>e.2)
  have z' : FreePlan.Regular (RP b zeroG) b r := FixedBox.regular.mpr ⟨br,s,c⟩
  have iz := (OrdinarySqueeze.criterion br).mpr ⟨s,CleanCut.cut s c⟩
  obtain ⟨j,t⟩ := PuncturedSeam.replacement ab br g iz h
  have ihe := (OrdinaryPointEdit.congr (right_shape (G:=G) (B:=B) b)).mp j
  have ig := ((OrdinaryFreeSeam.criterion ab br).mp ihe).1
  refine ⟨ig,fun v=>?_⟩
  have p := padding_right ab br g z' (fun _ _ e=>e.2) v
  have q := padding_right ab br ig z' (fun _ _ e=>e.2) v
  have s' := OrdinaryPointEdit.pointwise (a:=a) (b:=r) (right_shape (G:=G) (B:=B) b) v
  exact ⟨p.1.symm.trans ((t v).1.symm.trans (s'.1.trans q.1)),
    p.2.symm.trans ((t v).2.symm.trans (s'.2.trans q.2))⟩

private theorem necessary {m : Value} (ab : lt a b) (am : le a m) (mb : le m b)
    (g : Integrates (edit m G B) a b) : SeamSpike.Bounded B := by
  obtain ⟨s,h⟩ := (OrdinarySqueeze.criterion ab).mp g
  obtain ⟨l,r,w⟩ := FixedBox.global ab s (MixedCriterion.law h)
  exact ⟨l,r,fun v b => w m v am mb (.inr ⟨rfl,b⟩)⟩

theorem left_iff (ab : lt a b) (g : Integrates G a b) :
    Integrates (edit a G B) a b ↔ SeamSpike.Bounded B :=
  ⟨necessary ab (refl _) (weak ab),fun h=>(left_replacement ab g h).1⟩

theorem right_iff (ab : lt a b) (g : Integrates G a b) :
    Integrates (edit b G B) a b ↔ SeamSpike.Bounded B :=
  ⟨necessary ab (weak ab) (refl _),fun h=>(right_replacement ab g h).1⟩

#print axioms left_shape
#print axioms right_shape
#print axioms left_replacement
#print axioms right_replacement
#print axioms left_iff
#print axioms right_iff
end EndpointPuncture
