import KinkReverseFTC
import SeamSpike
import OrdinaryFreeSeam
set_option autoImplicit false
namespace PuncturedSeam
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open RationalDensity (Graph Dense)
open RelationalTail (Supply Cauchy Late Lower Upper)
open OrdinaryTag (ordinary)
open MixedMesh (Read base stage)
open FreeSeam (Block glue)
open MovingWindow (Near)
open NamedGraph (Agree)
variable {a b c x y z : Value} {G H K : Graph}
variable {B : Value → Prop}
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

private theorem middle (h : lt x y) : ∃ z, lt x z ∧ lt z y := by
  obtain ⟨z,p,q⟩ := CutHost.dense (CutHost.embed.mpr h)
  exact ⟨z,CutHost.embed.mp p,CutHost.embed.mp q⟩

def LP (b : Value) (G : Graph) : Graph := fun x v => lt x b ∧ G x v
def RP (b : Value) (H : Graph) : Graph := fun x v => lt b x ∧ H x v

theorem denseL (ab : lt a b) (d : Dense G a b) : Dense (LP b G) a b := by
  intro t p q atp tb pt tq
  by_cases h : t.v*b.d<b.v*t.d
  · obtain ⟨u,uq,ub,r⟩ := BoundedSeam.smaller q b
    have tu : lt t u := r.elim (fun e=>e.symm ▸ tq) (fun e=>e.symm ▸ h)
    obtain ⟨x,v,l,r',s,f,g⟩ := d t p u atp tb pt tu
    exact ⟨x,v,l,r',s,tt f uq,tt f ub,g⟩
  have bt : le b t := order h
  obtain ⟨u,lp,uq⟩ := middle (tt pt tb)
  -- Choose the larger of the left endpoint and this interior probe.
  let v := if a.v*u.d<u.v*a.d then u else a
  have v'a : le a v := by
    unfold v; split
    · rename_i e; exact weak e
    exact refl _
  have uv : le u v := by
    unfold v; split
    · exact refl _
    rename_i e; exact order e
  have vb : lt v b := by
    unfold v; split
    · exact uq
    exact ab
  obtain ⟨x,w,l,r,s,f,g⟩ := d v p b v'a (weak vb) (tt lp uv) vb
  exact ⟨x,w,l,r,s,tt f (weak (tl bt tq)),f,g⟩

theorem denseR (bc : lt b c) (d : Dense H b c) : Dense (RP b H) b c := by
  intro t p q bt tc pt tq
  by_cases h : b.v*t.d<t.v*b.d
  · let u := if p.v*b.d<b.v*p.d then b else p
    have pu : le p u := by
      unfold u
      split
      · rename_i e; exact weak e
      exact refl _
    have bu : le b u := by
      unfold u
      split
      · exact refl _
      rename_i e; exact order e
    have ut : lt u t := by
      unfold u
      split
      · exact h
      exact pt
    obtain ⟨x,v,l,r,s,f,g⟩ := d t u q bt tc ut tq
    exact ⟨x,v,l,r,tl pu s,f,tl bu s,g⟩
  have tb : le t b := order h
  obtain ⟨u,bu,uq⟩ := middle (tl bt tq)
  obtain ⟨v,vu,vc,e⟩ := BoundedSeam.smaller u c
  have bv : lt b v := e.elim (fun z=>z.symm ▸ bu) (fun z=>z.symm ▸ bc)
  obtain ⟨x,w,l,r,s,f,g⟩ := d v b q (weak bv) vc bv (tl vu uq)
  exact ⟨x,w,l,r,tl (weak (tt pt tb)) s,f,s,g⟩
#print axioms denseL
#print axioms denseR

theorem sub_base (inc : ∀ t v, le a t → le t c → G t v → H t v) {n : Nat} :
    ∀ x, Late (base G a c) n x → Late (base H a c) n x := by
  rintro x ⟨i,e,r⟩
  exact ⟨i,e,FreeSeam.keep (show Block G a c (stage i) a c x from r)
    (fun t v p q w _ _ _ _ => ⟨p,q,inc t v p q w⟩)⟩

theorem ready_sub (ab : lt a b) (d : Dense G a b) (cr : Cauchy (base H a b))
    (inc : ∀ t v, le a t → le t b → G t v → H t v) :
    Supply (base G a b) ∧ Cauchy (base G a b) ∧ Agree (base G a b) (base H a b) := by
  have s := OrdinarySqueeze.promote (OrdinaryTag.supply.mpr ⟨ab,d⟩)
  have l : RelationalTail.Below (base G a b) (base H a b) := fun j hj => let ⟨i,f⟩ := cr j hj
    ⟨i,fun x y hx hy => f x y (sub_base inc x hx) hy⟩
  have r : RelationalTail.Below (base H a b) (base G a b) := fun j hj => let ⟨i,f⟩ := cr j hj
    ⟨i,fun x y hx hy => f x y hx (sub_base inc y hy)⟩
  exact ⟨s,fun j hj => let ⟨i,f⟩ := cr j hj; ⟨i,fun x y hx hy=>f x y (sub_base inc x hx) (sub_base inc y hy)⟩,l,r⟩

def altered (b : Value) (G H : Graph) (B : Value → Prop) : Graph := fun x v =>
  LP b G x v ∨ RP b H x v ∨ (Same x b ∧ B v)

private theorem splitGraph {J U V : Graph}
    (L : FreePlan.Regular U a b) (R : FreePlan.Regular V b c)
    (Jb : ∀ x v, le a x → le x c → J x v →
      glue b U V x v ∨ (Same x b ∧ B v)) :
    ∀ {n : Nat} x, Late (base J a c) n x → Late (base (SeamSpike.aug b U V B) a c) n x := by
  have ab := weak L.1
  have bc := weak R.1
  intro n x e
  obtain ⟨i,ni,g,r⟩ := e
  have conv {x y : Value} {grid : StepMesh.Grid (stage i) x y} {w : Value}
      (r : Read J a c grid w) : Read (SeamSpike.aug b U V B) a c grid w := by
    induction r with
    | @leaf x y v ord fine spot =>
      obtain ⟨t,at',tc,d,near⟩ := spot
      cases Jb t v at' tc d with
      | inl d => exact .leaf ⟨t,at',tc,.inl d,near⟩
      | inr h =>
        obtain ⟨eq,hb⟩ := h
        exact .leaf ⟨b,ab,bc,.inr ⟨rfl,hb⟩,fun x hx hy =>
          let p := near x hx hy
          ⟨fun e => p.1 (GaugeReplay.carrySep rfl eq.symm e),fun e=>p.2 (GaugeReplay.carrySep eq.symm rfl e)⟩⟩
    | join _ _ u v => exact .join u v
  exact ⟨i,ni,g,conv r⟩

theorem replacement (ab : lt a b) (bc : lt b c)
    (g : OrdinaryFreeSeam.Integrates G a b) (h : OrdinaryFreeSeam.Integrates H b c)
    (bounded : SeamSpike.Bounded B) :
    let J := altered b G H B
    let O := glue b G H
    OrdinaryFreeSeam.Integrates J a c ∧
    ∀ v, (Lower (ordinary J a c) v ↔ Lower (ordinary O a c) v) ∧
      (Upper (ordinary J a c) v ↔ Upper (ordinary O a c) v) := by
  let U := LP b G
  let V := RP b H
  let J := altered b G H B
  let O := glue b G H
  have ac : lt a c := tt ab (weak bc)
  obtain ⟨sg,cg⟩ := (OrdinarySqueeze.criterion ab).mp g
  obtain ⟨sh,ch⟩ := (OrdinarySqueeze.criterion bc).mp h
  have dG := (OrdinaryTag.supply.mp g.1).2
  have dH := (OrdinaryTag.supply.mp h.1).2
  obtain ⟨su,cu,_⟩ := ready_sub ab (denseL ab dG) (MixedCriterion.law cg)
    (fun t v _ _ e => e.2)
  obtain ⟨sv,cv,_⟩ := ready_sub bc (denseR bc dH) (MixedCriterion.law ch)
    (fun t v _ _ e => e.2)
  have ru : FreePlan.Regular U a b := FixedBox.regular.mpr ⟨ab,su,cu⟩
  have rv : FreePlan.Regular V b c := FixedBox.regular.mpr ⟨bc,sv,cv⟩
  have ca := SeamSpike.stable ru rv bounded
  obtain ⟨⟨_,sp,cp,_,_⟩,_⟩ := FreePlan.join ru rv
  have sb : ∀ n, ∃ v, Late (base (glue b U V) a c) n v ∧ Late (base J a c) n v := by
    intro n
    obtain ⟨v,e⟩ := sp n
    exact ⟨v,e,sub_base (fun _ _ _ _ w => w.elim (fun p=>.inl p.2) (fun p=>.inr (.inl p.2))) v e⟩
  have sla : ∀ n x, Late (base J a c) n x → Late (base (SeamSpike.aug b U V B) a c) n x :=
    fun _ => splitGraph ru rv (fun _ _ _ _ w => w.elim
      (fun p=>.inl (.inl ⟨weak p.1,p⟩)) (fun p=>p.elim
        (fun q=>.inl (.inr ⟨weak q.1,q⟩)) (fun q=>.inr q)))
  have sj : Supply (base J a c) := fun n=>let ⟨v,_,p⟩ := sb n; ⟨v,p⟩
  have cj : Cauchy (base J a c) := by
    intro j hj
    obtain ⟨i,f⟩ := ca j hj
    exact ⟨i,fun x y hx hy=>f x y (sla i x hx) (sla i y hy)⟩
  have ag : Agree (base (glue b U V) a c) (base J a c) := by
    constructor <;> intro j hj <;> obtain ⟨i,f⟩ := ca j hj <;> refine ⟨i,?_⟩
    · intro x y hx hy
      have h1 : Late (base (SeamSpike.aug b U V B) a c) i x := by
        obtain ⟨r,s,h⟩ := hx
        exact ⟨r,s,SeamSpike.keepAug (show Block (glue b U V) a c (stage r) a c x from h)⟩
      exact f x y h1 (sla i y hy)
    intro x y hx hy
    have h1 : Late (base (SeamSpike.aug b U V B) a c) i y := by
      obtain ⟨r,s,h⟩ := hy
      exact ⟨r,s,SeamSpike.keepAug (show Block (glue b U V) a c (stage r) a c y from h)⟩
    exact f x y (sla i x hx) h1
  obtain ⟨so,ko⟩ := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨g,h⟩
  obtain ⟨so',co⟩ := (OrdinarySqueeze.criterion ac).mp ⟨so,ko⟩
  have ag' : Agree (base (glue b U V) a c) (base O a c) := by
    have d := (MixedCriterion.support sp).2
    exact (ready_sub ac d (MixedCriterion.law co)
      (fun _ _ _ _ w=>w.elim (fun p=>.inl ⟨p.1,p.2.2⟩) (fun p=>.inr ⟨p.1,p.2.2⟩))).2.2
  have a' := NamedGraph.trans sp ⟨ag.2,ag.1⟩ ag'
  obtain ⟨j,k⟩ := (OrdinarySqueeze.criterion ac).mpr ⟨sj,CleanCut.cut sj cj⟩
  refine ⟨⟨j,k⟩,fun v=>?_⟩
  have l := OrdinarySqueeze.agreement j k v
  have m := FixedSorted.both sj so' a' v
  have r := OrdinarySqueeze.agreement so ko v
  exact ⟨l.1.trans (m.1.trans r.1.symm),l.2.trans (m.2.trans r.2.symm)⟩

#print axioms splitGraph
#print axioms ready_sub
#print axioms replacement

theorem iff_bounded (ab : lt a b) (bc : lt b c)
    (g : OrdinaryFreeSeam.Integrates G a b) (h : OrdinaryFreeSeam.Integrates H b c) :
    OrdinaryFreeSeam.Integrates (altered b G H B) a c ↔ SeamSpike.Bounded B := by
  constructor
  · intro j
    have ac := tt ab (weak bc)
    obtain ⟨s,k⟩ := (OrdinarySqueeze.criterion ac).mp j
    obtain ⟨l,r,u⟩ := FixedBox.global ac s (MixedCriterion.law k)
    exact ⟨l,r,fun v hv => u b v (weak ab) (weak bc) (.inr (.inr ⟨rfl,hv⟩))⟩
  intro z
  exact (replacement ab bc g h z).1

#print axioms iff_bounded
end PuncturedSeam
