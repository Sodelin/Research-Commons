import DensePrefixTailRepair
set_option autoImplicit false
namespace LocalBoundTailRepair
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same delta)
open CutAudit (lt)
open WindowSlope (le area)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Supply)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open FreeSeam (Local)
open GaugeBalls (low high)
variable {H G : Graph} {a b : Value} {D : Value → Prop}

private def scaled (v k : Int) (hk : 0<k) : Value := ⟨v,k,hk⟩

theorem extreme (b : Value) (v k : Int) (hk : 0<k) :
    Same (area (low b k hk) b (atom v)) (scaled v k hk) := by
  have z : delta b (low b k hk)=b.d*b.d := by
    change b.v*(k*b.d)-(k*b.v-b.d)*b.d=b.d*b.d
    rw [subTimes,slide,switch b.v k,←slide,
      Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,←asc,inverse,comm 0,Int.add_zero]
  change (delta b (low b k hk)*v)*k=v*((b.d*(k*b.d))*1)
  rw [z,timesComm _ 1,Int.one_mul,switch b.d k,timesComm (b.d*b.d) v,slide v,timesComm (b.d*b.d) k]

theorem extreme_close (b : Value) (M j k : Int) (hk : 0<k)
    (small : j*(M+M)<k) :
    ¬Sep j (area (low b k hk) b (atom (-M))) (area (low b k hk) b (atom M)) := by
  intro e
  have q := GaugeReplay.carrySep (extreme b (-M) k hk) (extreme b M k hk) e
  change k*k≤j*(M*k-(-M)*k) at q
  rw [←subTimes,Int.sub_eq_add_neg,Int.neg_neg,←slide] at q
  rw [timesComm k k,timesComm (j*(M+M)) k] at q
  exact noLt (unscale hk q) small

/-- One finite bound on all admitted ordinates in an endpoint neighborhood.
    This is stronger than bounding only the fiber at the endpoint itself. -/
def BoundedNear (H : Graph) (a b : Value) :=
  ∃ l u : Value, ∃ m : Int, 0<m ∧ Local H a b b l u m

theorem box (ab : lt a b) (h : BoundedNear H a b) :
    DensePrefixTailRepair.TerminalBox H a b := by
  obtain ⟨l,u,m,hm,loc⟩ := h
  obtain ⟨M,hM,major⟩ := CubicTiltFTC.major l u
  have box' : Local H a b b (atom (-M)) (atom M) m :=
    fun t v at' tb tag near=>major v (loc t v at' tb tag near)
  intro j hj
  obtain ⟨p,ap,pb⟩ := CutHost.dense (CutHost.embed.mpr ab)
  have ap' := CutHost.embed.mp ap
  have pb' := CutHost.embed.mp pb
  let c := high b 1 (positive 0)
  have bc : lt b c := by
    have rr : ¬Sep 1 b b := fun e=>noLt (refl _) (RelationalTail.pos (positive 0) e)
    exact ((GaugeBalls.interval (t:=b) (positive 0)).mpr ⟨rr,rr⟩).2
  let A := p.d*b.d
  let B := b.d*c.d
  let C := 2*(2*m)+1
  let E := j*(M+M)+1
  let k := ((A+B)+C)+E
  have ha : 0<A := mulPos p.pos b.pos
  have hb : 0<B := mulPos b.pos c.pos
  have hc : 0<C := tri (mulPos (positive 1) (mulPos (positive 1) hm))
    (weak (show 2*(2*m)<C from refl _))
  have he : 0<E := tri (mulPos hj (tri hM (FiniteModulusSum.int_sum M M hM hM).1))
    (weak (show j*(M+M)<E from refl _))
  have abp := tri ha (FiniteModulusSum.int_sum A B ha hb).1
  have abcp := tri abp (FiniteModulusSum.int_sum (A+B) C abp hc).1
  have hk : 0<k := tri abcp (FiniteModulusSum.int_sum ((A+B)+C) E abcp he).1
  have abk : A+B≤k := tri (FiniteModulusSum.int_sum (A+B) C abp hc).1
    (FiniteModulusSum.int_sum ((A+B)+C) E abcp he).1
  have ck : C≤k := tri (FiniteModulusSum.int_sum (A+B) C abp hc).2
    (FiniteModulusSum.int_sum ((A+B)+C) E abcp he).1
  have ek : E≤k := (FiniteModulusSum.int_sum ((A+B)+C) E abcp he).2
  obtain ⟨⟨pl,lb,bh,_⟩,_,_,tight⟩ := StepMesh.strip pb' bc hk
    (tri (FiniteModulusSum.int_sum A B ha hb).1 abk)
    (tri (FiniteModulusSum.int_sum A B ha hb).2 abk)
    (tri (show 2*(2*m)<C from refl _) ck)
  refine ⟨low b k hk,atom (-M),atom M,m,TubePatch.smaller ap' pl,lb,hm,box',?_,?_⟩
  · exact fun s=>tight (CutMesh.right (mulPos (positive 1) hm) (weak bh) s)
  · exact extreme_close b M j k hk (tri (show j*(M+M)<E from refl _) ek)

theorem restore (g : Integrates G a b) (s : Supply (ordinary H a b))
    (d : DensePrefixes.DenseSites D a b) (p : DensePrefixes.Tested D G H a b)
    (t : BoundedNear H a b) :
    Integrates H a b ∧ ∀ X Y, RealWindow.Span a b X Y →
      NamedGraph.Agree (RealWindow.readings G a b X Y) (RealWindow.readings H a b X Y) :=
  DensePrefixTailRepair.box_restore g s d p (box (OrdinaryTag.supply.mp g.1).1 t)

theorem necessary (g : Integrates H a b) : BoundedNear H a b := by
  obtain ⟨l,u,h⟩ := OrdinaryTag.bounded g.1 (MixedCriterion.law g.2)
  exact ⟨l,u,1,positive 0,fun t v at' tb tag _=>h t v at' tb tag⟩

theorem iff_integrates (g : Integrates G a b) (s : Supply (ordinary H a b))
    (d : DensePrefixes.DenseSites D a b) (p : DensePrefixes.Tested D G H a b) :
    BoundedNear H a b ↔ Integrates H a b :=
  ⟨fun t=>(restore g s d p t).1,necessary⟩

#print axioms necessary
#print axioms iff_integrates
#print axioms extreme
#print axioms extreme_close
#print axioms box
#print axioms restore
end LocalBoundTailRepair
