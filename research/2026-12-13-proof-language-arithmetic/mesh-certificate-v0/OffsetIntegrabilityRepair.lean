import SharedAnchorOffset
set_option autoImplicit false
namespace OffsetIntegrabilityRepair
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Sep)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open CutHost (Point)
open RealWindow (Span readings)
open MovingWindow (Near)
open FreeSeam (Local)
variable {G H : Graph} {a b c d : Value} {S : Family} {D : Value → Prop}

theorem prefix_integrates (hd : le d a) (gc : le c a) (g : Integrates G c b)
    (s : Supply (ordinary H d b)) (ss : Supply S)
    (e : SharedAnchorOffset.ShiftTests D G H c d a b S)
    {t : Value} (at' : lt a t) (tb : lt t b) (dt : D t) :
    Integrates H d t := by
  have ct := TubePatch.larger gc at'
  have oo := TubePatch.larger hd at'
  have p := e t at' tb dt
  have gg := (IntrinsicNamedAddition.restrict g (refl _) ct (weak tb)).1
  have sp := PiecewiseMesh.supply.mpr ⟨gg.1,ss⟩
  have sh := CofinalEndpointSpokes.prefix_supply s (refl _) oo (weak tb)
  exact ⟨sh,CleanCut.cut sh (NamedGraph.trans sp p ⟨p.2,p.1⟩).1⟩

theorem anchor_beyond (ab : lt a b) (ds : DensePrefixes.DenseSites D a b)
    {x : Value} (xb : lt x b) : ∃ t, lt x t ∧ lt a t ∧ lt t b ∧ D t := by
  obtain ⟨q,xq,aq,qb⟩ : ∃ q, le x q ∧ le a q ∧ lt q b := by
    by_cases e : x.v*a.d<a.v*x.d
    · exact ⟨a,weak e,refl _,ab⟩
    · exact ⟨x,refl _,order e,xb⟩
  obtain ⟨v,l,r⟩ := CutHost.dense (CutHost.embed.mpr qb)
  have qv := CutHost.embed.mp l
  have vb := CutHost.embed.mp r
  obtain ⟨t,_,_,qt,tb,dt⟩ := ds v q b (Spike.Stack.transV aq (weak qv)) (weak vb) qv vb
  exact ⟨t,TubePatch.larger xq qt,TubePatch.larger aq qt,tb,dt⟩

theorem cofinal (hd : le d a) (gc : le c a) (ab : lt a b) (g : Integrates G c b)
    (s : Supply (ordinary H d b)) (ss : Supply S)
    (e : SharedAnchorOffset.ShiftTests D G H c d a b S) (ds : DensePrefixes.DenseSites D a b) :
    DensePrefixTailRepair.Cofinal H d b := by
  intro x _ xb
  obtain ⟨t,xt,at',tb,dt⟩ := anchor_beyond ab ds xb
  exact ⟨t,xt,weak tb,prefix_integrates hd gc g s ss e at' tb dt⟩

/-- A bound near the shared right endpoint is unaffected by moving the
    left origin farther away. The finer rank explicitly excludes old tags. -/
theorem extend_left_bound (ab : lt a b) (h : LocalBoundTailRepair.BoundedNear H a b) :
    LocalBoundTailRepair.BoundedNear H d b := by
  obtain ⟨l,u,m,hm,f⟩ := h
  let k := m+a.d*b.d
  have q := FiniteModulusSum.int_sum m (a.d*b.d) hm (mulPos a.pos b.pos)
  have hk : 0<k := tri hm q.1
  have w : Sep (a.d*b.d) a b := by
    have e := scale (mulPos a.pos b.pos) (show 1≤b.v*a.d-a.v*b.d from (gap _ _).mp ab)
    rw [timesComm _ 1,Int.one_mul] at e
    exact e
  have w' : Sep k a b :=
    tri w (rightScale ((gap _ _).mp ab) q.2)
  refine ⟨l,u,k,hk,?_⟩
  intro t v _ tb tag near
  have at' : le a t := order (fun p=>near.2 (CutMesh.left hk (weak p) w'))
  exact f t v at' tb tag (FiniteModulusSum.monotone hm q.1 near)

theorem repair (hd : le d a) (gc : le c a) (ab : lt a b) (g : Integrates G c b)
    (s : Supply (ordinary H d b)) (ss : Supply S)
    (e : SharedAnchorOffset.ShiftTests D G H c d a b S) (ds : DensePrefixes.DenseSites D a b)
    (h : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  have ct := cofinal hd gc ab g s ss e ds
  have box := LocalBoundTailRepair.box (TubePatch.larger hd ab) (extend_left_bound (d:=d) ab h)
  have intH : Integrates H d b := ⟨s,CleanCut.cut s
    (DensePrefixTailRepair.cauchy ct (DensePrefixTailRepair.from_box box))⟩
  exact ⟨intH,fun _ _ t=>SharedAnchorOffset.represented gc hd ab g intH ss e ds t⟩

theorem iff_bound (hd : le d a) (gc : le c a) (ab : lt a b) (g : Integrates G c b)
    (s : Supply (ordinary H d b)) (ss : Supply S)
    (e : SharedAnchorOffset.ShiftTests D G H c d a b S) (ds : DensePrefixes.DenseSites D a b) :
    LocalBoundTailRepair.BoundedNear H a b ↔ Integrates H d b :=
  ⟨fun h=>(repair hd gc ab g s ss e ds h).1,fun h=>
    LocalBoundTailRepair.necessary (IntrinsicNamedAddition.restrict h hd ab (refl _)).1⟩

#print axioms prefix_integrates
#print axioms anchor_beyond
#print axioms cofinal
#print axioms extend_left_bound
#print axioms repair
#print axioms iff_bound
end OffsetIntegrabilityRepair
