import OffsetIntegrabilityRepair
set_option autoImplicit false
namespace CalibratedAnchorOffset
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Late lower_cutoff Sep)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open MovingWindow (Near)
open EndpointMotion (add)
open OrientedCut (neg)
open PiecewiseMesh (pair assemble)
open PrimitiveIncrement (difference)
open RealWindow (Span readings)
variable {L R U V : Family} {G H : Graph} {a b c d p : Value} {D : Value → Prop}

private theorem near_add {j : Int} {x y u v : Value}
    (e : Near (2*j) x y) (f : Near (2*j) u v) : Near j (add x u) (add y v) := by
  have half {x y u v : Value} (e : ¬Sep (2*j) x y) (f : ¬Sep (2*j) u v) :
      ¬Sep j (add x u) (add y v) := by
    intro h
    cases RelationalTail.split h (add y u) with
    | inl q => exact e ((FamilyFTC.shiftSep _ _ _ _).mp q)
    | inr q =>
      rw [Spike.Stack.symV y u,Spike.Stack.symV y v] at q
      exact f ((FamilyFTC.shiftSep _ _ _ _).mp q)
  exact ⟨half e.1 f.1,half e.2 f.2⟩

theorem pair_right (c : Cauchy L) (e : Agree R U) : Agree (pair L R) (pair L U) := by
  have z (j : Int) (hj : 0<j) : MetricChart.Close j (pair L R) (pair L U) := by
    have h := mulPos (positive 1) hj
    obtain ⟨i,f⟩ := c _ h
    obtain ⟨k,g⟩ := NamedContinuity.close_of_agree e h
    refine ⟨i+k,?_⟩
    rintro _ _ ⟨m,l,x,y,lx,ly,rfl⟩ ⟨n,q,u,v,lu,lv,rfl⟩
    have il := lower_cutoff (Nat.le_trans (Nat.le_add_right i k) l) lx
    have iq := lower_cutoff (Nat.le_trans (Nat.le_add_right i k) q) lu
    have kl := lower_cutoff (Nat.le_trans (Nat.le_add_left k i) l) ly
    have kq := lower_cutoff (Nat.le_trans (Nat.le_add_left k i) q) lv
    exact near_add ⟨f u x iq il,f x u il iq⟩ (g y v kl kq)
  constructor
  · intro j hj
    obtain ⟨n,p⟩ := z j hj
    exact ⟨n,fun _ _ a b=>(p _ _ a b).2⟩
  · intro j hj
    obtain ⟨n,p⟩ := z j hj
    exact ⟨n,fun _ _ a b=>(p _ _ b a).1⟩

theorem difference_reflect (s : Supply L) (c : Cauchy (difference R L)) : Cauchy R := by
  intro j hj
  obtain ⟨n,f⟩ := c j hj
  obtain ⟨w,h⟩ := s n
  refine ⟨n,?_⟩
  intro x y p q e
  exact f _ _ (PrimitiveIncrement.late.mpr ⟨x,w,p,h,rfl⟩)
    (PrimitiveIncrement.late.mpr ⟨y,w,q,h,rfl⟩) ((FamilyFTC.shiftSep _ _ _ _).mpr e)

theorem recover (sl : Supply L) (sr : Supply R) (cl : Cauchy L)
    (cr : Cauchy R) : Agree (pair L (difference R L)) R := by
  have s := PiecewiseMesh.supply.mpr ⟨sl,PrimitiveIncrement.supply sr sl⟩
  have c := PiecewiseMesh.close cl (PrimitiveIncrement.below cr cl)
  apply (RelationalTail.same_iff s sr c cr).mpr
  apply JoinAudit.exact_enough s sr c cr
  intro n
  obtain ⟨l,pl⟩ := sl n
  obtain ⟨r,pr⟩ := sr n
  refine ⟨_,r,assemble pl (PrimitiveIncrement.late.mpr ⟨r,l,pr,pl,rfl⟩),pr,?_⟩
  change AdjacentSplice.Same (add l (add r (neg l))) r
  rw [←Spike.Stack.assoc]
  exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel l r

def computed (G H : Graph) (c d p : Value) : Family :=
  difference (ordinary H d p) (ordinary G c p)

def Calibrated (D : Value → Prop) (G H : Graph) (c d a b p : Value) :=
  ∀ x, lt a x → lt x b → D x → Agree (computed G H c d x) (computed G H c d p)

theorem computed_supply (gc : le c a) (hd : le d a) (ap : lt a p) (pb : lt p b)
    (g : Integrates G c b) (h : Supply (ordinary H d b)) : Supply (computed G H c d p) :=
  PrimitiveIncrement.supply
    (CofinalEndpointSpokes.prefix_supply h (refl _) (TubePatch.larger hd ap) (weak pb))
    (IntrinsicNamedAddition.self_supplied g c p (refl _) (TubePatch.larger gc ap) (weak pb))

theorem converts (gc : le c a) (hd : le d a) (ap : lt a p) (pb : lt p b)
    (g : Integrates G c b) (h : Supply (ordinary H d b))
    (e : Calibrated D G H c d a b p) :
    SharedAnchorOffset.ShiftTests D G H c d a b (computed G H c d p) := by
  have sp := computed_supply gc hd ap pb g h
  intro x ax xb dx
  have cx := TubePatch.larger gc ax
  have dd := TubePatch.larger hd ax
  have i := (IntrinsicNamedAddition.restrict g (refl _) cx (weak xb)).1
  have j := CofinalEndpointSpokes.prefix_supply h (refl _) dd (weak xb)
  have s := e x ax xb dx
  have c := (NamedGraph.trans sp s ⟨s.2,s.1⟩).1
  have cj := difference_reflect i.1 c
  have ci := MixedCriterion.law i.2
  have r := recover i.1 j ci cj
  have v := pair_right ci s
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨i.1,PrimitiveIncrement.supply j i.1⟩) ⟨r.2,r.1⟩ v

theorem repair (gc : le c a) (hd : le d a) (ap : lt a p) (pb : lt p b)
    (g : Integrates G c b) (h : Supply (ordinary H d b))
    (e : Calibrated D G H c d a b p) (ds : DensePrefixes.DenseSites D a b)
    (bh : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) :=
  OffsetIntegrabilityRepair.repair hd gc (TubePatch.smaller ap (weak pb)) g h
    (computed_supply gc hd ap pb g h) (converts gc hd ap pb g h e) ds bh

#print axioms pair_right
#print axioms difference_reflect
#print axioms recover
#print axioms computed_supply
#print axioms converts
#print axioms repair
end CalibratedAnchorOffset
