import TolerantAnchorRecovery
set_option autoImplicit false
namespace SharedAnchorOffset
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Late)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open PiecewiseMesh (pair assemble)
open PrimitiveIncrement (difference)
variable {L R W U S : Family} {G H : Graph} {a b c d : Value} {D : Value → Prop}

private theorem cancel (w l s : Value) :
    Same (add (add w s) (neg (add l s))) (add w (neg l)) := by
  rw [Spike.Stack.negative,Spike.Stack.exchange]
  have z : Same (add s (neg s)) (atom 0) := ZeroSeamCriterion.offset_zero.mpr rfl
  refine same_trans (GaugeReplay.carryAdd rfl z) ?_
  dsimp only [Same,add,AdjacentSplice.plus,atom,OrientedCut.neg]
  rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul]

/-- Even though all translated samples are admitted independently, the
    given shared additive offset has one cofinal cancellation witness. -/
theorem common_cancel (sw : Supply W) (sl : Supply L) (ss : Supply S)
    (cw : Cauchy W) (cl : Cauchy L) (cs : Cauchy S) :
    Agree (difference (pair W S) (pair L S)) (difference W L) := by
  let pw := PiecewiseMesh.supply.mpr ⟨sw,ss⟩
  let pl := PiecewiseMesh.supply.mpr ⟨sl,ss⟩
  let s₁ := PrimitiveIncrement.supply pw pl
  let s₂ := PrimitiveIncrement.supply sw sl
  let c₁ := PrimitiveIncrement.below (PiecewiseMesh.close cw cs) (PiecewiseMesh.close cl cs)
  let c₂ := PrimitiveIncrement.below cw cl
  apply (RelationalTail.same_iff s₁ s₂ c₁ c₂).mpr
  apply JoinAudit.exact_enough s₁ s₂ c₁ c₂
  intro n
  obtain ⟨w,p⟩ := sw n
  obtain ⟨l,q⟩ := sl n
  obtain ⟨s,r⟩ := ss n
  exact ⟨_,_,PrimitiveIncrement.late.mpr ⟨_,_,assemble p r,assemble q r,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨_,_,p,q,rfl⟩,cancel w l s⟩

theorem offset_cauchy (sl : Supply L) (ss : Supply S) (sr : Supply R) (e : Agree R (pair L S)) :
    Cauchy S := by
  have c := (NamedGraph.trans sr ⟨e.2,e.1⟩ e).1
  exact (PiecewiseMesh.separate (PiecewiseMesh.supply.mpr ⟨sl,ss⟩) c).2

def ShiftTests (D : Value → Prop) (G H : Graph) (c d a b : Value) (S : Family) :=
  ∀ x, lt a x → lt x b → D x →
    Agree (ordinary H d x) (pair (ordinary G c x) S)

theorem exact_test_pair (gc : le c a) (hd : le d a)
    (g : Integrates G c b) (h : Integrates H d b) (ss : Supply S)
    (e : ShiftTests D G H c d a b S) {x y : Value}
    (ax : lt a x) (xy : lt x y) (yb : lt y b) (dx : D x) (dy : D y) :
    Agree (ordinary G x y) (ordinary H x y) := by
  have ay := TubePatch.smaller ax (weak xy)
  have xb := TubePatch.smaller xy (weak yb)
  have cx := TubePatch.larger gc ax
  have cy := TubePatch.larger gc ay
  have ddx := TubePatch.larger hd ax
  have ddy := TubePatch.larger hd ay
  have L := (IntrinsicNamedAddition.restrict g (refl _) cx (weak xb)).1
  have W := (IntrinsicNamedAddition.restrict g (refl _) cy (weak yb)).1
  have L' := (IntrinsicNamedAddition.restrict h (refl _) ddx (weak xb)).1
  have W' := (IntrinsicNamedAddition.restrict h (refl _) ddy (weak yb)).1
  have lx := e x ax xb dx
  have wy := e y ay yb dy
  have cs := offset_cauchy L.1 ss L'.1 lx
  have drift := PrimitiveIncrement.congr wy lx
  have fixed := common_cancel W.1 L.1 ss (MixedCriterion.law W.2) (MixedCriterion.law L.2) cs
  have rG := TolerantAnchorRecovery.rational_difference g cx xy (weak yb)
  have rH := TolerantAnchorRecovery.rational_difference h ddx xy (weak yb)
  have a₀ := PrimitiveIncrement.supply W.1 L.1
  have a₁ := PrimitiveIncrement.supply W'.1 L'.1
  have a₂ := PrimitiveIncrement.supply (PiecewiseMesh.supply.mpr ⟨W.1,ss⟩)
    (PiecewiseMesh.supply.mpr ⟨L.1,ss⟩)
  exact NamedGraph.trans a₁
    (NamedGraph.trans a₀ ⟨rG.2,rG.1⟩
      (NamedGraph.trans a₂ ⟨fixed.2,fixed.1⟩ ⟨drift.2,drift.1⟩)) rH

theorem represented (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (h : Integrates H d b) (ss : Supply S)
    (e : ShiftTests D G H c d a b S) (ds : DensePrefixes.DenseSites D a b)
    {X Y : CutHost.Point} (s : RealWindow.Span a b X Y) :
    Agree (RealWindow.readings G a b X Y) (RealWindow.readings H a b X Y) := by
  have gg := (IntrinsicNamedAddition.restrict g gc ab (refl _)).1
  have hh := (IntrinsicNamedAddition.restrict h hd ab (refl _)).1
  have z (j : Int) (hj : 0<j) :=
    TolerantAnchorRecovery.represented_at gg hh ds s j hj (fun _ _ ax xy yb dx dy=>
      NamedContinuity.close_of_agree (exact_test_pair gc hd g h ss e ax xy yb dx dy)
        (mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) hj)))))
  constructor
  · intro j hj
    obtain ⟨n,p⟩ := z j hj
    exact ⟨n,fun _ _ u v=>(p _ _ u v).2⟩
  · intro j hj
    obtain ⟨n,p⟩ := z j hj
    exact ⟨n,fun _ _ u v=>(p _ _ v u).1⟩

#print axioms common_cancel
#print axioms offset_cauchy
#print axioms exact_test_pair
#print axioms represented
end SharedAnchorOffset
