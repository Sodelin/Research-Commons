import ApproximateSpokes
set_option autoImplicit false
namespace VariableAnchorRecovery
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RealWindow (Span readings)
open CutHost (Point rat)
open PrimitiveIncrement (difference)
variable {a b c : Value} {G H : Graph}

def MixedTests (D : Value → Prop) (G H : Graph) (a b : Value) :=
  ∀ c, lt a c → lt c b → D c →
    ApproximateSpokes.Left G H a c ∨ ApproximateSpokes.Right G H c b

private theorem represented_link (g : Integrates G a b) (h : Integrates H a b)
    {x y : Value} (ax : le a x) (xy : lt x y) (yb : le y b) :
    Agree (ordinary G x y) (ordinary H x y) ↔
      Agree (readings G a b (rat x) (rat y)) (readings H a b (rat x) (rat y)) := by
  obtain ⟨ig,eg⟩ := IntrinsicNamedAddition.restrict g ax xy yb
  obtain ⟨ih,eh⟩ := IntrinsicNamedAddition.restrict h ax xy yb
  have s := IntrinsicNamedAddition.rational_span ax xy yb
  exact ⟨fun q=>NamedGraph.trans ih.1 (NamedGraph.trans ig.1 ⟨eg.2,eg.1⟩ q) eh,
    fun q=>NamedGraph.trans (RealWindow.restriction h.1 h.2 s).1
      (NamedGraph.trans (RealWindow.restriction g.1 g.2 s).1 eg q) ⟨eh.2,eh.1⟩⟩

theorem subtract_suffix (g : Integrates G a b) {X Y Z : Point}
    (l : Span a b X Y) (r : Span a b Y Z) :
    Agree (difference (readings G a b X Z) (readings G a b Y Z))
      (readings G a b X Y) := by
  have w : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have sl := RealWindow.restriction g.1 g.2 l
  have sr := RealWindow.restriction g.1 g.2 r
  have sw := RealWindow.restriction g.1 g.2 w
  have e : MovingSeam.Exact (readings G a b Y Z) (readings G a b X Y)
      (readings G a b X Z) := by
    intro n
    obtain ⟨x,y,p,q,t⟩ := RealJoin.exact sl.1 sr.1 n
    refine ⟨y,x,q,p,?_⟩
    rw [Spike.Stack.symV y x]
    exact t
  exact (PrimitiveIncrement.exact_increment e
    (MixedCriterion.law sr.2) (MixedCriterion.law sl.2) (MixedCriterion.law sw.2)).2.2

theorem prefix_from_suffix (g : Integrates G a b) (h : Integrates H a b)
    (ac : lt a c) (cb : lt c b) (w : Agree (ordinary G a b) (ordinary H a b))
    (r : Agree (ordinary G c b) (ordinary H c b)) :
    Agree (ordinary G a c) (ordinary H a c) := by
  have ab := TubePatch.smaller ac (weak cb)
  have l := IntrinsicNamedAddition.rational_span (refl _) ac (weak cb)
  have s := IntrinsicNamedAddition.rational_span (weak ac) cb (refl _)
  have whole := IntrinsicNamedAddition.rational_span (refl _) ab (refl _)
  have A := subtract_suffix g l s
  have B := subtract_suffix h l s
  have W := (represented_link g h (refl _) ab (refl _)).mp w
  have R := (represented_link g h (weak ac) cb (refl _)).mp r
  have E := PrimitiveIncrement.congr W R
  have sg := PrimitiveIncrement.supply (RealWindow.restriction g.1 g.2 whole).1
    (RealWindow.restriction g.1 g.2 s).1
  have sh := PrimitiveIncrement.supply (RealWindow.restriction h.1 h.2 whole).1
    (RealWindow.restriction h.1 h.2 s).1
  exact (represented_link g h (refl _) ac (weak cb)).mpr
    (NamedGraph.trans sh (NamedGraph.trans sg ⟨A.2,A.1⟩ E) B)

theorem left_match (g : Integrates G a b) (h : Integrates H a b)
    (ac : lt a c) (cb : lt c b) (p : ApproximateSpokes.Left G H a c) :
    Agree (ordinary G a c) (ordinary H a c) := by
  have g' := (IntrinsicNamedAddition.restrict g (refl _) ac (weak cb)).1
  have h' := (IntrinsicNamedAddition.restrict h (refl _) ac (weak cb)).1
  exact CofinalEndpointSpokes.flip_agree.mpr
    (ApproximateSpokes.fixed_total (TwoEndpointRepair.flip_integrates g')
      (TwoEndpointRepair.flip_integrates h') (ApproximateSpokes.flip_left p))

theorem right_match (g : Integrates G a b) (h : Integrates H a b)
    (ac : lt a c) (cb : lt c b) (p : ApproximateSpokes.Right G H c b) :
    Agree (ordinary G c b) (ordinary H c b) :=
  ApproximateSpokes.fixed_total (IntrinsicNamedAddition.restrict g (weak ac) cb (refl _)).1
    (IntrinsicNamedAddition.restrict h (weak ac) cb (refl _)).1 p

private theorem right_alias (g : Integrates G a b) (h : Integrates H a b)
    (cy : lt a c) (cb : le c b) (bc : le b c)
    (w : Agree (ordinary G a b) (ordinary H a b)) :
    Agree (ordinary G a c) (ordinary H a c) := by
  have v := anti cb bc
  have y : CutHost.Same (rat c) (rat b) :=
    fun _=>⟨⟨GaugeReplay.carryLt rfl v,GaugeReplay.carryLt rfl v.symm⟩,
      ⟨GaugeReplay.carryLt v rfl,GaugeReplay.carryLt v.symm rfl⟩⟩
  have s := IntrinsicNamedAddition.rational_span (refl _) cy cb
  have t := IntrinsicNamedAddition.rational_span (refl _) (TubePatch.smaller cy cb) (refl _)
  have u := PrefixDeterminesIntegral.aliases g s (fun _=>⟨Iff.rfl,Iff.rfl⟩) y
  have v' := PrefixDeterminesIntegral.aliases h s (fun _=>⟨Iff.rfl,Iff.rfl⟩) y
  exact (represented_link g h (refl _) cy cb).mpr
    (NamedGraph.trans (RealWindow.restriction h.1 h.2 t).1
      (NamedGraph.trans (RealWindow.restriction g.1 g.2 t).1 u
        ((represented_link g h (refl _) (TubePatch.smaller cy cb) (refl _)).mp w)) ⟨v'.2,v'.1⟩)

theorem prefixes {D : Value → Prop} (g : Integrates G a b) (h : Integrates H a b)
    (w : Agree (ordinary G a b) (ordinary H a b)) (p : MixedTests D G H a b) :
    DensePrefixes.Tested D G H a b := by
  intro c ac cb dc
  by_cases q : c.v*b.d<b.v*c.d
  · cases p c ac q dc with
    | inl e => exact left_match g h ac q e
    | inr e => exact prefix_from_suffix g h ac q w (right_match g h ac q e)
  · exact right_alias g h ac cb (order q) w

theorem all_represented {D : Value → Prop} (g : Integrates G a b) (h : Integrates H a b)
    (d : DensePrefixes.DenseSites D a b) (w : Agree (ordinary G a b) (ordinary H a b))
    (p : MixedTests D G H a b) {X Y : Point} (s : Span a b X Y) :
    Agree (readings G a b X Y) (readings H a b X Y) :=
  DensePrefixes.all_represented g h d (prefixes g h w p) s

theorem calibrate_total (g : Integrates G a b) (h : Integrates H a b)
    (ac : lt a c) (cb : lt c b) (p : ApproximateSpokes.Left G H a c)
    (q : ApproximateSpokes.Right G H c b) :
    Agree (ordinary G a b) (ordinary H a b) := by
  have ab := TubePatch.smaller ac (weak cb)
  have x := IntrinsicNamedAddition.rational_span (refl _) ac (weak cb)
  have y := IntrinsicNamedAddition.rational_span (weak ac) cb (refl _)
  have z := IntrinsicNamedAddition.rational_span (refl _) ab (refl _)
  have L := FixedSorted.both (RealWindow.restriction g.1 g.2 x).1
    (RealWindow.restriction h.1 h.2 x).1
    ((represented_link g h (refl _) ac (weak cb)).mp (left_match g h ac cb p))
  have R := FixedSorted.both (RealWindow.restriction g.1 g.2 y).1
    (RealWindow.restriction h.1 h.2 y).1
    ((represented_link g h (weak ac) cb (refl _)).mp (right_match g h ac cb q))
  have sg := RealWindow.restriction g.1 g.2 z
  have sh := RealWindow.restriction h.1 h.2 z
  apply (represented_link g h (refl _) ab (refl _)).mpr
  apply (RelationalTail.same_iff sg.1 sh.1 (MixedCriterion.law sg.2) (MixedCriterion.law sh.2)).mpr
  intro w
  refine ((RealJoin.ordinary g.1 g.2 x y w).1.trans ?_).trans
    (RealJoin.ordinary h.1 h.2 x y w).1.symm
  constructor
  · rintro ⟨u,v,lu,rv,e⟩
    exact ⟨u,v,(L u).1.mp lu,(R v).1.mp rv,e⟩
  · rintro ⟨u,v,lu,rv,e⟩
    exact ⟨u,v,(L u).1.mpr lu,(R v).1.mpr rv,e⟩

theorem calibrated {D : Value → Prop} (g : Integrates G a b) (h : Integrates H a b)
    (d : DensePrefixes.DenseSites D a b) (p : MixedTests D G H a b)
    (ac : lt a c) (cb : lt c b) (l : ApproximateSpokes.Left G H a c)
    (r : ApproximateSpokes.Right G H c b) {X Y : Point} (s : Span a b X Y) :
    Agree (readings G a b X Y) (readings H a b X Y) :=
  all_represented g h d (calibrate_total g h ac cb l r) p s

theorem exact_criterion {D : Value → Prop} (g : Integrates G a b) (h : Integrates H a b)
    (d : DensePrefixes.DenseSites D a b) :
    (Agree (ordinary G a b) (ordinary H a b) ∧ MixedTests D G H a b) ↔
      ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  constructor
  · intro e _ _ s
    exact all_represented g h d e.1 e.2 s
  · intro e
    have eq := (RationalDeterminesRepresented1100.equivalent g h).mpr e
    have ab := (OrdinaryTag.supply.mp g.1).1
    refine ⟨eq a b (refl _) ab (refl _),?_⟩
    intro c ac cb _
    exact .inr (ApproximateSpokes.converse
      (IntrinsicNamedAddition.restrict g (weak ac) cb (refl _)).1
      (IntrinsicNamedAddition.restrict h (weak ac) cb (refl _)).1
      (eq c b (weak ac) cb (refl _)))

#print axioms calibrate_total
#print axioms calibrated
#print axioms exact_criterion
#print axioms subtract_suffix
#print axioms prefix_from_suffix
#print axioms left_match
#print axioms right_match
#print axioms prefixes
#print axioms all_represented
end VariableAnchorRecovery
