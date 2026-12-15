import CalibratedAnchorOffset
set_option autoImplicit false
namespace CalibrationCharacterization
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open PiecewiseMesh (pair assemble)
open PrimitiveIncrement (difference)
open RealWindow (Span readings)
open CutHost (rat)
variable {A B C E : Family} {G H : Graph} {a b c d p : Value} {D : Value → Prop}

def Ready (F : Family) := Supply F ∧ Cauchy F

private theorem diff {F G : Family} (f : Ready F) (g : Ready G) : Ready (difference F G) :=
  ⟨PrimitiveIncrement.supply f.1 g.1,PrimitiveIncrement.below f.2 g.2⟩

private theorem sym {L R : Family} (e : Agree L R) : Agree R L := ⟨e.2,e.1⟩

private theorem conS : Supply (constant (atom 0)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
private theorem conC : Cauchy (constant (atom 0)) := by
  intro j hj
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ e
  exact noLt (refl _) (RelationalTail.pos hj e)

private theorem neutral (v : Value) : Same (add v (atom 0)) v := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm v.d 1,Int.one_mul]

theorem self_zero (f : Ready A) : Agree (difference A A) (constant (atom 0)) := by
  have w := diff f f
  apply (RelationalTail.same_iff w.1 conS w.2 conC).mpr
  apply JoinAudit.exact_enough w.1 conS w.2 conC
  intro n
  obtain ⟨x,p⟩ := f.1 n
  exact ⟨_,_,PrimitiveIncrement.late.mpr ⟨x,x,p,p,rfl⟩,⟨n,Nat.le_refl _,rfl⟩,
    ZeroSeamCriterion.offset_zero.mpr rfl⟩

private theorem pair_zero (f : Ready A) : Agree (pair A (constant (atom 0))) A := by
  have s := PiecewiseMesh.supply.mpr ⟨f.1,conS⟩
  have c := PiecewiseMesh.close f.2 conC
  apply (RelationalTail.same_iff s f.1 c f.2).mpr
  apply JoinAudit.exact_enough s f.1 c f.2
  intro n
  obtain ⟨x,h⟩ := f.1 n
  exact ⟨_,x,assemble h ⟨n,Nat.le_refl _,rfl⟩,h,neutral x⟩

theorem zero_iff (f : Ready A) (g : Ready B) :
    Agree (difference A B) (constant (atom 0)) ↔ Agree A B := by
  constructor
  · intro e
    have u := CalibratedAnchorOffset.recover g.1 f.1 g.2 f.2
    have v := CalibratedAnchorOffset.pair_right g.2 e
    exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨g.1,conS⟩)
      (NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨g.1,(diff f g).1⟩) (sym u) v) (pair_zero g)
  · intro e
    exact NamedGraph.trans (diff g g).1 (PrimitiveIncrement.congr e ⟨g.2,g.2⟩) (self_zero g)

/-- Four independent names permit an exact common witness for either
    parenthesization of their signed rectangle. -/
theorem interchange (a : Ready A) (b : Ready B) (c : Ready C) (e : Ready E) :
    Agree (difference (difference A B) (difference C E))
      (difference (difference A C) (difference B E)) := by
  have f := diff (diff a b) (diff c e)
  have g := diff (diff a c) (diff b e)
  apply (RelationalTail.same_iff f.1 g.1 f.2 g.2).mpr
  apply JoinAudit.exact_enough f.1 g.1 f.2 g.2
  intro n
  obtain ⟨w0,h0⟩ := a.1 n
  obtain ⟨w1,h1⟩ := b.1 n
  obtain ⟨w2,h2⟩ := c.1 n
  obtain ⟨w3,h3⟩ := e.1 n
  have l := PrimitiveIncrement.late.mpr ⟨_,_,PrimitiveIncrement.late.mpr ⟨w0,w1,h0,h1,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨w2,w3,h2,h3,rfl⟩,rfl⟩
  have r := PrimitiveIncrement.late.mpr ⟨_,_,PrimitiveIncrement.late.mpr ⟨w0,w2,h0,h2,rfl⟩,
    PrimitiveIncrement.late.mpr ⟨w1,w3,h1,h3,rfl⟩,rfl⟩
  refine ⟨_,_,l,r,?_⟩
  change Same (add (add w0 (neg w1)) (neg (add w2 (neg w3))))
    (add (add w0 (neg w2)) (neg (add w1 (neg w3))))
  rw [Spike.Stack.negative,Spike.Stack.negative]
  rw [Spike.Stack.exchange w0 (neg w1) (neg w2) (neg (neg w3))]
  exact rfl

theorem rectangle (a : Ready A) (b : Ready B) (c : Ready C) (e : Ready E) :
    Agree (difference A B) (difference C E) ↔ Agree (difference A C) (difference B E) := by
  let l := diff (diff a b) (diff c e)
  let r := diff (diff a c) (diff b e)
  have u := interchange a b c e
  constructor
  · intro x
    exact (zero_iff (diff a c) (diff b e)).mp
      (NamedGraph.trans l.1 (sym u) ((zero_iff (diff a b) (diff c e)).mpr x))
  · intro x
    exact (zero_iff (diff a b) (diff c e)).mp
      (NamedGraph.trans r.1 u ((zero_iff (diff a c) (diff b e)).mpr x))

private theorem prefix_alias {a b x y : Value} (g : Integrates G a b)
    (ax : lt a x) (ay : lt a y) (xb : le x b) (yb : le y b) (e : Same x y) :
    Agree (ordinary G a x) (ordinary G a y) := by
  have s := IntrinsicNamedAddition.rational_span (refl _) ax xb
  have t := IntrinsicNamedAddition.rational_span (refl _) ay yb
  have q : CutHost.Same (rat x) (rat y) :=
    fun _=>⟨⟨GaugeReplay.carryLt rfl e,GaugeReplay.carryLt rfl e.symm⟩,
      ⟨GaugeReplay.carryLt e rfl,GaugeReplay.carryLt e.symm rfl⟩⟩
  have e' := PrefixDeterminesIntegral.aliases g s (fun _=>⟨Iff.rfl,Iff.rfl⟩) q
  exact NamedGraph.trans (RealWindow.restriction g.1 g.2 t).1
    (NamedGraph.trans (RealWindow.restriction g.1 g.2 s).1
      (IntrinsicNamedAddition.restrict g (refl _) ax xb).2 e')
    (sym (IntrinsicNamedAddition.restrict g (refl _) ay yb).2)

theorem necessity (gc : le c a) (hd : le d a) (ap : lt a p) (pb : lt p b)
    (g : Integrates G c b) (h : Integrates H d b)
    (e : RationalDeterminesRepresented1100.IntervalAgreement G H a b) :
    CalibratedAnchorOffset.Calibrated D G H c d a b p := by
  intro x ax xb _
  have cx := TubePatch.larger gc ax
  have cp := TubePatch.larger gc ap
  have ddx := TubePatch.larger hd ax
  have ddp := TubePatch.larger hd ap
  have ready {J : Graph} {o y : Value} (i : Integrates J o b) (oy : lt o y) (yb : lt y b) :
      Ready (ordinary J o y) :=
    let z := (IntrinsicNamedAddition.restrict i (refl _) oy (weak yb)).1
    ⟨z.1,MixedCriterion.law z.2⟩
  have gx := ready g cx xb
  have gp := ready g cp pb
  have hx := ready h ddx xb
  have hp := ready h ddp pb
  by_cases px : p.v*x.d<x.v*p.d
  · have G := TolerantAnchorRecovery.rational_difference g cp px (weak xb)
    have H := TolerantAnchorRecovery.rational_difference h ddp px (weak xb)
    have m := e p x (weak ap) px (weak xb)
    have sg := (IntrinsicNamedAddition.restrict g (weak cp) px (weak xb)).1.1
    have sh := (IntrinsicNamedAddition.restrict h (weak ddp) px (weak xb)).1.1
    exact (rectangle hx gx hp gp).mpr (NamedGraph.trans sg (NamedGraph.trans sh H (sym m)) (sym G))
  · by_cases xp : x.v*p.d<p.v*x.d
    · have G := TolerantAnchorRecovery.rational_difference g cx xp (weak pb)
      have H := TolerantAnchorRecovery.rational_difference h ddx xp (weak pb)
      have m := e x p (weak ax) xp (weak pb)
      have sg := (IntrinsicNamedAddition.restrict g (weak cx) xp (weak pb)).1.1
      have sh := (IntrinsicNamedAddition.restrict h (weak ddx) xp (weak pb)).1.1
      exact sym ((rectangle hp gp hx gx).mpr (NamedGraph.trans sg (NamedGraph.trans sh H (sym m)) (sym G)))
    · have s := anti (order px) (order xp)
      exact PrimitiveIncrement.congr (prefix_alias h ddx ddp (weak xb) (weak pb) s)
        (prefix_alias g cx cp (weak xb) (weak pb) s)

theorem exact_criterion (gc : le c a) (hd : le d a) (ap : lt a p) (pb : lt p b)
    (g : Integrates G c b) (h : Integrates H d b) (ds : DensePrefixes.DenseSites D a b) :
    CalibratedAnchorOffset.Calibrated D G H c d a b p ↔
      ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  have ab := TubePatch.smaller ap (weak pb)
  constructor
  · intro e X Y s
    exact SharedAnchorOffset.represented gc hd ab g h (CalibratedAnchorOffset.computed_supply gc hd ap pb g h.1)
      (CalibratedAnchorOffset.converts gc hd ap pb g h.1 e) ds s
  · intro e
    have ig := (IntrinsicNamedAddition.restrict g gc ab (refl _)).1
    have ih := (IntrinsicNamedAddition.restrict h hd ab (refl _)).1
    exact necessity gc hd ap pb g h ((RationalDeterminesRepresented1100.equivalent ig ih).mpr e)

#print axioms self_zero
#print axioms zero_iff
#print axioms interchange
#print axioms rectangle
#print axioms necessity
#print axioms exact_criterion
end CalibrationCharacterization
