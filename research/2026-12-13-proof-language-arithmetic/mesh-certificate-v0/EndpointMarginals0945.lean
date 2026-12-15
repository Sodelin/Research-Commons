import GaugeJointConvergence0940
set_option autoImplicit false
namespace EndpointMarginals0945
open ModulusZone (Value)
open EndpointMotion (add)
open OrientedCut (neg)
open RelationalTail (Cauchy Supply)
open CutHost (Point)
open RationalDensity (Graph)
open RationalCancellationTransfer (image RationalExact)
open RealWindow (Span)
open OrdinaryFreeSeam (Integrates)

variable {L R : RelationalTail.Family}

/-- Here the difference permits all independent pairs. Fixing one late
    reference reading recovers Cauchy convergence of the other side. -/
theorem difference_cauchy_iff (sl : Supply L) (sr : Supply R) :
    Cauchy (PrimitiveIncrement.difference R L) ↔ Cauchy R ∧ Cauchy L := by
  refine ⟨fun c=>⟨?_,?_⟩,fun h=>PrimitiveIncrement.below h.1 h.2⟩
  · intro k hk
    obtain ⟨n,h⟩ := c k hk
    obtain ⟨l,hl⟩ := sl n
    exact ⟨n,fun x y hx hy bad=>h _ _
      (PrimitiveIncrement.late.mpr ⟨x,l,hx,hl,rfl⟩)
      (PrimitiveIncrement.late.mpr ⟨y,l,hy,hl,rfl⟩)
      ((FamilyFTC.shiftSep _ _ _ _).mpr bad)⟩
  · intro k hk
    obtain ⟨n,h⟩ := c k hk
    obtain ⟨r,hr⟩ := sr n
    refine ⟨n,fun x y hx hy bad=>h _ _
      (PrimitiveIncrement.late.mpr ⟨r,y,hr,hy,rfl⟩)
      (PrimitiveIncrement.late.mpr ⟨r,x,hr,hx,rfl⟩) ?_⟩
    rw [Spike.Stack.symV r (neg y),Spike.Stack.symV r (neg x)]
    exact (FamilyFTC.shiftSep _ _ _ _).mpr (OrientedCut.reflected.mpr bad)

variable {G : Graph} {P : Value → Value} {a b : Value} {X Y : Point}

theorem rational_exact_marginals (g : Integrates G a b) (s : Span a b X Y)
    (f : RationalExact G a b (CompletedPacket.increment P)) :
    Cauchy (image P a b X) ∧ Cauchy (image P a b Y) := by
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
  have mapSupply {T : Point} (sr : Supply (NamedWindowTransfer.restrict a b T)) :
      Supply (image P a b T) := by
    intro n
    obtain ⟨x,i,ni,e⟩ := sr n
    exact ⟨P x,i,ni,x,e,rfl⟩
  have jc := GaugeJointConvergence0940.joint_cauchy g s f
  have c : Cauchy (PrimitiveIncrement.difference (image P a b Y) (image P a b X)) := by
    intro j hj
    obtain ⟨n,h⟩ := jc j hj
    exact ⟨n,fun x y hx hy=>h x y ((RationalCancellationTransfer.difference_late P).mpr hx)
      ((RationalCancellationTransfer.difference_late P).mpr hy)⟩
  have t := (difference_cauchy_iff (mapSupply sx) (mapSupply sy)).mp c
  exact ⟨t.2,t.1⟩

theorem checked_marginals (cert : DiagonalGauge0935.CheckedDiagonal G P a b)
    (g : Integrates G a b) (s : Span a b X Y) :
    Cauchy (image P a b X) ∧ Cauchy (image P a b Y) :=
  rational_exact_marginals g s (DiagonalGauge0935.diagonal_exact cert g)

/-- Each endpoint's full family gives a cut; no separate law, choice
    of a representative sequence, or convergence hypothesis is needed. -/
theorem checked_endpoint_cuts (cert : DiagonalGauge0935.CheckedDiagonal G P a b)
    (g : Integrates G a b) (s : Span a b X Y) :
    CutShape.IsCut (image P a b X) ∧ CutShape.IsCut (image P a b Y) := by
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
  have mapSupply {T : Point} (sr : Supply (NamedWindowTransfer.restrict a b T)) :
      Supply (image P a b T) := by
    intro n
    obtain ⟨x,i,ni,e⟩ := sr n
    exact ⟨P x,i,ni,x,e,rfl⟩
  obtain ⟨cx,cy⟩ := checked_marginals cert g s
  exact ⟨CleanCut.cut (mapSupply sx) cx,CleanCut.cut (mapSupply sy) cy⟩

open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)

private theorem visible_sep {v w : Value} (h : lt v w) :
    RelationalTail.Sep (v.d*w.d) v w := by
  have q := scale (mulPos v.pos w.pos) (show 1≤w.v*v.d-v.v*w.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at q
  exact q

theorem aliases_of_cauchy {x y : Value} (ax : le a x) (xb : le x b) (e : Same x y)
    (c : Cauchy (image P a b (CutHost.rat x))) : Same (P x) (P y) := by
  have u (i : Nat) : RelationalTail.Late (image P a b (CutHost.rat x)) i (P x) := by
    exact ⟨i,Nat.le_refl _,x,⟨ClosureTag.estimate_rat x (positive i),ax,xb⟩,rfl⟩
  have v (i : Nat) : RelationalTail.Late (image P a b (CutHost.rat x)) i (P y) := by
    obtain ⟨l,r,lp,rp,w,lx,xr⟩ := ClosureTag.estimate_rat x (positive i)
    exact ⟨i,Nat.le_refl _,y,⟨⟨l,r,lp,rp,w,GaugeReplay.carryLe rfl e lx,
      GaugeReplay.carryLe e rfl xr⟩,GaugeReplay.carryLe rfl e ax,GaugeReplay.carryLe e rfl xb⟩,rfl⟩
  apply anti
  · apply order
    intro bad
    obtain ⟨i,h⟩ := c _ (mulPos (P y).pos (P x).pos)
    exact h _ _ (u i) (v i) (visible_sep bad)
  · apply order
    intro bad
    obtain ⟨i,h⟩ := c _ (mulPos (P x).pos (P y).pos)
    exact h _ _ (v i) (u i) (visible_sep bad)

theorem rational_exact_aliases {x y : Value} (g : Integrates G a b)
    (f : RationalExact G a b (CompletedPacket.increment P)) (ax : le a x) (xb : le x b)
    (e : Same x y) : Same (P x) (P y) := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  by_cases p : x.v*b.d<b.v*x.d
  · have s : Span a b (CutHost.rat x) (CutHost.rat b) :=
      ⟨fun z za => TubePatch.smaller za ax, CutHost.embed.mpr p,fun _ v=>v⟩
    exact aliases_of_cauchy ax xb e (rational_exact_marginals g s f).1
  · have ea := anti xb (order p)
    have s : Span a b (CutHost.rat a) (CutHost.rat x) :=
      ⟨fun _ v=>v,CutHost.embed.mpr (GaugeReplay.carryLt rfl ea.symm ab),fun _ v=>TubePatch.larger xb v⟩
    exact aliases_of_cauchy ax xb e (rational_exact_marginals g s f).2

#print axioms rational_exact_aliases
#print axioms aliases_of_cauchy
#print axioms checked_endpoint_cuts
#print axioms difference_cauchy_iff
#print axioms rational_exact_marginals
#print axioms checked_marginals
end EndpointMarginals0945
