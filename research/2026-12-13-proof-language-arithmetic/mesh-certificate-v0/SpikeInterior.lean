import SpikeExterior
import SpikeActual
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

-- One synchronized pair at each requested cutoff suffices to obtain
-- a positive, independent strict separator of two Cauchy families.
theorem cut_gap (l : Cauchy L) (r : Cauchy R) (hk : 0<k)
    (d : ∀ n, ∃ x y, Late L n x ∧ Late R n y ∧ Sep k x y) :
    ∃ p, Upper L p ∧ Lower R p := by
  have j := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨a,i⟩ := l _ j
  obtain ⟨b,h⟩ := r _ j
  obtain ⟨x,y,f,g,e⟩ := d (a+b)
  obtain ⟨u,v⟩ := RelationalTail.halve e
  exact ⟨_,⟨_,j,a,fun z hz => (RelationalTail.split u z).resolve_left
    (i _ _ hz (lower_cutoff (Nat.le_add_right _ _) f))⟩,
    ⟨_,j,b,fun z hz => (RelationalTail.split v z).resolve_right
    (h _ _ (lower_cutoff (Nat.le_add_left _ _) g) hz)⟩⟩

theorem slope_ready (w : Ready (ordinary F (rat a) (rat b))) (z : Span a b X Y) :
    Ready (slope F a b X Y) :=
  RateGate.quotient (RealGrid.ready X) (Path.paths w (Path.endpoints z).1)
    (RealGrid.ready Y) (Path.paths w (Path.endpoints z).2)
    (RateMarkov.apart (RealGrid.supply X) (RealGrid.supply Y)
      (.inl (WindowRate.wide z.2.1)))

theorem punctured (w : Ready (ordinary F (rat a) (rat b))) (z : Span a b X Y) :
    Dom (signed F a b X Y) (ordinary (middle F X Y) X Y) ∧
    Dom (ordinary (middle F X Y) X Y) (signed F a b X Y) := by
  have t := Path.restriction w z
  have v := Path.any_pair w (Path.endpoints z).1 (Path.endpoints z).2
  have h := Path.recover w z
  obtain ⟨l,r⟩ := subdom (fun _ _ i => i.2.2) t (opened w z)
  exact ⟨(show Dom _ _ from ⟨v,t,h.1⟩).chain r,l.chain ⟨t,v,h.2⟩⟩

-- No monotonicity or continuity: every strict test of an integral
-- average already holds for an actual tag strictly inside the span.
theorem high_interior (w : Ready (ordinary F (rat a) (rat b))) (z : Span a b X Y)
    (h : Lower (slope F a b X Y) p) :
    ∃ T A : Point, middle F X Y T A ∧ A.L p := by
  have r := slope_ready w z
  obtain ⟨q,pq,k,hk,n,d⟩ := CleanCut.roundedL r.1 r.2 h
  obtain ⟨m,hm,i,f⟩ := WindowRate.wide z.2.1
  have t := (punctured w z).1
  obtain ⟨v,lo,hi⟩ := cut_gap (RealGrid.weight X Y (rat q)).2 t.lo.2
    (mulPos hm hk) (by
      intro j
      obtain ⟨u,e⟩ := r.1 (j+(n+i))
      obtain ⟨x,b,y,c,l,g,o,s,_,eq⟩ := SignedQuotient.late.mp e
      have wide := f x y (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) l)
        (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) o)
      have h' := d u (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) e)
      exact ⟨_,_,⟨j,Nat.le_refl _,x,y,q,lower_cutoff (Nat.le_add_right _ _) l,
        lower_cutoff (Nat.le_add_right _ _) o,RealGrid.fixed q j,rfl⟩,
        lower_cutoff (Nat.le_add_right _ _) (PrimitiveIncrement.late.mpr ⟨c,b,s,g,rfl⟩),
        carrySep rfl eq (WidthCancel.propagate wide h')⟩)
  obtain ⟨T,A,_,u,j⟩ := (ordinary_tags t.hi.1).2 v
    (RelationalTail.lower_transfer t.lo.1 t.bound hi)
  refine ⟨T,A,u,pass (A:=rat q) ?_ pq⟩
  intro e
  have i := mono z.2.1 (fun p => CutHost.asymm p e)
  exact RelationalTail.disjoint i.hi.1 (RelationalTail.lower_transfer i.lo.1 i.bound j) lo

theorem low_interior (w : Ready (ordinary F (rat a) (rat b))) (z : Span a b X Y)
    (h : Upper (slope F a b X Y) p) :
    ∃ T A : Point, middle F X Y T A ∧ A.U p := by
  have r := slope_ready w z
  obtain ⟨q,qp,k,hk,n,d⟩ := CleanCut.roundedU r.1 r.2 h
  obtain ⟨m,hm,i,f⟩ := WindowRate.wide z.2.1
  have t := (punctured w z).2
  obtain ⟨v,lo,hi⟩ := cut_gap t.hi.2 (RealGrid.weight X Y (rat q)).2
    (mulPos hm hk) (by
      intro j
      obtain ⟨u,e⟩ := r.1 (j+(n+i))
      obtain ⟨x,b,y,c,l,g,o,s,_,eq⟩ := SignedQuotient.late.mp e
      have wide := f x y (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) l)
        (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) o)
      have h' := d u (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) e)
      exact ⟨_,_,lower_cutoff (Nat.le_add_right _ _) (PrimitiveIncrement.late.mpr ⟨c,b,s,g,rfl⟩),
        ⟨j,Nat.le_refl _,x,y,q,lower_cutoff (Nat.le_add_right _ _) l,
        lower_cutoff (Nat.le_add_right _ _) o,RealGrid.fixed q j,rfl⟩,
        carrySep eq rfl (WidthCancel.propagate wide h')⟩)
  obtain ⟨T,A,_,u,j⟩ := (ordinary_tags t.lo.1).1 v (Dom.upper t lo)
  refine ⟨T,A,u,pass_right (B:=rat q) ?_ qp⟩
  intro e
  have i := mono z.2.1 (fun p => CutHost.asymm p e)
  exact RelationalTail.disjoint i.hi.1 (RelationalTail.lower_transfer i.lo.1 i.bound hi) j

#print axioms cut_gap
#print axioms slope_ready
#print axioms punctured
#print axioms high_interior
#print axioms low_interior
end Stair
end Twin
end Spike.Stack
