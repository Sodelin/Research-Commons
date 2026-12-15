import SpikeStairs
import RateMarkov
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

-- Signed secants of an actual primitive, with independently read
-- endpoint and primitive values; only the represented separation matters.
theorem reflect (o : less X Y) (v : Ready L) (w : Ready R)
    (l : Below (score X Y A) (difference R L))
    (r : Below (difference R L) (score X Y B)) :
    Dom (guess A) (rate (guess X) L (guess Y) R) ∧
    Dom (rate (guess X) L (guess Y) R) (guess B) := by
  have z := RateGate.quotient (RealGrid.ready X) v (RealGrid.ready Y) w
    (RateMarkov.apart (RealGrid.supply X) (RealGrid.supply Y) (.inl (WindowRate.wide o)))
  obtain ⟨m,hm,i,d⟩ := WindowRate.wide o
  refine ⟨⟨RealGrid.ready A,z,?_⟩,⟨z,RealGrid.ready B,?_⟩⟩
  · intro k hk
    obtain ⟨j,t⟩ := l _ (mulPos hm hk)
    refine ⟨i+j,?_⟩
    intro a s f g e
    obtain ⟨x,p,y,q,u,b,c,h,_,eq⟩ := SignedQuotient.late.mp g
    have wide := d _ _ (lower_cutoff (Nat.le_add_right _ _) u)
      (lower_cutoff (Nat.le_add_right _ _) c)
    exact t _ _ ⟨i+j,Nat.le_add_left _ _,x,y,a,u,c,f,rfl⟩
      (lower_cutoff (Nat.le_add_left _ _) (PrimitiveIncrement.late.mpr ⟨q,p,h,b,rfl⟩))
      (carrySep eq rfl (WidthCancel.propagate wide e))
  intro k hk
  obtain ⟨j,t⟩ := r _ (mulPos hm hk)
  refine ⟨i+j,?_⟩
  intro s a g f e
  obtain ⟨x,p,y,q,u,b,c,h,_,eq⟩ := SignedQuotient.late.mp g
  have wide := d _ _ (lower_cutoff (Nat.le_add_right _ _) u)
    (lower_cutoff (Nat.le_add_right _ _) c)
  exact t _ _ (lower_cutoff (Nat.le_add_left _ _) (PrimitiveIncrement.late.mpr ⟨q,p,h,b,rfl⟩))
    ⟨i+j,Nat.le_add_left _ _,x,y,a,u,c,f,rfl⟩
    (carrySep rfl eq (WidthCancel.propagate wide e))

theorem envelope (z : Ready (ordinary F X Y))
    (d : ∀ T Z, Tagged X T Y → F T Z → ¬less Z A ∧ ¬less B Z) :
    Dom (score X Y A) (ordinary F X Y) ∧ Dom (ordinary F X Y) (score X Y B) := by
  constructor
  · apply cofinal_dom (RealGrid.weight _ _ _) z
    intro n
    obtain ⟨_,j,p,S,f,_⟩ := z.1 n
    obtain ⟨_,q,_,r,_,u⟩ := straddle (ready f) (positive j)
    obtain ⟨k,hk,i,l⟩ := Dom.upper (constant_box f d).1 r
    obtain ⟨x,t⟩ := RealGrid.weight X Y A |>.1 (n+i)
    exact ⟨x,q,lower_cutoff (Nat.le_add_right _ _) t,⟨j,p,S,f,u⟩,
      weak (RelationalTail.pos hk (l _ (lower_cutoff (Nat.le_add_left _ _) t)))⟩
  apply cofinal_dom z (RealGrid.weight _ _ _)
  intro n
  obtain ⟨_,j,p,S,f,_⟩ := z.1 n
  obtain ⟨q,_,r,_,u,_⟩ := straddle (ready f) (positive j)
  obtain ⟨k,hk,i,l⟩ := RelationalTail.lower_transfer (ready f).1 (constant_box f d).2.bound r
  obtain ⟨x,t⟩ := RealGrid.weight X Y B |>.1 (n+i)
  exact ⟨q,x,⟨j,p,S,f,u⟩,lower_cutoff (Nat.le_add_right _ _) t,
    weak (RelationalTail.pos hk (l _ (lower_cutoff (Nat.le_add_left _ _) t)))⟩

def slope (F : Data) (a b : Value) (X Y : Point) :=
  rate (guess X) (accum F a b X) (guess Y) (accum F a b Y)

theorem enclose_slope (w : Ready (ordinary F (rat a) (rat b))) (e : Span a b X Y)
    (d : ∀ T Z, Tagged X T Y → F T Z → ¬less Z A ∧ ¬less B Z) :
    Dom (guess A) (slope F a b X Y) ∧ Dom (slope F a b X Y) (guess B) := by
  have z := Path.restriction w e
  have y := Path.any_pair w (Path.endpoints e).1 (Path.endpoints e).2
  have h := Path.recover w e
  obtain ⟨l,r⟩ := envelope z d
  exact reflect e.2.1 (Path.paths w (Path.endpoints e).1) (Path.paths w (Path.endpoints e).2)
    (l.chain ⟨z,y,h.2⟩).bound ((show Dom _ _ from ⟨y,z,h.1⟩).chain r).bound

-- No continuity assumption. Slope on [X,Y] lies between readings
-- at X and Y whenever these bound all intermediate legal outputs.
theorem monotone_slope (w : Ready (ordinary F (rat a) (rat b))) (e : Span a b X Y)
    (g : WeakRise F X Y) (x : F X A) (y : F Y B) :
    Dom (guess A) (slope F a b X Y) ∧ Dom (slope F a b X Y) (guess B) := by
  apply enclose_slope w e
  intro T Z t f
  exact ⟨g _ _ _ _ (first e.2.1) t x f
     (fun k => let ⟨p,tp,xp⟩ := k; T.core.apart _ (t.1 _ xp) tp),
    g _ _ _ _ t (last e.2.1) f y
     (fun k => let ⟨p,yp,tp⟩ := k; T.core.apart _ tp (t.2 _ yp))⟩

#print axioms reflect
#print axioms envelope
#print axioms enclose_slope
#print axioms monotone_slope
end Stair
end Twin
end Spike.Stack
