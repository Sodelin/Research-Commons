import SpikeOnce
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

-- Only the endpoints of these finite cells are sampled. Shared nodes
-- may use different eligible names of the ordinate on the two sides.
inductive Ends (F : Data) (m : Int) :
    Point → Point → Family → Family → Prop where
  | leaf {X Y A B} : less X Y → Fine m X Y → F X A → F Y B →
      Ends F m X Y (score X Y A) (score X Y B)
  | join {X Z Y L R U V} : Ends F m X Z L R → Ends F m Z Y U V →
      Ends F m X Y (pair L U) (pair R V)

theorem Ends.ordered (h : Ends F m X Y L R) : less X Y := by
  induction h with
  | leaf o => exact o
  | join _ _ p q => exact CutHost.trans p q

theorem first (e : less X Y) : Tagged X X Y := ⟨fun _ t => t,fun _ t => to_right e t⟩
theorem last (e : less X Y) : Tagged X Y Y := ⟨fun _ t => to_left e t,fun _ t => t⟩

theorem WeakRise.left (g : WeakRise F X Y) (o : less M Y) : WeakRise F X M :=
  fun _ _ _ _ t u => g _ _ _ _ (grow_left t o) (grow_left u o)

theorem WeakRise.right (g : WeakRise F X Y) (o : less X M) : WeakRise F M Y :=
  fun _ _ _ _ t u => g _ _ _ _ (grow_right o t) (grow_right o u)

theorem Ends.wedge (h : Ends F m X Y L R) (g : WeakRise F X Y) : Wedge F m X Y L R := by
  induction h with
  | leaf o f a b =>
    exact .leaf o f (first o) a (last o) b (g _ _ _ _ (first o) (last o) a b (CutHost.asymm o))
  | join a b p q => exact .join (p (g.left b.ordered)) (q (g.right a.ordered))

theorem Ends.values (h : Ends F m X Y L R) : (∃ A, F X A) ∧ (∃ B, F Y B) := by
  induction h with
  | leaf _ _ a b => exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  | join _ _ p q => exact ⟨p.1,q.2⟩

theorem constant_box (h : Mesh F m X Y S)
    (d : ∀ T Z, Tagged X T Y → F T Z → ¬less Z A ∧ ¬less B Z) :
    Dom (score X Y A) S ∧ Dom S (score X Y B) := by
  induction h with
  | leaf o _ t f =>
    obtain ⟨a,b⟩ := d _ _ t f
    exact ⟨mono o a,mono o b⟩
  | @join X M Y _ _ p q l r =>
    obtain ⟨a,b⟩ := l (fun _ _ t => d _ _ (grow_left t (ordered q)))
    obtain ⟨c,e⟩ := r (fun _ _ t => d _ _ (grow_right (ordered p) t))
    exact ⟨(split_score X M Y A).1.chain (a.sum c),(b.sum e).chain (split_score X M Y B).2⟩

theorem Dom.upper (h : Dom L R) (r : Upper R p) : Upper L p := by
  obtain ⟨k,hk,i,g⟩ := r
  have d := mulPos (positive 1) hk
  obtain ⟨j,f⟩ := h.bound _ d
  obtain ⟨v,w⟩ := h.hi.1 (i+j)
  exact ⟨_,d,j,fun u t =>
    (RelationalTail.split (g v (lower_cutoff (Nat.le_add_right _ _) w)) u).resolve_left
      (f u v t (lower_cutoff (Nat.le_add_left _ _) w))⟩

-- Direct sandwich, on every finite endpoint partition; the enclosed
-- integral still quantifies over all independently tagged partitions.
theorem Ends.sandwich (h : Ends F m X Y L R) (g : WeakRise F X Y)
    (s : Rich F X Y) : Dom L (ordinary F X Y) ∧ Dom (ordinary F X Y) R := by
  induction h with
  | @leaf X Y A B o _ a b =>
    have z := endpoint g o s a b
    have d : ∀ T Z, Tagged X T Y → F T Z → ¬less Z A ∧ ¬less B Z := by
      intro T Z t f
      exact ⟨g _ _ _ _ (first o) t a f
         (fun e => let ⟨p,tp,xp⟩ := e; T.core.apart _ (t.1 _ xp) tp),
        g _ _ _ _ t (last o) f b
         (fun e => let ⟨p,yp,tp⟩ := e; T.core.apart _ tp (t.2 _ yp))⟩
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
  | @join X M Y L R U V a b i j =>
    obtain ⟨p,q⟩ := i (g.left b.ordered) (s.left b.ordered)
    obtain ⟨r,t⟩ := j (g.right a.ordered) (s.right a.ordered)
    have v := plus_ready p.hi r.hi
    obtain ⟨_,x⟩ := a.values.1
    obtain ⟨_,y⟩ := b.values.2
    have z := endpoint g (CutHost.trans a.ordered b.ordered) s x y
    have e := Path.stitch p.hi.1 r.hi.1
    constructor
    · apply (p.sum r).chain
      apply cofinal_dom v z
      intro n
      obtain ⟨_,_,l,h,f⟩ := e n
      exact ⟨_,_,assemble l h,f,refl _⟩
    refine Dom.chain ?_ (q.sum t)
    apply cofinal_dom z v
    intro n
    obtain ⟨_,_,l,h,f⟩ := e n
    exact ⟨_,_,f,assemble l h,refl _⟩

#print axioms Ends.ordered
#print axioms first
#print axioms last
#print axioms WeakRise.left
#print axioms WeakRise.right
#print axioms Ends.wedge
#print axioms Ends.values
#print axioms constant_box
#print axioms Dom.upper
#print axioms Ends.sandwich
end Stair
end Twin
end Spike.Stack
