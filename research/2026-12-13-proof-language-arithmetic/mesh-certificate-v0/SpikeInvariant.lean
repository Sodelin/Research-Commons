import SpikeSigned
set_option autoImplicit false
namespace Spike.Path
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carrySep)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open TubeFTC (stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open GridReadout (Tube)
open FamilyFTC (sym shiftSep)
open CutHost (Point rat less)
open RealGrid (guess Partition)
open RealWindow (Span)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
variable {a b x y z u v t w : Value} {k i j m : Int} {G : RationalDensity.Graph} {n : Nat}
variable {U V S : Family} {A B X Y Z T : Point} {l r p q : Value} {F J : Data}
open Stack (Levels)

-- Supply goes with the arrows; convergence goes against them.
theorem supplies (h : Levels F J) (s : Supply (ordinary F X Y)) :
    Supply (ordinary J X Y) := by
  obtain ⟨e,f⟩ := h _ (positive 0)
  intro n
  obtain ⟨_,i,ni,S,p,_⟩ := s n
  obtain ⟨U,t,_⟩ := Stack.step (positive i) (positive 0) f p
  obtain ⟨v,z⟩ := TubeDivision.possible (Spike.ready t) (positive i)
  exact ⟨v,i,ni,U,t,z⟩

theorem equivalent (f : Levels F J) (g : Levels J F) :
    Ready (ordinary F X Y) ↔ Ready (ordinary J X Y) :=
  ⟨fun x => (Stack.transfer g (supplies f x.1) x.2).1,
   fun x => (Stack.transfer f (supplies g x.1) x.2).1⟩

theorem cofinal (s : Supply U) (t : Supply V) (c : Cauchy V) (d : Cauchy U)
    (l : ∀ n v, Late U n v → Late V n v) : Agree U V := by
  apply (RelationalTail.same_iff s t d c).mpr
  apply JoinAudit.exact_enough s t d c
  intro n
  obtain ⟨v,h⟩ := s n
  exact ⟨v,v,h,l _ _ h,rfl⟩

theorem anchored (s : Ready (ordinary F (rat a) (rat b)))
    (t : Ready (ordinary J (rat a) (rat b))) (f : Levels F J)
    (x : Inside a b X) : Agree (accum F a b X) (accum J a b X) := by
  have u := paths s x
  have v := paths t x
  have both {L R : Family} (l : Ready L) (r : Ready R) (e : Agree L R)
      (h : ∀ n w, Late L n w → Late (accum F a b X) n w)
      (g : ∀ n w, Late R n w → Late (accum J a b X) n w) :
      Agree (accum F a b X) (accum J a b X) := by
    have i := cofinal l.1 u.1 u.2 l.2 h
    have j := cofinal r.1 v.1 v.2 r.2 g
    exact NamedGraph.trans l.1 ⟨i.2,i.1⟩ (NamedGraph.trans r.1 e j)
  rcases X.core.locate _ _ (window s.1) with l|r
  · have p := front s x l
    have q := front t x l
    exact both p q (Stack.transfer f p.1 q.2).2.2.1
      (fun _ _ => direct l) (fun _ _ => direct l)
  have p := back s x r
  have q := back t x r
  have l : Ready (tailBack F a b X) :=
    ⟨PrimitiveIncrement.supply s.1 p.1,PrimitiveIncrement.below s.2 p.2⟩
  have m : Ready (tailBack J a b X) :=
    ⟨PrimitiveIncrement.supply t.1 q.1,PrimitiveIncrement.below t.2 q.2⟩
  exact both l m (PrimitiveIncrement.congr (Stack.transfer f s.1 t.2).2.2.1
    (Stack.transfer f p.1 q.2).2.2.1) (fun _ _ => backward r) (fun _ _ => backward r)

-- Only one direction of approximation is needed if the perturbed
-- graph is independently supplied on the whole ambient window.
theorem transfer (f : Levels F J) (s : Supply (ordinary F (rat a) (rat b)))
    (c : Cauchy (ordinary J (rat a) (rat b))) (x : Inside a b X) (y : Inside a b Y) :
    Ready (signed F a b X Y) ∧ Ready (signed J a b X Y) ∧
    Agree (signed F a b X Y) (signed J a b X Y) ∧
    ∀ p, (Lower (signed F a b X Y) p ↔ Lower (signed J a b X Y) p) ∧
         (Upper (signed F a b X Y) p ↔ Upper (signed J a b X Y) p) := by
  obtain ⟨u,v,_⟩ := Stack.transfer f s c
  have l := any_pair u x y
  have r := any_pair v x y
  have e := PrimitiveIncrement.congr (anchored u v f y) (anchored u v f x)
  exact ⟨l,r,e,FixedSorted.both l.1 r.1 e⟩

theorem invariant (f : Levels F J) (g : Levels J F)
    (w : Ready (ordinary J (rat a) (rat b))) (x : Inside a b X) (y : Inside a b Y) :
    Ready (signed F a b X Y) ∧ Ready (signed J a b X Y) ∧
    Agree (signed F a b X Y) (signed J a b X Y) ∧
    ∀ p, (Lower (signed F a b X Y) p ↔ Lower (signed J a b X Y) p) ∧
         (Upper (signed F a b X Y) p ↔ Upper (signed J a b X Y) p) :=
  transfer f (supplies g w.1) w.2 x y

#print axioms supplies
#print axioms equivalent
#print axioms cofinal
#print axioms anchored
#print axioms transfer
#print axioms invariant
end Spike.Path
