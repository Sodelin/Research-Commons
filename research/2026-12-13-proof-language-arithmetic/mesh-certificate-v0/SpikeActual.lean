import SpikeTrap
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

-- A strict comparison with the two-leaf sum gives a literal witness,
-- even when the represented ordinates cannot be ordered by a selector.
theorem low_side (l : less X M) (r : less M Y)
    (h : Upper (pair (score X M A) (score M Y B)) x) :
    Upper (score X Y A) x ∨ Upper (score X Y B) x := by
  have t := plus_ready (RealGrid.weight X M A) (RealGrid.weight M Y B)
  obtain ⟨q,e,g⟩ := CleanCut.roundedU t.1 t.2 h
  have u := RealGrid.weight X Y A
  have v := RealGrid.weight X Y B
  rcases RelationalTail.located u.1 u.2 e with a|a
  · right
    refine (RelationalTail.located v.1 v.2 e).resolve_left ?_
    intro b
    apply order_cases A B
    · intro w
      have d := (split_score X M Y B).1.chain ((mono l w).sum (stay (RealGrid.weight M Y B)))
      exact RelationalTail.disjoint t.1 (RelationalTail.lower_transfer v.1 d.bound b) g
    intro w
    have d := (split_score X M Y A).1.chain ((stay (RealGrid.weight X M A)).sum (mono r w))
    exact RelationalTail.disjoint t.1 (RelationalTail.lower_transfer u.1 d.bound a) g
  exact .inl a

theorem high_side (l : less X M) (r : less M Y)
    (h : Lower (pair (score X M A) (score M Y B)) x) :
    Lower (score X Y A) x ∨ Lower (score X Y B) x := by
  have t := plus_ready (RealGrid.weight X M A) (RealGrid.weight M Y B)
  obtain ⟨q,e,g⟩ := CleanCut.roundedL t.1 t.2 h
  have u := RealGrid.weight X Y A
  have v := RealGrid.weight X Y B
  rcases RelationalTail.located u.1 u.2 e with a|a
  · exact .inl a
  right
  refine (RelationalTail.located v.1 v.2 e).resolve_right ?_
  intro b
  apply order_cases A B
  · intro w
    have d := ((stay (RealGrid.weight X M A)).sum (mono r w)).chain (split_score X M Y A).2
    exact RelationalTail.disjoint u.1 (RelationalTail.lower_transfer t.1 d.bound g) a
  intro w
  have d := ((mono l w).sum (stay (RealGrid.weight M Y B))).chain (split_score X M Y B).2
  exact RelationalTail.disjoint v.1 (RelationalTail.lower_transfer t.1 d.bound g) b

-- Each witness arises from one of the child witnesses. No sampler or
-- extrema of the graph are needed, nor any input comparison oracle.
theorem mesh_tags (h : Mesh F k X Y S) : LowTag F X Y S ∧ HighTag F X Y S := by
  induction h with
  | leaf _ _ t a => exact ⟨fun _ u => ⟨_,_,t,a,u⟩,fun _ v => ⟨_,_,t,a,v⟩⟩
  | @join X M Y L R g f i j =>
    have t := plus_ready (ready g) (ready f)
    have a := PiecewiseMesh.addition t.1 t.2
    have l := ordered g
    have r := ordered f
    constructor
    · intro x e
      obtain ⟨p,q,u,v,w⟩ := (a x).2.mp e
      obtain ⟨T,A,b,c,d⟩ := i.1 p u
      obtain ⟨Z,B,y,z,s⟩ := j.1 q v
      have h := plus_ready (RealGrid.weight X M A) (RealGrid.weight M Y B)
      rcases low_side l r ((PiecewiseMesh.addition h.1 h.2 x).2.mpr ⟨p,q,d,s,w⟩) with t|t
      · exact ⟨_,_,grow_left b r,c,t⟩
      exact ⟨_,_,grow_right l y,z,t⟩
    intro x e
    obtain ⟨p,q,u,v,w⟩ := (a x).1.mp e
    obtain ⟨T,A,b,c,d⟩ := i.2 p u
    obtain ⟨Z,B,y,z,s⟩ := j.2 q v
    have h := plus_ready (RealGrid.weight X M A) (RealGrid.weight M Y B)
    rcases high_side l r ((PiecewiseMesh.addition h.1 h.2 x).1.mpr ⟨p,q,d,s,w⟩) with t|t
    · exact ⟨_,_,grow_left b r,c,t⟩
    exact ⟨_,_,grow_right l y,z,t⟩

-- Supply alone suffices. Even if scores do not converge, each strict
-- eventual one-sided test is witnessed by some actual tag.
theorem ordinary_tags (s : Supply (ordinary F X Y)) :
    LowTag F X Y (ordinary F X Y) ∧ HighTag F X Y (ordinary F X Y) := by
  constructor
  · rintro x ⟨i,hi,n,f⟩
    obtain ⟨_,g⟩ := s n
    obtain ⟨L,t,_⟩ := at_stage g
    obtain ⟨_,q,_,u,_,z⟩ := straddle (ready t) (positive n)
    have e := f q ⟨n,Nat.le_refl _,L,t,z⟩
    exact (mesh_tags t).1 x (CleanCut.upper_closed (weak (RelationalTail.pos hi e)) u)
  rintro x ⟨i,hi,n,f⟩
  obtain ⟨_,g⟩ := s n
  obtain ⟨L,t,_⟩ := at_stage g
  obtain ⟨q,_,u,_,z,_⟩ := straddle (ready t) (positive n)
  have e := f q ⟨n,Nat.le_refl _,L,t,z⟩
  exact (mesh_tags t).2 x (CleanCut.lower_closed (weak (RelationalTail.pos hi e)) u)


variable {H : Point → Family}

-- All positive subwindows, not just agreement on one total increment.
-- The fineness threshold m is arbitrary and need not be computed.
theorem trap_iff (w : Ready (ordinary F X Y))
    (v : ∀ A, (¬less A X) → (¬less Y A) → Ready (H A)) (m : Nat) :
    Trap F H X Y m ↔ ∀ A B, (¬less A X) → (¬less Y B) → less A B →
      NamedGraph.Agree (ordinary F A B) (difference (H B) (H A)) := by
  constructor
  · exact fun h _ _ a b o => (h.compare w a b o).2
  intro e
  refine ⟨v,?_⟩
  intro A B a b o _
  have c := e A B a b o
  have s := available.mpr ⟨o,(available.mp w.1).2.inside a b⟩
  have i := v A a (CutHost.asymm ((CutHost.cotrans o Y).resolve_right b))
  have j := v B (CutHost.asymm ((CutHost.cotrans o X).resolve_left a)) b
  have g := FixedSorted.both s (PrimitiveIncrement.supply j.1 i.1) c
  exact ⟨fun x u => (ordinary_tags s).1 x ((g x).2.mpr u),
         fun y l => (ordinary_tags s).2 y ((g y).1.mpr l)⟩

#print axioms trap_iff
#print axioms low_side
#print axioms high_side
#print axioms mesh_tags
#print axioms ordinary_tags
end Spike.Stack.Twin
