import SpikeDebit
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

variable {H : Point → Family}

-- H may be any raw name at each represented argument. Readiness only
-- matters in this domain, not globally. Each direction admits its own tag.
structure Trap (F : Data) (H : Point → Family) (X Y : Point) (m : Nat) : Prop where
  valid : ∀ A, (¬less A X) → (¬less Y A) → Ready (H A)
  localize : ∀ A B, (¬less A X) → (¬less Y B) → less A B → Fine (stage m) A B →
    LowTag F A B (difference (H B) (H A)) ∧ HighTag F A B (difference (H B) (H A))

theorem Trap.bill (h : Trap F H X Y m) (w : Mesh F (stage n) A B S) (v : m≤n)
    (a : ¬less A X) (b : ¬less Y B) :
    Debit F n A B S (difference (H B) (H A)) ∧
    Debit F n A B (difference (H B) (H A)) S := by
  induction w with
  | @leaf A B T Z o f t z =>
    obtain ⟨p,q,l,r,d⟩ := f
    obtain ⟨i,j⟩ := h.localize A B a b o ⟨p,q,l,r,fun g => d (tri g
      (rightScale ((gap _ _).mp (RelationalTail.pos (positive m) g)) (TubeFTC.stageLe v)))⟩
    exact ⟨.cell o ⟨p,q,l,r,d⟩ (fun _ g => ⟨_,_,t,z,g⟩) j,
           .cell o ⟨p,q,l,r,d⟩ i (fun _ g => ⟨_,_,t,z,g⟩)⟩
  | @join A M B L R e f u v =>
    have g := (CutHost.cotrans (ordered e) X).resolve_left a
    have j := (CutHost.cotrans (ordered f) Y).resolve_right b
    have t := h.valid A a (CutHost.asymm (CutHost.trans (ordered e) j))
    have z := h.valid B (CutHost.asymm (CutHost.trans g (ordered f))) b
    have q := h.valid M (CutHost.asymm g) (CutHost.asymm j)
    have c := (TubeSlope.compose t q z).2
    have p := plus_ready (ready e) (ready f)
    have s := PiecewiseMesh.addition p.1 p.2
    obtain ⟨i,k⟩ := u a (CutHost.asymm j)
    obtain ⟨l,r⟩ := v (CutHost.asymm g) b
    exact ⟨i.join l (fun w => CutHost.asymm w w) s c,
           k.join r (fun w => CutHost.asymm w w) c s⟩

theorem strict_compare (l : Ready L) (r : Ready R)
    (d : ∀ x y, Upper L x → Lower R y → lt x y → False) :
    RelationalTail.Below R L := by
  apply (RelationalTail.compare_iff r.1 l.1 r.2 l.2).mpr
  intro p a
  obtain ⟨q,b,f⟩ := CleanCut.roundedL r.1 r.2 a
  obtain ⟨s,c,g⟩ := CleanCut.roundedL r.1 r.2 f
  exact (RelationalTail.located l.1 l.2 b).resolve_right (fun u => d q s u g c)

theorem stage_gap (e : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp e)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

theorem Trap.compare (h : Trap F H X Y m) (w : Ready (ordinary F X Y))
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) :
    Ready (ordinary F A B) ∧ NamedGraph.Agree (ordinary F A B) (difference (H B) (H A)) := by
  obtain ⟨_,s,t⟩ := finite_test.mp w
  have u := h.valid A a (CutHost.asymm ((CutHost.cotrans o Y).resolve_right b))
  have v := h.valid B (CutHost.asymm ((CutHost.cotrans o X).resolve_left a)) b
  have c : Ready (difference (H B) (H A)) :=
    ⟨PrimitiveIncrement.supply v.1 u.1,PrimitiveIncrement.below v.2 u.2⟩
  have p : Ready (ordinary F A B) := by
    refine finite_test.mpr ⟨o,s.inside a b,?_⟩
    intro k hk
    obtain ⟨n,z⟩ := t k hk
    exact ⟨n,z.restrict s a b (fun _ _ e => e) (Nat.le_refl _)⟩
  refine ⟨p,strict_compare c p ?_,strict_compare p c ?_⟩
  · rintro x y l ⟨i,hi,j,g⟩ d
    have hk := mulPos x.pos y.pos
    obtain ⟨n,z⟩ := t _ hk
    let N := (m+n)+j
    obtain ⟨_,e⟩ := p.1 N
    obtain ⟨S,f,_⟩ := at_stage e
    obtain ⟨q,_,u,_,r,_⟩ := straddle (ready f) (positive N)
    have gq := g q ⟨N,Nat.le_add_left _ _,S,f,r⟩
    have nn : n≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have z' := z.restrict s (A:=X) (B:=Y) (fun t => CutHost.asymm t t)
      (fun t => CutHost.asymm t t) (J:=F) (fun _ _ a => a) nn
    exact (h.bill f (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) a b).2.bound
      z' s a b l (CleanCut.lower_closed (weak (RelationalTail.pos hi gq)) u) (stage_gap d)
  rintro x y ⟨i,hi,j,g⟩ l d
  have hk := mulPos x.pos y.pos
  obtain ⟨n,z⟩ := t _ hk
  let N := (m+n)+j
  obtain ⟨_,e⟩ := p.1 N
  obtain ⟨S,f,_⟩ := at_stage e
  obtain ⟨_,q,_,u,_,r⟩ := straddle (ready f) (positive N)
  have gq := g q ⟨N,Nat.le_add_left _ _,S,f,r⟩
  have nn : n≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have z' := z.restrict s (A:=X) (B:=Y) (fun t => CutHost.asymm t t)
    (fun t => CutHost.asymm t t) (J:=F) (fun _ _ a => a) nn
  exact (h.bill f (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) a b).1.bound
    z' s a b (CleanCut.upper_closed (weak (RelationalTail.pos hi gq)) u) l (stage_gap d)

theorem Trap.tests (h : Trap F H X Y m) (w : Ready (ordinary F X Y))
    (a : ¬less A X) (b : ¬less Y B) (o : less A B) (p : Value) :
    (Lower (ordinary F A B) p ↔ Lower (difference (H B) (H A)) p) ∧
    (Upper (ordinary F A B) p ↔ Upper (difference (H B) (H A)) p) := by
  obtain ⟨r,d⟩ := h.compare w a b o
  have u := h.valid A a (CutHost.asymm ((CutHost.cotrans o Y).resolve_right b))
  have v := h.valid B (CutHost.asymm ((CutHost.cotrans o X).resolve_left a)) b
  exact FixedSorted.both r.1 (PrimitiveIncrement.supply v.1 u.1) d p

#print axioms Trap.tests
#print axioms Trap.bill
#print axioms strict_compare
#print axioms stage_gap
#print axioms Trap.compare
end Spike.Stack.Twin
