import RelationalIntegralSqueeze
set_option autoImplicit false
namespace RepresentedWindowPadding
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Late Supply Cauchy Below Sep lower_cutoff)
open NamedGraph (Agree constant)
open PiecewiseMesh (pair assemble)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic
open OrdinaryFreeSeam (Integrates)
open MovingWindow (atom)
open AdjacentSplice (Same)
variable {a b : Value} {G H : Graph} {W X Y Z : Point}
private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))


private theorem spair {F G : Family} (s : Supply F) (t : Supply G) : Supply (pair F G) :=
  PiecewiseMesh.supply.mpr ⟨s,t⟩

private theorem join_span (l : Span a b X Y) (r : Span a b Y Z) : Span a b X Z :=
  ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩

theorem join (g : Integrates G a b) (l : Span a b X Y) (r : Span a b Y Z) :
    Agree (pair (readings G a b X Y) (readings G a b Y Z)) (readings G a b X Z) := by
  have a' := RealWindow.restriction g.1 g.2 l
  have b' := RealWindow.restriction g.1 g.2 r
  have w := RealWindow.restriction g.1 g.2 (join_span l r)
  have s := spair a'.1 b'.1
  have k := PiecewiseMesh.close (MixedCriterion.law a'.2) (MixedCriterion.law b'.2)
  have c := MixedCriterion.law w.2
  apply (RelationalTail.same_iff s w.1 k c).mpr
  apply JoinAudit.exact_enough s w.1 k c
  intro n
  obtain ⟨x,y,p,q,t⟩ := RealJoin.exact a'.1 b'.1 n
  exact ⟨_,_,assemble p q,t,rfl⟩

private theorem unzero {F : Family} (s : Supply F) (c : Cauchy F) :
    Agree F (pair F (constant (atom 0))) := by
  have s0 : Supply (constant (atom 0)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  have c0 : Cauchy (constant (atom 0)) := by
    intro j hj
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ b
    exact noLt (refl _) (RelationalTail.pos hj b)
  have t := spair s s0
  have d := PiecewiseMesh.close c c0
  apply (RelationalTail.same_iff s t c d).mpr
  apply JoinAudit.exact_enough s t c d
  intro n
  obtain ⟨x,p⟩ := s n
  refine ⟨x,add x (atom 0),p,assemble p ⟨n,Nat.le_refl _,rfl⟩,?_⟩
  dsimp only [add,AdjacentSplice.plus,atom]
  rw [timesComm x.d 1,Int.one_mul,timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero]

private theorem rearrange {P C Q : Family} (p : Supply P) (c : Supply C) (q : Supply Q)
    (pc : Cauchy P) (cc : Cauchy C) (qc : Cauchy Q) :
    Agree (pair C (pair P Q)) (pair (pair P C) Q) := by
  have l := spair c (spair p q)
  have r := spair (spair p c) q
  have cl := PiecewiseMesh.close cc (PiecewiseMesh.close pc qc)
  have cr := PiecewiseMesh.close (PiecewiseMesh.close pc cc) qc
  apply (RelationalTail.same_iff l r cl cr).mpr
  apply JoinAudit.exact_enough l r cl cr
  intro n
  obtain ⟨x,hx⟩ := p n
  obtain ⟨y,hy⟩ := c n
  obtain ⟨z,hz⟩ := q n
  refine ⟨_,_,assemble hy (assemble hx hz),assemble (assemble hx hy) hz,?_⟩
  rw [Spike.Stack.assoc x y z,Spike.Stack.symV y (add x z),Spike.Stack.assoc x z y,Spike.Stack.symV z y]

theorem exact_padding (h : Integrates H a b) (p : Span a b W X) (c : Span a b X Y) (q : Span a b Y Z) :
    Agree (pair (readings H a b X Y) (pair (readings H a b W X) (readings H a b Y Z)))
      (readings H a b W Z) := by
  have sp := RealWindow.restriction h.1 h.2 p
  have sc := RealWindow.restriction h.1 h.2 c
  have sq := RealWindow.restriction h.1 h.2 q
  have sw := RealWindow.restriction h.1 h.2 (join_span p c)
  have r := rearrange sp.1 sc.1 sq.1 (MixedCriterion.law sp.2) (MixedCriterion.law sc.2) (MixedCriterion.law sq.2)
  have e := join h p c
  exact NamedGraph.trans (spair (spair sp.1 sc.1) sq.1) r
    (NamedGraph.trans (spair sw.1 sq.1)
      ⟨TiledRateBudget.pair_below e.1 (MixedCriterion.law sq.2),
       TiledRateBudget.pair_below e.2 (MixedCriterion.law sq.2)⟩ (join h (join_span p c) q))

/-- Net signed padding may be nonnegative even if an individual side is negative. -/
theorem nested (g : Integrates G a b) (h : Integrates H a b)
    (p : Span a b W X) (c : Span a b X Y) (q : Span a b Y Z)
    (test : RelationalIntegralSqueeze.Order G H a b)
    (net : Below (constant (atom 0)) (pair (readings H a b W X) (readings H a b Y Z))) :
    Below (readings G a b X Y) (readings H a b W Z) := by
  have p' := (RealWindow.restriction h.1 h.2 p).1
  have c' := RealWindow.restriction g.1 g.2 c
  have h' := (RealWindow.restriction h.1 h.2 c).1
  have q' := (RealWindow.restriction h.1 h.2 q).1
  have z' : Supply (constant (atom 0)) := fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  exact chain (spair h' (spair p' q'))
    (chain (spair c'.1 z') (unzero c'.1 (MixedCriterion.law c'.2)).1
      (TiledRateBudget.pair_below (RelationalIntegralSqueeze.represented g h c test) net))
    (exact_padding h p c q).1

#print axioms join
#print axioms exact_padding
#print axioms nested
end RepresentedWindowPadding

