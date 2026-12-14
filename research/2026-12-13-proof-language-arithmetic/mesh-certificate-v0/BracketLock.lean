import PositiveComparison
import PointCoherence
set_option autoImplicit false
namespace BracketLock
open ModulusZone (Value)
open RelationalTail (Supply Late Family Sep Cauchy Below)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
open WindowSlope (area)
open CenterTilt (Bracket)
open OrientedCut (neg)
open WidthCancel (scaled)
variable {X Y F G : Family} {l u x y f g : Value} {k : Int}

private theorem flip (x y l : Value) : neg (area x y l) = area y x l := by
  have v : -(AdjacentSplice.delta y x*l.v)=AdjacentSplice.delta x y*l.v := by
    unfold AdjacentSplice.delta
    rw [timesComm,←timesNeg,diff,timesComm l.v]
  have de : (area x y l).d=(area y x l).d := by dsimp only [area]; rw [timesComm y.d x.d]
  have ext {a b : Value} (p : a.v=b.v) (q : a.d=b.d) : a=b := by
    cases a; cases b; dsimp only at p q; cases p; cases q; rfl
  exact ext v de

private theorem separate (h : CutAudit.lt l u) : Sep (l.d*u.d) l u := by
  have t := scale (mulPos l.pos u.pos) (show 1≤u.v*l.d-l.v*u.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

theorem order_of_band (s : Supply F) (t : Supply G) (lt : CutAudit.lt l u)
    (h : Bracket False X F Y G l u) : Below X Y := by
  have w := WeakAnchored.through (PrimitiveIncrement.supply t s) h.1.1 h.2.1
  intro k hk
  obtain ⟨n,r⟩ := w _ (mulPos hk (mulPos l.pos u.pos))
  refine ⟨n,?_⟩
  intro x y i j bad
  have p := WidthCancel.propagate bad (separate lt)
  rw [←flip x y l,←flip x y u] at p
  exact r _ _ ⟨n,Nat.le_refl _,x,y,l,i,j,⟨n,Nat.le_refl _,rfl⟩,rfl⟩
    ⟨n,Nat.le_refl _,x,y,u,i,j,⟨n,Nat.le_refl _,rfl⟩,rfl⟩ (OrientedCut.reflected.mp p)

theorem value_of_equal (sx : Supply X) (sy : Supply Y) (e : Agree X Y)
    (h : Bracket False X F Y G l u) : Below F G := by
  have c : Cauchy X := WeakAnchored.through sy e.1 e.2
  have s : Supply (scaled X Y (constant l)) := by
    intro n
    obtain ⟨x,i⟩ := sx n
    obtain ⟨y,j⟩ := sy n
    exact ⟨_,n,Nat.le_refl _,x,y,l,i,j,⟨n,Nat.le_refl _,rfl⟩,rfl⟩
  have z := WeakAnchored.through s (PositiveComparison.change (show Agree X X from ⟨c,c⟩) e l) h.1.1
  intro k hk
  obtain ⟨n,p⟩ := z k hk
  obtain ⟨x,t⟩ := sx n
  refine ⟨n,?_⟩
  intro f g i j bad
  apply p (area x x l) (EndpointMotion.add g (neg f))
    ⟨n,Nat.le_refl _,x,x,l,t,t,⟨n,Nat.le_refl _,rfl⟩,rfl⟩
    (PrimitiveIncrement.late.mpr ⟨g,f,j,i,rfl⟩)
  apply CenterTilt.right_iff.mp
  apply PointCoherence.shift_iff.mpr
  exact bad

theorem lock (sx : Supply X) (sy : Supply Y) (sf : Supply F) (sg : Supply G)
    (lt : CutAudit.lt l u)
    (p : Bracket False X F Y G l u) (q : Bracket False Y G X F l u) :
    Agree X Y ∧ Agree F G := by
  have e : Agree X Y := ⟨order_of_band sf sg lt p,order_of_band sg sf lt q⟩
  exact ⟨e,value_of_equal sx sy e p,value_of_equal sy sx ⟨e.2,e.1⟩ q⟩

theorem coincidence (sx : Supply X) (sy : Supply Y) (sf : Supply F) (sg : Supply G)
    (e : Agree X Y) (w : Agree F G) : Bracket False X F Y G l u := by
  refine PositiveComparison.compare sx sy sf sg
    (WeakAnchored.through sy e.1 e.2) (WeakAnchored.through sx e.2 e.1)
    (WeakAnchored.through sg w.1 w.2) (WeakAnchored.through sf w.2 w.1)
    e.1 (fun _ => w) ?_
  rintro ⟨k,hk,n,t⟩
  obtain ⟨m,r⟩ := e.2 k hk
  obtain ⟨x,hx⟩ := sx (n+m)
  obtain ⟨y,hy⟩ := sy (n+m)
  exact False.elim (r y x (RelationalTail.lower_cutoff (Nat.le_add_left _ _) hy)
    (RelationalTail.lower_cutoff (Nat.le_add_left _ _) hx)
    (t x y (RelationalTail.lower_cutoff (Nat.le_add_right _ _) hx)
      (RelationalTail.lower_cutoff (Nat.le_add_right _ _) hy)))

theorem criterion (sx : Supply X) (sy : Supply Y) (sf : Supply F) (sg : Supply G)
    (lt : CutAudit.lt l u) :
    (Bracket False X F Y G l u ∧ Bracket False Y G X F l u) ↔
      Agree X Y ∧ Agree F G :=
  ⟨fun ⟨p,q⟩ => lock sx sy sf sg lt p q,fun ⟨e,w⟩ =>
    ⟨coincidence sx sy sf sg e w,coincidence sy sx sg sf ⟨e.2,e.1⟩ ⟨w.2,w.1⟩⟩⟩

#print axioms coincidence
#print axioms criterion
#print axioms flip
#print axioms order_of_band
#print axioms value_of_equal
#print axioms lock
end BracketLock
