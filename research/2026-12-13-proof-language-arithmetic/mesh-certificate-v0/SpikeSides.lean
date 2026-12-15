import SpikeBridge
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

-- The two searches are independent: neither locates a gap across T.
def SearchL (F : Data) (a b : Value) (T : Point) :=
  ∀ p q, lt p q → LeftRead F a b T p ∨ ¬LeftRead F a b T q

def SearchR (F : Data) (a b : Value) (T : Point) :=
  ∀ p q, lt p q → (¬RightRead F a b T p) ∨ RightRead F a b T q

def LeftCap (F : Data) (a b : Value) (T : Point) (q : Value) :=
  ∃ p, lt p q ∧ ¬LeftRead F a b T p

def RightFloor (F : Data) (a b : Value) (T : Point) (p : Value) :=
  ∃ q, lt p q ∧ ¬RightRead F a b T q

theorem lcore (h : SearchL F a b T) :
    CutAudit.Core (LeftRead F a b T) (LeftCap F a b T) := by
  constructor
  · rintro q ⟨X,A,i,l,f,e⟩ ⟨p,r,g⟩
    exact g ⟨X,A,i,l,f,CutAudit.down A.core (weak r) e⟩
  · intro p q e
    obtain ⟨r,pr,rq⟩ := (rat q).core.left _ e
    exact (h _ _ pr).imp (fun g => g) (fun g => ⟨r,rq,g⟩)
  · exact fun _ e => rise_left e
  rintro q ⟨p,e,g⟩
  obtain ⟨r,pr,rq⟩ := (rat q).core.left _ e
  exact ⟨r,rq,p,pr,g⟩

theorem rcore (h : SearchR F a b T) :
    CutAudit.Core (RightFloor F a b T) (RightRead F a b T) := by
  constructor
  · rintro p ⟨q,r,g⟩ ⟨Y,B,i,l,f,e⟩
    exact g ⟨Y,B,i,l,f,CutAudit.up B.core (weak r) e⟩
  · intro p q e
    obtain ⟨r,pr,rq⟩ := (rat q).core.left _ e
    exact (h _ _ rq).imp (fun g => ⟨r,pr,g⟩) (fun g => g)
  · rintro p ⟨q,e,g⟩
    obtain ⟨r,pr,rq⟩ := (rat q).core.left _ e
    exact ⟨r,pr,q,rq,g⟩
  exact fun _ e => fall_right e

def incoming (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : SearchL F a b T) : Point where
  L := LeftRead F a b T
  U := LeftCap F a b T
  core := lcore h
  left := (inhabited w ta tb).1
  right := by
    obtain ⟨q,r⟩ := (inhabited w ta tb).2
    obtain ⟨p,e,v⟩ := fall_right r
    exact ⟨q,p,e,fun t => noLt (refl _) (separate_reads g t v)⟩

def outgoing (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : SearchR F a b T) : Point where
  L := RightFloor F a b T
  U := RightRead F a b T
  core := rcore h
  left := by
    obtain ⟨p,l⟩ := (inhabited w ta tb).1
    obtain ⟨q,e,v⟩ := rise_left l
    exact ⟨p,q,e,fun t => noLt (refl _) (separate_reads g v t)⟩
  right := (inhabited w ta tb).2

def FromLeft (F : Data) (a b : Value) (T Z : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X, Span a b X T →
    Close m (guess T) (guess X) → Close k (guess Z) (slope F a b T X)

def FromRight (F : Data) (a b : Value) (T Z : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ Y, Span a b T Y →
    Close m (guess T) (guess Y) → Close k (guess Z) (slope F a b T Y)

theorem from_left (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : ∀ p, LeftRead F a b T p ↔ Z.L p) : FromLeft F a b T Z := by
  intro k hk
  obtain ⟨l,u,vl,vu,e⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 hk
  obtain ⟨X,A,x,⟨p,xp,tp⟩,f,al⟩ := (h _).mpr ((RealGrid.tests Z l).1.mp vl)
  obtain ⟨Y,B,y,ty,j⟩ := (banks w ta tb).2
  obtain ⟨m,hm,t⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tb)
  refine ⟨m,hm,?_⟩
  intro V z c
  have xv : less X V := ⟨p,xp,(RealGrid.tests V p).1.mp (t _ c).1⟩
  have i := (fence w g x y f j z (CutHost.asymm xv) (CutHost.asymm ty)).1
  apply SignedQuotient.change_side.mp
  apply e _ (RelationalTail.lower_transfer i.lo.1 i.bound (RealGrid.lower al))
  obtain ⟨q,qu,s⟩ := CleanCut.roundedU (RealGrid.supply Z) (RealGrid.ready Z).2 vu
  apply (RelationalTail.located i.hi.1 i.hi.2 qu).resolve_left
  exact fun o => Z.core.apart q ((h _).mp ((left_mean w g ta tb).mpr ⟨V,z,o⟩))
    ((RealGrid.tests Z q).2.mp s)

theorem from_right (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : ∀ q, RightRead F a b T q ↔ Z.U q) : FromRight F a b T Z := by
  intro k hk
  obtain ⟨l,u,vl,vu,e⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 hk
  obtain ⟨Y,B,y,⟨p,tp,yp⟩,j,bu⟩ := (h _).mpr ((RealGrid.tests Z u).2.mp vu)
  obtain ⟨X,A,x,xt,f⟩ := (banks w ta tb).1
  obtain ⟨m,hm,t⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower ta) (RealGrid.upper tp)
  refine ⟨m,hm,?_⟩
  intro V z c
  have vy : less V Y := ⟨p,(RealGrid.tests V p).2.mp (t _ c).2,yp⟩
  have i := (fence w g x y f j z (CutHost.asymm xt) (CutHost.asymm vy)).2
  refine e _ ?_ (Dom.upper i (RealGrid.upper bu))
  obtain ⟨q,lq,s⟩ := CleanCut.roundedL (RealGrid.supply Z) (RealGrid.ready Z).2 vl
  apply (RelationalTail.located i.lo.1 i.lo.2 lq).resolve_right
  exact fun o => Z.core.apart q ((RealGrid.tests Z q).1.mp s)
    ((h _).mp ((right_mean w g ta tb).mpr ⟨V,z,o⟩))

theorem side_limits (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (l : SearchL F a b T) (r : SearchR F a b T) :
    FromLeft F a b T (incoming w g ta tb l) ∧ FromRight F a b T (outgoing w g ta tb r) :=
  ⟨from_left w g ta tb (fun _ => Iff.rfl),from_right w g ta tb (fun _ => Iff.rfl)⟩

#print axioms lcore
#print axioms rcore
#print axioms incoming
#print axioms outgoing
#print axioms from_left
#print axioms from_right
#print axioms side_limits
end Stair
end Twin
end Spike.Stack
