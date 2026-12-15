import SpikeResume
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

namespace Binary
variable {B₀ : Nat → Prop} {s : Nat → Value}

namespace Wire
variable {w : Wire}

open GaugeBalls (low high)
open RelationalTail (mid)

def Safe (w : Wire) (n : Nat) (k : Int) (z : Value) :=
  ∀ T, ValidBefore w n T → Tube k (guess T) z

-- Strict physical radius needs both strict cuts, not just eventual
-- agreement of some chosen sequence approaching from one side.
theorem ball (hk : 0<k) :
    Tube k (guess T) z ↔ T.L (GaugeBalls.low z k hk) ∧ T.U (GaugeBalls.high z k hk) := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨p,q,u,v,_,a,b⟩ := outside (A:=T) (B:=T) (fun g => CutHost.asymm g g) i
    exact ⟨CutAudit.down T.core (weak ((GaugeBalls.interval hk).mpr (h _ a).symm).1) u,
      CutAudit.up T.core (weak ((GaugeBalls.interval hk).mpr (h _ b).symm).2) v⟩
  rintro ⟨l,r⟩
  obtain ⟨i,u⟩ := RealGrid.left l
  obtain ⟨j,v⟩ := RealGrid.right r
  refine ⟨i+j,?_⟩
  intro x h
  exact ((GaugeBalls.interval (t:=z) (x:=x) hk).mp
    ⟨u _ (lower_cutoff (Nat.le_add_right _ _) h),
      v _ (lower_cutoff (Nat.le_add_left _ _) h)⟩).symm

-- Non-vacuity at this prefix is enough. No assumptions on future rows.
theorem bounded (hk : 0<k) (ok : ValidBefore w n T) (s : Safe w n k z) :
    ∃ x y, (summary w n).lo=some x ∧ (summary w n).hi=some y ∧
      lt (GaugeBalls.low z k hk) x ∧ lt y (GaugeBalls.high z k hk) := by
  obtain ⟨l,r⟩ := (ball hk).mp (s _ ok)
  have badL (g : ∀ i, i<n → w.l i=true → le (w.a i) (GaugeBalls.low z k hk)) : False := by
    have v : ValidBefore w n (rat (GaugeBalls.low z k hk)) :=
      ⟨fun i u h => noLt (g i u h),
       fun j u h e => ok.2 j u h (CutAudit.down T.core (weak e) l)⟩
    exact noLt (refl _) ((ball hk).mp (s _ v)).1
  have badR (g : ∀ j, j<n → w.r j=true → le (GaugeBalls.high z k hk) (w.b j)) : False := by
    have v : ValidBefore w n (rat (GaugeBalls.high z k hk)) :=
      ⟨fun i u h e => ok.1 i u h (CutAudit.up T.core (weak e) r),
       fun j u h => noLt (g j u h)⟩
    exact noLt (refl _) ((ball hk).mp (s _ v)).2
  have a : ∃ x, (summary w n).lo=some x ∧ lt (GaugeBalls.low z k hk) x := by
    cases e : (summary w n).lo with
    | none =>
      apply False.elim
      apply badL
      intro i u h
      obtain ⟨_,b,_⟩ := (extrema w n).1.2 i u h
      rw [e] at b
      contradiction
    | some x =>
      by_cases f : (GaugeBalls.low z k hk).v*x.d<x.v*(GaugeBalls.low z k hk).d
      · exact ⟨_,rfl,f⟩
      apply False.elim
      apply badL
      intro i u h
      obtain ⟨y,b,g⟩ := (extrema w n).1.2 i u h
      rw [e] at b
      have c := Option.some.inj b
      subst y
      exact FamilyFTC.trans g (order f)
  obtain ⟨x,u,g⟩ := a
  cases e : (summary w n).hi with
  | none =>
    apply False.elim
    apply badR
    intro i t h
    obtain ⟨_,b,_⟩ := (extrema w n).2.2 i t h
    rw [e] at b
    contradiction
  | some y =>
    by_cases f : y.v*(GaugeBalls.high z k hk).d<(GaugeBalls.high z k hk).v*y.d
    · exact ⟨_,_,u,rfl,g,f⟩
    apply False.elim
    apply badR
    intro i t h
    obtain ⟨v,b,a⟩ := (extrema w n).2.2 i t h
    rw [e] at b
    have c := Option.some.inj b
    subst v
    exact FamilyFTC.trans (order f) a

theorem centered (hk : 0<k) (u : (summary w n).lo=some x)
    (v : (summary w n).hi=some y) (l : lt (GaugeBalls.low z k hk) x)
    (r : lt y (GaugeBalls.high z k hk)) : Safe w n k z := by
  intro T h
  obtain ⟨i,g,t,rfl⟩ := (extrema w n).1.1 _ u
  obtain ⟨j,c,b,rfl⟩ := (extrema w n).2.1 _ v
  exact (ball hk).mpr ⟨(T.core.locate _ _ l).resolve_right (h.1 i g t),
    (T.core.locate _ _ r).resolve_left (h.2 j c b)⟩

private theorem mid_left (r s a b : Int) :
    (a*s+b*r)*r-a*(2*(r*s)) = r*(b*r-a*s) := by
  have w : a*(2*(r*s))=r*(a*s)+r*(a*s) := by
    rw [SignedOrderCore.switch a 2,SignedOrderCore.switch a r]
    change (1+1:Int)*_ = _
    rw [distributeLeft,Int.one_mul]
  rw [w,timesComm _ r,distribute,timesSub,
      ←subJoin,diag,comm 0,Int.add_zero]

private theorem mid_right (r s a b : Int) :
    b*(2*(r*s))-(a*s+b*r)*s = s*(b*r-a*s) := by
  have w : b*(2*(r*s))=s*(b*r)+s*(b*r) := by
    rw [SignedOrderCore.switch b 2,timesComm r s,SignedOrderCore.switch b s]
    change (1+1:Int)*_ = _
    rw [distributeLeft,Int.one_mul]
  rw [w,timesComm (a*s+b*r) s,distribute,timesSub,
      ←subJoin,diag,Int.add_zero]


-- The gap is at least twice the tolerance, including equality.
def Wide (k : Int) (x y : Value) := 2*(x.d*y.d) ≤ k*(y.v*x.d-x.v*y.d)

theorem half_left : Sep k x (RelationalTail.mid x y) ↔ Wide k x y := by
  dsimp only [RelationalTail.Sep,RelationalTail.mid,Wide]
  rw [mid_left,SignedOrderCore.switch k x.d]
  exact ⟨unscale x.pos,scale x.pos⟩

theorem half_right : Sep k (RelationalTail.mid x y) y ↔ Wide k x y := by
  dsimp only [RelationalTail.Sep,RelationalTail.mid,Wide]
  rw [mid_right,SignedOrderCore.switch k y.d,timesComm (2*(x.d*y.d)) y.d]
  exact ⟨unscale y.pos,scale y.pos⟩

theorem short (hk : 0<k) (g : ValidBefore w n T) (s : Safe w n k z)
    (u : (summary w n).lo=some x) (v : (summary w n).hi=some y) : ¬Wide k x y := by
  obtain ⟨a,b,e,f,l,r⟩ := bounded hk g s
  rw [u] at e
  rw [v] at f
  have h := Option.some.inj e
  have j := Option.some.inj f
  subst a b
  obtain ⟨i,c,t,rfl⟩ := (extrema w n).1.1 _ u
  obtain ⟨j,p,m,rfl⟩ := (extrema w n).2.1 _ v
  have xy : le (w.a i) (w.b j) := order
    (fun k => g.2 _ p m ((T.core.locate _ _ k).resolve_right (g.1 _ c t)))
  intro bad
  let o := RelationalTail.mid (w.a i) (w.b j)
  by_cases a : z.v*o.d < o.v*z.d
  · exact ((GaugeBalls.interval hk).mp ⟨TubePatch.smaller l xy,r⟩).2
      (CutMesh.left hk (weak a) (half_right.mpr bad))
  exact ((GaugeBalls.interval hk).mp ⟨l,TubePatch.larger xy r⟩).1
    (CutMesh.right hk (order a) (half_left.mpr bad))

def Optimal (k : Int) (s : Running) :=
  match s.lo,s.hi with
  | some x,some y => ¬Wide k x y
  | _,_ => False

def center (s : Running) := RelationalTail.mid (s.lo.getD zero) (s.hi.getD zero)

theorem midpoint (hk : 0<k) (h : Optimal k (summary w n)) :
    Safe w n k (center (summary w n)) := by
  unfold Optimal at h
  unfold center
  split at h
  next x y u v =>
    have p : ¬Sep k x (RelationalTail.mid x y) := fun e => h (half_left.mp e)
    have q : ¬Sep k (RelationalTail.mid x y) y := fun e => h (half_right.mp e)
    rw [u,v]
    intro T g
    obtain ⟨i,c,t,rfl⟩ := (extrema w n).1.1 _ u
    obtain ⟨j,d,l,rfl⟩ := (extrema w n).2.1 _ v
    have xy : le (w.a i) (w.b j) := order
      (fun k => g.2 _ d l ((T.core.locate _ _ k).resolve_right (g.1 _ c t)))
    exact centered hk u v
      ((GaugeBalls.interval hk).mpr ⟨p,fun e => q (CutMesh.right hk xy e)⟩).1
      ((GaugeBalls.interval hk).mpr ⟨fun e => p (CutMesh.left hk xy e),q⟩).2 _ g
  exact False.elim h

theorem minimax (hk : 0<k) (g : ValidBefore w n T) :
    (∃ z, Safe w n k z) ↔ Optimal k (summary w n) := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨x,y,l,r,_,_⟩ := bounded hk g h
    unfold Optimal
    rw [l,r]
    exact short hk g h l r
  exact fun h => ⟨_,midpoint hk h⟩

#print axioms ball
#print axioms bounded
#print axioms centered
#print axioms half_left
#print axioms half_right
#print axioms short
#print axioms midpoint
#print axioms minimax
end Wire
end Binary
end Stair
end Twin
end Spike.Stack
