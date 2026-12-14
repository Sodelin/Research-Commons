import TubeAllPairs
set_option autoImplicit false
namespace TubePatch
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)

theorem approach (ab : lt a b) (i : Inside a b T) (hk : 0<k) :
    ∃ x, le a x ∧ le x b ∧ Close k (guess T) (guess (rat x)) ∧ (T.L x ∨ T.U x) := by
  obtain ⟨l,r,d,e,g⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hk
  have p := (RealGrid.tests _ _).1.mp d
  have q := (RealGrid.tests _ _).2.mp e
  rcases T.core.locate _ _ ab with m|m
  · have z : ∃ x, lt a x ∧ lt l x ∧ T.L x := by
      by_cases c : l.v*a.d<a.v*l.d
      · obtain ⟨x,y,z⟩ := T.core.left _ m
        exact ⟨x,y,smaller c (weak y),z⟩
      obtain ⟨x,y,z⟩ := T.core.left _ p
      exact ⟨x,larger (order c) y,y,z⟩
    obtain ⟨x,ax,lx,h⟩ := z
    exact ⟨x,weak ax,order (fun bx => T.core.apart _ h (i.2 _ bx)),
      g _ (RealGrid.lower lx) (RealGrid.upper (CutAudit.separated T.core h q)),.inl h⟩
  have z : ∃ x, lt x b ∧ lt x r ∧ T.U x := by
    by_cases c : b.v*r.d<r.v*b.d
    · obtain ⟨x,y,z⟩ := T.core.right _ m
      exact ⟨x,y,smaller y (weak c),z⟩
    obtain ⟨x,y,z⟩ := T.core.right _ q
    exact ⟨x,smaller y (order c),y,z⟩
  obtain ⟨x,xb,xr,h⟩ := z
  exact ⟨x,order (fun xa => T.core.apart _ (i.1 _ xa) h),weak xb,
    g _ (RealGrid.lower (CutAudit.separated T.core p h)) (RealGrid.upper xr),.inr h⟩

-- A supplied endpoint value M need not be the canonical extension.
-- One bounded secant test at arbitrarily near rational arguments is enough.
def BoundedAt (P : Value → Family) (a b : Value) (T : Point) (M : Family) :=
  ∃ B : Int, 0<B ∧ ∀ j : Int, 0<j → ∃ x, le a x ∧ le x b ∧
    Close j (guess T) (guess (rat x)) ∧
    (PositiveComparison.Hits (guess T) M (guess (rat x)) (P x) (atom (-B)) (atom B) ∨
     PositiveComparison.Hits (guess (rat x)) (P x) (guess T) M (atom (-B)) (atom B))

def DerivativeAt (P : Value → Family) (a b : Value) (T : Point) (M V : Family) :=
  ∀ k : Int, 0<k → ∃ j : Int, 0<j ∧ ∀ x, le a x → le x b →
    Close j (guess T) (guess (rat x)) →
    (T.U x → Close k V (formed (guess T) M (guess (rat x)) (P x))) ∧
    (T.L x → Close k V (formed (guess (rat x)) (P x) (guess T) M))

private theorem common {u v : Int} (hu : 0<u) (hv : 0<v) : 0<u+v ∧ u≤u+v ∧ v≤u+v := by
  have l := orderJoin (refl u) (weak hv)
  have r := orderJoin (weak hu) (refl v)
  rw [Int.add_zero] at l
  rw [comm 0,Int.add_zero] at r
  exact ⟨tri hu l,l,r⟩

theorem bounded_at (ab : lt a b) (s : Total P a b) (i : Inside a b T)
    (m : Supply U) (v : Ready V) (d : DerivativeAt P a b T U V) :
    BoundedAt P a b T U := by
  obtain ⟨B,hB,l,r⟩ := RateContinuity.limits v.1 v.2
  obtain ⟨k,hk,e⟩ := MetricChart.slack v.1 l r
  obtain ⟨j,hj,f⟩ := d k hk
  refine ⟨B,hB,?_⟩
  intro n hn
  obtain ⟨h,o,p⟩ := common hj hn
  obtain ⟨x,ax,xb,g,y⟩ := approach ab i h
  obtain ⟨t,u⟩ := f x ax xb (NamedContinuity.clip hj o g)
  refine ⟨x,ax,xb,NamedContinuity.clip hn p g,?_⟩
  rcases y with y|y
  · obtain ⟨z,w⟩ := e _ (u y)
    exact .inr (PrimitiveRate.hits (PrimitiveRate.supply (RealGrid.supply (rat x)) (s x ax xb)
      (RealGrid.supply T) m (WindowRate.wide (CutHost.left.mpr y))) z w)
  obtain ⟨z,w⟩ := e _ (t y)
  exact .inl (PrimitiveRate.hits (PrimitiveRate.supply (RealGrid.supply T) m
    (RealGrid.supply (rat x)) (s x ax xb) (WindowRate.wide (CutHost.right.mpr y))) z w)


theorem attached (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (i : Inside a b T) (m : Ready U) (u : BoundedAt P a b T U) :
    Agree U (extension a b P T) := by
  have a' := TubeFTC.supply ab s d c i
  have b' := TubeFTC.stable_extension ab s d c T
  apply (RelationalTail.same_iff m.1 a' m.2 b').mpr
  apply (JoinAudit.close_iff m.1 a' m.2 b').mp
  intro n k hk
  have dk := mulPos (positive 1) hk
  have dd := mulPos (positive 1) dk
  obtain ⟨B,hB,t⟩ := u
  obtain ⟨j,hj,f⟩ := TubeFTC.transfer ab s d c dd
  obtain ⟨h,o,p⟩ := common hj (mulPos dk hB)
  obtain ⟨x,ax,xb,r,g⟩ := t _ h
  have v := NamedContinuity.join (TubeFTC.supply ab s d c
    (X:=rat x) ⟨fun _ z => smaller z ax,fun _ z => larger xb z⟩)
      (f _ _ (NamedContinuity.clip hj o r))
      (close_of_agree (TubeFTC.restriction ab s d c ax xb) dd)
  have w := NamedContinuity.clip (mulPos dk hB) p r
  obtain ⟨l,b⟩ := v
  have z : ∃ y z, Late U (n+l) y ∧ Late (P x) (n+l) z ∧ Near (2*k) y z := by
    rcases g with g|g
    · exact RateContinuity.often dk g w _
    obtain ⟨z,y,u,v,f⟩ := RateContinuity.often dk g (reverse w) (n+l)
    exact ⟨y,z,v,u,f.2,f.1⟩
  obtain ⟨y,z,j',q,near⟩ := z
  obtain ⟨p',r'⟩ := a' (n+l)
  have u' := b _ _ (lower_cutoff (Nat.le_add_left _ _) r') (lower_cutoff (Nat.le_add_left _ _) q)
  exact ⟨y,p',lower_cutoff (Nat.le_add_right _ _) j',lower_cutoff (Nat.le_add_right _ _) r',
    fun bad => (RelationalTail.split bad z).elim near.1 u'.2,
    fun bad => (RelationalTail.split bad z).elim u'.1 near.2⟩

theorem actual_pair (ab : lt a b) (s : Total P a b) (d : Domain H a b)
    (c : Secants P H a b) (i : Inside a b X) (j : Inside a b Y) (u : Ready U) (v : Ready V)
    (l : BoundedAt P a b X U) (r : BoundedAt P a b Y V) :
    Agree (difference V U) (oriented H a b X Y) ∧
    ∀ p, (Lower (difference V U) p ↔ Lower (oriented H a b X Y) p) ∧
         (Upper (difference V U) p ↔ Upper (oriented H a b X Y) p) := by
  obtain ⟨_,f⟩ := all_pairs ab s d c
  obtain ⟨g,h,e,_⟩ := f X Y i j
  have q := NamedGraph.trans g.1 (PrimitiveIncrement.congr (attached ab s d c j v r)
    (attached ab s d c i u l)) e
  exact ⟨q,FixedSorted.both (PrimitiveIncrement.supply v.1 u.1) h.1 q⟩

#print axioms approach
#print axioms bounded_at
#print axioms attached
#print axioms actual_pair
end TubePatch
