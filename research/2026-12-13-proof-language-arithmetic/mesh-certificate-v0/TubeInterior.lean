import TubeSweep
set_option autoImplicit false
namespace TubeSlope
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

open CutHost (less rat)
-- Whole-window supply is enough to get local density at a strict interior
-- center. No assumption that any rational tag itself supports an exact value.
theorem center_supply (s : Supply (solid H a b (rat a) (rat b)))
    (ta : T.L a) (tb : T.U b) : Supply (center H a b T) := by
  intro n
  obtain ⟨_,l,r,i,j,w,_⟩ := ClosureTag.exists_estimate T (positive n)
  obtain ⟨x,ax,tx⟩ := T.core.left _ ta
  obtain ⟨y,yb,ty⟩ := T.core.right _ tb
  obtain ⟨p,lp,ap,tp⟩ : ∃ p, le l p ∧ lt a p ∧ T.L p := by
    by_cases h : x.v*l.d<l.v*x.d
    · exact ⟨l,refl _,CutAudit.up (rat a).core (weak h) ax,i⟩
    exact ⟨x,order h,ax,tx⟩
  obtain ⟨q,qr,qb,tq⟩ : ∃ q, le q r ∧ lt q b ∧ T.U q := by
    by_cases h : r.v*y.d<y.v*r.d
    · exact ⟨r,refl _,(show (rat b).L r from CutAudit.down (rat b).core (weak h) yb),j⟩
    exact ⟨y,order h,yb,ty⟩
  obtain ⟨W,V,f,g,e⟩ := interior_tag s ap (CutAudit.separated T.core tp tq) qb
  obtain ⟨_,h⟩ := V.left
  obtain ⟨_,z⟩ := V.right
  obtain ⟨u,v,au,ub,t,pu,uq,_⟩ := e _ (positive n) _ _ _ _ f g h z
  exact ⟨v,n,Nat.le_refl _,u,⟨n,Nat.le_refl _,l,r,i,j,w,trans lp (weak pu),
    trans (weak uq) qr⟩,au,ub,t⟩

theorem prefix_ready (w : Ready (solid H a b (rat a) (rat b)))
    (xa : X.L a) (xb : X.U b) : Ready (solid H a b (rat a) X) := by
  have l := supply w.1 (show Span a b (rat a) X from
    ⟨fun _ h => h,CutHost.left.mpr xa,fun _ h => CutAudit.up X.core (weak h) xb⟩)
  have r := supply w.1 (show Span a b X (rat b) from
    ⟨fun _ h => CutAudit.down X.core (weak h) xa,CutHost.right.mpr xb,fun _ h => h⟩)
  exact ⟨l,(reflect l r w.2).1⟩

theorem restrict (w : Ready (solid H a b (rat a) (rat b)))
    (xa : X.L a) (xy : less X Y) (yb : Y.U b) :
    Ready (solid H a b X Y) ∧ Ready (solid H a b (rat a) X) ∧ Ready (solid H a b (rat a) Y) := by
  have y := CutHost.left.mp (CutHost.trans (CutHost.left.mpr xa) xy)
  have x := CutHost.right.mp (CutHost.trans xy (CutHost.right.mpr yb))
  have l := prefix_ready w xa x
  have r := prefix_ready w y yb
  have g := supply w.1 (show Span a b X Y from
    ⟨fun _ h => CutAudit.down X.core (weak h) xa,xy,fun _ h => CutAudit.up Y.core (weak h) yb⟩)
  exact ⟨⟨g,(reflect l.1 g r.2).2⟩,l,r⟩

theorem interior (w : Ready (solid H a b (rat a) (rat b)))
    (ta : T.L a) (tb : T.U b) (g : Cauchy (center H a b T)) :
    ∃ Z, TubeFTC.Exact H a b T Z ∧ Law H a b T Z ∧
      (∀ U, TubeFTC.Exact H a b T U → CutHost.Same Z U) ∧
      ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, less X Y →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Ready (rate H a b X Y) ∧ Ready (secant H a b (rat a) X Y) ∧
        Close k (guess Z) (rate H a b X Y) ∧ Close k (guess Z) (secant H a b (rat a) X Y) := by
  obtain ⟨Z,z,f,u,r⟩ := forward ⟨center_supply w.1 ta tb,g⟩
  refine ⟨Z,z,f,u,?_⟩
  intro k hk
  obtain ⟨m,hm,t⟩ := r k hk
  obtain ⟨n,hn,o⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower ta) (RealGrid.upper tb)
  have g₁ : m≤m+n := by have e := orderJoin (refl m) (weak hn); rw [Int.add_zero] at e; exact e
  have g₂ : n≤m+n := by have e := orderJoin (weak hm) (refl n); rw [comm 0 n,Int.add_zero] at e; exact e
  have clip {j : Int} {F : Family} (hj : 0<j) (q : j≤m+n)
      (u : Close (m+n) (guess T) F) : Close j (guess T) F := by
    obtain ⟨i,p⟩ := u
    exact ⟨i,fun _ _ x y => RationalProgram.clip hj q (p _ _ x y)⟩
  refine ⟨m+n,tri hm g₁,?_⟩
  intro X Y xy x y
  have xa := (RealGrid.tests X a).1.mp (o _ (clip hn g₂ x)).1
  have yb := (RealGrid.tests Y b).2.mp (o _ (clip hn g₂ y)).2
  obtain ⟨i,l,r⟩ := restrict w xa xy yb
  obtain ⟨j,e⟩ := t _ _ i (clip hm g₁ x) (clip hm g₁ y)
  exact ⟨ready i,WindowRate.formed_ready l r xy,j,e _ l r⟩

#print axioms center_supply
#print axioms prefix_ready
#print axioms restrict
#print axioms interior
end TubeSlope
