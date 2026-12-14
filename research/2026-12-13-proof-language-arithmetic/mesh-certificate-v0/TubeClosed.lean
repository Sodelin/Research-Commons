import TubeRestriction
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

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

theorem window (s : Supply (solid H a b (rat a) (rat b))) : lt a b := by
  obtain ⟨_,i,_,_,d,_⟩ := s 0
  exact CutHost.embed.mp (GridReadout.ordered (TubeFTC.realize d (positive i)))

-- The ambient endpoints may be the center, or the equality question
-- may be undecided. Every open bracket still contains an interior tag.
theorem centered (s : Supply (solid H a b (rat a) (rat b))) (t : Inside a b T) :
    Supply (center H a b T) := by
  intro n
  obtain ⟨_,l,r,i,j,w,_⟩ := ClosureTag.exists_estimate T (positive n)
  have ar : lt a r := by
    obtain ⟨q,qr,f⟩ := T.core.right _ j
    have aq : le a q := order (fun z => T.core.apart _ (t.1 _ z) f)
    exact (show (rat r).L a from CutAudit.down (rat r).core aq qr)
  have lb : lt l b := by
    obtain ⟨p,lp,f⟩ := T.core.left _ i
    have pb : le p b := order (fun z => T.core.apart _ f (t.2 _ z))
    exact CutAudit.up (rat l).core pb lp
  obtain ⟨x,lx,ax,xb,xr⟩ : ∃ x, le l x ∧ le a x ∧ lt x b ∧ lt x r := by
    by_cases z : l.v*a.d<a.v*l.d
    · exact ⟨a,weak z,refl _,window s,ar⟩
    exact ⟨l,refl _,order z,lb,CutAudit.separated T.core i j⟩
  obtain ⟨y,yb,yr,xy⟩ : ∃ y, le y b ∧ le y r ∧ lt x y := by
    by_cases z : r.v*b.d<b.v*r.d
    · exact ⟨r,weak z,refl _,xr⟩
    exact ⟨b,refl _,order z,xb⟩
  obtain ⟨p,xp,py⟩ := (rat y).core.left _ xy
  obtain ⟨q,pq,qy⟩ := (rat y).core.left _ py
  have ap : (rat a).U p := (show (rat p).L a from CutAudit.down (rat p).core ax xp)
  have qb : (rat b).L q := (show (rat q).U b from CutAudit.up (rat q).core yb qy)
  obtain ⟨W,V,f,g,e⟩ := interior_tag s ap pq qb
  obtain ⟨_,h⟩ := V.left
  obtain ⟨_,z⟩ := V.right
  obtain ⟨u,v,au,ub,t,pu,uq,_⟩ := e _ (positive n) _ _ _ _ f g h z
  exact ⟨v,n,Nat.le_refl _,u,⟨n,Nat.le_refl _,l,r,i,j,w,trans lx (trans (weak xp) (weak pu)),
    trans (weak uq) (trans (weak qy) yr)⟩,au,ub,t⟩

theorem additive (w : Ready (solid H a b (rat a) (rat b))) (e : Span a b X Y) (f : Span a b Y Z) :
    MovingSeam.PlusCuts (solid H a b X Y) (solid H a b Y Z) (solid H a b X Z) :=
  (addition (supply w.1 e) (supply w.1 f)
    (restriction w ⟨e.1,CutHost.trans e.2.1 f.2.1,f.2.2⟩).2).2.2

theorem closed (w : Ready (solid H a b (rat a) (rat b)))
    (t : Inside a b T) (g : Cauchy (center H a b T)) :
    ∃ Z, TubeFTC.Exact H a b T Z ∧ Law H a b T Z ∧
      (∀ U, TubeFTC.Exact H a b T U → CutHost.Same Z U) ∧
      ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, Span a b X Y →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Ready (rate H a b X Y) ∧ Close k (guess Z) (rate H a b X Y) ∧
        ∀ W, Span a b W X → Ready (secant H a b W X Y) ∧
          Close k (guess Z) (secant H a b W X Y) := by
  obtain ⟨Z,z,f,u,r⟩ := forward ⟨centered w.1 t,g⟩
  refine ⟨Z,z,f,u,?_⟩
  intro k hk
  obtain ⟨m,hm,h⟩ := r k hk
  refine ⟨m,hm,?_⟩
  intro X Y e x y
  have i := restriction w e
  obtain ⟨j,v⟩ := h _ _ i x y
  refine ⟨ready i,j,?_⟩
  intro W p
  have l := restriction w p
  have r := restriction w (show Span a b W Y from ⟨p.1,CutHost.trans p.2.1 e.2.1,e.2.2⟩)
  exact ⟨WindowRate.formed_ready l r e.2.1,v _ l r⟩

#print axioms window
#print axioms centered
#print axioms additive
#print axioms closed
end TubeSlope
