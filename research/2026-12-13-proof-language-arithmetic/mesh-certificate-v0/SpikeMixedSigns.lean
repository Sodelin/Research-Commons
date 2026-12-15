import SpikeChanges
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

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Scatter
variable {hi : 0<i} {hk : 0<k} {p q : Value}


namespace Transform
open OrientedCut (neg involution)
variable {m : Int} {R₀ : Data}


namespace Lattice
open CircleCover (reflect)
variable {f g : Point → Point}


local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

variable {test : Point → Prop}

theorem Piece.left (h : Piece F X M test) (o : less M Y) : Piece F X Y test := by
  obtain ⟨A,B,a,b,r⟩ := h
  exact ⟨A,B,a,fun z => b (CutHost.trans o z),r⟩

theorem Piece.right (h : Piece F M Y test) (o : less X M) : Piece F X Y test := by
  obtain ⟨A,B,a,b,r⟩ := h
  exact ⟨A,B,fun z => a (CutHost.trans z o),b,r⟩

theorem piece_splice (l : less X M) (r : less M Y)
    (h : Piece F X M test ∨ Piece F M Y test) : Piece F X Y test :=
  h.elim (fun u => u.left r) (fun v => v.right l)

theorem force_one (h : lt (add x y) p) (d : lt p (add u v)) :
    lt x u ∨ lt y v := by
  by_cases e : x.v*u.d < u.v*x.d
  · exact .inl e
  right
  by_cases j : y.v*v.d < v.v*y.d
  · exact j
  exact False.elim (noLt (transV (both (order e) (order j)) (weak h)) d)

theorem signed_pieces (d : Division X Y) (w : Ready (ordinary F X Y)) :
    (less (integral w) (variation d w) → Piece F X Y (fun v => less v origin)) ∧
    (less (reflect (integral w)) (variation d w) → Piece F X Y (less origin)) := by
  induction d with
  | @leaf X Y _ =>
    constructor
    · rintro ⟨p,u,h⟩
      have e : (integral w).L p ∨ (integral w).U (neg p) := h
      have v := e.resolve_left (fun g => (integral w).core.apart p g u)
      refine ⟨X,Y,fun g => CutHost.asymm g g,fun g => CutHost.asymm g g,w,CutHost.right.mpr ?_⟩
      by_cases j : (atom 0).v*p.d < p.v*(atom 0).d
      · exact CutAudit.up (integral w).core (Directed.flip (x:=atom 0) (y:=p) (weak j)) v
      exact CutAudit.up (integral w).core (order j) u
    rintro ⟨p,u,h⟩
    have e : (integral w).L p ∨ (reflect (integral w)).L p := h
    have v := e.resolve_right (fun g => (reflect (integral w)).core.apart p g u)
    refine ⟨X,Y,fun g => CutHost.asymm g g,fun g => CutHost.asymm g g,w,CutHost.left.mpr ?_⟩
    by_cases j : (atom 0).v*p.d < p.v*(atom 0).d
    · exact CutAudit.down (integral w).core (weak j) v
    exact CutAudit.down (integral w).core (Directed.flip (x:=p) (y:=atom 0) (order j)) u
  | @join X M Y l r i j =>
    let a := first_part w l r
    let b := last_part w l r
    have s := join_tests w a b
    constructor
    · rintro ⟨p,u,h⟩
      obtain ⟨x,y,f,g,t⟩ := (s p).2.mp u
      obtain ⟨c,e,o,q,k⟩ := (plus_lower (variation l a) (variation r b) p).mp h
      apply piece_splice l.ordered r.ordered
      exact (force_one t k).imp
        (fun t => (i a).1 ⟨x,f,CutAudit.down (variation l a).core (weak t) o⟩)
        (fun t => (j b).1 ⟨y,g,CutAudit.down (variation r b).core (weak t) q⟩)
    rintro ⟨p,u,h⟩
    obtain ⟨x,y,f,g,t⟩ := (s (neg p)).1.mp u
    obtain ⟨c,e,o,q,k⟩ := (plus_lower (variation l a) (variation r b) p).mp h
    have t' := Directed.reverse_order t
    rw [involution,negative] at t'
    apply piece_splice l.ordered r.ordered
    refine (force_one t' k).imp
      (fun z => (i a).2 ⟨neg x,?_,CutAudit.down (variation l a).core (weak z) o⟩)
      (fun z => (j b).2 ⟨neg y,?_,CutAudit.down (variation r b).core (weak z) q⟩)
    · change Lower _ (neg (neg x))
      rw [involution]
      exact f
    change Lower _ (neg (neg y))
    rw [involution]
    exact g

-- One finite division already beats both signed readings on a mixed
-- interval. Both signs are then detected among its leaves.
theorem mixed_changes (w : Ready (ordinary F X Y)) (m : Mixed w) : Changes F X Y := by
  obtain ⟨p,⟨u,v⟩,l⟩ := absolute_gap.mpr m
  obtain ⟨d,h⟩ := (strict_sup w p).mp l
  have e := signed_pieces d w
  exact ⟨e.2 ⟨p,v,h⟩,e.1 ⟨p,u,h⟩⟩

theorem changes_iff (w : Ready (ordinary F X Y)) :
    Changes F X Y ↔ Mixed w :=
  ⟨changes_mixed w,mixed_changes w⟩

theorem prefix_iff (w : Ready (ordinary F X Y)) :
    PrefixMixed F X Y ↔ ∀ Z, less X Z → ¬less Y Z → Changes F X Z :=
  ⟨fun h _ o b => let r := slice w (fun z => CutHost.asymm z z) b o
                  mixed_changes r (h o b r),
   fun h {_} o b r => changes_mixed r (h _ o b)⟩

#print axioms Piece.left
#print axioms Piece.right
#print axioms piece_splice
#print axioms force_one
#print axioms signed_pieces
#print axioms mixed_changes
#print axioms changes_iff
#print axioms prefix_iff
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

