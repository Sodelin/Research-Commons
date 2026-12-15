import SpikeAttain
import SpikeDifferential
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


theorem back (h : CutHost.Same A B) : CutHost.Same B A :=
  fun p => ⟨(h p).1.symm,(h p).2.symm⟩

theorem via (h : CutHost.Same A B) (g : CutHost.Same B C) : CutHost.Same A C :=
  fun p => ⟨(h p).1.trans (g p).1,(h p).2.trans (g p).2⟩

theorem plus_congr (h : CutHost.Same A B) (g : CutHost.Same C D) :
    CutHost.Same (plusPoint A C) (plusPoint B D) := by
  have t {P Q : Point} (e : CutHost.Same P Q) : ¬less P Q := by
    rintro ⟨p,u,l⟩
    exact Q.core.apart p l ((e p).2.mp u)
  exact CutHost.tight (grow_sum (t h) (t g)) (grow_sum (t (back h)) (t (back g)))

-- Only dense occurrence of the selected triples is needed. The source
-- can have many ordinates at a single tag, or none at some tags.
theorem coupled (l : Ready (ordinary F X Y)) (r : Ready (ordinary J X Y))
    (s : Rich K X Y) (h : ∀ T Z, K T Z → ∃ A B, F T A ∧ J T B ∧
      CutHost.Same Z (plusPoint A B)) :
    ∃ w : Ready (ordinary K X Y),
      CutHost.Same (integral w) (plusPoint (integral l) (integral r)) := by
  have o := (available.mp l.1).1
  have d : Common F J X Y := by
    intro p q u v t
    obtain ⟨T,Z,a,b,c⟩ := s p q u v t
    obtain ⟨A,B,g,k,_⟩ := h _ _ c
    exact ⟨T,a,b,⟨A,g⟩,B,k⟩
  have e : ∀ T Z, K T Z → superpose F J T Z := by
    intro T Z z
    obtain ⟨A,B,g,k,y⟩ := h T Z z
    exact ⟨A,B,g,k,back y⟩
  obtain ⟨_,_,v,p⟩ := Stack.linear l.2 r.2 o d
  obtain ⟨a,b⟩ := Stair.subdom e v (available.mpr ⟨o,s⟩)
  have same := FixedSorted.both a.lo.1 v.1 (show Agree _ _ from ⟨a.bound,b.bound⟩)
  refine ⟨a.lo,?_⟩
  apply via (A:=integral a.lo) (B:=integral v) same
  exact fun q => ⟨(p q).1.trans (plus_lower (integral l) (integral r) q).symm,
    (p q).2.trans (plus_upper (integral l) (integral r) q).symm⟩

theorem diagonal {h : Point → Point} (s : Rich F X Y)
    (l : Ready (ordinary (image f F) X Y)) (r : Ready (ordinary (image g F) X Y))
    (e : ∀ A, CutHost.Same (h A) (plusPoint (f A) (g A))) :
    ∃ w : Ready (ordinary (image h F) X Y),
      CutHost.Same (integral w) (plusPoint (integral l) (integral r)) := by
  apply coupled l r
  · intro p q a b c
    obtain ⟨T,Z,u,v,t⟩ := s p q a b c
    exact ⟨T,h Z,u,v,Z,t,identity _⟩
  rintro T Z ⟨A,u,j⟩
  exact ⟨f A,g A,⟨A,u,identity _⟩,⟨A,u,identity _⟩,via j (e A)⟩

#print axioms back
#print axioms via
#print axioms plus_congr
#print axioms coupled
#print axioms diagonal
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

