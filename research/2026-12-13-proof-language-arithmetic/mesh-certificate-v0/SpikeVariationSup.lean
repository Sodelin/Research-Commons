import SpikeVariationLoss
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


theorem exists_division (h : Mesh F (stage n) X Y S) : ∃ d : Division X Y, Small n d := by
  induction h with
  | leaf o f => exact ⟨.leaf o,f⟩
  | join _ _ l r =>
    obtain ⟨a,e⟩ := l
    obtain ⟨b,f⟩ := r
    exact ⟨.join a b,e,f⟩

theorem supplied (w : Ready (ordinary F X Y)) (n : Nat) :
    ∃ d : Division X Y, Small n d := by
  obtain ⟨_,e⟩ := w.1 n
  obtain ⟨_,h,_⟩ := at_stage e
  exact exists_division h

theorem eventually_above (w : Ready (ordinary F X Y))
    (l : (integral (abs_ready w)).L p) :
    ∃ n, ∀ m, n≤m → ∀ d : Division X Y, Small m d → (variation d w).L p := by
  obtain ⟨q,pq,r⟩ := (integral (abs_ready w)).core.left p l
  obtain ⟨s,qs,u⟩ := (integral (abs_ready w)).core.left q r
  obtain ⟨n,b⟩ := (finite_test.mp w).2.2 _ (mulPos q.pos s.pos)
  refine ⟨n,?_⟩
  intro m nm d h
  have h' := b.restrict (available.mp w.1).2 (A:=X) (B:=Y)
    (fun z => CutHost.asymm z z) (fun z => CutHost.asymm z z) (J:=F) (fun _ _ e => e) nm
  exact ((variation d w).core.locate p q pq).resolve_right
    (fun t => loss_bound w h' d h t u (stage_gap qs))

theorem strict_sup (w : Ready (ordinary F X Y)) (p : Value) :
    (integral (abs_ready w)).L p ↔ ∃ d : Division X Y, (variation d w).L p := by
  constructor
  · intro l
    obtain ⟨n,e⟩ := eventually_above w l
    obtain ⟨d,t⟩ := supplied w n
    exact ⟨d,e n (Nat.le_refl _) d t⟩
  rintro ⟨d,t⟩
  exact passL (variation_upper d w) t

-- A least upper bound exhibited in the represented order, not a
-- postulate that arbitrary bounded subsets have suprema.
theorem least_upper_bound (w : Ready (ordinary F X Y)) (C : Point) :
    (¬less C (integral (abs_ready w))) ↔
      ∀ d : Division X Y, ¬less C (variation d w) := by
  constructor
  · rintro h d ⟨p,u,l⟩
    exact h ⟨p,u,(strict_sup w p).mpr ⟨d,l⟩⟩
  rintro f ⟨p,u,l⟩
  obtain ⟨d,t⟩ := (strict_sup w p).mp l
  exact f d ⟨p,u,t⟩

#print axioms exists_division
#print axioms supplied
#print axioms eventually_above
#print axioms strict_sup
#print axioms least_upper_bound
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

