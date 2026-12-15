import SpikeDirected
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

namespace Directed
open OrientedCut (neg involution)

theorem reverse_order (e : lt x y) : lt (neg y) (neg x) := by
  by_cases p : (neg y).v*(neg x).d < (neg x).v*(neg y).d
  · exact p
  have t := flip (x:=neg x) (y:=neg y) (order p)
  rw [involution,involution] at t
  exact False.elim (noLt t e)

-- Only an upper test is needed for a uniform upper bound. No lower
-- test, monotonicity, single-valuedness or positivity is needed.
theorem upper (s : Supply (ordinary F X Y)) (u : Upper (ordinary F X Y) b) :
    ∃ d, 0<d.v ∧ Ceiling F X Y d := by
  obtain ⟨k,hk,n,v⟩ := u
  obtain ⟨_,m,l,S,h,_⟩ := s n
  have d : Billed F id (stage m) X Y b := by
    intro R r
    obtain ⟨_,q,_,⟨i,hi,j,w⟩,_,e⟩ := straddle (ready r) (positive m)
    have p := RelationalTail.pos hk (v q ⟨m,l,R,r,e⟩)
    exact ⟨j,fun x a => transV (weak (RelationalTail.pos hi (w x a))) (weak p)⟩
  obtain ⟨a,p,t⟩ := bound (.inl rfl) h d
  exact ⟨a,p,fun T Z j z g => t T Z j z (RealGrid.left g)⟩

theorem lower (s : Supply (ordinary F X Y)) (u : Lower (ordinary F X Y) a) :
    ∃ d, 0<d.v ∧ ∀ T Z, Tagged X T Y → F T Z → ¬Z.U (neg d) := by
  obtain ⟨k,hk,n,v⟩ := u
  obtain ⟨_,m,l,S,h,_⟩ := s n
  have d : Billed F OrientedCut.neg (stage m) X Y (neg a) := by
    intro R r
    obtain ⟨p,_,⟨i,hi,j,w⟩,_,e,_⟩ := straddle (ready r) (positive m)
    have q := RelationalTail.pos hk (v p ⟨m,l,R,r,e⟩)
    exact ⟨j,fun x c => flip (transV (weak q) (weak (RelationalTail.pos hi (w x c))))⟩
  obtain ⟨b,p,t⟩ := bound (.inr rfl) h d
  refine ⟨b,p,?_⟩
  intro T Z j z g
  obtain ⟨n,e⟩ := RealGrid.right g
  apply t T Z j z
  refine ⟨n,?_⟩
  intro x i
  have w := reverse_order (e _ i)
  rw [involution] at w
  exact w

theorem two_tests (s : Supply (ordinary F X Y))
    (l : Lower (ordinary F X Y) a) (r : Upper (ordinary F X Y) b) :
    ∃ p q, Stair.Boxed F X Y p q := by
  obtain ⟨x,_,u⟩ := lower s l
  obtain ⟨y,_,v⟩ := upper s r
  obtain ⟨p,h⟩ := (rat (neg x)).left
  obtain ⟨q,g⟩ := (rat y).right
  refine ⟨p,q,?_⟩
  intro T Z t z
  exact ⟨(Z.core.locate p (neg x) h).resolve_right (u T Z t z),
    (Z.core.locate y q g).resolve_left (v T Z t z)⟩

theorem boxed (w : Ready (ordinary F X Y)) : ∃ p q, Stair.Boxed F X Y p q := by
  obtain ⟨_,_,l,r,_⟩ := straddle w (positive 0)
  exact two_tests w.1 l r

#print axioms reverse_order
#print axioms upper
#print axioms lower
#print axioms two_tests
#print axioms boxed
end Directed
end Survey
end Strip
end Secant
end Spike.Stack.Twin
