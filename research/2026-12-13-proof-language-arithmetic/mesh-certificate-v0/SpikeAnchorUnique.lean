import SpikeSpanActivity
import SpikeAnchored
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open Spike.Stack.Twin.Stair
open ModulusZone (Value)
open RealWindow (Span)
open ClosureTag (Inside)
open SignedOrderCore PairArithmetic
open MetricChart (Close)
open RealGrid (guess)
open MovingWindow (atom)
open RateGate (Ready)
open RelationalTail (Supply)
variable {a b : Value} {T Z W X : Point} {F : Data}

/-- No whole-domain integrability needed if one actual supplied secant
    is available in each neighborhood. Either sign may witness it. -/
def LiveProbe (F : Data) (a b : Value) (T : Point) :=
  ∀ m : Int, 0 < m → ∃ X : Point,
    (Span a b X T ∨ Span a b T X) ∧ Close m (guess T) (guess X) ∧
    Supply (Stair.slope F a b T X)

theorem unique_live (s : LiveProbe F a b T) (h : Anchored F a b T Z)
    (g : Anchored F a b T W) : CutHost.Same Z W := by
  apply overlap_same
  intro l u zl zu x y wx wy
  obtain ⟨i,hi,I⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower zl) (RealGrid.upper zu)
  obtain ⟨j,hj,J⟩ := MetricChart.slack (RealGrid.supply W) (RealGrid.lower wx) (RealGrid.upper wy)
  obtain ⟨m,hm,M⟩ := h _ hi
  obtain ⟨n,hn,N⟩ := g _ hj
  have a' := orderJoin (refl m) (weak hn)
  rw [Int.add_zero] at a'
  have b' := orderJoin (refl n) (weak hm)
  rw [Int.add_zero,comm n] at b'
  obtain ⟨P,v,c,r⟩ := s _ (tri hm a')
  have p := I _ (M P v (NamedContinuity.clip hm a' c))
  exact ⟨_,r,p.1,p.2,J _ (N P v (NamedContinuity.clip hn b' c))⟩

theorem live_iff (w : Ready (ordinary F (rat a) (rat b))) :
    LiveProbe F a b T ↔ Inside a b T := by
  constructor
  · intro f
    obtain ⟨_,s,_⟩ := f 1 (positive 0)
    exact s.elim (fun v => (Path.endpoints v).2) (fun v => (Path.endpoints v).1)
  intro t m hm
  obtain ⟨x,v,c⟩ := fixed_iff.mpr (joint_iff.mpr ⟨Path.window w.1,t⟩) m hm
  have q : Inside a b (rat x) :=
    v.elim (fun e => (Path.endpoints e).1) (fun e => (Path.endpoints e).2)
  exact ⟨_,v,c,(RateGate.quotient (RealGrid.ready T) (Path.paths w t) (RealGrid.ready (rat x))
    (Path.paths w q) (RateMarkov.apart (RealGrid.supply T) (RealGrid.supply (rat x))
      (v.elim (fun e => .inr (WindowRate.wide e.2.1)) (fun e => .inl (WindowRate.wide e.2.1))))).1⟩

def AnchorUnique (F : Data) (a b : Value) (T : Point) :=
  ∀ Z W, Anchored F a b T Z → Anchored F a b T W → CutHost.Same Z W

theorem anchored_iff (w : Ready (ordinary F (rat a) (rat b))) :
    AnchorUnique F a b T ↔ Inside a b T := by
  refine ⟨?_,fun t _ _ => unique_live ((live_iff w).mpr t)⟩
  intro u
  have d : ¬ ¬ Inside a b T := by
    intro v
    have any (Z : Point) : Anchored F a b T Z :=
      fun _ _ => ⟨1,positive 0,fun _ s _ => False.elim (v (s.elim
        (fun e => (Path.endpoints e).2) (fun e => (Path.endpoints e).1)))⟩
    exact seam_distinct 0 (u _ _ (any _) (any _))
  constructor
  · intro x xa
    obtain ⟨y,xy,ya⟩ := (rat a).core.left x xa
    exact (T.core.locate _ _ xy).resolve_right (fun ty => d (fun t => T.core.apart y (t.1 y ya) ty))
  intro x bx
  obtain ⟨y,yx,by'⟩ := (rat b).core.right x bx
  exact (T.core.locate _ _ yx).resolve_left (fun ty => d (fun t => T.core.apart y ty (t.2 y by')))

theorem anchored_origin : Anchored wave (atom 0) (val 0) origin origin :=
  fixed_center origin_derivative

theorem anchored_origin_unique (h : Anchored wave (atom 0) (val 0) origin Z) :
    CutHost.Same Z origin := (anchored_iff whole).mpr (joint_iff.mp origin_joint).2 _ _ h anchored_origin

#print axioms unique_live
#print axioms live_iff
#print axioms anchored_iff
#print axioms anchored_origin
#print axioms anchored_origin_unique
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
