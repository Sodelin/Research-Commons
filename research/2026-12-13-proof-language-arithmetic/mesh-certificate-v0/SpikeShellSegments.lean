import SpikeWaveSlopeValue
import SpikeAlignedMore
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open ModulusZone (Value)
open RateGate (Ready)
open WindowSlope (area)
open RealGrid (Tagged)
open CutAudit (lt)
open SignedOrderCore PairArithmetic

def shellSegment (n : Nat) {a b : Value}
    (l : ¬less (rat a) (site (n+1))) (r : ¬less (site n) (rat b)) (o : lt a b) :
    Ready (ordinary wave (rat a) (rat b)) :=
  slice (one_shell n) l r (CutHost.embed.mpr o)

theorem shell_segment_exact (n : Nat) {a b : Value}
    (l : ¬less (rat a) (site (n+1))) (r : ¬less (site n) (rat b)) (o : lt a b) :
    CutHost.Same (integral (shellSegment n l r o)) (rat (area a b (slopeValue n))) := by
  apply rational_constant_exact
  intro T Z t g
  exact via (fixed n T Z ⟨fun _ f=>t.1 _ (passL l f),fun _ f=>t.2 _ (passU r f)⟩ g)
    (shell_slope_normal n)

theorem shell_segment_positive (n : Nat) {a b : Value}
    (l : ¬less (rat a) (site (n+1))) (r : ¬less (site n) (rat b)) (o : lt a b)
    (e : even n = true) :
    less origin (integral (shellSegment n l r o)) := by
  apply positive_constant (c:=slopeValue n) _ o
  · change 0 < polarity n
    unfold polarity
    rw [if_pos e]
    exact positive 0
  · intro T Z t g
    exact via (fixed n T Z ⟨fun _ f=>t.1 _ (passL l f),fun _ f=>t.2 _ (passU r f)⟩ g)
      (shell_slope_normal n)

theorem shell_segment_negative (n : Nat) {a b : Value}
    (l : ¬less (rat a) (site (n+1))) (r : ¬less (site n) (rat b)) (o : lt a b)
    (e : even n = false) :
    less (integral (shellSegment n l r o)) origin := by
  apply negative_constant (c:=slopeValue n) _ o
  · change polarity n < 0
    unfold polarity
    rw [if_neg (fun h => Bool.noConfusion (e.symm.trans h))]
    decide
  · intro T Z t g
    exact via (fixed n T Z ⟨fun _ f=>t.1 _ (passL l f),fun _ f=>t.2 _ (passU r f)⟩ g)
      (shell_slope_normal n)

#print axioms shell_segment_exact
#print axioms shell_segment_positive
#print axioms shell_segment_negative
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
