import SpikeWaveRemainder
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open ModulusZone (Value)
open CircleCover (reflect)
open OrientedCut (neg involution)
open SignedOrderCore PairArithmetic
local infix:50 " ≡ₚ " => CutHost.Same

def tailNorm (n : Nat) : Value :=
  ⟨1,5 * scale4 n,mulPos (positive 4) (positiveScale4 n)⟩

theorem norm_remainder (n : Nat) :
    absolute (integral (signedTailReady n)) ≡ₚ rat (tailNorm (n+1)) := by
  have e := signed_remainder n
  have pos : (rat (tailNorm (n+1))).L (MovingWindow.atom 0) := by
    change 0 * (5 * scale4 (n+1)) < 1 * 1
    rw [zeroTimes, Int.one_mul]
    exact positive 0
  unfold fifthTail polarity at e
  cases h : even (n+1)
  · rw [h] at e
    let q := tailNorm (n+1)
    change integral (signedTailReady n) ≡ₚ rat (neg q) at e
    have d : rat q ≡ₚ reflect (rat (neg q)) := by
      apply CutHost.tight
      · rintro ⟨z,u,l⟩
        have g := Directed.reverse_order (show CutAudit.lt (neg q) (neg z) from l)
        rw [involution,involution] at g
        exact noLt (weak g) u
      rintro ⟨z,u,l⟩
      have g := Directed.reverse_order (show CutAudit.lt (neg z) (neg q) from u)
      rw [involution,involution] at g
      exact noLt (weak g) l
    have r := via (reflected e) (back d)
    have b := (r _).1.mpr pos
    exact via (negative_side (fun v => (integral (signedTailReady n)).core.apart _ v b)) r
  rw [h] at e
  have b := (e _).1.mpr pos
  exact via (positive_side (fun v => (integral (signedTailReady n)).core.apart _ b v)) e

#print axioms norm_remainder
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
