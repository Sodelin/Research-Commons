import SpikeGeometricLedger
import SpikeWaveExact
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open AdjacentSplice (delta)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (area)

theorem scale_square (n : Nat) : scale4 n = dyadicDen n * dyadicDen n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scale4,dyadicDen,ih]
    have t (x : Int) : 2*x = x+x := by
      change (1+1)*x = x+x
      rw [distributeLeft,Int.one_mul]
    rw [←t]
    have z : (4:Int)=2*2 := rfl
    rw [z]
    calc
      (2*2)*(dyadicDen n*dyadicDen n) = 2*(2*(dyadicDen n*dyadicDen n)) := slide _ _ _
      _ = 2*(dyadicDen n*(2*dyadicDen n)) := congrArg (fun x:Int => 2*x) (SignedOrderCore.switch _ _ _)
      _ = (2*dyadicDen n)*(2*dyadicDen n) := (slide _ _ _).symm

def unitMass (n : Nat) : Value :=
  ⟨1,scale4 (n+1),by rw [scale_square]; exact mulPos (val (n+1)).pos (val (n+1)).pos⟩

theorem shell_absolute_normal (n : Nat) :
    AdjacentSplice.Same
      (area (val (n+1)) (val n) (add (val n) (neg (val (n+1)))))
      (unitMass n) := by
  unfold AdjacentSplice.Same unitMass
  change ((1 * dyadicDen (n+1) - 1 * dyadicDen n) *
    (1 * dyadicDen (n+1) + -1 * dyadicDen n)) *
    scale4 (n+1) =
    1*((dyadicDen n * dyadicDen (n+1)) * (dyadicDen n * dyadicDen (n+1)))
  rw [scale_square,Int.one_mul,Int.one_mul,Int.one_mul,Int.sub_eq_add_neg, timesComm (-1)]
  rw [timesNeg, timesComm (dyadicDen n) 1,Int.one_mul]
  rw [dyadicDen,asc,inverse,Int.add_zero]
  let a := dyadicDen n
  change (a*a)*((a+a)*(a+a)) = (a*(a+a))*(a*(a+a))
  rw [slide, SignedOrderCore.switch a (a+a), ←slide]

private theorem normalized_rat {p q : Value} (h : AdjacentSplice.Same p q) :
    CutHost.Same (CutHost.rat p) (CutHost.rat q) := by
  unfold AdjacentSplice.Same at h
  refine CutHost.tight (fun z => ?_) (fun z => ?_)
  · have t := CutHost.embed.mp z
    unfold CutAudit.lt at t
    rw [h] at t
    exact noLt (refl _) t
  · have t := CutHost.embed.mp z
    unfold CutAudit.lt at t
    rw [h] at t
    exact noLt (refl _) t

theorem normalized_abs_shell (n : Nat) :
    CutHost.Same (integral (abs_ready (one_shell n))) (CutHost.rat (unitMass n)) :=
  via (abs_shell n) (normalized_rat (shell_absolute_normal n))

#print axioms normalized_abs_shell
#print axioms scale_square
#print axioms shell_absolute_normal
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
