import SpikeNormalizedMass
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open AdjacentSplice (delta)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (area)
theorem stock_rat {p q : Value} (h : AdjacentSplice.Same p q) :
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

open CutHost (rat)
local infix:50 " ≡ₚ " => CutHost.Same

def stockValue (a : Int) (n : Nat) : Value := ⟨a,scale4 (n+1),(unitMass n).pos⟩

theorem stock_step (a b : Int) (n : Nat) :
    rat (add (stockValue b (n+1)) (stockValue a n)) ≡ₚ rat (stockValue (4*a+b) (n+1)) := by
  apply stock_rat
  change (b * scale4 (n+1) + a * scale4 (n+1+1)) * scale4 (n+1+1) =
    (4*a+b)*(scale4 (n+1+1)*scale4 (n+1))
  rw [timesComm (scale4 (n+1+1)) (scale4 (n+1)),←slide (4*a+b),distributeLeft (4*a) b,
    slide 4 a, SignedOrderCore.switch 4 a, ←scale4,comm]

theorem bill_stock (cost : Nat → Value) (n : Nat) (piece bank : Nat → Int)
    (h : ∀ i, rat (cost i) ≡ₚ rat (stockValue (piece i) i))
    (z : bank 1 = piece n)
    (step : ∀ k, bank (k+1+1) = 4 * bank (k+1) + piece (n+k+1)) (k : Nat) :
    rat (bill cost n k) ≡ₚ rat (stockValue (bank (k+1)) (n+k)) := by
  induction k with
  | zero => rw [z]; exact h n
  | succ k ih =>
    rw [step]
    exact via (back (ratPlus _ _)) (via (plus_congr (h _) ih)
      (via (ratPlus _ _) (stock_step _ _ _)))

theorem abs_block_stock (n k : Nat) :
    integral (abs_ready (blockReady n k)) ≡ₚ rat (stockValue (magnitudeStock (k+1)) (n+k)) :=
  via (abs_block n k) (bill_stock absCost n (fun _ => 1) magnitudeStock
    (fun i => stock_rat (shell_absolute_normal i)) rfl (fun _ => rfl) k)

theorem signedCost_normal (n : Nat) :
    rat (signedCost n) ≡ₚ rat (stockValue (polarity n) n) := by
  apply stock_rat
  have h : AdjacentSplice.Same (absCost n) (unitMass n) := shell_absolute_normal n
  unfold signedCost diff high low polarity
  cases even n
  · let r := dyadicDen n
    let s := dyadicDen (n+1)
    let d := delta (val n) (val (n+1))
    change d*(1*r + -1*s)*scale4 (n+1) = -1*((r*s)*(s*r))
    change d*(1*s + -1*r)*scale4 (n+1) = 1*((r*s)*(r*s)) at h
    have j : 1*r + -1*s = -(1*s + -1*r) := by
      rw [timesComm (-1) s,timesNeg,timesComm (-1) r,timesNeg,flipSum,Int.neg_neg,
        timesComm s 1,timesComm r 1,comm]
    rw [j,timesNeg,timesComm (-(d*_)),timesNeg,timesComm (scale4 _),h,
      timesComm s r,timesComm (-1),timesNeg,timesComm _ 1]
  exact h

theorem signed_prefix_stock (k : Nat) :
    integral (blockReady 0 k) ≡ₚ rat (stockValue (signedStock (k+1)) k) := by
  have h := bill_stock signedCost 0 polarity signedStock signedCost_normal rfl
    (fun i => by rw [Nat.zero_add]; rfl) k
  rw [Nat.zero_add] at h
  exact via (signed_block 0 k) h

#print axioms stock_rat
#print axioms stock_step
#print axioms bill_stock
#print axioms abs_block_stock
#print axioms signedCost_normal
#print axioms signed_prefix_stock
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
