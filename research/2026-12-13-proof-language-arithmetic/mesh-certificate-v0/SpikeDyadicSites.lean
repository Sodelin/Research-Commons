import SpikePersistentMix
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point less rat)
open MovingWindow (atom)

open SignedOrderCore PairArithmetic

def dyadicDen : Nat → Int
  | 0 => 1
  | n+1 => dyadicDen n + dyadicDen n

private theorem den_pos (n : Nat) : 0 < dyadicDen n := by
  induction n with
  | zero => exact positive 0
  | succ n h =>
    change 0 < dyadicDen n + dyadicDen n
    change (1:Int) + 0 ≤ dyadicDen n + dyadicDen n
    exact orderJoin (show (1:Int)≤dyadicDen n from h) (weak h)

private theorem den_grows (n : Nat) : Int.ofNat (n+1) ≤ dyadicDen n := by
  induction n with
  | zero => exact refl 1
  | succ n h =>
    change Int.ofNat (n+1)+1 ≤ dyadicDen n + dyadicDen n
    exact orderJoin h (den_pos n)

def dyadicValue (n : Nat) : Value := ⟨1,dyadicDen n, den_pos n⟩

def dyadicSite (n : Nat) : Point := rat (dyadicValue n)

theorem dyadic_positive (n : Nat) : less (rat (atom 0)) (dyadicSite n) := by
  apply CutHost.embed.mpr
  change (0:Int)*dyadicDen n < 1*1
  rw [zeroTimes,Int.one_mul]
  exact positive 0

theorem dyadic_decrease (n : Nat) : less (dyadicSite (n+1)) (dyadicSite n) := by
  apply CutHost.embed.mpr
  change (1:Int)*dyadicDen n < 1*(dyadicDen n+dyadicDen n)
  rw [Int.one_mul,Int.one_mul]
  change dyadicDen n + 1 ≤ dyadicDen n + dyadicDen n
  exact orderJoin (refl _) (den_pos n)

theorem dyadic_cofinal (T : Point) (h : less (rat (atom 0)) T) :
    ∃ n, less (dyadicSite n) T := by
  obtain ⟨p,z,r⟩ := CutHost.dense h
  have a := CutHost.embed.mp z
  change (0:Int)*p.d < p.v*1 at a
  rw [zeroTimes,timesComm p.v 1,Int.one_mul] at a
  obtain ⟨n,i⟩ := oneRep p.pos
  let k := n+1
  have j : p.d < dyadicDen k := by
    change p.d+1 ≤ dyadicDen (n+1)
    rw [i]
    exact den_grows (n+1)
  have b := rightScale (den_pos k) (show (1:Int)≤p.v from a)
  rw [Int.one_mul] at b
  refine ⟨k,CutHost.trans (CutHost.embed.mpr ?_) r⟩
  change (1:Int)*p.d < p.v*dyadicDen k
  rw [Int.one_mul]
  exact tri j b

/-- Each positive real prefix contains consecutive shells of both
parities, with no decision about the real endpoint. -/
theorem dyadic_both (T : Point) (h : less (rat (atom 0)) T) :
    ∃ n, less (rat (atom 0)) (dyadicSite (n+n+2)) ∧
      less (dyadicSite (n+n+2)) (dyadicSite (n+n+1)) ∧
      less (dyadicSite (n+n+1)) (dyadicSite (n+n)) ∧
      less (dyadicSite (n+n)) T := by
  obtain ⟨n,g⟩ := dyadic_cofinal T h
  have monotone (a b : Nat) (s : a≤b) :
      ¬less (dyadicSite a) (dyadicSite b) := by
    induction s with
    | refl => exact fun z=>CutHost.asymm z z
    | @step b _ ih =>
      exact fun z => (CutHost.cotrans z (dyadicSite b)).elim ih (CutHost.asymm (dyadic_decrease b))
  have f : less (dyadicSite (n+n)) T :=
    (CutHost.cotrans g (dyadicSite (n+n))).resolve_left (monotone n (n+n) (Nat.le_add_right n n))
  exact ⟨n,dyadic_positive _,dyadic_decrease _,dyadic_decrease _,f⟩

#print axioms dyadic_positive
#print axioms dyadic_decrease
#print axioms dyadic_cofinal
#print axioms dyadic_both
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
