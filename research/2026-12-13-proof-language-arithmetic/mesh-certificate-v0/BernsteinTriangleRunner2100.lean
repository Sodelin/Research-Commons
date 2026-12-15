import BernsteinTriangleRight2055
import BernsteinMaterialEquiv2055
set_option autoImplicit false
namespace CoefficientPole.BernsteinTriangleRunner
open BernsteinMaterialized (view pack viewPack)
open BernsteinGeneric2035 (check)
open BernsteinTriangle2055 (leftVector leftLength leftSlot)
open BernsteinTriangleRight2055 (rightVector rightLength rightSlot)
open BernsteinFinitePrefix (left_congr right_congr)

def run (n : Nat) (lo hi : Int) (xs : List Int) : Nat → Bool
  | 0 => check lo hi (view xs) n
  | fuel+1 => check lo hi (view xs) n ||
    (run n ((2:Int)^n*lo) ((2:Int)^n*hi) (leftVector n xs) fuel &&
     run n ((2:Int)^n*lo) ((2:Int)^n*hi) (rightVector n xs) fuel)

theorem exact (n fuel : Nat) (lo hi : Int) (xs : List Int) (f : Nat → Int)
    (S : xs.length=n+1) (H : ∀ i, i≤n → view xs i=f i) :
    run n lo hi xs fuel = BernsteinRecursiveGeneric2040.run n lo hi f fuel := by
  induction fuel generalizing lo hi xs f with
  | zero => exact BernsteinMaterialEquiv.checkCongr H lo hi
  | succ j I =>
    simp only [run,BernsteinRecursiveGeneric2040.run]
    rw [BernsteinMaterialEquiv.checkCongr H lo hi]
    have L : ∀ i, i≤n → view (leftVector n xs) i=BernsteinSplitGeneric2040.left n f i := by
      intro i J
      exact (leftSlot n xs i J S).trans (left_congr H J)
    have R : ∀ i, i≤n → view (rightVector n xs) i=BernsteinSplitGeneric2040.right n f i := by
      intro i J
      exact (rightSlot n xs i J S).trans (right_congr H i)
    rw [I _ _ _ _ (leftLength _ _) L,I _ _ _ _ (rightLength _ _) R]

theorem packed (n fuel : Nat) (lo hi : Int) (f : Nat → Int) :
    run n lo hi (pack n f) fuel=BernsteinRecursiveGeneric2040.run n lo hi f fuel :=
  exact n fuel lo hi _ f (by simp [pack]) (viewPack n f)

theorem sound {n fuel : Nat} {lo hi : Int} {f : Nat → Int}
    (H : run n lo hi (pack n f) fuel=true) :
    BernsteinRecursiveGeneric2040.Margin n lo hi f := by
  rw [packed] at H
  exact BernsteinRecursiveGeneric2040.sound n fuel H

open BernsteinMaterialized (q a0 b0 c upper)
def hard (fuel : Nat) : Bool := run q.num.length 11796480 upper (pack q.num.length c) fuel
#eval (hard 8,hard 9,hard 10)
theorem hardAccepts : hard 9=true := by decide
theorem hardFTC (cs : List ModulusZone.Value) : RawPointFTC.Ordinary q a0 b0 cs :=
  BernsteinMaterialized.ordinary (k:=2097152) (lo:=11796480) (hi:=upper)
    (by decide) (by decide) (by decide) false (by decide)
    (sound hardAccepts) (CompiledBernsteinWindow.alias (by decide) (by decide)) cs

#print axioms exact
#print axioms hardAccepts
#print axioms hardFTC
end CoefficientPole.BernsteinTriangleRunner
