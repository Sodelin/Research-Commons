import BernsteinMaterialized2055
import BernsteinFinitePrefix2055
set_option autoImplicit false
namespace CoefficientPole.BernsteinMaterialEquiv
open BernsteinMaterialized (run view pack viewPack)
open BernsteinGeneric2035 (check)
open BernsteinSplitGeneric2040 (left right)
open BernsteinFinitePrefix (left_congr right_congr)

theorem checkCongr {n : Nat} {c e : Nat → Int} (H : ∀ i, i≤n → c i=e i) (lo hi : Int) :
    check lo hi c n = check lo hi e n := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  constructor <;> intro A i I
  · rw [←H i (by have J := List.mem_range.mp I; omega)]
    exact A i I
  · rw [H i (by have J := List.mem_range.mp I; omega)]
    exact A i I

theorem exact (n fuel : Nat) (lo hi : Int) (xs : List Int) (c : Nat → Int)
    (H : ∀ i, i≤n → view xs i=c i) :
    run n lo hi xs fuel = BernsteinRecursiveGeneric2040.run n lo hi c fuel := by
  induction fuel generalizing lo hi xs c with
  | zero => exact checkCongr H lo hi
  | succ j I =>
    simp only [run,BernsteinRecursiveGeneric2040.run]
    rw [checkCongr H lo hi]
    have L : ∀ i, i≤n → view (pack n (left n (view xs))) i=left n c i := by
      intro i J
      rw [viewPack n _ i J]
      exact left_congr H J
    have R : ∀ i, i≤n → view (pack n (right n (view xs))) i=right n c i := by
      intro i J
      rw [viewPack n _ i J]
      exact right_congr H i
    rw [I _ _ _ _ L,I _ _ _ _ R]

theorem packed (n fuel : Nat) (lo hi : Int) (c : Nat → Int) :
    run n lo hi (pack n c) fuel = BernsteinRecursiveGeneric2040.run n lo hi c fuel :=
  exact n fuel lo hi _ c (viewPack n c)

#print axioms exact
#print axioms packed
end CoefficientPole.BernsteinMaterialEquiv
