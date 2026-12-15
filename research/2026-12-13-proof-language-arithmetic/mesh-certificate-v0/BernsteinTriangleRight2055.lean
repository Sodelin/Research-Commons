import BernsteinTriangle2055
set_option autoImplicit false
namespace CoefficientPole.BernsteinTriangleRight2055
open BernsteinTriangle2055 (leftVector leftLength leftSlot)
open BernsteinSplitGeneric2040 (left right reverse)

def rightVector (n : Nat) (l : List Int) : List Int :=
  (leftVector n l.reverse).reverse

theorem rightLength (n : Nat) (l : List Int) :
    (rightVector n l).length=n+1 := by simp [rightVector,leftLength]

theorem reverseSlot (n : Nat) (l : List Int) (i : Nat)
    (H : i≤n) (L : l.length=n+1) :
    BernsteinTriangle2055.get l.reverse i = reverse n (BernsteinTriangle2055.get l) i := by
  unfold BernsteinTriangle2055.get reverse
  rw [List.getElem?_reverse (by omega),L]
  rfl

theorem rightSlot (n : Nat) (l : List Int) (i : Nat)
    (H : i≤n) (L : l.length=n+1) :
    BernsteinTriangle2055.get (rightVector n l) i = right n (BernsteinTriangle2055.get l) i := by
  have Len := leftLength n l.reverse
  have Len' : l.reverse.length=n+1 := by simpa using L
  rw [rightVector,reverseSlot _ _ _ H Len,right]
  change BernsteinTriangle2055.get (leftVector n l.reverse) (n-i) =
    left n (reverse n (BernsteinTriangle2055.get l)) (n-i)
  rw [leftSlot n l.reverse (n-i) (by omega) Len']
  unfold left
  rw [BernsteinGeneric2035.congr 1 1 (n-i) (fun j h => reverseSlot n l j (by omega) L)]

#eval rightVector 2 BernsteinTriangle2055.test
example : rightVector 2 BernsteinTriangle2055.test = [262148,786436,2359300] := by decide

#print axioms rightSlot
end CoefficientPole.BernsteinTriangleRight2055
