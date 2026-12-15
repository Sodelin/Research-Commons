import AutoCompactFTC2110
import AutomaticCapAudit2110
set_option autoImplicit false
namespace CoefficientPole.CompactGuardAlias
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinWindow (gap left right)
open WindowBernsteinAlias (widthStock represent sumPos)
open AdjacentSplice (Same)
open CompactEagerFTC (compact positive sameRead check)

theorem ordinaryAliased {p target : Row} {a b : Value} {k lo hi : Int} {fuel : Nat}
    (G : 0<gap a b) (K : 0<k) (rev : Bool)
    (B : widthStock (compact p) a b≤k*(if rev then -hi else lo))
    (H : check p a b lo hi fuel=true)
    (alias : ∀ x, Same (read p x) (read target x))
    (cs : List Value) : RawPointFTC.Ordinary target a b cs := by
  let z := compact p
  let f := CompiledBernsteinWindow.controls a b z
  let r := represent z a b (positive p) G f
  have A : ∀ x, Same (r x) (read target x) := fun x =>
    AdjacentSplice.same_trans (CompiledBernsteinWindow.alias (positive p) G x) (AdjacentSplice.same_trans (sameRead p x) (alias x))
  have O : WindowSlope.le a b := by unfold WindowSlope.le; unfold gap at G; omega
  apply RawMarginFTC.ordinaryAliased cs O K rev r A
  have H' : BernsteinRecursiveGeneric2040.run z.num.length lo hi f fuel=true := by
    rw [←EagerBernsteinFTC.exact]
    exact H
  intro x I
  let u := left a b x
  let v := right a b x
  have U : 0≤u := Int.mul_nonneg (Int.le_of_lt a.pos) (by
    have J := I.2
    change x.v*b.d≤b.v*x.d at J
    omega)
  have V : 0≤v := Int.mul_nonneg (Int.le_of_lt b.pos) (by
    have J := I.1
    change a.v*x.d≤x.v*a.d at J
    omega)
  have T := BernsteinRecursiveGeneric2040.sound z.num.length fuel H' u v U V
  have Z : 0≤(u+v)^z.num.length := Int.le_of_lt (Int.pow_pos (sumPos G x))
  cases rev with
  | false =>
    change widthStock z a b*(u+v)^z.num.length≤k*BernsteinGeneric2035.eval f u v z.num.length
    change widthStock z a b≤k*lo at B
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right B Z)
      (Int.mul_le_mul_of_nonneg_left T.1 (Int.le_of_lt K))
  | true =>
    change widthStock z a b*(u+v)^z.num.length≤k*(-BernsteinGeneric2035.eval f u v z.num.length)
    change widthStock z a b≤k*(-hi) at B
    have L : (-hi)*(u+v)^z.num.length≤-BernsteinGeneric2035.eval f u v z.num.length := by
      rw [Int.neg_mul]
      omega
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right B Z)
      (Int.mul_le_mul_of_nonneg_left L (Int.le_of_lt K))

open AutomaticCapAudit (a b miss miss2)

theorem fixture (cs : List Value) : RawPointFTC.Ordinary miss a b cs :=
  ordinaryAliased (k:=widthStock (compact miss2) a b) (by decide) (by decide)
    false (by decide) AutomaticCapAudit.scaledPass (fun x => (AutomaticCapAudit.sameMiss x).symm) cs

#print axioms ordinaryAliased
#print axioms fixture
end CoefficientPole.CompactGuardAlias
