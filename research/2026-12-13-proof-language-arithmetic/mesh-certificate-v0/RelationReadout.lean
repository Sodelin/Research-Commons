import RelationOnly
import StaticReadout
set_option autoImplicit false
namespace RelationReadout
open StaticReadout

-- This is the only place where the interpretation picks integer
-- comparison and rescales the endpoint values for mismatched stocks.
def aligned (a b : Band) : Prop :=
  RelationOnly.Cross (fun x y : Int => x ≤ y)
    (lo a * den b) (hi a * den b) (lo b * den a) (hi b * den a)

theorem same_test {a b : Band} : aligned a b ↔ StaticReadout.Cross a b :=
  Iff.rfl

private theorem unpack {j : Int} (h : Int.NonNeg j) : ∃ n : Nat, j=Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n,rfl⟩

private theorem integerCompose {x y z : Int} (p : x≤y) (q : y≤z) : x≤z := by
  obtain ⟨a,ha⟩ := unpack (show Int.NonNeg (y-x) from p)
  obtain ⟨b,hb⟩ := unpack (show Int.NonNeg (z-y) from q)
  have e : z-x=Int.ofNat (a+b) :=
    (PairArithmetic.close x y z).symm.trans
      ((congrArg (fun t : Int => t+(z-y)) ha).trans (congrArg (fun t : Int => Int.ofNat a+t) hb))
  exact Eq.mpr (congrArg Int.NonNeg e) (Int.NonNeg.mk (a+b))

theorem rationals_cross_from_shared {a b : Band}
    (inside : RelationOnly.Shared (fun x y : Int => x ≤ y)
      (lo a * den b) (hi a * den b) (lo b * den a) (hi b * den a)) :
    StaticReadout.Cross a b :=
  RelationOnly.crosses_of_shared (fun x y : Int => x ≤ y) integerCompose inside

#print axioms same_test
#print axioms rationals_cross_from_shared
end RelationReadout
