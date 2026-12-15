import BernsteinNamedZero2150
set_option autoImplicit false
namespace CoefficientPole.BernsteinConstantZero2200
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinLocalMargin2140 (namedImage rationalCenter namedCauchy)
open RelationalTail (Family Cauchy Sep Late)
open NamedGraph (constant Agree)
open MovingWindow (atom)
open AdjacentSplice (Same)

theorem agree_of_cofinal_alias {F : Family} (C : Cauchy F) (z : Value)
    (S : ∀ n, ∃ x, Late F n x ∧ Same x z) :
    Agree F (constant z) := by
  constructor
  · intro k K
    obtain ⟨n,T⟩ := C k K
    obtain ⟨w,W,A⟩ := S n
    refine ⟨n,?_⟩
    rintro x y X ⟨_,_,rfl⟩ E
    exact T x w X W (GaugeReplay.carrySep A.symm (show Same x x from rfl) E)
  · intro k K
    obtain ⟨n,T⟩ := C k K
    obtain ⟨w,W,A⟩ := S n
    refine ⟨n,?_⟩
    rintro x y ⟨_,_,rfl⟩ Y E
    exact T w y W Y (GaugeReplay.carrySep (show Same y y from rfl) A.symm E)

theorem rational_named_zero (p : Row) (a b t : Value) (I : PoleFixture.In a b t)
    (Z : (read p t).v = 0) : Agree (namedImage p a b (constant t)) (constant (atom 0)) := by
  have C := rationalCenter I
  apply agree_of_cofinal_alias (namedCauchy (p:=p) C)
  intro n
  have H := NamedContinuity.close_of_agree
    (show Agree (constant t) (constant t) from ⟨C.2.1,C.2.1⟩) (SignedOrderCore.positive n)
  refine ⟨read p t,⟨n,Nat.le_refl _,t,I,H,rfl⟩,?_⟩
  change (read p t).v * 1 = 0 * (read p t).d
  simp only [Z,Int.zero_mul]

theorem rational_no_pruned (p : Row) (a b t : Value) (AB : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (I : PoleFixture.In a b t) (Z : (read p t).v = 0)
    (cs : List Value) (n : Nat) :
    (BernsteinPrunedRawFTC2140.run p a b AB n cs).hasGuard=false :=
  BernsteinNamedZero2150.noPrunedGuard p a b AB W _ (rationalCenter I)
    (rational_named_zero p a b t I Z) cs n

#print axioms agree_of_cofinal_alias
#print axioms rational_named_zero
#print axioms rational_no_pruned
end CoefficientPole.BernsteinConstantZero2200
