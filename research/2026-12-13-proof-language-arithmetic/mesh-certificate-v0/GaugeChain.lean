import GaugeWindow
set_option autoImplicit false
namespace GaugeChain
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open CoordinateStocks ArbitraryTag
open AdjacentSplice (Same Sat)
open WindowSlope (le)

def Chain (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∃ x tag : Nat → Value, ∃ last : Nat, x 0=a ∧ x last=b ∧
    ∀ i, i<last → le (x i) (tag i) ∧ le (tag i) (x (i+1)) ∧
      ¬Sep (Int.ofNat n+1) (x i) (x (i+1)) ∧
      ∃ m, R (tag i) m ∧ ¬Sep (Int.ofNat m+1) (x i) (tag i) ∧
        ¬Sep (Int.ofNat m+1) (tag i) (x (i+1))

end GaugeChain
