import HybridExact2205
import RawEndpointFast2205
import RawConstantFast2205
set_option autoImplicit false
namespace CoefficientPole.TieredPolynomialDecision2205
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (le)
open HybridExact2205 (SafeFTC)
open PolynomialDecisionNamed2200 (NamedRoot)

inductive Result where
  | constantZero
  | constantGuard (k : Nat)
  | endpoint (h : RawEndpointFast2205.Hit)
  | hybrid (r : HybridExact2205.Result)

def Meaning (p : Row) (a b : Value) : Result → Prop
  | .constantZero => NamedRoot p a b
  | .constantGuard k => SafeFTC p a b (k:Int)
  | .endpoint _ => NamedRoot p a b
  | .hybrid r => HybridExact2205.Meaning p a b r

def run (p : Row) (a b : Value) (O : le a b) (d : Nat) : {r : Result // Meaning p a b r} :=
  match H : ListDegree.lastDegree p.num with
  | none =>
    let Z := RawConstantFast2205.zero p H a b O
    ⟨.constantZero,PolynomialDecisionNamed2200.exactZeroBridge p a b a O Z.1 Z.2⟩
  | some 0 =>
    let k := RawConstantFast2205.budget p
    let A := RawConstantFast2205.guarded p H a b O
    have K : 0<(k:Int) := Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
    ⟨.constantGuard k,K,A.1,A.2⟩
  | some (_+1) =>
    match RawEndpointFast2205.probe p a b O with
    | some ⟨r,H⟩ => ⟨.endpoint r,H⟩
    | none =>
      let z := HybridExact2205.run p a b O d
      ⟨.hybrid z.val,z.property⟩

def route : Result → Nat
  | .constantZero => 0
  | .constantGuard _ => 1
  | .endpoint _ => 2
  | .hybrid .pruned => 3
  | .hybrid (.raw _) => 4

open MovingWindow (atom)
def linear : Row := ⟨[1,1],1,by decide⟩
def constant : Row := ⟨[2,0,0],1,by decide⟩
theorem fixtures :
    route (run linear (atom 0) (atom 1) (by decide) 0).val=3 ∧
    route (run constant (atom 0) (atom 1) (by decide) 0).val=1 ∧
    route (run RawEndpointFast2205.crossRow (atom 0) (atom 1) (by decide) 0).val=2 := by decide

#print axioms run
#print axioms fixtures
end CoefficientPole.TieredPolynomialDecision2205
