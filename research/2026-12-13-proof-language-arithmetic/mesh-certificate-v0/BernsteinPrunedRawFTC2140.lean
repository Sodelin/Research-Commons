import BernsteinUnscaledFTC2135
import BernsteinPrunedMinimum2140
import BernsteinExactPrunedGate2140
set_option autoImplicit false
namespace CoefficientPole.BernsteinPrunedRawFTC2140
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinDirectScale2120 (degree controls minControl)
open DirectSignedRunner2125 (Output orient)
open BernsteinWindow (gap)

def fastMin (p : Row) (a b : Value) (n : Nat) :=
  BernsteinPrunedMinimum2140.incumbentMin (degree p) n (controls p a b)

theorem sameMin (p : Row) (a b : Value) (n : Nat) :
    fastMin p a b n = minControl p a b n :=
  BernsteinPrunedMinimum2140.incumbentMin_exact _ _ _

def run (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (n : Nat) (cs : List Value) : Output p a b n cs := by
  by_cases G : 0<gap a b
  · if P : 0<fastMin p a b n then
      have Q : 0<minControl p a b n := sameMin p a b n ▸ P
      exact .certified ⟨false,Q,BernsteinUnscaledFTC2135.ordinaryFromLeaves p a b O G false n Q cs⟩
    else if N : 0<fastMin (orient p true) a b n then
      have Q : 0<minControl (orient p true) a b n := sameMin (orient p true) a b n ▸ N
      exact .certified ⟨true,Q,BernsteinUnscaledFTC2135.ordinaryFromLeaves p a b O G true n Q cs⟩
    else exact .unclassified
  · exact DirectSignedRunner2125.run p a b O n cs

theorem sameRunner (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (n : Nat) (cs : List Value) :
    run p a b O n cs = BernsteinUnscaledFTC2135.run p a b O n cs := by
  unfold run BernsteinUnscaledFTC2135.run
  by_cases G : 0<gap a b
  · rw [dif_pos G,dif_pos G]
    by_cases P : 0<minControl p a b n
    · rw [dif_pos P, dif_pos ((sameMin p a b n).symm ▸ P)]
    · rw [dif_neg P,dif_neg (fun H => P (sameMin p a b n ▸ H))]
      by_cases N : 0<minControl (RowSignReflection.reflected p) a b n
      · have T : 0<minControl (orient p true) a b n := N
        rw [dif_pos N, dif_pos ((sameMin (orient p true) a b n).symm ▸ T)]
      · have T : ¬0<minControl (orient p true) a b n := N
        rw [dif_neg N, dif_neg (fun H => T (sameMin (orient p true) a b n ▸ H))]
  · rw [dif_neg G,dif_neg G]

def accepts (p : Row) (a b : Value) (n : Nat) (negative : Bool) : Bool :=
  let r := orient p negative
  BernsteinExactPrunedGate2140.gate (degree r) 1 n (controls r a b)

theorem acceptsExact (p : Row) (a b : Value) (n : Nat) (negative : Bool) :
    accepts p a b n negative=true ↔ 0<minControl (orient p negative) a b n := by
  change BernsteinExactPrunedGate2140.gate _ 1 n _ = true ↔ _
  rw [BernsteinExactPrunedGate2140.exact]
  unfold minControl
  exact ⟨Int.lt_of_lt_of_le (by decide),Int.add_one_le_of_lt⟩

open AutomaticCapAudit (miss a b)
theorem fixture : (run miss a b (by decide) 2 []).hasGuard=true ∧
    accepts miss a b 2 true=false := by decide

#print axioms sameRunner
#print axioms acceptsExact
#print axioms fixture
end CoefficientPole.BernsteinPrunedRawFTC2140
