import BernsteinDirectScale2120
import BernsteinReflection2125
import BernsteinSignExclusion2125
import BernsteinNegativeScale2125
set_option autoImplicit false
namespace CoefficientPole.DirectSignedRunner2125
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinWindow (gap)
open WindowSlope (le)
open BernsteinDirectScale2120 (degree minControl scaleFor)
open RowSignReflection (reflected)

def orient (p : Row) (negative : Bool) : Row := if negative then reflected p else p

structure Receipt (p : Row) (a b : Value) (n : Nat) (cs : List Value) where
  negative : Bool
  post : 0 < minControl (orient p negative) a b n
  ftc : RawPointFTC.Ordinary p a b cs

def Receipt.gain {p : Row} {a b : Value} {n : Nat} {cs : List Value}
    (r : Receipt p a b n cs) : Int := scaleFor (orient p r.negative) a b n

inductive Output (p : Row) (a b : Value) (n : Nat) (cs : List Value) where
  | point (out : RawPointFTC.Outcome p a b cs)
  | certified (receipt : Receipt p a b n cs)
  | unclassified

def Output.hasGuard {p : Row} {a b : Value} {n : Nat} {cs : List Value} :
    Output p a b n cs → Bool
  | .certified _ => true
  | _ => false

abbrev NegativeTheorem :=
  ∀ (p : Row) (a b : Value) (n : Nat), 0<gap a b →
    0<minControl (reflected p) a b n → ∀ cs, RawPointFTC.Ordinary p a b cs

def runWith (negative : NegativeTheorem) (p : Row) (a b : Value) (O : le a b)
    (n : Nat) (cs : List Value) : Output p a b n cs := by
  by_cases G : 0 < gap a b
  · if P : 0<minControl p a b n then
      exact .certified ⟨false,P,BernsteinDirectScale2120.ordinary p a b n G P cs⟩
    else if N : 0<minControl (reflected p) a b n then
      exact .certified ⟨true,N,negative p a b n G N cs⟩
    else exact .unclassified
  · apply Output.point
    have E : AdjacentSplice.Same a b := by
      unfold gap at G
      change a.v*b.d ≤ b.v*a.d at O
      change a.v*b.d = b.v*a.d
      omega
    exact RawPointFTC.compile p a b E cs

theorem guardedWith (negative : NegativeTheorem) (p : Row) (a b : Value) (O : le a b)
    (n : Nat) (cs : List Value) (G : 0<gap a b) :
    (runWith negative p a b O n cs).hasGuard=true ↔
      0<minControl p a b n ∨ 0<minControl (reflected p) a b n := by
  unfold runWith
  rw [dif_pos G]
  by_cases P : 0<minControl p a b n
  · simp [P,Output.hasGuard]
  · by_cases N : 0<minControl (reflected p) a b n <;> simp [P,N,Output.hasGuard]

theorem exclusive (p : Row) (a b : Value) (n : Nat) :
    ¬ (0<minControl p a b n ∧ 0<minControl (reflected p) a b n) := by
  unfold minControl degree BernsteinDirectScale2120.controls
  rw [BernsteinReflection2125.rowDegree,funext (BernsteinReflection2125.rowControls p a b)]
  exact BernsteinSignExclusion2125.mutuallyExclusive _ _ _

def run (p : Row) (a b : Value) (O : le a b) (n : Nat) (cs : List Value) :
    Output p a b n cs := runWith BernsteinNegativeScale2125.forRunner p a b O n cs

theorem exactSuccess (p : Row) (a b : Value) (O : le a b)
    (n : Nat) (cs : List Value) (G : 0<gap a b) :
    (run p a b O n cs).hasGuard=true ↔
      0<minControl p a b n ∨ 0<minControl (reflected p) a b n :=
  guardedWith _ p a b O n cs G

def summary {p : Row} {a b : Value} {n : Nat} {cs : List Value} :
    Output p a b n cs → Option (Bool × Int)
  | .certified r => some (r.negative,r.gain)
  | _ => none

open AutomaticCapAudit (miss a b)
theorem fixtures :
    summary (run miss a b (by decide) 1 []) = none ∧
    summary (run miss a b (by decide) 2 []) = some (false,3) ∧
    summary (run (reflected miss) a b (by decide) 2 []) = some (true,3) := by decide

#print axioms fixtures
#print axioms exactSuccess
#print axioms run
#print axioms exclusive
#print axioms guardedWith
end CoefficientPole.DirectSignedRunner2125
