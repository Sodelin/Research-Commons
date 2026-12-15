import RawPointGuard2015
set_option autoImplicit false
namespace CoefficientPole.RawPointFTC
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open AdjacentSplice (Same)
open WindowSlope (le)
open RationalProgram (Tree verify)

def Ordinary (p : Row) (a b : Value) (cs : List Value) : Prop :=
  let ds := MasonGuardPacket.coefficients p
  GaugeOrdinary.Conclusion (QuotientPacket.primitive cs ds) (QuotientPacket.slope cs ds) a b

private theorem ordered {a b : Value} (H : Same a b) : le a b := by
  change a.v*b.d ≤ b.v*a.d
  rw [show a.v*b.d=b.v*a.d from H]
  exact Int.le_refl _

inductive Outcome (p : Row) (a b : Value) (cs : List Value) where
  | zero (x : Value) (inside : PoleFixture.In a b x) (hit : (read p x).v=0)
  | checked (k : Int) (tree : Tree)
      (checked : verify a b tree (.recip k (RawEndpointFirst.form p))=true)
      (ftc : Ordinary p a b cs)

theorem noBracket (p : Row) (a b : Value) (H : Same a b) (u v : Value) :
    (RawPointGuard.run p a b H).val ≠ .bracket u v := by
  unfold RawPointGuard.run
  split <;> intro h <;> contradiction

def compile (p : Row) (a b : Value) (H : Same a b) (cs : List Value) :
    Outcome p a b cs := by
  let output := RawPointGuard.run p a b H
  have C := output.property
  cases E : output.val with
  | zero x =>
    rw [E] at C
    exact .zero x C.1 C.2
  | guard n tree =>
    rw [E] at C
    exact .checked n tree C (QuotientPacket.checked cs (MasonGuardPacket.coefficients p) (ordered H) C)
  | bracket u v =>
    exact False.elim (noBracket p a b H u v E)

def report (p : Row) : String :=
  let a := atom 2
  let b := RawPointGuard.aliasTwo
  match compile p a b (by rfl) [atom 1,atom 2] with
  | .zero x _ _ => "exact zero at " ++ toString (x.v,x.d)
  | .checked n tree _ _ =>
    if verify a b tree (.recip n (RawEndpointFirst.form p)) then "verified guard and ordinary FTC"
    else "invalid"

#eval report ⟨[4,-4,1],-7,by decide⟩
#eval report ⟨[5,-4,1],-7,by decide⟩
#print axioms noBracket
#print axioms compile
end CoefficientPole.RawPointFTC
