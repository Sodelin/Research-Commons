import ExecutableRawFTC2200
import PolynomialDecisionNamed2200
set_option autoImplicit false
namespace CoefficientPole.HybridExact2205
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinLocalMargin2140 (NamedAway)
open ExecutableRawDecision (Cert)
open PolynomialDecisionNamed2200 (NamedRoot)
open WindowSlope (le)
open PoleFixture (In)

inductive Result where
  | pruned
  | raw (r : ExecutableRawDecision.Result)

def SafeFTC (p : Row) (a b : Value) (k : Int) : Prop :=
  0<k ∧ NamedAway p a b k ∧ ∀ cs,
    RawPointFTC.Ordinary p a b cs ∧ ExecutableRawFTC2200.Completed p a b cs

def Meaning (p : Row) (a b : Value) : Result → Prop
  | .pruned => ∃ k, SafeFTC p a b k
  | .raw (.guard k tree) => Cert p a b (.guard k tree) ∧ SafeFTC p a b k
  | .raw (.zero x) => In a b x ∧ (read p x).v=0 ∧ NamedRoot p a b
  | .raw (.bracket _ _) => NamedRoot p a b

def precheck (p : Row) (a b : Value) (O : le a b) (d : Nat) : Bool :=
  if 0<BernsteinWindow.gap a b then (BernsteinPrunedRawFTC2140.run p a b O d []).hasGuard
  else false

theorem certPrefix (p : Row) (a b : Value) (O : le a b) (d : Nat) (H : precheck p a b O d=true) :
    ∃ k, SafeFTC p a b k := by
  unfold precheck at H
  split at H
  next W =>
    obtain ⟨k,K,A⟩ := (BernsteinNamedPruned2145.exact p a b O W []).mp ⟨d,H⟩
    exact ⟨k,K,A,fun cs => ⟨BernsteinNamedFTC2145.ordinary K A O cs,
      fun _ _ S => BernsteinNamedFTC2145.completed K A cs S⟩⟩
  next => cases H

theorem certRaw (p : Row) (a b : Value) (O : le a b)
    (r : ExecutableRawDecision.Result) (H : Cert p a b r) : Meaning p a b (.raw r) := by
  cases r with
  | guard k t => exact ⟨H,ExecutableRawFTC2200.guarded O H⟩
  | zero x => exact ⟨H.1,H.2,PolynomialDecisionNamed2200.exactZeroBridge p a b x O H.1 H.2⟩
  | bracket _ _ => exact PolynomialDecisionNamed2200.exactBoundedBridge p a b O H

def run (p : Row) (a b : Value) (O : le a b) (d : Nat) : {r : Result // Meaning p a b r} :=
  if H : precheck p a b O d=true then
    ⟨.pruned,certPrefix p a b O d H⟩
  else
    let out := ExecutableRawDecision.run p a b O
    ⟨.raw out.val,certRaw p a b O out.val out.property⟩

theorem hit (p : Row) (a b : Value) (O : le a b) (d : Nat) (H : precheck p a b O d=true) :
    (run p a b O d).val = .pruned := by simp only [run,dif_pos H]

theorem miss (p : Row) (a b : Value) (O : le a b) (d : Nat) (H : precheck p a b O d=false) :
    (run p a b O d).val = .raw (ExecutableRawDecision.run p a b O).val := by
  have N : ¬ precheck p a b O d=true := fun E => Bool.noConfusion (H.symm.trans E)
  simp only [run,dif_neg N]

theorem exclusive (p : Row) (a b : Value) (O : le a b) {k : Int} (H : SafeFTC p a b k) :
    ¬NamedRoot p a b :=
  (PolynomialDecisionNamed2200.exact p a b O).mpr ⟨k,H.1,H.2.1⟩

#print axioms run
#print axioms hit
#print axioms miss
#print axioms exclusive
end CoefficientPole.HybridExact2205
