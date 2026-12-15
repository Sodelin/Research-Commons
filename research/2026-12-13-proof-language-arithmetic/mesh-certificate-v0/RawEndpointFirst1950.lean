import ExecutableRawDecision1945
import ExecutableRootRefine1945
set_option autoImplicit false
namespace CoefficientPole.RawEndpointFirst
open ModulusZone (Value)
open WindowSlope (le)
open RationalProgram (eval)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open SignedOrderCore
open ExecutableRawDecision (Result Cert)
open MovingWindow (atom)

def form (p : Row) := QuotientPacket.expression (MasonGuardPacket.coefficients p)

theorem exactRead (p : Row) (x : Value) : AdjacentSplice.Same (eval (form p) x) (read p x) := by
  unfold form
  rw [QuotientPacket.expression_eval]
  exact MasonGuardPacket.readPacket p x

theorem crossRoot {p : Row} {a b : Value} (ab : le a b)
    (h : ExecutableLeafScan.crossing (form p) a b) :
    MasonGridRoot.BoundedRoot a b (read p) := by
  have safe : RationalProgram.Safe a b (form p) := QuotientPacket.safe _
  have raw : MasonGridRoot.BoundedRoot a b (eval (form p)) := by
    rcases h with ⟨l,r⟩ | ⟨l,r⟩
    · exact MasonGridRoot.increasing safe ab (weak l) (weak r)
    · exact MasonGridRoot.decreasing safe ab (weak l) (weak r)
  obtain ⟨F,C,W,Z⟩ := raw
  exact ⟨F,C,W,MasonGridRoot.recodeZero (exactRead p) Z⟩

def run (p : Row) (a b : Value) (ab : le a b) : {r : Result // Cert p a b r} :=
  if h : (read p a).v = 0 then ⟨.zero a,⟨refl _,ab⟩,h⟩
  else if h : (read p b).v = 0 then ⟨.zero b,⟨ab,refl _⟩,h⟩
  else if h : (eval (form p) a).v < 0 ∧ 0 < (eval (form p) b).v then
    ⟨.bracket a b,crossRoot ab (Or.inl h)⟩
  else if h : 0 < (eval (form p) a).v ∧ (eval (form p) b).v < 0 then
    ⟨.bracket a b,crossRoot ab (Or.inr h)⟩
  else ExecutableRawDecision.run p a b ab

theorem refineCross {p : Row} {a b : Value} (ab : le a b)
    (h : ExecutableLeafScan.crossing (form p) a b) (n : Nat) :
    let q := ExecutableRootRefine.refine (form p) (.cross a b) n
    le a q.1 ∧ le q.1 q.2 ∧ le q.2 b ∧
      (ExecutableRootRefine.oriented (form p) a q.1).v ≤ 0 ∧
      0 ≤ (ExecutableRootRefine.oriented (form p) a q.2).v :=
  ExecutableRootRefine.brackets ⟨⟨refl _,ab⟩,⟨ab,refl _⟩,ab,h⟩ n

def check (p : Row) : String :=
  match (run p (atom 0) (atom 1) (by decide)).val with
  | .guard _ _ => "guard"
  | .zero x => "zero at " ++ toString x.v ++ "/" ++ toString x.d
  | .bracket x y => "bracket [" ++ toString x.v ++ "/" ++ toString x.d ++ "," ++
    toString y.v ++ "/" ++ toString y.d ++ "]"

#eval check ⟨[-1,2],1,by decide⟩
#eval check ⟨[1,-2],3,by decide⟩
#eval check ⟨[-1,1],1,by decide⟩
#print axioms refineCross
#print axioms crossRoot
#print axioms run
end CoefficientPole.RawEndpointFirst
