import ExecutableLeafScan1940
import MasonEvenGridFixture1935
set_option autoImplicit false
namespace ExecutableRootRefine
open ModulusZone (Value)
open RationalProgram (Form eval)
open OrientedCut (neg)
open WindowSlope (le)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open CoefficientPole.MasonEvenGridFixture (B grid)

def oriented (f : Form) (x : Value) (t : Value) : Value :=
  if (eval f x).v<0 then eval f t else neg (eval f t)

def refine (f : Form) (h : ExecutableLeafScan.Hit) (n : Nat) : Value × Value :=
  match h with
  | .zero x => (x,x)
  | .cross x y => SignedBisection.walk (oriented f x) x y n

theorem direction {f : Form} {x y : Value} (H : ExecutableLeafScan.crossing f x y) :
    (oriented f x x).v≤0 ∧ 0≤(oriented f x y).v := by
  unfold oriented
  split
  next A =>
    exact ⟨weak A,by
      rcases H with ⟨_,b⟩|⟨c,_⟩
      · exact weak b
      exact False.elim (Int.not_lt.mpr (weak A) c)⟩
  next A =>
    rcases H with ⟨l,_⟩|⟨l,r⟩
    · exact False.elim (A l)
    refine ⟨?_,?_⟩
    · simpa only [Int.neg_zero] using negOrder (weak l)
    · simpa only [Int.neg_zero] using negOrder (weak r)

theorem brackets {f : Form} {a b x y : Value}
    (H : ExecutableLeafScan.Cert f a b (.cross x y)) (n : Nat) :
    let p := refine f (.cross x y) n
    le a p.1 ∧ le p.1 p.2 ∧ le p.2 b ∧
      (oriented f x p.1).v≤0 ∧ 0≤(oriented f x p.2).v := by
  dsimp only [refine]
  have ⟨A,B⟩ := direction H.2.2.2
  have ⟨L,R⟩ := SignedBisection.nest (oriented f x) H.2.2.1 (i:=0) (Nat.zero_le n)
  have K := SignedBisection.signs (oriented f x) A B n
  exact ⟨Spike.Stack.transV H.1.1 L,SignedBisection.order _ H.2.2.1 n,
    Spike.Stack.transV R H.2.1.2,K.1,K.2⟩

def demo (depth : Nat) : Option ((Int × Int) × (Int × Int)) :=
  let f := CoefficientPole.MasonGridRoot.supportForm B
  (ExecutableLeafScan.find f grid).map fun hit =>
    let q := refine f hit depth
    ((q.1.v,q.1.d),(q.2.v,q.2.d))

#eval demo 4
#print axioms direction
#print axioms brackets
end ExecutableRootRefine
