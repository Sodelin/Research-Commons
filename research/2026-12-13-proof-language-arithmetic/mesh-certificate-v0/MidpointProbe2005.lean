import RawEndpointFirst1950
import NormalizedGrid1950
import SignedMidpointFixture2000
import QuarterSplitBoundary2005
set_option autoImplicit false

namespace CoefficientPole.MidpointProbe
open ModulusZone (Value)
open WindowSlope (le)
open RationalProgram (eval)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonRawMultiplicityBasis (Basis)
open MasonGridRoot (BoundedRoot supportForm)
open SquarefreeGuardTransfer
open ExecutableRawDecision (Result Cert)
open SignedOrderCore PairArithmetic
open RelationalTail (mid)
open MovingWindow (atom)
open Spike.Stack (transV)

private theorem halves {x y : Value} (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

theorem crossing {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    (H : ExecutableLeafScan.crossing (supportForm B) a b) : BoundedRoot a b (read p) := by
  have S := MasonGridRoot.supportSafe B a b
  have R : BoundedRoot a b (eval (supportForm B)) := by
    rcases H with ⟨l,r⟩|⟨l,r⟩
    · exact MasonGridRoot.increasing S ab (weak l) (weak r)
    · exact MasonGridRoot.decreasing S ab (weak l) (weak r)
  obtain ⟨F,C,W,Z⟩ := R
  exact ⟨F,C,W,(MasonRepresentedZero.sameCut B ⟨0,W⟩).mp
    (MasonGridRoot.recodeZero (MasonGridRoot.supportRecode B) Z)⟩

theorem widen {g : Value → Value} {a b x y : Value} (L : le a x) (R : le y b)
    (H : BoundedRoot x y g) : BoundedRoot a b g := by
  obtain ⟨F,C,W,Z⟩ := H
  exact ⟨F,C,fun t T => ⟨transV L (W t T).1,transV (W t T).2 R⟩,Z⟩

inductive Found (p : Row) (a b : Value) where
  | zero (t : Value) (inRange : PoleFixture.In a b t) (exactZero : (read p t).v=0)
  | bracket (x y : Value) (left : le a x) (right : le y b) (root : BoundedRoot x y (read p))

def single {p : Row} (B : Basis p.num) (a b : Value) (ab : le a b)
    : Option (Found p a b) :=
  if A : (read p a).v=0 then some (.zero a ⟨refl _,ab⟩ A)
  else if R : (read p b).v=0 then some (.zero b ⟨ab,refl _⟩ R)
  else if H : ExecutableLeafScan.crossing (supportForm B) a b then
    some (.bracket a b (refl _) (refl _) (crossing B ab H))
  else none

def embed {p : Row} {a b x y : Value} (L : le a x) (R : le y b) :
    Found p x y → Found p a b
  | .zero t I Z => .zero t ⟨transV L I.1,transV I.2 R⟩ Z
  | .bracket l r A B H => .bracket l r (transV L A) (transV B R) H

def search {p : Row} (B : Basis p.num) :
    (depth : Nat) → (a b : Value) → le a b → Option (Found p a b)
  | 0,a,b,ab => single B a b ab
  | n+1,a,b,ab =>
    match single B a b ab with
    | some h => some h
    | none =>
      let c := NormalizedGrid.norm (mid a b)
      let E := NormalizedGrid.same (mid a b)
      let L := GaugeReplay.carryLe rfl E (halves ab).1
      let R := GaugeReplay.carryLe E rfl (halves ab).2
      ((search B n a c L).map (embed (refl _) R)).orElse
        (fun _ => (search B n c b R).map (embed L (refl _)))

def result {p : Row} {a b : Value} : Found p a b → {r : Result // Cert p a b r}
  | .zero t I Z => ⟨.zero t,I,Z⟩
  | .bracket x y L R H => ⟨.bracket x y,widen L R H⟩

def run (depth : Nat) (p : Row) (a b : Value) (ab : le a b) : {r : Result // Cert p a b r} :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ E => ⟨.zero a,⟨refl _,ab⟩,MasonBasisCoverage.allZeroReads p E a⟩
  | .nonzero _ _ B _ =>
    match search B depth a b ab with
    | some h => result h
    | none => ExecutableRawDecision.live B a b ab

def demo (n : Nat) : String :=
  match (run n SignedMidpointFixture.q (atom 0) (atom 2) (by decide)).val with
  | .zero _ => "zero"
  | .guard _ _ => "guard"
  | .bracket a b => "bracket " ++ toString (a.v,a.d) ++ " " ++ toString (b.v,b.d)

def quarterTest (n : Nat) : Bool :=
  (search QuarterSplitBoundary.basis n (atom 0) (atom 2) (by decide)).isSome

#eval demo 1
#eval quarterTest 1
#eval quarterTest 2
#print axioms crossing
#print axioms search
#print axioms run
end CoefficientPole.MidpointProbe
