import BernsteinCeil2025
import NormalizeStock2020
import RawPointFTC2020
import RawDyadicProbe2010
set_option autoImplicit false
namespace CoefficientPole.SignedQuadraticRunner
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open BernsteinRawQuadratic (row)
open BernsteinWindow (controls stock low high gap)
open AdjacentSplice (Same)
open RawPointFTC (Ordinary)

inductive Outcome (p : Row) (a b : Value) (cs : List Value) where
  | point (result : RawPointFTC.Outcome p a b cs)
  | positive (ftc : Ordinary p a b cs)
  | negative (ftc : Ordinary p a b cs)
  | unclassified

private theorem rebuild (p : Row) (c l q : Int) (H : p.num=[c,l,q]) (D : 0<p.den) :
    row c l q p.den D = p := by
  cases p
  simp only [row] at *
  cases H
  rfl

def runAt (m : Int) (M : 0<m) (p : Row) (a b : Value) (ab : le a b) (cs : List Value) (depth : Nat) :
    Outcome p a b cs := by
  if E : gap a b = 0 then
    have S : Same a b := by
      change a.v*b.d=b.v*a.d
      unfold gap at E
      omega
    exact .point (RawPointFTC.compile p a b S cs)
  else
    have A : 0 < gap a b := by
      unfold le at ab
      unfold gap at E ⊢
      omega
    let z := NormalizeStock2020.normalize p
    have Z : 0<z.den := NormalizeStock2020.positive p
    cases C : z.num with
    | nil => exact .unclassified
    | cons c u =>
      cases u with
      | nil => exact .unclassified
      | cons l v =>
        cases v with
        | nil => exact .unclassified
        | cons q w =>
          cases w with
          | cons _ _ => exact .unclassified
          | nil =>
            have P := rebuild z c l q C Z
            let s := stock a b
            let t := controls c l q s (low a b) (high a b)
            if H : BernsteinRecursive2010.run m t depth=true then
              have F := BernsteinCeil.auto depth A Z M (Or.inl H) cs
              rw [P,NormalizeStock2020.sameCoefficients p] at F
              exact .positive F
            else if H : BernsteinRecursive2010.run m (BernsteinSigned2015.neg t) depth=true then
              have F := BernsteinCeil.auto depth A Z M (Or.inr H) cs
              rw [P,NormalizeStock2020.sameCoefficients p] at F
              exact .negative F
            else exact .unclassified

def run (p : Row) (a b : Value) (ab : le a b) (cs : List Value) (depth : Nat) :
    Outcome p a b cs := runAt 1 (by decide) p a b ab cs depth

inductive WithFallback (p : Row) (a b : Value) (cs : List Value) where
  | fast (out : Outcome p a b cs)
  | fallback (result : {r : ExecutableRawDecision.Result // ExecutableRawDecision.Cert p a b r})

def runWithFallback (p : Row) (a b : Value) (ab : le a b) (cs : List Value) (depth : Nat) :
    WithFallback p a b cs :=
  match run p a b ab cs depth with
  | .unclassified => .fallback (RawDyadicProbe.run p a b ab depth)
  | t => .fast t

def tag {p : Row} {a b : Value} {cs : List Value} : Outcome p a b cs → String
  | .point (.zero _ _ _) => "point zero"
  | .point (.checked _ _ _ _) => "point guard + FTC"
  | .positive _ => "positive guard + FTC"
  | .negative _ => "negative guard + FTC"
  | .unclassified => "unclassified"

def positiveRow : Row := ⟨[-262145,1048576,-1048576],-1048576,by decide⟩
def negativeRow : Row := ⟨[262145,-1048576,1048576],-1048576,by decide⟩
def exampleOn (p : Row) (n : Nat) : String :=
  tag (run p (atom (-2)) (atom 3) (by decide) [atom 1,atom 2] n)
#eval exampleOn positiveRow 1
#eval exampleOn negativeRow 1
#eval exampleOn negativeRow 0
#eval tag (run ⟨[4,-4,1],-7,by decide⟩ (atom 2) RawPointGuard.aliasTwo (by decide) [atom 1] 0)
#eval tag (run ⟨[5,-4,1],-7,by decide⟩ (atom 2) RawPointGuard.aliasTwo (by decide) [atom 1] 0)
def fallbackDemo : String :=
  match runWithFallback RawDyadicProbe.fixture (atom 0) (atom 1) (by decide) [atom 1] 2 with
  | .fast out => tag out
  | .fallback r => "fallback: " ++ RawDyadicProbe.kind r.val
#eval fallbackDemo
#print axioms rebuild
#print axioms runAt
#print axioms run
#print axioms runWithFallback
end CoefficientPole.SignedQuadraticRunner
