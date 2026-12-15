import SignedQuadraticRunner2025
import CubicAutoBudget2035
set_option autoImplicit false
namespace CoefficientPole.SignedPolyRunner
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open BernsteinWindow (stock low high gap)
open BernsteinCubicWindow2030 (controls)
open BernsteinRawCubic (row)
open SignedQuadraticRunner (Outcome WithFallback)

private theorem rebuild (p : Row) (c l q r : Int) (H : p.num=[c,l,q,r]) (D : 0<p.den) :
    row c l q r p.den D = p := by
  cases p
  simp only [row] at *
  cases H
  rfl

def cubic (m : Int) (M : 0<m) (p : Row) (a b : Value) (A : 0<gap a b)
    (cs : List Value) (depth : Nat) : Outcome p a b cs := by
  let z := NormalizeStock2020.normalize p
  have Z : 0<z.den := NormalizeStock2020.positive p
  match H : z.num with
  | [c,l,q,r] =>
    have P := rebuild z c l q r H Z
    let t := controls c l q r (stock a b) (low a b) (high a b)
    if C : BernsteinCubic2025.run m t depth=true then
      have F := CubicAutoBudget.auto depth A Z M (Or.inl C) cs
      rw [P,NormalizeStock2020.sameCoefficients p] at F
      exact .positive F
    else if C : BernsteinCubic2025.run m (BernsteinCubicSigned.neg t) depth=true then
      have F := CubicAutoBudget.auto depth A Z M (Or.inr C) cs
      rw [P,NormalizeStock2020.sameCoefficients p] at F
      exact .negative F
    else exact .unclassified
  | _ => exact .unclassified

def runAt (m : Int) (M : 0<m) (p : Row) (a b : Value) (ab : le a b)
    (cs : List Value) (depth : Nat) : Outcome p a b cs :=
  match SignedQuadraticRunner.runAt m M p a b ab cs depth with
  | .unclassified =>
    if A : 0<gap a b then cubic m M p a b A cs depth else .unclassified
  | x => x

def run (p : Row) (a b : Value) (ab : le a b) (cs : List Value) (depth : Nat) :
    Outcome p a b cs := runAt 1 (by decide) p a b ab cs depth

def runFallbackAt (m : Int) (M : 0<m) (p : Row) (a b : Value) (ab : le a b) (cs : List Value)
    (depth : Nat) : WithFallback p a b cs :=
  match runAt m M p a b ab cs depth with
  | .unclassified => .fallback (RawDyadicProbe.run p a b ab depth)
  | t => .fast t

def fixturePlus : Row := ⟨[-65537,458751,-524288,-1048576],-1048576,by decide⟩
def fixtureMinus : Row := ⟨[65537,-458751,524288,1048576],-1048576,by decide⟩

def tag (p : Row) (n : Nat) :=
  SignedQuadraticRunner.tag (runAt 768 (by decide) p RawCubicWindowFTC.start (atom 1)
    (by decide) [atom 1,atom 2] n)
#eval (tag fixturePlus 8, tag fixturePlus 9, tag fixtureMinus 9)
#eval SignedQuadraticRunner.tag (run SignedQuadraticRunner.positiveRow (atom (-2)) (atom 3) (by decide) [] 1)
#eval SignedQuadraticRunner.tag (run fixturePlus (atom 2) RawPointGuard.aliasTwo (by decide) [] 0)
def fallbackDemo : String :=
  match runFallbackAt 1 (by decide) RawDyadicProbe.fixture (atom 0) (atom 1) (by decide) [] 2 with
  | .fast o => SignedQuadraticRunner.tag o
  | .fallback f => "fallback: " ++ RawDyadicProbe.kind f.val
#eval fallbackDemo
#print axioms cubic
#print axioms runAt
#print axioms runFallbackAt
end CoefficientPole.SignedPolyRunner
