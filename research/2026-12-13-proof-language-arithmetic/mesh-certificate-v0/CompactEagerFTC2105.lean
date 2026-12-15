import EagerBernsteinFTC2100
import RawDyadicProbe2010
import RawExactDegree2100
set_option autoImplicit false
namespace CoefficientPole.CompactEagerFTC
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinWindow (gap left right)
open WindowBernsteinAlias (widthStock represent sumPos)
open AdjacentSplice (Same)
open MovingWindow (atom)

def compact (p : Row) : Row := RawExactDegree.row (NormalizeStock2020.normalize p)

theorem positive (p : Row) : 0<(compact p).den := NormalizeStock2020.positive p

theorem sameRead (p : Row) (x : Value) : Same (read (compact p) x) (read p x) :=
  AdjacentSplice.same_trans (RawExactDegree.sameRead _ x) (NormalizeStock2020.sameRead p x)

def check (p : Row) (a b : Value) (lo hi : Int) (fuel : Nat) : Bool :=
  EagerBernsteinFTC.check (compact p) a b lo hi fuel

theorem ordinary {p : Row} {a b : Value} {k lo hi : Int} {fuel : Nat}
    (G : 0<gap a b) (K : 0<k) (rev : Bool)
    (B : widthStock (compact p) a b≤k*(if rev then -hi else lo))
    (H : check p a b lo hi fuel=true) (cs : List Value) : RawPointFTC.Ordinary p a b cs := by
  let z := compact p
  let f := CompiledBernsteinWindow.controls a b z
  let r := represent z a b (positive p) G f
  have A : ∀ x, Same (r x) (read p x) := fun x =>
    AdjacentSplice.same_trans (CompiledBernsteinWindow.alias (positive p) G x) (sameRead p x)
  have O : WindowSlope.le a b := by unfold WindowSlope.le; unfold gap at G; omega
  apply RawMarginFTC.ordinaryAliased cs O K rev r A
  have H' : BernsteinRecursiveGeneric2040.run z.num.length lo hi f fuel=true := by
    rw [←EagerBernsteinFTC.exact]
    exact H
  intro x I
  let u := left a b x
  let v := right a b x
  have U : 0≤u := Int.mul_nonneg (Int.le_of_lt a.pos) (by
    have J := I.2
    change x.v*b.d≤b.v*x.d at J
    omega)
  have V : 0≤v := Int.mul_nonneg (Int.le_of_lt b.pos) (by
    have J := I.1
    change a.v*x.d≤x.v*a.d at J
    omega)
  have T := BernsteinRecursiveGeneric2040.sound z.num.length fuel H' u v U V
  have Z : 0≤(u+v)^z.num.length := Int.le_of_lt (Int.pow_pos (sumPos G x))
  cases rev with
  | false =>
    change widthStock z a b*(u+v)^z.num.length≤k*BernsteinGeneric2035.eval f u v z.num.length
    change widthStock z a b≤k*lo at B
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right B Z)
      (Int.mul_le_mul_of_nonneg_left T.1 (Int.le_of_lt K))
  | true =>
    change widthStock z a b*(u+v)^z.num.length≤k*(-BernsteinGeneric2035.eval f u v z.num.length)
    change widthStock z a b≤k*(-hi) at B
    have L : (-hi)*(u+v)^z.num.length≤-BernsteinGeneric2035.eval f u v z.num.length := by
      rw [Int.neg_mul]
      omega
    exact Int.le_trans (by simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right B Z)
      (Int.mul_le_mul_of_nonneg_left L (Int.le_of_lt K))

inductive Outcome (p : Row) (a b : Value) (cs : List Value) where
  | point (out : RawPointFTC.Outcome p a b cs)
  | certified (negative : Bool) (ftc : RawPointFTC.Ordinary p a b cs)
  | unclassified

def run (p : Row) (a b : Value) (ab : WindowSlope.le a b)
    (m h : Int) (M : 0<m) (fuel : Nat) (cs : List Value) : Outcome p a b cs := by
  by_cases G : 0<gap a b
  · let w := widthStock (compact p) a b
    let k := BernsteinCeil.least w m
    have K := BernsteinCeil.least_pos (WindowBernsteinAlias.positive (positive p) a b) M
    have L : w≤k*m := (BernsteinCeil.least_iff M).mp (Int.le_refl _)
    if C : check p a b m h fuel=true then
      exact .certified false (ordinary G K false L C cs)
    else if C : check p a b (-h) (-m) fuel=true then
      exact .certified true (ordinary G K true (by simpa only [Int.neg_neg] using L) C cs)
    else exact .unclassified
  · have A : Same a b := by
      unfold gap at G
      unfold WindowSlope.le at ab
      change a.v*b.d=b.v*a.d
      omega
    exact .point (RawPointFTC.compile p a b A cs)

inductive WithFallback (p : Row) (a b : Value) (cs : List Value) where
  | fast (out : Outcome p a b cs)
  | fallback (cert : {r : ExecutableRawDecision.Result // ExecutableRawDecision.Cert p a b r})

def runFallback (p : Row) (a b : Value) (ab : WindowSlope.le a b)
    (m h : Int) (M : 0<m) (fuel : Nat) (cs : List Value) : WithFallback p a b cs :=
  match run p a b ab m h M fuel cs with
  | .unclassified => .fallback (RawDyadicProbe.run p a b ab fuel)
  | z => .fast z

def tag {p : Row} {a b : Value} {cs : List Value} : Outcome p a b cs → String
  | .point (.zero _ _ _) => "point zero"
  | .point (.checked _ _ _ _) => "point guard + FTC"
  | .certified false _ => "positive guard + FTC"
  | .certified true _ => "negative guard + FTC"
  | .unclassified => "unclassified"

def fixture (d : Int) (D : d≠0) : Row := ⟨[65537,-524288,1048576,0,0,0],d,D⟩
#eval (tag (run (fixture 1048576 (by decide)) (atom 0) (atom 1) (by decide) 6 3538950 (by decide) 1 []),
  tag (run (fixture 1048576 (by decide)) (atom 0) (atom 1) (by decide) 6 3538950 (by decide) 2 []),
  tag (run (fixture (-1048576) (by decide)) (atom 0) (atom 1) (by decide) 6 3538950 (by decide) 2 []))
def fallbackExample : String :=
  match runFallback RawDyadicProbe.fixture (atom 0) (atom 1) (by decide) 1 100 (by decide) 2 [] with
  | .fast t => tag t
  | .fallback f => "fallback: " ++ RawDyadicProbe.kind f.val
#eval fallbackExample
#print axioms runFallback
#print axioms sameRead
#print axioms ordinary
#print axioms run
end CoefficientPole.CompactEagerFTC
