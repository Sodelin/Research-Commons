import MasonRawMultiplicityBasis1440
import MasonRosterRemoved1410
set_option autoImplicit false
namespace CoefficientPole.MasonIndependentRoster
open MasonRawMultiplicityBasis (Basis powers)
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Bezout)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product plus product_eval plus_eval eval_identifies scale_coeff)
open StockPowerInventory (Roster mergeDerivative)
open PolynomialPowerWronskian (power)
open ListDegree (diffList last_exact)
open StockSquarefree (Squarefree)
open PairArithmetic

abbrev Row := List Int

def radical : List Row → Row
  | [] => [1]
  | f::fs => product f (radical fs)

def common (n : Nat) : List Row → Row
  | [] => [1]
  | f::fs => product (power f n) (common (n+1) fs)

def deriv (n : Nat) : List Row → Row
  | [] => diffList [1]
  | f::fs => mergeDerivative f (radical fs) (deriv (n+1) fs) (Int.ofNat (n+1))

private def unit (p : Row) : Bezout [1] p := by
  refine ⟨1,by decide,[1],[],?_⟩
  apply eval_identifies
  intro x
  rw [plus_eval,product_eval,product_eval]
  change (1+x*0)*(1+x*0)+eval x p*0=1+x*0
  rw [Int.mul_zero,Int.add_zero,Int.mul_zero,Int.add_zero,Int.one_mul]

def tail_guard {f : Row} {rows : List Row} (c : Each (Bezout f ·) rows) :
    Bezout f (radical rows) :=
  match c with
  | .nil => RationalLinearBezout.swap (unit f)
  | .cons h t => RationalLinearBezout.swap
    (RationalLinearBezout.product_left (RationalLinearBezout.swap h)
      (RationalLinearBezout.swap (tail_guard t)))

/-- No order/degree assumptions beyond the supplied certificate: list
    position n indexes exponent n+1, including constant-unit placeholders. -/
def compile (n : Nat) (rows : List Row) (H : ∀ f,f∈rows → Squarefree f)
    (C : Pairwise rows) : Roster (powers (n+1) rows) (common n rows) (radical rows) (deriv n rows) :=
  match C with
  | .nil => .nil
  | .cons (x:=f) h t =>
    .cons f n (IntegerPseudoEuclid.constant_bezout f (diffList f) ((last_exact _ _).mp (H f (.head _))))
      (tail_guard h) (compile (n+1) _ (fun r e=>H r (.tail _ e)) t)
termination_by structural C

def packet {p : Row} (B : Basis p) :
    Roster (powers 1 B.rows) (common 0 B.rows) (radical B.rows) (deriv 0 B.rows) :=
  compile 0 B.rows B.squarefree B.pairwise

def align {p z : Row} {n len : Nat} (T : StockDerivativeStrip.Trace p n z len) (B : Basis p) :
    StockRosterTrace.Aligned T (packet B) :=
  StockRosterTrace.align T (packet B)
    ⟨B.l,B.r,B.liveL,B.liveR,fun k=>(scale_coeff _ _ _).symm.trans
      ((B.coeff k).trans (scale_coeff _ _ _))⟩

/-- Each raw emitted radical is proportional to the corresponding
    peeled squarefree product of any independent valid indexed basis. -/
def actual_radicals {p z : Row} {n len : Nat}
    (T : StockDerivativeStrip.Trace p n z len) (B : Basis p) :
    StockRosterRemoved.Outputs (StockDerivativeStrip.removedRows T)
      (StockRosterRemoved.peeledRadicals len (packet B)) :=
  StockRosterRemoved.all_removed (align T B)

#print axioms tail_guard
#print axioms compile
#print axioms align
#print axioms actual_radicals
end CoefficientPole.MasonIndependentRoster
