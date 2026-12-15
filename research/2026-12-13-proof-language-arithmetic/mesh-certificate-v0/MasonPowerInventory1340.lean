import MasonSquarefreePower1335
import MasonStockSquarefree1330
set_option autoImplicit false
namespace CoefficientPole.StockPowerInventory
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList coefficients)
open StockPolynomialPacking (Bezout)
open RationalLinearBezout (swap product_left)
open StockSquarefree (transport absorb)
open PolynomialPowerWronskian (power dprod_eval)
open PairArithmetic SignedOrderCore

abbrev mergeDerivative (f r h : List Int) (s : Int) :=
  plus (product (scale s (diffList f)) r) (product f h)

/-- Constructive pairwise crossing: the old reduced derivative and the
    new factor derivative supply the two residues of the merged one. -/
def cofactorBezout {f r h : List Int} (s : Int) (nz : s≠0)
    (F : Bezout f (diffList f)) (R : Bezout r h) (cross : Bezout f r) :
    Bezout (product f r) (mergeDerivative f r h s) :=
  let S := StockSquarefreePower.scale_right s nz F
  let L := absorb h (swap (product_left (swap S) (swap cross)))
  let Q := absorb (scale s (diffList f)) (swap (product_left cross (swap R)))
  let E := transport (fun x=>by rw [plus_eval,plus_eval,product_eval,product_eval,product_eval,
    comm (eval x f*eval x h),timesComm (eval x r) (eval x (scale s (diffList f)))]) Q
  product_left L E

structure Evidence (p g r h : List Int) where
  original : ∀ x,eval x p=eval x g*eval x r
  derivative : ∀ x,eval x (diffList p)=eval x g*eval x h
  coprime : Bezout r h

private theorem shuffle4 (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem next_eval (x : Int) (f : List Int) (n : Nat) :
    eval x (power f (n+1))=eval x f*eval x (power f n) :=
  product_eval _ _ _

def consEvidence {p g r h : List Int} (f : List Int) (n : Nat)
    (F : Bezout f (diffList f)) (cross : Bezout f r) (T : Evidence p g r h) :
    Evidence (product (power f (n+1)) p) (product (power f n) g)
      (product f r) (mergeDerivative f r h (Int.ofNat (n+1))) :=
  ⟨by
    intro x
    rw [product_eval,next_eval,T.original x,product_eval,product_eval]
    rw [timesComm (eval x f) (eval x (power f n)),shuffle4],
  by
    intro x
    rw [dprod_eval,StockSquarefreePower.derivative_eval,T.original x,T.derivative x,next_eval,
      product_eval,plus_eval,product_eval,product_eval,scale_eval,distribute]
    rw [shuffle4, timesComm (eval x f) (eval x (power f n)),
      shuffle4 (eval x (power f n)) (eval x f) (eval x g) (eval x h)],
  cofactorBezout _ (fun nz=>Nat.noConfusion (Int.ofNat.inj nz)) F T.coprime cross⟩

private theorem scalar (x z : Int) : eval x [z]=z := by
  change z+x*0=z
  rw [Int.mul_zero,Int.add_zero]

def base : Evidence [1] [1] [1] (diffList [1]) :=
  ⟨by intro x; rw [scalar,Int.one_mul],
    by intro x; rw [scalar,Int.one_mul],
    ⟨1,by decide,[1],[],by
      apply eval_identifies
      intro x
      rw [plus_eval,product_eval,product_eval,scalar,Int.one_mul]
      change 1+eval x (diffList [1])*0=1
      rw [Int.mul_zero,Int.add_zero]⟩⟩

/-- The roster provides one head-vs-tail-radical crossing line at
    each join. Certificate construction is by structural recursion. -/
inductive Roster : List Int → List Int → List Int → List Int → Type where
  | nil : Roster [1] [1] [1] (diffList [1])
  | cons {p g r h : List Int} (f : List Int) (n : Nat)
      (F : Bezout f (diffList f)) (cross : Bezout f r) (T : Roster p g r h) :
      Roster (product (power f (n+1)) p) (product (power f n) g)
        (product f r) (mergeDerivative f r h (Int.ofNat (n+1)))

def certify : {p g r h : List Int} → Roster p g r h → Evidence p g r h
  | _,_,_,_,.nil => base
  | _,_,_,_,.cons f n F cross T => consEvidence f n F cross (certify T)

#print axioms cofactorBezout
#print axioms consEvidence
#print axioms certify
end CoefficientPole.StockPowerInventory

