import MasonRationalLinearBezout
set_option autoImplicit false
namespace CoefficientPole.StockCrossProducts
open StockPolynomialPacking (Bezout)
open RationalLinearBezout (swap product_left rationalPowers)
open RationalSynthetic (factorRow)
open PolynomialPowerWronskian (power)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product plus eval_identifies plus_eval product_eval)
open ListDegree (coefficients)

def fullProduct : List (List Int)→List Int
  | [] => [1]
  | p::ps => product p (fullProduct ps)

def Against : List (List Int)→List Int→Type
  | [], _ => PUnit
  | p::ps,q => Bezout p q × Against ps q

def Cross (rows : List (List Int)) : List (List Int)→Type
  | [] => PUnit
  | q::qs => Against rows q × Cross rows qs

private def unitAgainst (q : List Int) : Bezout [1] q where
  stock := 1
  live := by intro e; cases e
  u := [1]
  v := []
  exact := by
    apply eval_identifies
    intro x
    have e : eval x [1]=1 := by
      change 1+x*0=1
      rw [Int.mul_zero,Int.add_zero]
    rw [plus_eval,product_eval,product_eval,e]
    change (1:Int)*1+eval x q*0=1
    rw [Int.one_mul,Int.mul_zero,Int.add_zero]

def foldAgainst (rows : List (List Int)) (q : List Int) (certs : Against rows q) :
    Bezout (fullProduct rows) q :=
  match rows with
  | [] => unitAgainst q
  | _::ps => product_left certs.1 (foldAgainst ps q certs.2)

def foldCross (rows cols : List (List Int)) (certs : Cross rows cols) :
    Bezout (fullProduct rows) (fullProduct cols) :=
  match cols with
  | [] => swap (unitAgainst (fullProduct rows))
  | q::qs => swap (product_left (swap (foldAgainst rows q certs.1))
      (swap (foldCross rows qs certs.2)))

structure RationalEntry where
  den : Int
  num : Int
  count : Nat
  den_live : den≠0

def entryRow (z : RationalEntry) : List Int :=
  power (factorRow z.den z.num) z.count

def Separate (p q : RationalEntry) : Prop := p.num*q.den≠q.num*p.den

def rationalAgainst (rows : List RationalEntry) (q : RationalEntry)
    (sep : ∀ p,p∈rows → Separate p q) : Against (rows.map entryRow) (entryRow q) :=
  match rows with
  | [] => PUnit.unit
  | p::ps => ⟨rationalPowers p.den p.num q.den q.num (sep p (List.mem_cons_self ..)) p.count q.count,
      rationalAgainst ps q (fun z e=>sep z (List.mem_cons_of_mem _ e))⟩

def rationalCross (rows cols : List RationalEntry)
    (sep : ∀ p,p∈rows → ∀ q,q∈cols → Separate p q) :
    Cross (rows.map entryRow) (cols.map entryRow) :=
  match cols with
  | [] => PUnit.unit
  | q::qs => ⟨rationalAgainst rows q (fun p hp=>sep p hp q (List.mem_cons_self ..)),
    rationalCross rows qs (fun p hp z hz=>sep p hp z (List.mem_cons_of_mem _ hz))⟩

def rationalProducts (rows cols : List RationalEntry)
    (sep : ∀ p,p∈rows → ∀ q,q∈cols → Separate p q) :
    Bezout (fullProduct (rows.map entryRow)) (fullProduct (cols.map entryRow)) :=
  foldCross _ _ (rationalCross rows cols sep)

#print axioms foldAgainst
#print axioms foldCross
#print axioms rationalCross
#print axioms rationalProducts
end CoefficientPole.StockCrossProducts

