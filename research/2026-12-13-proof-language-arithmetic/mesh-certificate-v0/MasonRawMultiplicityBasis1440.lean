import MasonActualLayers1440
import MasonNestedPairwise1440
import MasonRawNestedDifference1440
set_option autoImplicit false
namespace CoefficientPole.MasonRawMultiplicityBasis
open MasonWeightedLayers (Chain stock weighted)
open MasonActualLayers (Witness fromTrace)
open StockDerivativeStrip (Trace removedRows run orderedProduct jointStock terminal_stock stocks_live)
open StockSquarefree (Squarefree)
open StockPolynomialPacking (Divides)
open ListDegree (coefficients)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open IntegerVanishing (product_nonzero)
open SignedOrderCore PairArithmetic

def factors {q : List Int} {qs : List (List Int)} : Chain q qs → List (List Int)
  | .last => [q]
  | .more B T => B.q :: factors T

def powers (n : Nat) : List (List Int) → List Int
  | [] => [1]
  | b::bs => product (power b n) (powers (n+1) bs)

private theorem one (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

theorem same_powered {q : List Int} {qs : List (List Int)} (C : Chain q qs) (k : Nat) (x : Int) :
    eval x (weighted k C)=eval x (powers k (factors C)) := by
  induction C generalizing k with
  | @last q =>
    change eval x (power q k)=eval x (product (power q k) [1])
    rw [product_eval,one,timesComm _ 1,Int.one_mul]
  | more D T ih =>
    change eval x (product (power D.q k) (weighted (k+1) T))=
      eval x (product (power D.q k) (powers (k+1) (factors T)))
    rw [product_eval,product_eval,ih]

def asCuts {q : List Int} {qs : List (List Int)} (C : Chain q qs)
    (sq : ∀ p,p∈q::qs → Squarefree p) :
    MasonNestedPairwise.Chain q (factors C) :=
  match C with
  | .last => .keep q
  | .more B T => .cut B (sq _ (.head _)) (asCuts T (fun p h=>sq p (.tail _ h)))

theorem factors_squarefree {q : List Int} {qs : List (List Int)} (C : Chain q qs)
    (sq : ∀ p,p∈q::qs → Squarefree p) :
    ∀ p,p∈factors C → Squarefree p := by
  induction C with
  | last =>
    intro p E
    exact sq p E
  | more B T ih =>
    intro p E
    cases E with
    | head => exact StockNestedDifference.factorWitness (MasonSquarefreeSplit.swapped B) (sq _ (.head _)) |> StockSquarefree.clean_guard
    | tail _ e => exact ih (fun p h=>sq p (.tail _ h)) p e

structure Basis (p : List Int) where
  rows : List (List Int)
  squarefree : ∀ q, q∈rows → Squarefree q
  pairwise : MasonNestedPairwise.Pairwise rows
  l : Int
  r : Int
  liveL : l≠0
  liveR : r≠0
  coeff : ∀ k,coefficients (scale l p) k=coefficients (scale r (powers 1 rows)) k

private def build {p : List Int} {rows : List (List Int)} (W : Witness p rows)
    {a b : Int} (al : a≠0) (bl : b≠0)
    (S : ∀ q,q∈rows → Squarefree q)
    (H : ∀ k,coefficients (scale a p) k=coefficients (scale b (orderedProduct rows)) k) :
    Basis p := by
  cases W with
  | empty =>
    exact ⟨[],S,.nil,a,b,al,bl,H⟩
  | head R C =>
    refine ⟨factors C,factors_squarefree C S,MasonNestedPairwise.allPairs (asCuts C S),
      stock 1 C*a,b,product_nonzero (MasonWeightedLayers.stock_live 1 C) al,bl,?_⟩
    apply eval_identifies
    intro x
    have P := FinitePolynomialPacking.eval_identical _ _ H x
    have Y := FinitePolynomialPacking.eval_identical _ _ (MasonWeightedLayers.coefficient_recombine C) x
    rw [scale_eval,scale_eval] at P
    rw [scale_eval] at Y
    rw [scale_eval,scale_eval,slide,P,switch (stock 1 C),Y,same_powered C 1 x]

def basis {p z : List Int} {n h : Nat} (T : Trace p n z h) : Basis p :=
  build (fromTrace T) (stocks_live T) (terminal_stock T).1
    (MasonYunRawSquarefree.every_emitted T) (terminal_stock T).2

def compute (p : List Int) : Option (Basis p) :=
  (run p).map (fun z=>basis z.2.trace)

#print axioms same_powered
#print axioms asCuts
#print axioms factors_squarefree
#print axioms basis
#print axioms compute
end CoefficientPole.MasonRawMultiplicityBasis

namespace CoefficientPole.MasonRawMultiplicityBasis
open MasonActualLayers (Witness fromTrace)
open StockDerivativeStrip (Trace orderedProduct)
open StockSquarefree (Squarefree)
open ListDegree (coefficients)
open IntegerRowArithmetic (scale)

/-- The structural row projection lets downstream proofs compare computed
basis rows without unfolding the private arithmetic packaging. -/
def factorRows {p : List Int} {rs : List (List Int)} (W : Witness p rs) : List (List Int) :=
  match W with
  | .empty => []
  | .head _ C => factors C

private theorem build_rows {p : List Int} {rows : List (List Int)} (W : Witness p rows)
    {a b : Int} (al : a≠0) (bl : b≠0) (S : ∀ q,q∈rows → Squarefree q)
    (H : ∀ k,coefficients (scale a p) k=coefficients (scale b (orderedProduct rows)) k) :
    (build W al bl S H).rows = factorRows W := by
  cases W <;> rfl

theorem basis_rows {p z : List Int} {n h : Nat} (T : Trace p n z h) :
    (basis T).rows=factorRows (fromTrace T) :=
  build_rows _ _ _ _ _

#print axioms basis_rows
end CoefficientPole.MasonRawMultiplicityBasis
