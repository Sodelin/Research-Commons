import MasonWeightedLayers1440
set_option autoImplicit false
namespace CoefficientPole.MasonActualLayers
open StockDerivativeStrip (Trace removedRows orderedProduct next jointStock terminal_stock stocks_live)
open ListDegree (coefficients)
open MasonRawNestedRadicals (Q adjacent)
open IntegerDegree (Degree)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open StockPolynomialPacking (Divides)
open MasonWeightedLayers (Chain weighted stock)
open MasonStripScale (Rel flip move)
open IntegerVanishing (product_nonzero)
open SignedOrderCore PairArithmetic

def moveDivisor {D E p : List Int} (r : Rel D E) (B : Divides D p) : Divides E p := by
  refine ⟨r.s*B.stock,product_nonzero r.ns B.live,scale r.t B.q,?_⟩
  apply eval_identifies
  intro x
  have H := FinitePolynomialPacking.eval_identical (scale r.s D) (scale r.t E)
    (fun k=>(scale_coeff _ _ _).trans ((r.eq k).trans (scale_coeff _ _ _).symm)) x
  have J := FinitePolynomialPacking.eval_identical _ _ B.exact x
  rw [scale_eval,scale_eval] at H
  rw [scale_eval,product_eval] at J
  rw [scale_eval,product_eval,scale_eval,slide,J,←slide,H,slide,switch r.t]

private def attach {p a b : List Int} {l : List (List Int)}
    (live : IntegerPseudoEuclid.Live p) (u : Rel a (Q p)) (v : Rel b (Q (next p)))
    (tail : Chain b l) : Chain a (b::l) :=
  .more (move (flip u) (moveDivisor (flip v) (adjacent p live))) tail

/-- A chain tied to exactly the quotient row stored in each trace hop.
The first alignment field is needed only for linking to the previous
state and certifies its nonzero stock normalization. -/
inductive Witness (p : List Int) : List (List Int) → Type where
  | empty : Witness p []
  | head {q : List Int} {qs : List (List Int)} (R : Rel q (Q p))
      (C : Chain q qs) : Witness p (q::qs)

private def prepend {p q : List Int} {rs : List (List Int)} (h : IntegerPseudoEuclid.Live p)
    (R : Rel q (Q p)) (W : Witness (next p) rs) : Witness p (q::rs) :=
  match W with
  | .empty => .head R .last
  | .head B rest => .head R (attach h R B rest)

def fromTrace {p z : List Int} {n h : Nat} (T : Trace p n z h) : Witness p (removedRows T) :=
  match T with
  | .stop _ => .empty
  | .hop (n:=n) D C _ V =>
    let A := MasonYunRawSquarefree.receipt_proportional (MasonStripDegreeBudget.current V)
      C.original (ActualStockGcd.derivativeCommon p).original
    prepend ⟨n+1,D.2⟩ A (fromTrace V)

structure Recombined (p : List Int) where
  left : Int
  right : Int
  leftLive : left≠0
  rightLive : right≠0
  powered : List Int
  exact : ∀ k,coefficients (scale left p) k=coefficients (scale right powered) k

private def compose {p : List Int} {rows : List (List Int)} (W : Witness p rows)
    {a b : Int} (al : a≠0) (bl : b≠0)
    (H : ∀ k,coefficients (scale a p) k=coefficients (scale b (orderedProduct rows)) k) :
    Recombined p := by
  cases W with
  | empty => exact ⟨a,b,al,bl,[1],H⟩
  | head R C =>
    refine ⟨stock 1 C*a,b,product_nonzero (MasonWeightedLayers.stock_live 1 C) al,bl,weighted 1 C,?_⟩
    apply eval_identifies
    intro x
    have P := FinitePolynomialPacking.eval_identical _ _ H x
    have Y := FinitePolynomialPacking.eval_identical _ _ (MasonWeightedLayers.coefficient_recombine C) x
    rw [scale_eval,scale_eval] at P
    rw [scale_eval] at Y
    rw [scale_eval,scale_eval,slide,P,switch (stock 1 C),Y]

/-- Composes the exact trace product and the exact weighted differences
    coefficientwise, without any supplied multiplicity roster. -/
def recombined {p z : List Int} {n h : Nat} (T : Trace p n z h) : Recombined p :=
  compose (fromTrace T) (stocks_live T) (terminal_stock T).1 (terminal_stock T).2

#print axioms moveDivisor
#print axioms fromTrace
#print axioms recombined
end CoefficientPole.MasonActualLayers
