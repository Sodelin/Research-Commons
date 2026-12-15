import MasonNegativeInventory1800
import MasonIntegralGcdTotal1645
set_option autoImplicit false
namespace CoefficientPole.MasonMinimumReportedFactor
open MasonNegativeInventory (entries roster rank pick pick_mem pick_le)
open MasonSparseRejectWitness (Shared produce)
open MasonIntegralBoundary (Integral)
open MasonIntegralGcdTotal (trans)
open StockPolynomialPacking (Divides lift)
open StockSparseBasis (Entry taggedProduct)
open PolynomialPowerWronskian (power)
open ListDegree (coefficients lastDegree last_exact)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (product product_eval scale_coeff eval_identifies)
open IntegerSynthetic (eval)
open IntegerDegree (Degree)
open PairArithmetic

private def left (p q : List Int) : Integral p (product p q) :=
  ⟨q,fun _=>rfl⟩

private def right (p q : List Int) : Integral q (product p q) :=
  ⟨p,by
    apply eval_identifies
    intro x
    rw [product_eval,product_eval,timesComm]⟩

private def inPower (e : Entry) (h : 0<e.1) : Integral e.2 (power e.2 e.1) :=
  match e with
  | (0,_) => False.elim (Nat.not_lt_zero 0 h)
  | (n+1,p) => left p (power p n)

def inTagged : (es : List Entry) → (∀ u,u∈es → 0<u.1) →
    (e : Entry) → e∈es → Integral e.2 (taggedProduct es)
  | [],_,_,h => False.elim (List.not_mem_nil h)
  | u::us,P,e,h =>
    if z : e=u then
      z.symm ▸ trans (inPower u (P u (.head _))) (left (power u.2 u.1) (taggedProduct us))
    else
      trans (inTagged us (fun f h=>P f (.tail _ h)) e
        ((List.mem_cons.mp h).resolve_left z)) (right (power u.2 u.1) (taggedProduct us))

def unstockOne {p q : List Int} (D : Divides p q) (H : D.stock=1) : Integral p q :=
  ⟨D.q,fun k=>by have E := D.exact k; rw [scale_coeff,H,Int.one_mul] at E; exact E⟩

private def inOutput {p : List Int} (O : MasonCompactReport.Output p) (e : Entry) (h : e∈O.entries) :
    Integral e.2 p :=
  let D := MasonContentDivisibilities.scaleBelow O.identity (lift (inTagged O.entries O.positiveExponents e h)) rfl
  unstockOne D rfl

structure Selected {p q : List Int} (F : Shared p q) where
  block : Entry
  member : block∈entries F
  index : Nat
  degree_exact : Degree (coefficients block.2) (index+1)
  minimum : ∀ other,other∈entries F → index+1≤rank other
  inside : Integral block.2 F.row
  left : Divides block.2 p
  right : Divides block.2 q

def selected {p q : List Int} (F : Shared p q) : Selected F := by
  let O := (roster F).1
  cases E : entries F with
  | nil => exact False.elim (MasonNegativeInventory.hasFactor F E)
  | cons h hs =>
    let e := pick h hs
    have M : e∈O.entries := by
      change e∈entries F
      rw [E]
      exact pick_mem h hs
    cases N : lastDegree e.2 with
    | none =>
      exact False.elim (by
        obtain ⟨i,Z⟩ := O.positiveRows e M
        exact Option.noConfusion (N.symm.trans Z))
    | some i =>
      cases i with
      | zero =>
        exact False.elim (by
          obtain ⟨j,Z⟩ := O.positiveRows e M
          exact Nat.noConfusion (Option.some.inj (N.symm.trans Z)))
      | succ i =>
        let D := inOutput O e M
        refine ⟨e,(show e∈entries F from M),i,(last_exact _ _).mp N,?_,D,StockEuclideanTransfer.trans (lift D) F.left,
          StockEuclideanTransfer.trans (lift D) F.right⟩
        intro other H
        have B := pick_le h hs other (E ▸ H)
        change rank e≤rank other at B
        unfold rank at B
        rw [N] at B
        exact B

def actualIntegrals {p q : List Int} (P : Live p) (Q : Live q)
    (H : MasonSparseUnitGuard.test p q=false) :
    let S := selected (produce P Q H)
    Integral S.block.2 p × Integral S.block.2 q :=
  let A := MasonCompactDomain.verified P
  let B := MasonCompactDomain.verified Q
  let G := MasonContentDivisibilities.product_content A.2 B.2
  let S := selected (produce P Q H)
  ⟨trans S.inside (unstockOne G.meetLeft G.stockOne.1),
    trans S.inside (unstockOne G.meetRight G.stockOne.2.1)⟩

#print axioms inTagged
#print axioms selected
#print axioms actualIntegrals
end CoefficientPole.MasonMinimumReportedFactor
