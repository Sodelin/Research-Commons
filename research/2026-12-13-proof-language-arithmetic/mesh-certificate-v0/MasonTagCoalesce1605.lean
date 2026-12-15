import MasonSharedProduct1600
import MasonDisjointCanonical1555
set_option autoImplicit false
namespace CoefficientPole.MasonTagCoalesce
open StockSparseBasis (Entry taggedProduct)
open IntegerRowArithmetic (product product_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open PairArithmetic SignedOrderCore
open ListDegree (coefficients)

def insert (e : Entry) : List Entry → List Entry
  | [] => [e]
  | f::fs => if e.1<f.1 then e::f::fs
    else if e.1=f.1 then (f.1,product e.2 f.2)::fs
    else f::insert e fs

def coalesce : List Entry → List Entry
  | [] => []
  | e::es => insert e (coalesce es)

private theorem powEval (p : List Int) (n : Nat) (x : Int) : eval x (power p n)=(eval x p)^n := by
  induction n with
  | zero =>
    change 1+x*0=1
    rw [Int.mul_zero,Int.add_zero]
  | succ n ih =>
    change eval x (product p (power p n))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

private theorem grid (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powMul (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih,grid]

theorem insert_eval (e : Entry) (es : List Entry) (x : Int) :
    eval x (taggedProduct (insert e es)) = eval x (power e.2 e.1)*eval x (taggedProduct es) := by
  induction es with
  | nil =>
    cases e
    exact product_eval _ _ _
  | cons f es ih =>
    obtain ⟨n,p⟩ := e
    obtain ⟨m,q⟩ := f
    by_cases L : n<m
    · rw [insert,if_pos L]
      exact product_eval _ _ _
    · rw [insert,if_neg L]
      by_cases E : n=m
      · rw [if_pos E]
        change eval x (product (power (product p q) m) (taggedProduct es))=
          eval x (power p n)*eval x (product (power q m) (taggedProduct es))
        rw [product_eval,product_eval,powEval,powEval,powEval,product_eval,powMul,E,slide]
      · rw [if_neg E]
        change eval x (product (power q m) (taggedProduct (insert (n,p) es)))=
          eval x (power p n)*eval x (product (power q m) (taggedProduct es))
        rw [product_eval,product_eval,ih,switch (eval x (power q m))]

theorem exact_eval (es : List Entry) (x : Int) :
    eval x (taggedProduct (coalesce es))=eval x (taggedProduct es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨n,p⟩ := e
    change eval x (taggedProduct (insert (n,p) (coalesce es)))=
      eval x (product (power p n) (taggedProduct es))
    rw [insert_eval,ih,product_eval]

theorem exact_coeff (es : List Entry) (k : Nat) :
    coefficients (taggedProduct (coalesce es)) k=coefficients (taggedProduct es) k :=
  eval_identifies _ _ (exact_eval es) k

theorem origins (e f : Entry) (es : List Entry) (h : f∈insert e es) :
    f.1=e.1 ∨ ∃ q,q∈es ∧ f.1=q.1 := by
  induction es with
  | nil =>
    cases h with
    | head => exact .inl rfl
    | tail _ m => cases m
  | cons x xs ih =>
    by_cases L : e.1<x.1
    · rw [insert,if_pos L] at h
      cases h with
      | head => exact .inl rfl
      | tail _ t => exact .inr ⟨_,t,rfl⟩
    · rw [insert,if_neg L] at h
      by_cases E : e.1=x.1
      · rw [if_pos E] at h
        cases h with
        | head => exact .inl E.symm
        | tail _ t => exact .inr ⟨_,.tail _ t,rfl⟩
      · rw [if_neg E] at h
        cases h with
        | head => exact .inr ⟨_,.head _,rfl⟩
        | tail _ t =>
          cases ih t with
          | inl e => exact .inl e
          | inr h =>
            obtain ⟨q,k,w⟩ := h
            exact .inr ⟨q,.tail _ k,w⟩

abbrev Ordered (es : List Entry) := es.Pairwise (fun a b=>a.1<b.1)

theorem insert_ordered (e : Entry) {es : List Entry} (O : Ordered es) : Ordered (insert e es) := by
  induction O with
  | nil => exact .cons (by intro x h; cases h) .nil
  | @cons x xs h O ih =>
    by_cases L : e.1<x.1
    · rw [insert,if_pos L]
      refine .cons (fun q k=>?_) (.cons h O)
      cases k with
      | head => exact L
      | tail _ k => exact Nat.lt_trans L (h _ k)
    · rw [insert,if_neg L]
      by_cases E : e.1=x.1
      · rw [if_pos E]
        exact .cons h O
      · rw [if_neg E]
        refine .cons (fun f k=>?_) ih
        cases origins e f xs k with
        | inl u =>
          rw [u]
          exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt L) (fun v=>E v.symm)
        | inr j =>
          obtain ⟨q,m,t⟩ := j
          rw [t]
          exact h _ m

theorem ordered (es : List Entry) : Ordered (coalesce es) := by
  induction es with
  | nil => exact .nil
  | cons e es ih => exact insert_ordered e ih

theorem ordered_fixed {es : List Entry} (O : Ordered es) : coalesce es=es := by
  induction O with
  | nil => rfl
  | @cons e es h o ih =>
    change insert e (coalesce es)=e::es
    rw [ih]
    cases es with
    | nil => rfl
    | cons f fs => rw [insert,if_pos (h f (.head _))]

theorem idempotent (es : List Entry) : coalesce (coalesce es)=coalesce es :=
  ordered_fixed (ordered es)

theorem fixture :
    coalesce [(4,[1,1]),(2,[0,1]),(4,[-1,1])]=[(2,[0,1]),(4,[-1,0,1])] := by rfl

#print axioms exact_coeff
#print axioms ordered
#print axioms idempotent
#print axioms fixture
end CoefficientPole.MasonTagCoalesce
