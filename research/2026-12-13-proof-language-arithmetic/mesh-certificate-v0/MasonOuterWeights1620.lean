import MasonOuterOverlap1615
import MasonWeightedColumns1615
set_option autoImplicit false
namespace CoefficientPole.MasonOuterWeights
open MasonSingleAcrossRoster (Row Columns orderedProduct)
open MasonOuterOverlap (Trace Refined)
open StockSparseBasis (Entry taggedProduct)
open PolynomialPowerWronskian (power)
open IntegerRowArithmetic (product product_eval eval_identifies)
open IntegerSynthetic (eval)
open ListDegree (coefficients)
open SignedOrderCore PairArithmetic

inductive Weights : List Row → Type where
  | nil : Weights []
  | cons {p : Row} {ps : List Row} (tag : Nat) (tail : Weights ps) : Weights (p::ps)

def entries {rs : List Row} : Weights rs → List Entry
  | .nil => []
  | .cons (p:=p) n t => (n,p)::entries t

theorem rows_exact {rs : List Row} (A : Weights rs) : (entries A).map Prod.snd=rs := by
  induction A with
  | nil => rfl
  | cons n t ih => exact congrArg (_::·) ih

def fromEntries (es : List Entry) : Weights (es.map Prod.snd) :=
  match es with
  | [] => .nil
  | e::es => .cons e.1 (fromEntries es)

theorem from_entries (es : List Entry) : entries (fromEntries es)=es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e
    exact congrArg (_::·) ih

def append {a b : List Row} : Weights a → Weights b → Weights (a++b)
  | .nil,B => B
  | .cons n T,B => .cons n (append T B)

def common (e : Nat) {gs rs qs : List Row} (C : Columns gs rs qs) : Weights qs → Weights gs :=
  match C with
  | .nil => fun _=>.nil
  | .cons _ _ _ _ T => fun
    | .cons n W => .cons (e+n) (common e T W)

def residual {gs rs qs : List Row} (C : Columns gs rs qs) : Weights qs → Weights rs :=
  match C with
  | .nil => fun _=>.nil
  | .cons _ _ _ _ T => fun
    | .cons n W => .cons n (residual T W)

private theorem one (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem powEval (r : Row) (n : Nat) (x : Int) : eval x (power r n)=(eval x r)^n := by
  induction n with
  | zero => exact one _
  | succ n ih =>
    change eval x (product r (power r n))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

private theorem grid (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powMul (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih,grid]

private theorem onePow (n : Nat) : (1:Int)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,ih,Int.one_mul]

private theorem powAdd (a : Int) (m n : Nat) : a^(m+n)=a^m*a^n := by
  induction n with
  | zero => exact ((timesComm _ 1).trans (Int.one_mul _)).symm
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ a n,ih,slide]

abbrev view {rs : List Row} (W : Weights rs) (x : Int) := eval x (taggedProduct (entries W))

theorem append_eval {a b : List Row} (A : Weights a) (B : Weights b) (x : Int) :
    view (append A B) x = view A x*view B x := by
  induction A with
  | nil =>
    change view B x=eval x [1]*view B x
    rw [one,Int.one_mul]
  | @cons p a n T ih =>
    change eval x (product (power p n) (taggedProduct (entries (append T B)))) =
      eval x (product (power p n) (taggedProduct (entries T)))*view B x
    rw [product_eval,product_eval,slide]
    change eval x (power p n)*view (append T B) x=eval x (power p n)*(view T x*view B x)
    rw [ih]

theorem columns_eval (e : Nat) {gs rs qs : List Row} (C : Columns gs rs qs)
    (W : Weights qs) (x : Int) :
    view (common e C W) x * view (residual C W) x =
      eval x (power (orderedProduct gs) e)*view W x := by
  induction C with
  | nil =>
    cases W
    change eval x [1]*eval x [1]=eval x (power [1] e)*eval x [1]
    rw [powEval,one,onePow]
  | @cons g r q gs rs qs E G R sep T ih =>
    cases W with
    | cons f W =>
      have qsplit : eval x q=eval x g*eval x r := (congrArg (eval x) E).trans (product_eval _ _ _)
      change eval x (product (power g (e+f)) (taggedProduct (entries (common e T W))))*
        eval x (product (power r f) (taggedProduct (entries (residual T W)))) =
        eval x (power (product g (orderedProduct gs)) e)*
        eval x (product (power q f) (taggedProduct (entries W)))
      rw [product_eval,product_eval,product_eval,grid,ih W,powEval,powEval,powEval,powEval,powEval,
        product_eval,qsplit,powAdd,slide ((eval x g)^e),←powMul,grid,←powMul]

/-- Each original left tag is retained on its left residual, and added
    to the right tag on each of that step's shared factors. The right
    residual keeps its original exponent for the recursive frame. -/
def weights {a b out : List Row} (T : Trace a b out) : Weights a → Weights b → Weights out :=
  match T with
  | .done _ => fun _ B=>B
  | .step S C tail => fun
    | .cons e A, B => .cons e (append (common e C B) (weights tail A (residual C B)))

theorem exact_eval {a b out : List Row} (T : Trace a b out)
    (A : Weights a) (B : Weights b) (x : Int) :
    view (weights T A B) x = view A x*view B x := by
  induction T with
  | done =>
    cases A
    change view B x=eval x [1]*view B x
    rw [one,Int.one_mul]
  | @step p ps rs rr final S C tail ih =>
    cases A with
    | cons e A =>
      change eval x (product (power S.left e) (taggedProduct
         (entries (append (common e C B) (weights tail A (residual C B))))))=
        eval x (product (power p e) (taggedProduct (entries A)))*view B x
      rw [product_eval,product_eval]
      change eval x (power S.left e)*view (append (common e C B) (weights tail A (residual C B))) x=
        eval x (power p e)*view A x*view B x
      rw [append_eval,ih A (residual C B)]
      rw [switch (view (common e C B) x) (view A x),columns_eval e C B,
        switch (view A x) (eval x (power (orderedProduct S.removed) e)),
        ←slide (eval x (power S.left e)),
        powEval,powEval,←powMul,timesComm (eval x S.left) (eval x (orderedProduct S.removed)),
        ←S.rebuild x,←powEval,←slide]

theorem exact_coeff {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) (k : Nat) :
    coefficients (taggedProduct (entries (weights T A B))) k =
      coefficients (product (taggedProduct (entries A)) (taggedProduct (entries B))) k :=
  eval_identifies _ _ (fun x=>(exact_eval T A B x).trans (product_eval _ _ _).symm) k

#print axioms rows_exact
#print axioms columns_eval
#print axioms exact_coeff
end CoefficientPole.MasonOuterWeights
