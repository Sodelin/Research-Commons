import MasonOverlapMeetJoin1630
set_option autoImplicit false
namespace CoefficientPole.MasonOverlapSideViews
open MasonSingleAcrossRoster (Row Columns orderedProduct)
open MasonOuterOverlap (Trace)
open MasonOuterWeights
open MasonOverlapMeetJoin
open StockSparseBasis (taggedProduct)
open PolynomialPowerWronskian (power)
open IntegerRowArithmetic (product product_eval eval_identifies)
open IntegerSynthetic (eval)
open ListDegree (coefficients)
open SignedOrderCore PairArithmetic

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

abbrev L : Nat→Nat→Nat := fun a _=>a
abbrev R : Nat→Nat→Nat := fun _ b=>b

theorem padLeft_eval {rs : List Row} (W : Weights rs) (x : Int) :
    view (relabel L (padRight W)) x=1 := by
  induction W with
  | nil => exact one x
  | @cons row rs n W ih =>
    change eval x (product (power row 0) (taggedProduct (entries (relabel L (padRight W)))))=1
    rw [product_eval]
    change eval x [1]*view (relabel L (padRight W)) x=1
    rw [one,Int.one_mul,ih]

theorem padRight_exact {rs : List Row} (W : Weights rs) :
    relabel R (padRight W)=W := by
  induction W with
  | nil => rfl
  | cons n W ih => exact congrArg (Weights.cons n) ih

theorem columnLeft (e : Nat) {gs rs qs : List Row} (C : Columns gs rs qs) (B : Weights qs) (x : Int) :
    view (relabel L (columns e C B)) x=eval x (power (orderedProduct gs) e) := by
  induction C with
  | nil =>
    cases B
    change eval x [1]=eval x (power [1] e)
    rw [powEval,one,onePow]
  | @cons g r q gs rs qs E G Rr sep T ih =>
    cases B with
    | cons f W =>
      change eval x (product (power g e) (taggedProduct (entries (relabel L (columns e T W)))))=
        eval x (power (product g (orderedProduct gs)) e)
      rw [product_eval]
      change eval x (power g e)*view (relabel L (columns e T W)) x=_
      rw [ih W,powEval,powEval,powEval,product_eval,powMul]

theorem columnRight (e : Nat) {gs rs qs : List Row} (C : Columns gs rs qs) (B : Weights qs) (x : Int) :
    view (relabel R (columns e C B)) x * view (residual C B) x = view B x := by
  induction C with
  | nil =>
    cases B
    change eval x [1]*eval x [1]=eval x [1]
    rw [one,Int.one_mul]
  | @cons g r q gs rs qs E G Rr sep T ih =>
    cases B with
    | cons f W =>
      change eval x (product (power g f) (taggedProduct (entries (relabel R (columns e T W)))))*
        eval x (product (power r f) (taggedProduct (entries (residual T W)))) =
        eval x (product (power q f) (taggedProduct (entries W)))
      rw [product_eval,product_eval,product_eval,grid]
      change (eval x (power g f)*eval x (power r f))*(view (relabel R (columns e T W)) x*view (residual T W) x)=
        eval x (power q f)*view W x
      rw [ih W,powEval,powEval,powEval,E,product_eval,powMul]

theorem left {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) (x : Int) :
    view (relabel L (pairs T A B)) x = view A x := by
  induction T with
  | done =>
    cases A
    change view (relabel L (padRight B)) x=eval x [1]
    rw [padLeft_eval,one]
  | @step p ps rs rr final S C tail ih =>
    cases A with
    | cons e A =>
      change eval x (product (power S.left e) (taggedProduct (entries
        (relabel L (appendPairs (columns e C B) (pairs tail A (residual C B)))))))=
        eval x (product (power p e) (taggedProduct (entries A)))
      rw [product_eval,product_eval,relabel_append]
      change eval x (power S.left e)*view (append (relabel L (columns e C B))
        (relabel L (pairs tail A (residual C B)))) x=eval x (power p e)*view A x
      rw [append_eval,ih A,columnLeft,←slide,powEval,powEval,←powMul,
        timesComm (eval x S.left) (eval x (orderedProduct S.removed)),←S.rebuild,←powEval]

theorem right {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) (x : Int) :
    view (relabel R (pairs T A B)) x = view B x := by
  induction T with
  | done =>
    cases A
    change view (relabel R (padRight B)) x=view B x
    rw [padRight_exact]
  | @step p ps rs rr final S C tail ih =>
    cases A with
    | cons e A =>
      change eval x (product (power S.left 0) (taggedProduct (entries
        (relabel R (appendPairs (columns e C B) (pairs tail A (residual C B)))))))=view B x
      rw [product_eval,relabel_append]
      change eval x [1]*view (append (relabel R (columns e C B))
        (relabel R (pairs tail A (residual C B)))) x=view B x
      rw [one,Int.one_mul,append_eval,ih A,columnRight]

theorem left_coeff {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) (k : Nat) :
    coefficients (taggedProduct (entries (relabel L (pairs T A B)))) k =
      coefficients (taggedProduct (entries A)) k :=
  eval_identifies _ _ (left T A B) k

theorem right_coeff {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) (k : Nat) :
    coefficients (taggedProduct (entries (relabel R (pairs T A B)))) k =
      coefficients (taggedProduct (entries B)) k :=
  eval_identifies _ _ (right T A B) k

#print axioms left
#print axioms right
#print axioms left_coeff
#print axioms right_coeff
end CoefficientPole.MasonOverlapSideViews
