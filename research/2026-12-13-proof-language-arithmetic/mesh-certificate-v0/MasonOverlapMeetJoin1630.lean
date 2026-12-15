import MasonOuterWeights1620
set_option autoImplicit false
namespace CoefficientPole.MasonOverlapMeetJoin
open MasonSingleAcrossRoster (Row Columns orderedProduct)
open MasonOuterOverlap (Trace)
open MasonOuterWeights
open StockSparseBasis (taggedProduct)
open PolynomialPowerWronskian (power)
open IntegerRowArithmetic (product product_eval eval_identifies)
open IntegerSynthetic (eval)
open ListDegree (coefficients)
open SignedOrderCore PairArithmetic

inductive Exponents : List Row → Type where
  | nil : Exponents []
  | cons {p : Row} {ps : List Row} (a b : Nat) (tail : Exponents ps) : Exponents (p::ps)

def relabel (f : Nat→Nat→Nat) {rs : List Row} : Exponents rs → Weights rs
  | .nil => .nil
  | .cons a b T => .cons (f a b) (relabel f T)

def padRight {rs : List Row} : Weights rs → Exponents rs
  | .nil => .nil
  | .cons b T => .cons 0 b (padRight T)

def appendPairs {a b : List Row} : Exponents a → Exponents b → Exponents (a++b)
  | .nil,B => B
  | .cons e f T,B => .cons e f (appendPairs T B)

def columns (e : Nat) {gs rs qs : List Row} (C : Columns gs rs qs) : Weights qs → Exponents gs :=
  match C with
  | .nil => fun _=>.nil
  | .cons _ _ _ _ T => fun
    | .cons n W => .cons e n (columns e T W)

def pairs {a b out : List Row} (T : Trace a b out) : Weights a → Weights b → Exponents out :=
  match T with
  | .done _ => fun _ B => padRight B
  | .step S C tail => fun
    | .cons e A, B => .cons e 0 (appendPairs (columns e C B) (pairs tail A (residual C B)))

theorem relabel_append (f : Nat→Nat→Nat) {a b : List Row} (P : Exponents a) (Q : Exponents b) :
    relabel f (appendPairs P Q) = append (relabel f P) (relabel f Q) := by
  induction P with
  | nil => rfl
  | cons e n T ih => exact congrArg (Weights.cons (f e n)) ih

private theorem add_right {rs : List Row} (W : Weights rs) :
    relabel Nat.add (padRight W) = W := by
  induction W with
  | nil => rfl
  | cons n T ih =>
    change Weights.cons (0+n) _=Weights.cons n _
    rw [Nat.zero_add,ih]

private theorem add_columns (e : Nat) {gs rs qs : List Row} (C : Columns gs rs qs) (W : Weights qs) :
    relabel Nat.add (columns e C W) = common e C W := by
  induction C with
  | nil => cases W; rfl
  | cons _ _ _ _ T ih =>
    cases W with
    | cons n W => exact congrArg (Weights.cons (e+n)) (ih W)

theorem sum_exact {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) :
    relabel Nat.add (pairs T A B)=weights T A B := by
  induction T with
  | done => cases A; exact add_right B
  | step S C tail ih =>
    cases A with
    | cons e A =>
      change Weights.cons (e+0) (relabel Nat.add (appendPairs (columns e C B) (pairs tail A (residual C B)))) =
        Weights.cons e (append (common e C B) (weights tail A (residual C B)))
      rw [Nat.add_zero,relabel_append,add_columns,ih]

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

private theorem powAdd (a : Int) (m n : Nat) : a^(m+n)=a^m*a^n := by
  induction n with
  | zero => exact ((timesComm _ 1).trans (Int.one_mul _)).symm
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ a n,ih,slide]

theorem plus_eval (F G : Nat→Nat→Nat) {rs : List Row} (P : Exponents rs) (x : Int) :
    view (relabel F P) x * view (relabel G P) x =
    view (relabel (fun a b=>F a b+G a b) P) x := by
  induction P with
  | nil =>
    change eval x [1]*eval x [1]=eval x [1]
    rw [one,Int.one_mul]
  | @cons p ps e f T ih =>
    change eval x (product (power p (F e f)) (taggedProduct (entries (relabel F T)))) *
      eval x (product (power p (G e f)) (taggedProduct (entries (relabel G T)))) =
      eval x (product (power p (F e f+G e f)) (taggedProduct (entries (relabel (fun a b=>F a b+G a b) T))))
    rw [product_eval,product_eval,product_eval,grid]
    change (eval x (power p (F e f))*eval x (power p (G e f)))*(view (relabel F T) x*view (relabel G T) x)=
      eval x (power p (F e f+G e f))*view (relabel (fun a b=>F a b+G a b) T) x
    rw [ih,powEval,powEval,powEval,powAdd]

private theorem minMax (a b : Nat) : min a b + max a b = a+b := by
  cases Nat.le_total a b with
  | inl h => rw [Nat.min_eq_left h,Nat.max_eq_right h]
  | inr h => rw [Nat.min_eq_right h,Nat.max_eq_left h,Nat.add_comm]

theorem relabel_eq {F G : Nat→Nat→Nat} (H : ∀ a b,F a b=G a b) {rs : List Row} (P : Exponents rs) :
    relabel F P=relabel G P := by
  induction P with
  | nil => rfl
  | cons e f T ih =>
    change Weights.cons (F e f) _=Weights.cons (G e f) _
    rw [H,ih]

abbrev meet {rs : List Row} (P : Exponents rs) := relabel Nat.min P
abbrev join {rs : List Row} (P : Exponents rs) := relabel Nat.max P

theorem meetJoinEval {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) (x : Int) :
    view (meet (pairs T A B)) x * view (join (pairs T A B)) x = view A x * view B x :=
  (plus_eval Nat.min Nat.max (pairs T A B) x).trans
    ((congrArg (fun w=>view w x) ((relabel_eq minMax _).trans (sum_exact T A B))).trans (exact_eval T A B x))

theorem meetJoinCoeff {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b) (k : Nat) :
    coefficients (product (taggedProduct (entries (meet (pairs T A B)))) (taggedProduct (entries (join (pairs T A B))))) k =
      coefficients (product (taggedProduct (entries A)) (taggedProduct (entries B))) k := by
  apply eval_identifies
  intro x
  rw [product_eval,product_eval]
  exact meetJoinEval T A B x

#print axioms sum_exact
#print axioms plus_eval
#print axioms meetJoinCoeff
end CoefficientPole.MasonOverlapMeetJoin
