import MasonAcrossRosterColumns1610
import MasonOverlapCompiler1610
set_option autoImplicit false
namespace CoefficientPole.MasonWeightedColumns
open MasonSingleAcrossRoster
open MasonNestedPairwise (Each Pairwise)
open StockSparseBasis (Entry taggedProduct)
open PolynomialPowerWronskian (power)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product product_eval eval_identifies)
open PairArithmetic SignedOrderCore
open ListDegree (coefficients)

/-- Each common piece inherits the left exponent and its own right
    exponent; each right-only piece retains its own right exponent. -/
def tags (e : Nat) (es : List Entry) {gs rs : List Row}
    (C : Columns gs rs (es.map Prod.snd)) : List Entry :=
  match es,C with
  | [],.nil => []
  | x::xs,.cons (g:=g) (r:=r) _ _ _ _ T =>
    (e+x.1,g)::(x.1,r)::tags e xs T
termination_by structural es

theorem tag_rows (e : Nat) (es : List Entry) {gs rs : List Row}
    (C : Columns gs rs (es.map Prod.snd)) :
    (tags e es C).map Prod.snd=interleave C := by
  induction es generalizing gs rs with
  | nil => cases C; rfl
  | cons x xs ih =>
    cases C with
    | @cons g r q gs rs qs E G R sep T => exact congrArg (fun t=>g::r::t) (ih T)

private theorem one (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem powEval (p : Row) (n : Nat) (x : Int) : eval x (power p n)=(eval x p)^n := by
  induction n with
  | zero => exact one x
  | succ n ih =>
    change eval x (product p (power p n))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powProduct (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih,grid]

private theorem powAdd (a : Int) (e f : Nat) : a^(e+f)=a^e*a^f := by
  induction f with
  | zero => exact ((timesComm _ 1).trans (Int.one_mul _)).symm
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ a n,ih,slide]

private theorem onePow (n : Nat) : (1:Int)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,ih,Int.one_mul]

private theorem distribute_column (g r rest value : Int) (e f : Nat) :
    g^(e+f)*(r^f*(rest^e*value))=(g*rest)^e*((g*r)^f*value) := by
  rw [powAdd,powProduct,powProduct,
    ←slide (r^f) (rest^e),timesComm (r^f) (rest^e),slide (rest^e) (r^f),
    slide (g^e) (g^f),switch (g^f) (rest^e),
    ←slide (g^f) (r^f),←slide (g^e) (rest^e)]

theorem tags_eval (e : Nat) (es : List Entry) {gs rs : List Row}
    (C : Columns gs rs (es.map Prod.snd)) (x : Int) :
    eval x (taggedProduct (tags e es C)) =
      eval x (power (orderedProduct gs) e)*eval x (taggedProduct es) := by
  induction es generalizing gs rs with
  | nil =>
    cases C
    change eval x [1]=eval x (power [1] e)*eval x [1]
    rw [powEval,one,onePow,Int.one_mul]
  | cons t es ih =>
    cases C with
    | @cons g r q gs rs qs E G R sep C =>
      have V : eval x t.2=eval x g*eval x r :=
        (congrArg (eval x) E).trans (product_eval _ _ _)
      change eval x (product (power g (e+t.1)) (product (power r t.1) (taggedProduct (tags e es C)))) =
        eval x (power (product g (orderedProduct gs)) e)*eval x (product (power t.2 t.1) (taggedProduct es))
      rw [product_eval,product_eval,product_eval,ih C,powEval,powEval,powEval,powEval,powEval,product_eval,V]
      exact distribute_column _ _ _ _ e t.1

def entries (p : Row) (P : Good p) (e : Nat) (es : List Entry) (Q : Each Good (es.map Prod.snd)) :
    List Entry :=
  (e,(MasonSingleAcrossRoster.scan p P Q).left)::tags e es (right_exact p P Q)

theorem exact_eval (p : Row) (P : Good p) (e : Nat) (es : List Entry)
    (Q : Each Good (es.map Prod.snd)) (x : Int) :
    eval x (taggedProduct (entries p P e es Q)) =
      eval x (power p e)*eval x (taggedProduct es) := by
  let T := MasonSingleAcrossRoster.scan p P Q
  change eval x (product (power T.left e) (taggedProduct (tags e es (right_exact p P Q)))) =_
  rw [product_eval,tags_eval,powEval,powEval,powEval,←slide,←powProduct]
  rw [timesComm (eval x T.left) (eval x (orderedProduct T.removed)),←T.rebuild x]

theorem exact_coeff (p : Row) (P : Good p) (e : Nat) (es : List Entry)
    (Q : Each Good (es.map Prod.snd)) (k : Nat) :
    coefficients (taggedProduct (entries p P e es Q)) k =
      coefficients (product (power p e) (taggedProduct es)) k :=
  eval_identifies _ _ (fun x=>(exact_eval p P e es Q x).trans (product_eval _ _ _).symm) k

def goodColumns {gs rs qs : List Row} (T : Columns gs rs qs) : Each Good (interleave T) :=
  match T with
  | .nil => .nil
  | .cons _ G R _ tail => .cons G (.cons R (goodColumns tail))

def goodEntries (p : Row) (P : Good p) (e : Nat) (es : List Entry) (Q : Each Good (es.map Prod.snd)) :
    Each Good ((entries p P e es Q).map Prod.snd) :=
  .cons (MasonSingleAcrossRoster.scan p P Q).goods ((tag_rows e es (right_exact p P Q)).symm ▸ goodColumns (right_exact p P Q))

def pairwise (p : Row) (P : Good p) (e : Nat) (es : List Entry)
    (Q : Each Good (es.map Prod.snd)) (B : Pairwise (es.map Prod.snd)) :
    Pairwise ((entries p P e es Q).map Prod.snd) :=
  let T := right_exact p P Q
  let D := tag_rows e es T
  .cons (D.symm ▸ preserveEach T (MasonSingleAcrossRoster.scan p P Q).avoids) (D.symm ▸ columns_pairwise T B)

#print axioms tags
#print axioms tag_rows
#print axioms tags_eval
#print axioms exact_coeff
#print axioms goodEntries
#print axioms pairwise
end CoefficientPole.MasonWeightedColumns
