import MasonOuterWeights1620
import MasonYunPowerTransport1430
set_option autoImplicit false
namespace CoefficientPole.MasonWeightedDivisibility
open MasonOuterWeights (Weights entries view)
open StockSparseBasis (taggedProduct)
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Divides Bezout stock_degree_budget)
open PolynomialPowerWronskian (power)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open RationalLinearBezout (swap power_left)
open PairArithmetic SignedOrderCore

abbrev powered {rs : List (List Int)} (A : Weights rs) := taggedProduct (entries A)

inductive Le : {rs : List (List Int)} → Weights rs → Weights rs → Prop where
  | nil : Le .nil .nil
  | cons {r : List Int} {rs : List (List Int)} {m n : Nat} {A B : Weights rs}
      (e : m≤n) (rest : Le A B) : Le (Weights.cons (p:=r) m A) (.cons n B)

def difference {rs : List (List Int)} : Weights rs → Weights rs → Weights rs
  | .nil,_ => .nil
  | .cons m A,.cons n B => .cons (n-m) (difference A B)

private theorem one (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem powEval (p : List Int) (n : Nat) (x : Int) : eval x (power p n)=(eval x p)^n := by
  induction n with
  | zero => exact one _
  | succ n ih =>
    change eval x (product p (power p n))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

private theorem powAdd (s : Int) (m n : Nat) : s^(m+n)=s^m*s^n := by
  induction n with
  | zero => exact ((timesComm _ 1).trans (Int.one_mul _)).symm
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ s n,ih,slide]

private theorem grid (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

theorem difference_eval {rs : List (List Int)} {A B : Weights rs} (H : Le A B) (x : Int) :
    view B x=view A x*view (difference A B) x := by
  induction H with
  | nil =>
    change eval x [1]=eval x [1]*eval x [1]
    rw [one,Int.one_mul]
  | @cons p rs m n A B E T ih =>
    change eval x (product (power p n) (powered B))=
      eval x (product (power p m) (powered A))*
        eval x (product (power p (n-m)) (powered (difference A B)))
    rw [product_eval,product_eval,product_eval,grid,powEval,powEval,powEval,←powAdd,cut E]
    exact congrArg (((eval x p)^n)*·) ih

def divides {rs : List (List Int)} {A B : Weights rs} (H : Le A B) :
    Divides (powered A) (powered B) :=
  ⟨1,by decide,powered (difference A B),by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval]
    exact difference_eval H x⟩

private def unitRight (p : List Int) : Bezout p [1] :=
  swap ⟨1,by decide,[1],[],by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,one,Int.one_mul]
    change 1+eval x p*0=1
    rw [Int.mul_zero,Int.add_zero]⟩

def against_weighted {p : List Int} {rs : List (List Int)}
    (E : Each (Bezout p ·) rs) (W : Weights rs) : Bezout p (powered W) :=
  match E,W with
  | .nil,.nil => unitRight p
  | .cons H t,.cons n W => MasonTagCoalesce.rightJoin
      (swap (power_left (swap H) n)) (against_weighted t W)

private def leftD (p q : List Int) : Divides p (product p q) :=
  MasonSingleAcrossRoster.product_left_divides p q

private def rightD (p q : List Int) : Divides q (product p q) :=
  MasonSquarefreeSplit.swapped (leftD p q)

structure Active (p : List Int) where
  index : Nat
  exact : Degree (coefficients p) (index+1)

theorem head_order {p : List Int} {rs : List (List Int)}
    {A B : Weights rs} {m n : Nat}
    (D : Active p) (C : Each (Bezout p ·) rs)
    (H : Divides (powered (Weights.cons (p:=p) m A)) (powered (Weights.cons (p:=p) n B))) :
    m≤n := by
  have h := StockEuclideanTransfer.trans (leftD (power p m) (powered A)) H
  have r := MasonYunPowerTransport.strip_right (power_left (against_weighted C B) m) h
  have d := FiniteFactorDegrees.power_degree p (D.index+1) m D.exact
  have e := FiniteFactorDegrees.power_degree p (D.index+1) n D.exact
  exact Nat.le_of_mul_le_mul_left (stock_degree_budget r d e.1 e.2) (Nat.zero_lt_succ _)

def tail_divides {p : List Int} {rs : List (List Int)} {A B : Weights rs} {m n : Nat}
    (C : Each (Bezout p ·) rs)
    (H : Divides (powered (Weights.cons (p:=p) m A)) (powered (Weights.cons (p:=p) n B))) :
    Divides (powered A) (powered B) := by
  have h := StockEuclideanTransfer.trans (rightD (power p m) (powered A)) H
  have r := MasonSquarefreeSplit.eval_target (Q:=product (powered B) (power p n))
    (fun x=>by
      change eval x (product (power p n) (powered B))=eval x (product (powered B) (power p n))
      rw [product_eval,product_eval,timesComm (eval x (power p n))]) h
  exact MasonYunPowerTransport.strip_right (swap (power_left (against_weighted C A) n)) r

theorem only_if {rs : List (List Int)} (D : Each Active rs) (C : Pairwise rs) (A B : Weights rs) :
    Divides (powered A) (powered B) → Le A B := by
  induction D with
  | nil =>
    cases A
    cases B
    exact fun _=>.nil
  | cons H t ih =>
    cases C with
    | cons E R =>
      cases A with
      | cons m A =>
        cases B with
        | cons n B =>
          intro T
          exact .cons (head_order H E T) (ih R A B (tail_divides E T))

theorem exact_iff {rs : List (List Int)} (D : Each Active rs) (C : Pairwise rs) (A B : Weights rs) :
    Nonempty (Divides (powered A) (powered B)) ↔ Le A B :=
  ⟨fun ⟨h⟩=>only_if D C A B h,fun e=>⟨divides e⟩⟩

#print axioms difference_eval
#print axioms divides
#print axioms head_order
#print axioms tail_divides
#print axioms exact_iff
end CoefficientPole.MasonWeightedDivisibility
