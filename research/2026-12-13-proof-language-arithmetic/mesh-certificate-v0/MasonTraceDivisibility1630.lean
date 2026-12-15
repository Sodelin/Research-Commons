import MasonWeightedDivisibility1630
import MasonOverlapSideViews1630
import MasonCompactRecode1530
set_option autoImplicit false
namespace CoefficientPole.MasonWeightedDivisibility
open MasonOuterWeights (Weights entries view)
open MasonOverlapMeetJoin (pairs relabel)
open MasonOverlapSideViews (L R)
open MasonOuterOverlap (Trace)
open MasonNestedPairwise (Each Pairwise)
open MasonBasisProperties (Compact)
open StockPolynomialPacking (Divides)
open PolynomialPowerWronskian (power)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open PairArithmetic SignedOrderCore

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


/-- Degree-zero canonical rows are literally [1], so their tag values
    impose no divisibility comparison. Every nonneutral slot compares. -/
inductive WeakLe : {rs : List (List Int)} → Weights rs → Weights rs → Prop where
  | nil : WeakLe .nil .nil
  | cons {p : List Int} {rs : List (List Int)} {m n : Nat} {A B : Weights rs}
      (H : p=[1] ∨ m≤n) (T : WeakLe A B) :
      WeakLe (Weights.cons (p:=p) m A) (.cons n B)

private theorem onePower (n : Nat) (x : Int) : eval x (power [1] n)=1 := by
  induction n with
  | zero => exact one x
  | succ n ih =>
    change eval x (product [1] (power [1] n))=1
    rw [product_eval,one,ih,Int.one_mul]

theorem weak_eval {rs : List (List Int)} {A B : Weights rs} (W : WeakLe A B) (x : Int) :
    view B x=view A x*view (difference A B) x := by
  induction W with
  | nil =>
    change eval x [1]=eval x [1]*eval x [1]
    rw [one,Int.one_mul]
  | @cons p rs m n A B H T ih =>
    change eval x (product (power p n) (powered B))=
      eval x (product (power p m) (powered A))*
        eval x (product (power p (n-m)) (powered (difference A B)))
    rw [product_eval,product_eval,product_eval]
    cases H with
    | inl e =>
      rw [e,onePower,onePower,onePower,Int.one_mul,Int.one_mul,Int.one_mul]
      exact ih
    | inr e =>
      rw [grid,powEval,powEval,powEval,←powAdd,cut e]
      exact congrArg (((eval x p)^n)*·) ih

def weak_divides {rs : List (List Int)} {A B : Weights rs} (H : WeakLe A B) :
    Divides (powered A) (powered B) :=
  ⟨1,by decide,powered (difference A B),by
    apply eval_identifies
    intro x
    rw [scale_eval,Int.one_mul,product_eval]
    exact weak_eval H x⟩

theorem weak_only_if {rs : List (List Int)} (D : Each Compact rs) (C : Pairwise rs) (A B : Weights rs) :
    Divides (powered A) (powered B) → WeakLe A B := by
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
          apply WeakLe.cons _ (ih R A B (tail_divides E T))
          cases e : H.degree with
          | zero => exact .inl (StockSparseBasis.constant_unit H e)
          | succ d => exact .inr (head_order ⟨d,e ▸ H.exact⟩ E T)

theorem weak_iff {rs : List (List Int)} (D : Each Compact rs) (C : Pairwise rs) (A B : Weights rs) :
    Nonempty (Divides (powered A) (powered B)) ↔ WeakLe A B :=
  ⟨fun ⟨h⟩=>weak_only_if D C A B h,fun e=>⟨weak_divides e⟩⟩

/-- Exact criterion on the actual common refinement. Neighboring input
    factors need not match before computing the refinement. -/
theorem trace_iff {a b out : List (List Int)} (T : Trace a b out)
    (D : Each Compact out) (C : Pairwise out) (A : Weights a) (B : Weights b) :
    Nonempty (Divides (powered A) (powered B)) ↔
      WeakLe (relabel L (pairs T A B)) (relabel R (pairs T A B)) := by
  let l := MasonCompactRecode.coefficientsAlias (MasonOverlapSideViews.left_coeff T A B)
  let r := MasonCompactRecode.coefficientsAlias (MasonOverlapSideViews.right_coeff T A B)
  constructor
  · intro ⟨d⟩
    exact weak_only_if D C _ _
      (MasonActualLayers.moveDivisor (MasonStripScale.flip l)
        (MasonStripScale.move (MasonStripScale.flip r) d))
  · intro h
    exact ⟨MasonActualLayers.moveDivisor l (MasonStripScale.move r (weak_divides h))⟩

#print axioms weak_eval
#print axioms weak_only_if
#print axioms trace_iff
end CoefficientPole.MasonWeightedDivisibility
