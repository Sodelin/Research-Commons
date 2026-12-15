import ComputablePositiveGuard1945
import MasonConstantDenominator1940
set_option autoImplicit false
namespace CoefficientPole.FastGuard
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (atom)
open RationalProgram (Form Tree verify eval Away far need Safe)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E coeffEval)
open AdjacentSplice (Same same_trans)
open MasonGuardPacket (coefficients readPacket)
open MasonGuardRational
open ListDegree (lastDegree last_exact)
open MasonRootFiber (readInput)
open StepMesh (Grid)

structure Checked (a b : Value) (f : Form) where
  mesh : Tree
  checks : verify a b mesh f = true

theorem plainChecks (a b : Value) (ds : List Value) (s : Tree) :
    verify a b s (QuotientPacket.expression ds)=true := by
  induction ds with
  | nil => rfl
  | cons c cs ih => simp only [QuotientPacket.expression,verify,ih,Bool.and_self]

def singleLeaf {a b : Value} (ds : List Value) (n : Int) (N : 0<n)
    (width : ¬RelationalTail.Sep (need a b (QuotientPacket.expression ds) n) a b)
    (sample : far n (eval (QuotientPacket.expression ds) a)=true) :
    Checked a b (.recip n (QuotientPacket.expression ds)) :=
  ⟨.leaf,by
    change (verify a b .leaf (QuotientPacket.expression ds) &&
      (decide (0<n) && (decide (¬ a.d*b.d ≤ (need a b (QuotientPacket.expression ds) n)*(b.v*a.d-a.v*b.d)) &&
        far n (eval (QuotientPacket.expression ds) a)))) = true
    unfold RelationalTail.Sep at width
    rw [plainChecks,decide_eq_true N,decide_eq_true width,sample]
    rfl⟩

def tryLocal (a b : Value) (ds : List Value) (n : Int) :
    Option (Checked a b (.recip n (QuotientPacket.expression ds))) :=
  if N : verify a b .leaf (.recip n (QuotientPacket.expression ds)) = true
  then some ⟨.leaf,N⟩ else none

theorem localMargin {a b : Value} (ds : List Value) (n : Int)
    (R : Checked a b (.recip n (QuotientPacket.expression ds))) :
    ∀ x, WindowOscillation.InWindow x a b → Away n (eval (QuotientPacket.expression ds) x) :=
  (RationalProgram.sound R.checks).2.2

def constValue (p : Row) : Value := MasonGuardEval.intRead p 0

theorem constRead {p : Row} (H : lastDegree p.num=some 0) (x : Value) :
    Same (read p x) (constValue p) := by
  let c := ListDegree.coefficients p.num 0
  have D := (last_exact _ _).mp H
  have C : ∀ k,ListDegree.coefficients p.num k = ListDegree.coefficients [c] k := by
    intro k
    cases k with
    | zero => rfl
    | succ k => exact D.1 _ (Nat.zero_lt_succ _)
  have T := coeffEval x p.num [c] C
  have W : Same (E x [c]) (atom c) := by
    change Same (EndpointMotion.add (RealLinear.mul x (atom 0)) (atom c)) (atom c)
    simp [Same,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_comm]
  have I := FinitePolynomialPacking.eval_identical p.num [c] C 0
  have I' : IntegerSynthetic.eval 0 p.num = c := by simpa [IntegerSynthetic.eval] using I
  refine same_trans (CubicTiltFTC.prod (x:=MasonGuardPacket.inverseStock p) rfl (same_trans T W)) ?_
  simp [Same,RealLinear.mul,atom,MasonGuardPacket.inverseStock,constValue,MasonGuardEval.intRead,I',
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem constLive {p : Row} (H : lastDegree p.num=some 0) :
    (constValue p).v ≠ 0 := by
  have D := ((last_exact _ _).mp H).2
  let c := ListDegree.coefficients p.num 0
  have C (k : Nat) : ListDegree.coefficients p.num k = ListDegree.coefficients [c] k := by
    cases k with
    | zero => rfl
    | succ k => exact ((last_exact _ _).mp H).1 _ (Nat.zero_lt_succ _)
  have I := FinitePolynomialPacking.eval_identical p.num [c] C 0
  have I' : IntegerSynthetic.eval 0 p.num = c := by simpa [IntegerSynthetic.eval] using I
  change IntegerSynthetic.eval 0 p.num * p.den ≠ 0
  rw [I']
  exact IntegerVanishing.product_nonzero D p.live

def constBase (p : Row) : Form := .const (constValue p)

def constBudget (p : Row) : Int := (constValue p).d

def compactConst {p : Row} (H : lastDegree p.num=some 0) {a b : Value} (ab : le a b) :
    Checked a b (.recip (2*constBudget p) (constBase p)) := by
  let f := constBase p
  let n := constBudget p
  let g := ExecutableStepMesh.build 1 a b ab
  have N : 0<n := (constValue p).pos
  have A : ∀ x, PoleFixture.In a b x → Away n (eval f x) := by
    intro x _
    have D := constLive H
    rcases Int.lt_trichotomy (constValue p).v 0 with P|P|P
    · right
      change n ≤ n*(-(constValue p).v)
      have Q : 1 ≤ -(constValue p).v := by omega
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left Q (Int.le_of_lt N)
    · exact False.elim (D P)
    · left
      change n ≤ n*(constValue p).v
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left (show 1 ≤ (constValue p).v from P) (Int.le_of_lt N)
  refine ⟨RationalProgram.tree g,?_⟩
  have C := RationalProgram.sufficient A (m:=1) (k:=1) (by decide) (Int.le_refl _) g
    (Int.le_refl _) (Int.le_refl _)
  change RationalProgram.scan f (2*n) 1 (RationalProgram.tree g) a b=true at C
  change (true && (decide (0<2*n) && RationalProgram.scan f (2*n) 1 (RationalProgram.tree g) a b))=true
  rw [decide_eq_true (Int.mul_pos (by decide : (0:Int)<2) N),C]
  rfl

theorem constSemantic {p : Row} (H : lastDegree p.num=some 0) (x : Value) (n : Int) :
    Same (eval (.recip n (QuotientPacket.expression (coefficients p))) x)
      (eval (.recip n (constBase p)) x) := by
  apply WindowPacket.inv_same
  rw [QuotientPacket.expression_eval]
  exact same_trans (readPacket p x) (constRead H x)

#print axioms singleLeaf
#print axioms tryLocal
#print axioms compactConst
#print axioms constSemantic
end CoefficientPole.FastGuard
