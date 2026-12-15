import MasonRawMultiplicityBasis1440
import MasonBasisRestock1445
set_option autoImplicit false
namespace CoefficientPole.MasonDisjointProduct
open MasonRawMultiplicityBasis (Basis powers)
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Bezout)
open StockSquarefree (Squarefree)
open IntegerRowArithmetic (product scale product_eval scale_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open IntegerVanishing (product_nonzero)
open PairArithmetic SignedOrderCore

abbrev Row := List Int
abbrev Cross (a b : List Row) := Each (fun r=>Each (Bezout r ·) b) a

/-- The aligned dense inputs already use the same absolute exponent
    positions; units encode any absent sparse factor. -/
inductive Zip : List Row → List Row → List Row → Type where
  | nil : Zip [] [] []
  | cons {a b : Row} {as bs cs : List Row} :
      Zip as bs cs → Zip (a::as) (b::bs) (product a b::cs)

def zip (a b : List Row) (h : a.length=b.length) : Σ c, Zip a b c :=
  match a,b with
  | [],[] => ⟨[],.nil⟩
  | [],_::_ => False.elim (Nat.noConfusion h)
  | _::_,[] => False.elim (Nat.noConfusion h)
  | f::a,g::b =>
    let z := zip a b (Nat.succ.inj h)
    ⟨product f g::z.1,.cons z.2⟩

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem powProd (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih,grid]

private theorem unit_eval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem power_eval (p : Row) (n : Nat) (x : Int) :
    eval x (power p n)=(eval x p)^n := by
  induction n with
  | zero => exact unit_eval x
  | succ n ih =>
    change eval x (product p (power p n))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

theorem weighted {a b c : List Row} (Z : Zip a b c) (n : Nat) (x : Int) :
    eval x (powers n c)=eval x (powers n a)*eval x (powers n b) := by
  induction Z generalizing n with
  | nil => rw [powers,unit_eval,Int.one_mul]
  | @cons a b as bs cs T ih =>
    change eval x (product (power (product a b) n) (powers (n+1) cs)) =
      eval x (product (power a n) (powers (n+1) as))*
      eval x (product (power b n) (powers (n+1) bs))
    rw [product_eval,product_eval,product_eval,ih (n+1),power_eval,power_eval,power_eval,
      product_eval,powProd,grid]

private def first {F : Row→Type} {p : Row} {ps : List Row} : Each F (p::ps) → F p
  | .cons h _ => h

private def tail {F : Row→Type} {p : Row} {ps : List Row} : Each F (p::ps) → Each F ps
  | .cons _ t => t

private def cross_tail {p q : Row} {as bs : List Row} (E : Cross (p::as) (q::bs)) : Cross as bs :=
  (tail E).changePred (fun w=>tail w)

private def zip_cross {p q : Row} {a b c : List Row} (Z : Zip a b c)
    (pa : Each (Bezout p ·) a) (pb : Each (Bezout p ·) b)
    (qa : Each (Bezout q ·) a) (qb : Each (Bezout q ·) b) :
    Each (Bezout (product p q) ·) c :=
  match Z,pa,pb,qa,qb with
  | .nil,_,_,_,_ => .nil
  | .cons T,.cons A pa,.cons B pb,.cons C qa,.cons D qb =>
    .cons (RationalLinearBezout.product_left
      (RationalLinearBezout.swap (RationalLinearBezout.product_left (RationalLinearBezout.swap A) (RationalLinearBezout.swap B)))
      (RationalLinearBezout.swap (RationalLinearBezout.product_left (RationalLinearBezout.swap C) (RationalLinearBezout.swap D))))
      (zip_cross T pa pb qa qb)

def pairwise {a b c : List Row} (Z : Zip a b c) (X : Cross a b)
    (A : Pairwise a) (B : Pairwise b) : Pairwise c :=
  match Z,A,B with
  | .nil,_,_ => .nil
  | .cons T,.cons aF aT,.cons bF bT =>
    let ab := tail (first X)
    let ba := (tail X).changePred (fun w=>RationalLinearBezout.swap (first w))
    .cons (zip_cross T aF ab ba bF) (pairwise T (cross_tail X) aT bT)

theorem squarefree {a b c : List Row} (Z : Zip a b c) (X : Cross a b)
    (A : ∀ p,p∈a → Squarefree p) (B : ∀ p,p∈b → Squarefree p) :
    ∀ p,p∈c → Squarefree p := by
  induction Z with
  | nil => intro p e; cases e
  | cons T ih =>
    intro p e
    cases e with
    | head =>
      exact StockSquarefree.product_squarefree (A _ (.head _)) (B _ (.head _))
        (StockSquarefree.clean_guard (first (first X)))
    | tail _ E =>
      exact ih (cross_tail X) (fun p e=>A p (.tail _ e))
        (fun p e=>B p (.tail _ e)) p E

/-- An independently certified cross-disjoint pair combines exactly.
    Coincident exponent positions are multiplied, not concatenated. -/
def combine {p q : Row} (A : Basis p) (B : Basis q) {c : List Row}
    (Z : Zip A.rows B.rows c) (X : Cross A.rows B.rows) : Basis (product p q) := by
  refine ⟨c,squarefree Z X A.squarefree B.squarefree,pairwise Z X A.pairwise B.pairwise,
    A.l*B.l,A.r*B.r,product_nonzero A.liveL B.liveL,product_nonzero A.liveR B.liveR,?_⟩
  apply eval_identifies
  intro x
  have a := FinitePolynomialPacking.eval_identical _ _ A.coeff x
  have b := FinitePolynomialPacking.eval_identical _ _ B.coeff x
  rw [scale_eval,scale_eval] at a b
  rw [scale_eval,product_eval,scale_eval,weighted Z,grid,a,b,←grid]

#print axioms zip
#print axioms weighted
#print axioms pairwise
#print axioms squarefree
#print axioms combine
end CoefficientPole.MasonDisjointProduct
