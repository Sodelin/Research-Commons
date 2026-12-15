import MasonOverlapSplit1605
import MasonCoalescedCertificates1605
set_option autoImplicit false
namespace CoefficientPole.MasonSingleAcrossRoster
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Divides Bezout)
open MasonBasisProperties (Compact)
open StockSquarefree (Squarefree)
open MasonNestedPairwise (Each Pairwise)
open MasonOverlapSplit (Split canonical)
open StockEuclideanTransfer (trans self)
open RationalLinearBezout (swap)
open PairArithmetic SignedOrderCore

abbrev Row := List Int

structure Good (p : Row) where
  normal : Compact p
  squarefree : Squarefree p

private theorem unitEval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

def product_left_divides (p q : Row) : Divides p (product p q) :=
  ⟨1,by decide,q,fun k=>(scale_coeff _ _ _).trans (Int.one_mul _)⟩

def splitDivides {g r p : Row} (h : p=product g r) : Divides g p :=
  h.symm ▸ product_left_divides g r

def freeRight {d p q : Row} (D : Divides d q) (B : Bezout p q) : Bezout p d :=
  DerivativeQuotient.inheritBezoutClean (self p) D B

def freeLeft {d p q : Row} (D : Divides d p) (B : Bezout p q) : Bezout d q :=
  DerivativeQuotient.inheritBezoutClean D (self q) B

/-- The leftover left row is coprime to the *whole* original right row.
    This doesn't require that the right rows be mutually disjoint. -/
def residual_cross {p q : Row} (Q : Split p q) : Bezout Q.l q := by
  exact Eq.mp (congrArg (Bezout Q.l ·) Q.exactRight.symm)
    (MasonTagCoalesce.rightJoin (swap Q.gcdLeft) Q.leftRight)

def left_divisor {p q : Row} (Q : Split p q) : Divides Q.l p :=
  Eq.mp (congrArg (Divides Q.l ·) Q.exactLeft.symm)
    (MasonSquarefreeSplit.swapped (product_left_divides Q.g Q.l))

/-- Any independent line to the original source still holds for both
    of its pieces, via synthesized nonzero stock receipts. -/
def retain_guards {p q u : Row} (S : Split p q) (B : Bezout p u) :
    Bezout S.g u × Bezout S.l u :=
  ⟨freeLeft (splitDivides S.exactLeft) B,freeLeft (left_divisor S) B⟩

inductive Matches : List Row → List Row → Type where
  | nil : Matches [] []
  | cons {g q : Row} {gs qs : List Row} (D : Divides g q) (T : Matches gs qs) :
      Matches (g::gs) (q::qs)

def orderedProduct : List Row → Row
  | [] => [1]
  | g::gs => product g (orderedProduct gs)

structure Scan (p : Row) (qs : List Row) where
  left : Row
  goods : Good left
  removed : List Row
  pieces : Each Good removed
  remainderDivides : Divides left p
  allDivide : Each (Divides · p) removed
  finds : Matches removed qs
  disjoint : Pairwise removed
  disjointLeft : Each (Bezout left ·) removed
  avoids : Each (Bezout left ·) qs
  rebuild : ∀ x,eval x p=eval x (orderedProduct removed)*eval x left

/-- Scan the original right rows in order. All stock, pairwise and
    source relationships are computed and retained, not guessed. -/
def scan (p : Row) (P : Good p) : {qs : List Row} → Each Good qs → Scan p qs
  | [],_ => ⟨p,P,[],.nil,self p,.nil,.nil,.nil,.nil,.nil,
      fun x=>by change eval x p=eval x [1]*eval x p; rw [unitEval,Int.one_mul]⟩
  | q::qs,.cons Q more =>
    let S := canonical p q P.squarefree Q.squarefree P.normal Q.normal
    let A := scan S.l ⟨S.lc,S.leftFree⟩ more
    let D := left_divisor S
    let cross := freeLeft A.remainderDivides (swap S.gcdLeft)
    ⟨A.left,A.goods,S.g::A.removed,.cons ⟨S.gc,S.gcdFree⟩ A.pieces,
      trans A.remainderDivides D,
      .cons (splitDivides S.exactLeft) (A.allDivide.changePred (fun H=>trans H D)),
      .cons (splitDivides S.exactRight) A.finds,
      .cons (A.allDivide.changePred (fun H=>freeRight H S.gcdLeft)) A.disjoint,
      .cons cross A.disjointLeft,
      .cons (freeLeft A.remainderDivides (residual_cross S)) A.avoids,
      fun x=>by
        have H := congrArg (eval x) S.exactLeft
        rw [product_eval] at H
        change eval x p=eval x (product S.g (orderedProduct A.removed))*eval x A.left
        rw [product_eval,slide]
        exact H.trans (congrArg (eval x S.g*·) (A.rebuild x))⟩
termination_by structural qs more => more

theorem coefficient_rebuild {p : Row} {qs : List Row} (S : Scan p qs) (k : Nat) :
    ListDegree.coefficients p k =
      ListDegree.coefficients (product (orderedProduct S.removed) S.left) k :=
  eval_identifies _ _ (fun x=>(S.rebuild x).trans (product_eval _ _ _).symm) k

#print axioms residual_cross
#print axioms retain_guards
#print axioms scan
#print axioms coefficient_rebuild
end CoefficientPole.MasonSingleAcrossRoster

