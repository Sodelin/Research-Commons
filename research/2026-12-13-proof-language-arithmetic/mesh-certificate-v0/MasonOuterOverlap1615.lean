import MasonAcrossRosterColumns1610
set_option autoImplicit false
namespace CoefficientPole.MasonOuterOverlap
open MasonSingleAcrossRoster
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Bezout)

def rightGood {gs rs qs : List Row} : Columns gs rs qs → Each Good rs
  | .nil => .nil
  | .cons _ _ R _ t => .cons R (rightGood t)

def keepRight {u : Row} {gs rs qs : List Row} (T : Columns gs rs qs) :
    Each (Bezout u ·) qs → Each (Bezout u ·) rs :=
  match T with
  | .nil => fun _=>.nil
  | .cons e _ _ _ more => fun
    | .cons H t => .cons (freeRight (MasonSquarefreeSplit.swapped (product_left_divides _ _))
        (e ▸ H)) (keepRight more t)

def keepCommon {u : Row} {gs rs qs : List Row} (T : Columns gs rs qs) :
    Each (Bezout u ·) qs → Each (Bezout u ·) gs :=
  match T with
  | .nil => fun _=>.nil
  | .cons e _ _ _ more => fun
    | .cons H t => .cons (freeRight (splitDivides e) H) (keepCommon more t)

private def asRight {q g r : Row} (e : q= IntegerRowArithmetic.product g r) :
    StockPolynomialPacking.Divides r q :=
  Eq.mp (congrArg (StockPolynomialPacking.Divides r ·) e.symm)
    (MasonSquarefreeSplit.swapped (product_left_divides g r))

def rightPairwise {gs rs qs : List Row} (T : Columns gs rs qs) :
    Pairwise qs → Pairwise rs :=
  match T with
  | .nil => fun _=>.nil
  | .cons e _ _ _ more => fun
    | .cons E p => .cons
      (keepRight more (E.changePred (fun h=>freeLeft (asRight e) h)))
      (rightPairwise more p)

private def joinEach {F G H : Row → Type}
    (f : {p : Row} → F p → G p → H p) :
    {xs : List Row} → Each F xs → Each G xs → Each H xs
  | _,.nil,_ => .nil
  | _,.cons a atail,.cons b btail => .cons (f a b) (joinEach f atail btail)

def commonRight {gs rs qs : List Row} (T : Columns gs rs qs) :
    Pairwise qs → Each (fun g=>Each (Bezout g ·) rs) gs :=
  match T with
  | .nil => fun _=>.nil
  | .cons e _ _ sep more => fun
    | .cons E p =>
      .cons (.cons sep (keepRight more (E.changePred (fun h=>freeLeft (splitDivides e) h))))
        (joinEach (fun b t=>.cons (RationalLinearBezout.swap b) t)
          (keepCommon more (E.changePred (fun h=>freeLeft (asRight e) h)))
          (commonRight more p))

private def eachAppend {F : Row → Type} {a b : List Row} :
    Each F a → Each F b → Each F (a++b)
  | .nil,t => t
  | .cons h t,r => .cons h (eachAppend t r)

private def pairAppend {a b : List Row} :
    Pairwise a → Pairwise b → Each (fun f=>Each (Bezout f ·) b) a → Pairwise (a++b)
  | .nil,p,_ => p
  | .cons h t,p,.cons X xs => .cons (eachAppend h X) (pairAppend t p xs)

inductive Trace : List Row → List Row → List Row → Type where
  | done (rs : List Row) : Trace [] rs rs
  | step {p : Row} {ps rs rr final : List Row}
      (S : Scan p rs) (C : Columns S.removed rr rs) (more : Trace ps rr final) :
      Trace (p::ps) rs (S.left::S.removed++final)

structure Refined (a b : List Row) where
  rows : List Row
  good : Each Good rows
  separated : Pairwise rows
  safeguarded : ∀ u,Each (Bezout u ·) a → Each (Bezout u ·) b → Each (Bezout u ·) rows
  trace : Trace a b rows

/-- Finite all-left × evolving-right scan. Unlike an assumption-level
    normal form, every split is the computed normalized gcd; the
    trace preserves literal row reconstruction at each occurrence. -/
def compile {a b : List Row} (A : Each Good a) (B : Each Good b)
    (Pa : Pairwise a) (Pb : Pairwise b) : Refined a b :=
  match A,Pa with
  | .nil,.nil => ⟨b,B,Pb,fun _ _ H=>H,.done b⟩
  | .cons (x:=p) (xs:=ps) P more,.cons H tail =>
    let S := MasonSingleAcrossRoster.scan p P B
    let C := right_exact p P B
    let U := compile more (rightGood C) tail (rightPairwise C Pb)
    let leftSide := H.changePred (fun h=>freeLeft S.remainderDivides h)
    let rightSide := keepRight C S.avoids
    let leftCross : Each (fun g=>Each (Bezout g ·) ps) S.removed :=
      S.allDivide.changePred (J:=fun g=>Each (Bezout g ·) ps)
        (fun {g} D=>H.changePred (J:=fun u=>Bezout g u) (fun h=>freeLeft D h))
    let rightCross := commonRight C Pb
    let over := joinEach (fun {g} a b=>U.safeguarded g a b) leftCross rightCross
    ⟨S.left::S.removed++U.rows,.cons S.goods (eachAppend S.pieces U.good),
      .cons (eachAppend S.disjointLeft (U.safeguarded S.left leftSide rightSide))
        (pairAppend S.disjoint U.separated over),
      fun u L R=>match L with
        | .cons root tail =>
          .cons (freeRight S.remainderDivides root)
            (eachAppend (S.allDivide.changePred (fun D=>freeRight D root))
              (U.safeguarded u tail (keepRight C R))),
      .step S C U.trace⟩
termination_by structural A

#print axioms rightPairwise
#print axioms commonRight
#print axioms compile
end CoefficientPole.MasonOuterOverlap
