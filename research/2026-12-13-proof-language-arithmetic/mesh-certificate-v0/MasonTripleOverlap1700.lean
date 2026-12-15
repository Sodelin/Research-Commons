import MasonCommonRosterLattice1700
set_option autoImplicit false
namespace CoefficientPole.MasonTripleOverlap
open MasonSingleAcrossRoster (Row Good)
open MasonNestedPairwise (Each Pairwise)
open MasonBasisProperties (Compact)
open StockSparseBasis (Entry taggedProduct)
open MasonOuterWeights (Weights fromEntries from_entries rows_exact entries)
open MasonOverlapMeetJoin (pairs relabel)
open MasonOverlapSideViews (L R left_coeff right_coeff)
open MasonWeightedDivisibility (powered)
open ListDegree (coefficients)
open MasonCompactReport (Output compute)
open MasonContentDivisibilities (actualGoods)
open MasonSignedContentReadout (signed)
open IntegerRowArithmetic (scale scale_coeff)

structure Triple (es fs gs : List Entry) where
  rows : List Row
  good : Each Good rows
  separated : Pairwise rows
  a : Weights rows
  b : Weights rows
  c : Weights rows
  leftExact : ∀ k, coefficients (powered a) k=coefficients (taggedProduct es) k
  midExact : ∀ k, coefficients (powered b) k=coefficients (taggedProduct fs) k
  rightExact : ∀ k, coefficients (powered c) k=coefficients (taggedProduct gs) k

def normal {rs : List Row} : Each Good rs → Each Compact rs
  | .nil => .nil
  | .cons A B => .cons A.normal (normal B)

/-- Two actual refinements give one shared physical roster for all three
    inputs. The second exact trace is traversed with two distinct left
    weight vectors, preserving each original exponent separately. -/
def refineTriple (es fs gs : List Entry)
    (A : Each Good (es.map Prod.snd)) (B : Each Good (fs.map Prod.snd))
    (C : Each Good (gs.map Prod.snd)) (Ap : Pairwise (es.map Prod.snd))
    (Bp : Pairwise (fs.map Prod.snd)) (Cp : Pairwise (gs.map Prod.snd)) : Triple es fs gs := by
  let T := MasonOuterOverlap.compile A B Ap Bp
  let U := MasonOuterOverlap.compile T.good C T.separated Cp
  let J := pairs T.trace (fromEntries es) (fromEntries fs)
  let La := relabel L J
  let Lb := relabel R J
  let Rc := fromEntries gs
  let Ja := pairs U.trace La Rc
  let Jb := pairs U.trace Lb Rc
  refine ⟨U.rows,U.good,U.separated,relabel L Ja,relabel L Jb,relabel R Ja,?_,?_,?_⟩
  · intro k
    exact (left_coeff U.trace La Rc k).trans ((left_coeff T.trace (fromEntries es) (fromEntries fs) k).trans
      (congrArg (fun e=>coefficients (taggedProduct e) k) (from_entries es)))
  · intro k
    exact (left_coeff U.trace Lb Rc k).trans ((right_coeff T.trace (fromEntries es) (fromEntries fs) k).trans
      (congrArg (fun e=>coefficients (taggedProduct e) k) (from_entries fs)))
  · intro k
    exact (right_coeff U.trace La Rc k).trans
      (congrArg (fun e=>coefficients (taggedProduct e) k) (from_entries gs))

def actual {p q r : List Int} {A : Output p} {B : Output q} {C : Output r}
    (P : compute p=some A) (Q : compute q=some B) (R : compute r=some C) : Triple A.entries B.entries C.entries :=
  refineTriple _ _ _ (actualGoods P) (actualGoods Q) (actualGoods R) A.pairwise B.pairwise C.pairwise

structure Reconstruct {p q r : List Int} {es fs gs : List Entry} (T : Triple es fs gs) where
  left : ∀ k, coefficients p k=coefficients (scale (signed p) (powered T.a)) k
  mid : ∀ k, coefficients q k=coefficients (scale (signed q) (powered T.b)) k
  right : ∀ k, coefficients r k=coefficients (scale (signed r) (powered T.c)) k

def actual_exact {p q r : List Int} {A : Output p} {B : Output q} {C : Output r}
    (P : compute p=some A) (Q : compute q=some B) (R : compute r=some C) :
    Reconstruct (p:=p) (q:=q) (r:=r) (actual P Q R) := by
  let T := actual P Q R
  refine ⟨fun k=>?_,fun k=>?_,fun k=>?_⟩
  · exact (A.identity k).trans ((scale_coeff _ _ _).trans
      ((congrArg (signed p*·) (T.leftExact k).symm).trans (scale_coeff _ _ _).symm))
  · exact (B.identity k).trans ((scale_coeff _ _ _).trans
      ((congrArg (signed q*·) (T.midExact k).symm).trans (scale_coeff _ _ _).symm))
  · exact (C.identity k).trans ((scale_coeff _ _ _).trans
      ((congrArg (signed r*·) (T.rightExact k).symm).trans (scale_coeff _ _ _).symm))

#print axioms refineTriple
#print axioms actual
#print axioms actual_exact
end CoefficientPole.MasonTripleOverlap
