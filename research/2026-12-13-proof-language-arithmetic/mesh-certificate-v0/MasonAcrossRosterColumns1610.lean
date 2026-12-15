import MasonSingleAcrossRoster1610
set_option autoImplicit false
namespace CoefficientPole.MasonSingleAcrossRoster
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Bezout)
open MasonOverlapSplit (canonical)
open IntegerRowArithmetic (product)

def rightRows (p : Row) (P : Good p) : {qs : List Row} → Each Good qs → List Row
  | [],_ => []
  | q::qs,.cons Q more =>
    let S := canonical p q P.squarefree Q.squarefree P.normal Q.normal
    S.r::rightRows S.l ⟨S.lc,S.leftFree⟩ more

/-- The same deterministic scan simultaneously checks the entire
    opposite roster's exact aligned split, not just left reconstruction. -/
inductive Columns : List Row → List Row → List Row → Type where
  | nil : Columns [] [] []
  | cons {g r q : Row} {gs rs qs : List Row}
      (eq : q=product g r) (G : Good g) (R : Good r) (sep : Bezout g r)
      (tail : Columns gs rs qs) : Columns (g::gs) (r::rs) (q::qs)

def right_exact (p : Row) (P : Good p) : {qs : List Row} → (T : Each Good qs) →
    Columns (scan p P T).removed (rightRows p P T) qs
  | [],.nil => .nil
  | q::qs,.cons Q more =>
    let S := canonical p q P.squarefree Q.squarefree P.normal Q.normal
    .cons S.exactRight ⟨S.gc,S.gcdFree⟩ ⟨S.rc,S.rightFree⟩ S.gcdRight
      (right_exact S.l ⟨S.lc,S.leftFree⟩ more)

def interleave {gs rs qs : List Row} : Columns gs rs qs → List Row
  | .nil => []
  | .cons (g:=g) (r:=r) _ _ _ _ T => g::r::interleave T

private def rightPart {q g r : Row} (e : q=product g r) :
    StockPolynomialPacking.Divides r q :=
  Eq.mp (congrArg (StockPolynomialPacking.Divides r ·) e.symm)
    (MasonSquarefreeSplit.swapped (product_left_divides g r))

/-- Each outside line remains a line against *both* parts of every
    right input after the scan. -/
def preserveEach {u : Row} {gs rs qs : List Row} (T : Columns gs rs qs) :
    Each (Bezout u ·) qs → Each (Bezout u ·) (interleave T) :=
  match T with
  | .nil => fun _=>.nil
  | .cons e _ _ _ more => fun
    | .cons H t => .cons (freeRight (splitDivides e) H) (.cons (freeRight (rightPart e) H) (preserveEach more t))

/-- If original right rows are pairwise coprime, replacing every one by
    its two actual parts gives pairwise coprimality of the entire result. -/
def columns_pairwise {gs rs qs : List Row} (T : Columns gs rs qs) :
    Pairwise qs → Pairwise (interleave T) :=
  match T with
  | .nil => fun _=>.nil
  | .cons e _ _ cross more => fun
    | .cons H t => 
      let g := preserveEach more (H.changePred (fun h=>freeLeft (splitDivides e) h))
      let r := preserveEach more (H.changePred (fun h=>freeLeft (rightPart e) h))
      .cons (.cons cross g) (.cons r (columns_pairwise more t))

#print axioms right_exact
#print axioms preserveEach
#print axioms columns_pairwise
end CoefficientPole.MasonSingleAcrossRoster
