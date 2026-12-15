import OriginalRootReduction2340
import MasonRawNestedDifference1440
set_option autoImplicit false
namespace CoefficientPole.SingularitySupportCatalog2345
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardBezout (intRow)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read)
open NamedRootUniquenessInterface2225 (RootAt root_transfer)
open NamedDerivativeOrder2320 (arbitraryStock)
open NamedMultiplicity2315 (TailAway coprime_tailAway coprime_disjoint divisor_root)
open OriginalRootReduction2340 (basisFromLive squarefree_live residualVsWhole)
open RationalReduction2325 (quotient peelRoot rootNotApart)
open ResidualNumeratorApart2330 (stockTail)
open IntegerPseudoEuclid (Live combine)
open StockPolynomialPacking (Bezout)
open RelationalTail (Family)
open WindowSlope (le)

def rod (q : Row) (Q : Live q.num) : Row := support (basisFromLive q Q)

theorem rod_squarefree (q : Row) (Q : Live q.num) : StockSquarefree.Squarefree (rod q Q).num :=
  MasonSupportBezout.squarefreeProduct (basisFromLive q Q).pairwise (basisFromLive q Q).squarefree

def retainedRow (q : Row) (Q : Live q.num) (t : Row) : Row :=
  intRow (combine (rod q Q).num t.num).row

private def receipts (q : Row) (Q : Live q.num) (t : Row) :=
  ActualStockGcd.common_receipts (rod q Q).num t.num

def holeRow (q : Row) (Q : Live q.num) (t : Row) : Row :=
  intRow (receipts q Q t).1.q

theorem retained_live (q : Row) (Q : Live q.num) (t : Row) :
    Live (retainedRow q Q t).num :=
  IntegerPseudoEuclid.combine_live _ _ (.inl (squarefree_live _ (rod_squarefree q Q)))

theorem hole_live (q : Row) (Q : Live q.num) (t : Row) : Live (holeRow q Q t).num :=
  let L := StockQuotientDegree.recover (receipts q Q t).1 (squarefree_live _ (rod_squarefree q Q))
  ⟨L.quotient, L.quotientExact.2⟩

theorem retained_squarefree (q : Row) (Q : Live q.num) (t : Row) :
    StockSquarefree.Squarefree (retainedRow q Q t).num :=
  StockSquarefree.clean_guard (StockNestedDifference.factorWitness
    (receipts q Q t).1 (rod_squarefree q Q))

theorem hole_squarefree (q : Row) (Q : Live q.num) (t : Row) :
    StockSquarefree.Squarefree (holeRow q Q t).num :=
  StockSquarefree.clean_guard (StockNestedDifference.factorWitness
    (MasonSquarefreeSplit.swapped (receipts q Q t).1) (rod_squarefree q Q))

def pairCoprime (q : Row) (Q : Live q.num) (t : Row) :
    Bezout (retainedRow q Q t).num (holeRow q Q t).num :=
  MasonSquarefreeSplit.split_coprime (receipts q Q t).1 (rod_squarefree q Q)

def holeTargetCoprime (q : Row) (Q : Live q.num) (t : Row) :
    Bezout (holeRow q Q t).num t.num :=
  residualVsWhole (rod q Q).num t.num (rod_squarefree q Q)

private theorem sw (x y : Value) :
    AdjacentSplice.Same (RealLinear.mul x y) (RealLinear.mul y x) := by
  simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]

theorem disjoint (q : Row) (Q : Live q.num) (t : Row) {a b : Value} (O : le a b)
    {X : Family} (G : RootAt (retainedRow q Q t) a b X)
    (H : RootAt (holeRow q Q t) a b X) : False :=
  coprime_disjoint (pairCoprime q Q t) O G H

theorem exhaustive (q : Row) (Q : Live q.num) (t : Row) {a b : Value} (O : le a b)
    {X : Family} (Z : RootAt q a b X) :
    RootAt (retainedRow q Q t) a b X ∨ RootAt (holeRow q Q t) a b X := by
  have S : RootAt (rod q Q) a b X := (root_transfer (basisFromLive q Q) a b X).mpr Z
  let D := quotient (p:=rod q Q) (receipts q Q t).1
  rcases coprime_tailAway (pairCoprime q Q t) O Z.1 with G | H
  · exact .inr ((arbitraryStock D.quotient).mp
      (peelRoot (fun x => AdjacentSplice.same_trans (MasonGuardRational.literal D x) (sw _ _)) S G))
  · exact .inl (peelRoot (MasonGuardRational.literal D) S (stockTail D.quotient H))

theorem hole_to_targetAway (q : Row) (Q : Live q.num) (t : Row)
    {a b : Value} (O : le a b) {X : Family} (H : RootAt (holeRow q Q t) a b X) :
    TailAway t a b X :=
  stockTail t ((coprime_tailAway (holeTargetCoprime q Q t) O H.1).resolve_left
    (rootNotApart O H))

theorem retained_iff (q : Row) (Q : Live q.num) (t : Row) {a b : Value} (O : le a b)
    {X : Family} :
    RootAt (retainedRow q Q t) a b X ↔ RootAt q a b X ∧ RootAt t a b X := by
  constructor
  · intro G
    exact ⟨(root_transfer (basisFromLive q Q) a b X).mp
      (RationalReduction2325.factorRoot (MasonGuardRational.literal
        (quotient (p:=rod q Q) (receipts q Q t).1)) G),
      RationalReduction2325.factorRoot (MasonGuardRational.literal
        (quotient (p:=t) (receipts q Q t).2)) G⟩
  · rintro ⟨Z,T⟩
    exact (exhaustive q Q t O Z).resolve_right
      (fun H => rootNotApart O T (hole_to_targetAway q Q t O H))

theorem hole_iff (q : Row) (Q : Live q.num) (t : Row) {a b : Value} (O : le a b)
    {X : Family} :
    RootAt (holeRow q Q t) a b X ↔ RootAt q a b X ∧ TailAway t a b X := by
  constructor
  · intro H
    let D := quotient (p:=rod q Q) (receipts q Q t).1
    have S := RationalReduction2325.factorRoot
      (fun x => AdjacentSplice.same_trans (MasonGuardRational.literal D x) (sw _ _))
      ((arbitraryStock D.quotient).mpr H)
    exact ⟨(root_transfer (basisFromLive q Q) a b X).mp S, hole_to_targetAway q Q t O H⟩
  · rintro ⟨Z,A⟩
    exact (exhaustive q Q t O Z).resolve_left
      (fun G => rootNotApart O ((retained_iff q Q t O).mp G).2 A)

#print axioms retainedRow
#print axioms holeRow
#print axioms retained_live
#print axioms hole_live
#print axioms retained_squarefree
#print axioms hole_squarefree
#print axioms pairCoprime
#print axioms holeTargetCoprime
#print axioms exhaustive
#print axioms disjoint
#print axioms retained_iff
#print axioms hole_iff
end CoefficientPole.SingularitySupportCatalog2345
