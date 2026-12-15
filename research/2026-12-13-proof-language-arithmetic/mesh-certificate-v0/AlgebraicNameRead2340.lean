import GeneratedRootCoverage2310
import NamedDerivativeOrder2320
import RootNameCongruence2320
import RationalReduction2325
set_option autoImplicit false
namespace CoefficientPole.AlgebraicNameRead2340
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardBezout (intRow)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedMultiplicity2315 (TailAway divisor_root)
open MasonLiteralRationalLcm (QDiv fromStocked)
open NamedContinuity (Center)
open RelationalTail (Family Late)
open BernsteinLocalMargin2140 (namedImage NamedAway)
open WindowSlope (le)
open PoleFixture (In)
open RationalProgram (Away)
open IntegerRowArithmetic (product)

theorem tailTransfer (q : Row) {a b c d : Value} (CD : le c d)
    (I : ∀ x, In c d x → In a b x) {X : Family} (XAB : Center a b X) (XCD : Center c d X)
    (E : TailAway q c d X) : TailAway q a b X := by
  obtain ⟨k,K,n,N⟩ := E
  obtain ⟨j,J⟩ := LayerNamedMultiplicity2315.awayStable
    (BernsteinLocalMargin2140.namedCauchy (p:=q) XAB) K
  obtain ⟨u,U⟩ := BernsteinLocalMargin2140.namedSupply (p:=q) CD XCD (n+j)
  have UU : Late (namedImage q a b X) j u := by
    obtain ⟨t,T,x,W,C,E⟩ := U
    exact ⟨t,Nat.le_trans (Nat.le_add_left _ _) T,x,I x W,C,E⟩
  exact ⟨_,Int.mul_pos (by decide) K,j,J _ UU
    (N _ (RelationalTail.lower_cutoff (Nat.le_add_right _ _) U))⟩

theorem usingPanel (p q h : Row) {a b : Value}
    (F : QDiv p h) (G : QDiv q h) (T : NamedRootPanel2235.Panel h a b)
    {X : Family} (P : RootAt p a b X) :
    RootAt q a b X ∨ TailAway q a b X := by
  have H := divisor_root F P
  obtain ⟨w,W,Z⟩ := NamedRootPanel2235.covers T X H
  have bounds := NamedRootPanel2235.windowBounds T w W
  have CD := bounds.2.1
  have inclusion (x : Value) (X : In w.1 w.2 x) : In a b x :=
    ⟨BernsteinDyadicCenter2155.trans bounds.1 X.1,BernsteinDyadicCenter2155.trans X.2 bounds.2.2⟩
  obtain ⟨Y,HY,U⟩ := NamedRootPanel2235.allIsolated T w W
  rcases PolynomialDecisionNamed2200.guardOrZeroWith PolynomialDecisionNamed2200.exactZeroBridge
    PolynomialDecisionNamed2200.exactBoundedBridge q w.1 w.2 CD with ⟨k,K,A⟩|⟨Q,QW,QZ⟩
  · exact .inr (tailTransfer q CD inclusion P.1 Z.1 (by
      obtain ⟨n,N⟩ := A X Z.1
      exact ⟨k,K,n,fun y V => (BernsteinLocalMargin2140.zeroSep k y).mp (N y V)⟩))
  · have UQ := U Q (divisor_root G ⟨QW,QZ⟩)
    have UX := U X Z
    have EQ := NamedGraph.trans HY.1.1 ⟨UQ.2,UQ.1⟩ UX
    have T' := RootNameCongruence2320.transport q w.1 w.2 CD Z.1.1 Z.1.2.1 EQ ⟨QW,QZ⟩
    exact .inl ((NamedRootWindow2230.root_iff q a b w.1 w.2 X inclusion
      (NamedRootPanel2235.ordered T) CD P.1 Z.1).mpr T')

theorem algebraicRead (p q : Row) {a b : Value} (AB : le a b)
    (L : IntegerPseudoEuclid.Live p.num) {X : Family} (P : RootAt p a b X) :
    RootAt q a b X ∨ TailAway q a b X := by
  cases MasonBasisCoverage.classify q.num with
  | identicallyZero _ E =>
    exact .inl (GeneratedRootCoverage2310.zeroEveryName q a b AB
      (MasonBasisCoverage.allZeroReads q E) X P.1)
  | nonzero n N _ _ =>
    have Q : IntegerPseudoEuclid.Live q.num := ⟨n,((ListDegree.last_exact _ _).mp N).2⟩
    let h := intRow (product p.num q.num)
    have V : IntegerPseudoEuclid.Live h.num := MasonGaussClose.live_product L Q
    obtain ⟨T,_,_⟩ := GeneratedRootCoverage2310.finiteWhenNonzero h a b AB V
    have F : QDiv p h := fromStocked (MasonSingleAcrossRoster.product_left_divides p.num q.num)
    have G : QDiv q h := fromStocked (MasonSquarefreeSplit.swapped
      (MasonSingleAcrossRoster.product_left_divides p.num q.num))
    exact usingPanel p q h F G T P

theorem exclusive (p q : Row) {a b : Value} (AB : le a b) (L : IntegerPseudoEuclid.Live p.num)
    {X : Family} (P : RootAt p a b X) :
    (RootAt q a b X ∧ ¬TailAway q a b X) ∨ (TailAway q a b X ∧ ¬RootAt q a b X) :=
  (algebraicRead p q AB L P).elim (fun H => Or.inl ⟨H,RationalReduction2325.rootNotApart AB H⟩)
    (fun H => Or.inr ⟨H,fun R => RationalReduction2325.rootNotApart AB R H⟩)


def PositiveTail (q : Row) (a b : Value) (X : Family) : Prop :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ y, Late (namedImage q a b X) n y → y.d≤k*y.v

def NegativeTail (q : Row) (a b : Value) (X : Family) : Prop :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ y, Late (namedImage q a b X) n y → y.d≤k*(-y.v)

theorem orientTail (q : Row) {a b : Value} (AB : le a b) {X : Family} (C : Center a b X)
    (A : TailAway q a b X) : PositiveTail q a b X ∨ NegativeTail q a b X := by
  obtain ⟨k,K,n,N⟩ := A
  have KK : 0<2*k := Int.mul_pos (by decide) K
  obtain ⟨j,J⟩ := BernsteinLocalMargin2140.namedCauchy (p:=q) C (2*k) KK
  obtain ⟨u,U⟩ := BernsteinLocalMargin2140.namedSupply (p:=q) AB C (n+j)
  have E := (BernsteinLocalMargin2140.zeroSep k u).mpr
    (N u (RelationalTail.lower_cutoff (Nat.le_add_right _ _) U))
  have V := RelationalTail.lower_cutoff (Nat.le_add_left _ _) U
  rcases E with E|E
  · refine .inl ⟨2*k,KK,j,fun y Y => ?_⟩
    have T := (RelationalTail.split E y).resolve_right (J u y V Y)
    change 1*y.d ≤ (2*k)*(y.v*1-0*y.d) at T
    simpa only [Int.mul_one,Int.one_mul,Int.zero_mul,Int.sub_zero] using T
  · refine .inr ⟨2*k,KK,j,fun y Y => ?_⟩
    have T := (RelationalTail.split E y).resolve_left (J y u Y V)
    change y.d*1 ≤ (2*k)*(0*y.d-y.v*1) at T
    simpa only [Int.mul_one,Int.zero_mul,Int.zero_sub] using T

theorem signedRead (p q : Row) {a b : Value} (AB : le a b)
    (L : IntegerPseudoEuclid.Live p.num) {X : Family} (P : RootAt p a b X) :
    RootAt q a b X ∨ PositiveTail q a b X ∨ NegativeTail q a b X :=
  (algebraicRead p q AB L P).elim Or.inl (fun H => .inr (orientTail q AB P.1 H))

#print axioms signedRead
#print axioms tailTransfer
#print axioms usingPanel
#print axioms algebraicRead
#print axioms exclusive
end CoefficientPole.AlgebraicNameRead2340
