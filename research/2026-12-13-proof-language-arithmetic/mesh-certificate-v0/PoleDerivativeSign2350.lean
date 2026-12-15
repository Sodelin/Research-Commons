import ComputedSingularityCatalog2345
import AlgebraicNameRead2340
import IntrinsicRootOrder2320
import ResidualPoleOrderCatalog2350
set_option autoImplicit false
namespace CoefficientPole.PoleDerivativeSign2350
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedDerivativeOrder2320 (derivativeRow)
open IntrinsicRootOrder2320 (OrderAt)
open AlgebraicNameRead2340 (PositiveTail NegativeTail)
open RelationalTail (Family)
open RationalReduction2325 (residualNum residualDen)
open WindowSlope (le)
open IntegerPseudoEuclid (Live)

def SignedTail (q : Row) (a b : Value) (X : Family) : Prop :=
  PositiveTail q a b X ∨ NegativeTail q a b X

theorem signOfNonzeroRead (p q : Row) (P : Live p.num)
    {a b : Value} (O : le a b) {X : Family}
    (D : RootAt p a b X) (N : ¬RootAt q a b X) :
    SignedTail q a b X :=
  (AlgebraicNameRead2340.signedRead p q O P D).resolve_left N

/-- At a retained denominator zero, the numerator and the first
    surviving formal denominator derivative both have quantitative
    signed tails at the same name. Not a side-of-pole limit theorem. -/
theorem signJet {p q : Row} (R : RationalReduction2325.Result p q) (Q : Live q.num)
    {a b : Value} (O : le a b) {X : Family} (D : RootAt (residualDen R) a b X)
    {n : Nat} (J : OrderAt (residualDen R) a b X n) :
    SignedTail (residualNum R) a b X ∧ SignedTail (derivativeRow (residualDen R) n) a b X := by
  have A := RationalReduction2325.retained R O D
  exact ⟨signOfNonzeroRead q _ Q O A.1 A.2,signOfNonzeroRead q _ Q O A.1 J.2⟩

theorem orderAndSign {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : Live q.num) (V : Live (residualDen R).num)
    {a b : Value} (O : le a b) {X : Family} (D : RootAt (residualDen R) a b X) :
    ∃ n, 0<n ∧ OrderAt (residualDen R) a b X n ∧
      SignedTail (residualNum R) a b X ∧ SignedTail (derivativeRow (residualDen R) n) a b X ∧
      ∀ m, OrderAt (residualDen R) a b X m → m=n := by
  let B := OriginalRootReduction2340.basisFromLive (residualDen R) V
  obtain ⟨n,H,_⟩ := (NamedRootLabels2315.exactLabel B O X).mp D
  have J := IntrinsicRootOrder2320.labelOrder B O H
  have K : 0<n := by obtain ⟨i,T,_⟩ := H; rw [←T]; exact Nat.succ_pos _
  obtain ⟨A,B⟩ := signJet R Q O D J
  exact ⟨n,K,J,A,B,fun _ L => IntrinsicRootOrder2320.unique L J⟩

theorem notBothSigns (q : Row) {a b : Value} (O : le a b) {X : Family}
    (C : NamedContinuity.Center a b X)
    (A : PositiveTail q a b X) (B : NegativeTail q a b X) : False := by
  obtain ⟨k,K,i,I⟩ := A
  obtain ⟨j,J,n,N⟩ := B
  obtain ⟨v,V⟩ := BernsteinLocalMargin2140.namedSupply (p:=q) O C (i+n)
  have L := I v (RelationalTail.lower_cutoff (Nat.le_add_right _ _) V)
  have R := N v (RelationalTail.lower_cutoff (Nat.le_add_left _ _) V)
  have P := SignedOrderCore.reflectPos K (Int.lt_of_lt_of_le v.pos L)
  have M := SignedOrderCore.reflectPos J (Int.lt_of_lt_of_le v.pos R)
  omega

theorem signedExactlyOne (q : Row) {a b : Value} (O : le a b) {X : Family}
    (C : NamedContinuity.Center a b X) (H : SignedTail q a b X) :
    (PositiveTail q a b X ∧ ¬ NegativeTail q a b X) ∨
    (NegativeTail q a b X ∧ ¬ PositiveTail q a b X) :=
  H.elim (fun P => Or.inl ⟨P,notBothSigns q O C P⟩)
    (fun N => Or.inr ⟨N,fun P => notBothSigns q O C P N⟩)

theorem catalogSigns {p q : Row} {Q : Live q.num} {a b : Value} {O : le a b}
    (e : ResidualPoleOrderCatalog2350.Entry p q Q a b O) {X : Family}
    (H : LabeledRootCatalog2320.TaggedRoot e X) :
    let R := RationalReduction2325.reduce p q Q
    let n := MultiplicityLedger2315.weight e.1
    SignedTail (residualNum R) a b X ∧ SignedTail (derivativeRow (residualDen R) n) a b X := by
  have B := (ResidualPoleOrderCatalog2350.tagged e H).2
  exact signJet (RationalReduction2325.reduce p q Q) Q O (B.2.2.1.1 0 B.2.1) B.2.2.1

#print axioms catalogSigns
#print axioms signedExactlyOne
#print axioms signOfNonzeroRead
#print axioms signJet
#print axioms orderAndSign
end CoefficientPole.PoleDerivativeSign2350
