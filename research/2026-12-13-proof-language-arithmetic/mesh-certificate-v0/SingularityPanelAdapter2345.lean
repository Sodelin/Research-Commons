import KnownDenominatorSingularity2340
import GeneratedRootCoverage2310
import ExactQuotientAdmission2325
set_option autoImplicit false
namespace CoefficientPole.SingularityPanelAdapter2345
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open RationalReduction2325 (Result residualDen Removable)
open RelationalTail (Family Supply Late)
open ReducedCompletionAgreement2330 (punctured)
open ReducedPoleGrowth2330 (Beyond)
open LocalQuotientClassification2335 (FiniteCompletion)
open NamedRootPanel2235 (Panel windows stock)
open WindowSlope (le)
open IntegerPseudoEuclid (Live)

structure Partition {p q : Row} (R : Result p q) (a b : Value) where
  poles : Row
  holes : Row
  polesLive : Live poles.num
  holesLive : Live holes.num
  poleExact : ∀ X : Family, RootAt poles a b X ↔ RootAt (residualDen R) a b X
  holeExact : ∀ X : Family, RootAt holes a b X ↔ Removable R a b X
  exhaustive : ∀ X : Family, RootAt q a b X ↔ RootAt poles a b X ∨ RootAt holes a b X
  disjoint : ∀ X : Family, RootAt poles a b X → RootAt holes a b X → False

structure Catalog {p q : Row} {R : Result p q} {a b : Value} (P : Partition R a b) where
  poles : Panel P.poles a b
  holes : Panel P.holes a b

def build {p q : Row} {R : Result p q} {a b : Value} (P : Partition R a b) (O : le a b) :
    Catalog P :=
  ⟨GeneratedRootCoverage2310.run (OriginalRootReduction2340.basisFromLive _ P.polesLive) a b O,
    GeneratedRootCoverage2310.run (OriginalRootReduction2340.basisFromLive _ P.holesLive) a b O⟩

def counts {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b} (C : Catalog P) :
    Nat × Nat := (stock C.poles,stock C.holes)

theorem exactCounts {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b} (C : Catalog P) :
    Nonempty (FiniteRootCardinality2235.Panel P.poles a b (counts C).1) ∧
    Nonempty (FiniteRootCardinality2235.Panel P.holes a b (counts C).2) :=
  ⟨FiniteRootCardinality2235.fromTree C.poles,FiniteRootCardinality2235.fromTree C.holes⟩

theorem covers {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b} (C : Catalog P)
    {X : Family} (D : RootAt q a b X) :
    (∃ w ∈ windows C.poles, RootAt P.poles w.1 w.2 X) ∨
    (∃ w ∈ windows C.holes, RootAt P.holes w.1 w.2 X) :=
  ((P.exhaustive X).mp D).elim (fun Z => .inl (NamedRootPanel2235.covers _ X Z))
    (fun Z => .inr (NamedRootPanel2235.covers _ X Z))

theorem neverBoth {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b} (C : Catalog P)
    {X : Family} {u v : Value × Value}
    (U : u∈windows C.poles) (V : v∈windows C.holes)
    (A : RootAt P.poles u.1 u.2 X) (B : RootAt P.holes v.1 v.2 X) : False :=
  P.disjoint X (NamedRootPanel2235.liftWindow C.poles U A) (NamedRootPanel2235.liftWindow C.holes V B)

theorem poleMeaning {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) (Q : Live q.num) (AB : CutAudit.lt a b) {X : Family} {w : Value × Value}
    (W : w∈windows C.poles) (Z : RootAt P.poles w.1 w.2 X) :
    Supply (punctured p q a b X) ∧
      (∀ M : Int, ∃ n, ∀ v, Late (punctured p q a b X) n v → Beyond M v) ∧
      ¬ FiniteCompletion (punctured p q a b X) := by
  have RZ := (P.poleExact X).mp (NamedRootPanel2235.liftWindow C.poles W Z)
  have F := ActualQuotientSingularity2330.actualPole R Q AB RZ
  exact ⟨F.1,F.2,fun ⟨_,S,_,E⟩ => EscapingNoCompletion2335.actualNoCompletion R Q AB RZ S E⟩

theorem holeMeaning {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) (Q : Live q.num) (AB : CutAudit.lt a b) {X : Family} {w : Value × Value}
    (W : w∈windows C.holes) (Z : RootAt P.holes w.1 w.2 X) :
    FiniteCompletion (punctured p q a b X) := by
  have H := (P.holeExact X).mp (NamedRootPanel2235.liftWindow C.holes W Z)
  exact LocalQuotientClassification2335.finiteOfTailApart R Q AB H.2.2.1.1 H.2.2.2

inductive Tag where | pole | hole
deriving DecidableEq

def display {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) : List (Tag × (Value × Value)) :=
  (windows C.poles).map (fun w => (.pole,w)) ++ (windows C.holes).map (fun w => (.hole,w))

theorem displayLength {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) : (display C).length = (counts C).1 + (counts C).2 := by
  simp [display,counts,NamedRootPanel2235.length]

theorem neverAliasAcross {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) (O : le a b)
    {X Y : Family} {u v : Value × Value}
    (U : u∈windows C.poles) (V : v∈windows C.holes)
    (A : RootAt P.poles u.1 u.2 X) (B : RootAt P.holes v.1 v.2 Y)
    (E : NamedGraph.Agree X Y) : False := by
  have X' := NamedRootPanel2235.liftWindow C.poles U A
  have Y' := NamedRootPanel2235.liftWindow C.holes V B
  exact P.disjoint Y (RootNameCongruence2320.transport P.poles a b O Y'.1.1 Y'.1.2.1 E X') Y'

theorem noPoleExactly {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) :
    (counts C).1=0 ↔ ¬PolynomialDecisionNamed2200.NamedRoot (residualDen R) a b := by
  rw [counts,NamedRootPanel2235.zeroCount]
  constructor
  · rintro H ⟨X,CX,Z⟩
    have W := (P.poleExact X).mpr ⟨CX,Z⟩
    exact H ⟨X,W.1,W.2⟩
  · rintro H ⟨X,CX,Z⟩
    have W := (P.poleExact X).mp ⟨CX,Z⟩
    exact H ⟨X,W.1,W.2⟩

theorem admissionExactly {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) (O : le a b) :
    (counts C).1=0 ↔ (ExactQuotientAdmission2325.run (residualDen R) a b O).admitted=true :=
  (noPoleExactly C).trans (ExactQuotientAdmission2325.exactAdmission _ a b O).symm

theorem wholeReducedFTC {p q : Row} {R : Result p q} {a b : Value} {P : Partition R a b}
    (C : Catalog P) (AB : CutAudit.lt a b) (H : (counts C).1=0) :
    let ns := MasonGuardPacket.coefficients (RationalReduction2325.residualNum R)
    RationalProgram.Result (QuotientPacket.slope ns (MasonGuardPacket.coefficients (residualDen R))) a b ∧
      ExactQuotientAdmission2325.EndpointLaw (residualDen R) a b ns := by
  have Z := (noPoleExactly C).mp H
  let G := PolynomialDecisionNamed2200.computedGuard (residualDen R) a b (SignedOrderCore.weak AB) Z
  exact ((ExactQuotientAdmission2325.transfers G.property (SignedOrderCore.weak AB)
    (MasonGuardPacket.coefficients (RationalReduction2325.residualNum R))).2.2) AB

#print axioms wholeReducedFTC
#print axioms neverAliasAcross
#print axioms admissionExactly
#print axioms build
#print axioms covers
#print axioms neverBoth
#print axioms exactCounts
#print axioms poleMeaning
#print axioms holeMeaning
end CoefficientPole.SingularityPanelAdapter2345
