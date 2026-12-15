import LocalHoleNotGlobal2335
import LocalQuotientClassification2335
set_option autoImplicit false
namespace CoefficientPole.RepresentativeReceipt2340
open ModulusZone (Value)
open RelationalTail (Family)
open MovingWindow (atom)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open BernsteinLocalMargin2140 (namedImage namedCauchy)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedMultiplicity2315 (TailAway)
open WindowSlope (le)

inductive Receipt (p : Row) (a b : Value) (X : Family) where
  | root (Z : RootAt p a b X)
  | apart (A : TailAway p a b X)

def branch {p : Row} {a b : Value} {X : Family} : Receipt p a b X → Bool
  | .root _ => true
  | .apart _ => false

theorem root_of_rep (p : Row) (a b t : Value) (X : Family)
    (C : Center a b X) (E : Agree X (constant t)) (Z : (read p t).v=0) :
    RootAt p a b X := by
  have I := QuadraticIrrationalAudit2230.rational_agree_in C E
  refine ⟨C,BernsteinConstantZero2200.agree_of_cofinal_alias (namedCauchy C) _ ?_⟩
  intro n
  refine ⟨read p t,⟨n,Nat.le_refl _,t,I,NamedContinuity.close_of_agree E (SignedOrderCore.positive n),rfl⟩,?_⟩
  change (read p t).v*1=0*(read p t).d
  rw [Z,Int.zero_mul,Int.zero_mul]

theorem apart_of_rep (p : Row) (a b t : Value) (X : Family)
    (C : Center a b X) (E : Agree X (constant t)) (Z : (read p t).v≠0) :
    TailAway p a b X := by
  let k := (read p t).d
  have K : 0<k := (read p t).pos
  have A : RationalProgram.Away k (read p t) := by
    have P (v : Int) (V : 1≤v) : k ≤ k*v := by
      simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left V (Int.le_of_lt K)
    by_cases T : (read p t).v<0
    · exact .inr (P _ (by omega))
    · exact .inl (P _ (by omega))
  have I := QuadraticIrrationalAudit2230.rational_agree_in C E
  obtain ⟨m,M,H⟩ := NamedRootLocation2230.fromAway p I K A
  have KK : 0<2*k := Int.mul_pos (by decide) K
  have MM : 0<2*m := Int.mul_pos (by decide) M
  have W := NamedContinuity.close_of_agree (show Agree (constant t) X from ⟨E.2,E.1⟩) MM
  refine ⟨2*k,KK,(2*m).toNat,?_⟩
  rintro _ ⟨i,J,x,P,B,rfl⟩
  have L : 2*m≤(i:Int)+1 := by omega
  obtain ⟨n,N⟩ := NamedContinuity.join C.1 W (NamedContinuity.clip MM L B)
  exact H x P (N t x ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩)

/-- The actual branch test reads a trusted rational representative. There is
    no test for equality with an arbitrary supplied Cauchy name here. -/
def decideAtRep (p : Row) (a b t : Value) (X : Family)
    (C : Center a b X) (E : Agree X (constant t)) : Receipt p a b X :=
  if Z : (read p t).v=0 then .root (root_of_rep p a b t X C E Z)
  else .apart (apart_of_rep p a b t X C E Z)

theorem sound {p : Row} {a b : Value} {X : Family} (R : Receipt p a b X) :
    RootAt p a b X ∨ TailAway p a b X :=
  match R with | .root H => .inl H | .apart H => .inr H

theorem branchExact (p : Row) (a b t : Value) (X : Family)
    (C : Center a b X) (E : Agree X (constant t)) :
    branch (decideAtRep p a b t X C E)=true ↔ (read p t).v=0 := by
  unfold decideAtRep
  split <;> simp_all [branch]

open LocalHoleNotGlobal2335 (p q Q R a g h P)
open RationalReduction2325 (residualDen)

def centerHole : Center a g (constant h) := LocalHoleNotGlobal2335.globalOriginalRoot.1
def centerPole : Center a g (constant P) := LocalHoleNotGlobal2335.poleOnGlobal.1
def autoHole := decideAtRep (residualDen R) a g h (constant h) centerHole ⟨centerHole.2.1,centerHole.2.1⟩
def autoPole := decideAtRep (residualDen R) a g P (constant P) centerPole ⟨centerPole.2.1,centerPole.2.1⟩

theorem autoBranches : branch autoHole=false ∧ branch autoPole=true := by decide

theorem autoHoleCompletion :
    LocalQuotientClassification2335.FiniteCompletion (ReducedCompletionAgreement2330.punctured p q a g (constant h)) := by
  cases E : autoHole with
  | root Z =>
    have B := autoBranches.1
    simp [E,branch] at B
  | apart A =>
    exact LocalQuotientClassification2335.finiteOfTailApart R Q (by decide) centerHole A

theorem autoPoleNoCompletion :
    ¬LocalQuotientClassification2335.FiniteCompletion (ReducedCompletionAgreement2330.punctured p q a g (constant P)) := by
  cases E : autoPole with
  | root Z =>
    rintro ⟨G,S,_,A⟩
    exact EscapingNoCompletion2335.actualNoCompletion R Q (by decide) Z S A
  | apart H =>
    have B := autoBranches.2
    simp [E,branch] at B

#print axioms decideAtRep
#print axioms branchExact
#print axioms autoBranches
#print axioms autoHoleCompletion
#print axioms autoPoleNoCompletion
end CoefficientPole.RepresentativeReceipt2340
