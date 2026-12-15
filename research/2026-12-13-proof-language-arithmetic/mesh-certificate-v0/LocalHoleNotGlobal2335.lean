import ActualQuotientSingularity2330
import ComputedHoleFixture2325
import HybridExact2205
set_option autoImplicit false
set_option maxRecDepth 10000
namespace CoefficientPole.LocalHoleNotGlobal2335
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MovingWindow (atom)
open RationalReduction2325 (reduce residualNum residualDen)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedGraph (Agree constant)
open BernsteinLocalMargin2140 (NamedAway rationalCenter)
open MasonGuardPacket (coefficients)
open ReducedCompletionAgreement2330 (punctured reduced)
open PolynomialDecisionNamed2200 (NamedRoot)

def p : Row := CancelledHoleAudit2325.oldDen
def q : Row := ⟨[2,-3,1],1,by decide⟩
def Q : IntegerPseudoEuclid.Live q.num := ⟨2,by decide⟩
def R := reduce p q Q
def a := atom 0
def h := atom 1
def b : Value := ⟨3,2,by decide⟩
def g := atom 3
def P := atom 2

theorem reducedValues :
    (read R.common h).v=0 ∧ (read (residualDen R) h).v≠0 ∧
    (read R.common P).v≠0 ∧ (read (residualDen R) P).v=0 ∧
    (read (residualNum R) P).v≠0 := by decide

theorem localGuard : ∃ k, 0<k ∧ NamedAway (residualDen R) a b k := by
  obtain ⟨k,K,A,_⟩ := HybridExact2205.certPrefix (residualDen R) a b
    (by decide) 0 (by decide)
  exact ⟨k,K,A⟩

theorem noGlobalGuard (k : Int) :
    ¬ NamedAway (residualDen R) a g k := by
  have I : PoleFixture.In a g P := by constructor <;> decide
  intro N
  have A := (BernsteinLocalMargin2140.named_away_iff _ _ _ _).mp N P I
  have B := (read (residualDen R) P).pos
  unfold RationalProgram.Away at A
  rw [reducedValues.2.2.2.1,Int.neg_zero,Int.mul_zero] at A
  exact A.elim (Int.not_le.mpr B) (Int.not_le.mpr B)

theorem localOriginalRoot : RootAt q a b (constant h) := by
  have I : PoleFixture.In a b h := by constructor <;> decide
  exact ⟨rationalCenter I,BernsteinConstantZero2200.rational_named_zero q a b h I (by decide)⟩

theorem poleOnGlobal : RootAt (residualDen R) a g (constant P) := by
  have I : PoleFixture.In a g P := by constructor <;> decide
  exact ⟨rationalCenter I,BernsteinConstantZero2200.rational_named_zero _ a g P I reducedValues.2.2.2.1⟩

theorem removableLocal : RationalReduction2325.Removable R a b (constant h) := by
  obtain ⟨k,K,G⟩ := localGuard
  have H := (BernsteinLocalMargin2140.named_away_iff _ _ _ _).mp G
  refine RationalReduction2325.removable R localOriginalRoot ⟨k,K,0,?_⟩
  rintro y ⟨_,_,x,I,_,rfl⟩
  exact H x I

theorem extensionAtOne :
    RelationalTail.Supply (punctured p q a b (constant h)) ∧
    Agree (punctured p q a b (constant h)) (constant (atom (-1))) := by
  obtain ⟨k,K,G⟩ := localGuard
  have AB : CutAudit.lt a b := by decide
  have C := localOriginalRoot.1
  obtain ⟨S,A⟩ := ActualQuotientSingularity2330.removableExtension R Q AB C K G
  have V := NamedQuotient.control (coefficients (residualNum R)) (coefficients (residualDen R))
    K (BernsteinNamedFTC2145.transfer K G)
  have B : Agree (reduced R a b (constant h)) (constant (atom (-1))) := by
    apply BernsteinConstantZero2200.agree_of_cofinal_alias (NamedQuotient.cauchy V C.1)
    intro n
    have H := NamedContinuity.close_of_agree (show Agree (constant h) (constant h) from
      ⟨C.2.1,C.2.1⟩) (SignedOrderCore.positive n)
    have I : PoleFixture.In a b h := by constructor <;> decide
    refine ⟨_,⟨n,Nat.le_refl _,h,I,H,rfl⟩,?_⟩
    unfold AdjacentSplice.Same
    decide
  exact ⟨S,NamedGraph.trans (NamedQuotient.supply (SignedOrderCore.weak AB) C _) A B⟩


theorem globalTailAtHole :
    NamedMultiplicity2315.TailAway (residualDen R) a g (constant h) := by
  obtain ⟨k,K,G⟩ := localGuard
  have F := (BernsteinLocalMargin2140.named_away_iff _ _ _ _).mp G
  refine ⟨k,K,3,?_⟩
  rintro y ⟨j,J,x,I,C,rfl⟩
  apply F x ⟨I.1,?_⟩
  have T : (3:Int) ≤ (j:Int)+1 := by omega
  obtain ⟨n,N⟩ := NamedContinuity.clip (show (0:Int)<3 by decide) T C
  have H := (N h x ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩).1
  unfold RelationalTail.Sep h atom at H
  unfold WindowSlope.le b
  simp only [Int.one_mul,Int.mul_one] at H
  change x.v*2 ≤ 3*x.d
  by_cases E : x.v*2≤3*x.d
  · exact E
  · have D := x.pos
    exact False.elim (H (by omega))

theorem globalOriginalRoot : RootAt q a g (constant h) := by
  have I : PoleFixture.In a g h := by constructor <;> decide
  exact ⟨rationalCenter I,BernsteinConstantZero2200.rational_named_zero q a g h I (by decide)⟩

theorem globalPointClassification :
    RationalReduction2325.Removable R a g (constant h) ∧
      ¬ RootAt (residualDen R) a g (constant h) :=
  ⟨RationalReduction2325.removable R globalOriginalRoot globalTailAtHole,
    fun Z => RationalReduction2325.rootNotApart (by decide) Z globalTailAtHole⟩

#print axioms localGuard
#print axioms noGlobalGuard
#print axioms removableLocal
#print axioms extensionAtOne
#print axioms globalTailAtHole
#print axioms globalPointClassification
end CoefficientPole.LocalHoleNotGlobal2335
