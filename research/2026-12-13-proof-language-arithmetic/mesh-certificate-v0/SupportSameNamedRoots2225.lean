import SupportTrackedRoot2220
set_option autoImplicit false
namespace CoefficientPole.SupportSameNamedRoots2225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read)
open RelationalTail (Family Late)
open NamedGraph (Agree constant image)
open MovingWindow (atom)
open BernsteinLocalMargin2140 (namedImage)
open NamedContinuity (Center)

def Samples (a b : Value) (X : Family) : Family :=
  fun i x => PoleFixture.In a b x ∧ MetricChart.Close ((i:Int)+1) X (constant x)

theorem image_exact (p : Row) (a b : Value) (X : Family) :
    image (fun x y => y=read p x) (Samples a b X) = namedImage p a b X := by
  funext i y
  apply propext
  simp only [image,Samples,namedImage,and_assoc]

theorem sameRoots {p : Row} (B : Basis p.num) (a b : Value) (X : Family) :
    Agree (namedImage (support B) a b X) (constant (atom 0)) ↔
    Agree (namedImage p a b X) (constant (atom 0)) := by
  have W : ∃ i, ∀ x, Late (Samples a b X) i x → WindowOscillation.InWindow x a b :=
    ⟨0,fun _ ⟨_,_,I,_⟩ => I⟩
  have E := MasonRepresentedZero.sameCut B W
  unfold MasonRepresentedZero.IsZero at E
  simpa only [image_exact] using E

theorem sameExistence {p : Row} (B : Basis p.num) (a b : Value) :
    PolynomialDecisionNamed2200.NamedRoot (support B) a b ↔
    PolynomialDecisionNamed2200.NamedRoot p a b := by
  constructor
  · rintro ⟨X,C,A⟩
    exact ⟨X,C,(sameRoots B a b X).mp A⟩
  · rintro ⟨X,C,A⟩
    exact ⟨X,C,(sameRoots B a b X).mpr A⟩

theorem uniqueRecode {p : Row} (B : Basis p.num) (a b : Value)
    (U : ∀ X Y, Center a b X → Center a b Y →
      Agree (namedImage (support B) a b X) (constant (atom 0)) →
      Agree (namedImage (support B) a b Y) (constant (atom 0)) → Agree X Y) :
    ∀ X Y, Center a b X → Center a b Y →
      Agree (namedImage p a b X) (constant (atom 0)) →
      Agree (namedImage p a b Y) (constant (atom 0)) → Agree X Y :=
  fun X Y CX CY A D => U X Y CX CY ((sameRoots B a b X).mpr A) ((sameRoots B a b Y).mpr D)

#print axioms sameRoots
#print axioms sameExistence
#print axioms uniqueRecode
end CoefficientPole.SupportSameNamedRoots2225
