import SupportSameNamedRoots2225
import PolynomialDecisionNamed2200
import NamedRootIsolation2225
set_option autoImplicit false
namespace CoefficientPole.NamedRootUniquenessInterface2225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open RelationalTail (Family)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open NamedContinuity (Center)
open BernsteinLocalMargin2140 (namedImage)

def RootAt (p : Row) (a b : Value) (X : Family) : Prop :=
  Center a b X ∧ Agree (namedImage p a b X) (constant (atom 0))

def Unique (p : Row) (a b : Value) : Prop :=
  ∀ X Y, RootAt p a b X → RootAt p a b Y → Agree X Y

def Isolated (p : Row) (a b : Value) : Prop :=
  ∃ X, RootAt p a b X ∧ ∀ Y, RootAt p a b Y → Agree X Y

theorem root_transfer {p : Row} (B : Basis p.num) (a b : Value) (X : Family) :
    RootAt (support B) a b X ↔ RootAt p a b X := by
  unfold RootAt
  rw [SupportSameNamedRoots2225.sameRoots B a b X]

theorem unique_transfer {p : Row} (B : Basis p.num) (a b : Value) :
    Unique (support B) a b ↔ Unique p a b := by
  constructor
  · intro H X Y A D
    exact H X Y ((root_transfer B a b X).mpr A) ((root_transfer B a b Y).mpr D)
  · intro H X Y A D
    exact H X Y ((root_transfer B a b X).mp A) ((root_transfer B a b Y).mp D)

theorem isolated_transfer {p : Row} (B : Basis p.num) (a b : Value) :
    Isolated (support B) a b ↔ Isolated p a b := by
  constructor
  · rintro ⟨X,C,U⟩
    exact ⟨X,(root_transfer B a b X).mp C,fun Y E => U Y ((root_transfer B a b Y).mpr E)⟩
  · rintro ⟨X,C,U⟩
    exact ⟨X,(root_transfer B a b X).mpr C,fun Y E => U Y ((root_transfer B a b Y).mp E)⟩

theorem isolatedOfRoot (p : Row) (a b : Value)
    (H : PolynomialDecisionNamed2200.NamedRoot p a b) (U : Unique p a b) :
    Isolated p a b := by
  obtain ⟨X,C,Z⟩ := H
  exact ⟨X,⟨C,Z⟩,fun Y R => U X Y ⟨C,Z⟩ R⟩

theorem uniqueOfSeparation (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (H : NamedRootIsolation2225.InverseSeparation p a b) : Unique p a b :=
  fun _ _ A B => NamedRootIsolation2225.coincide p O H A.1 B.1 A.2 B.2

theorem isolatedViaSupport {p : Row} (B : Basis p.num) (a b : Value)
    (O : WindowSlope.le a b) (A : PolynomialDecisionNamed2200.NamedRoot p a b)
    (H : NamedRootIsolation2225.InverseSeparation (support B) a b) : Isolated p a b :=
  isolatedOfRoot p a b A ((unique_transfer B a b).mp (uniqueOfSeparation _ _ _ O H))

#print axioms isolatedViaSupport
#print axioms isolated_transfer
#print axioms isolatedOfRoot
end CoefficientPole.NamedRootUniquenessInterface2225
