import DecreasingJointCompletion0315
import ControlledMapOrder0305
set_option autoImplicit false
namespace CoefficientPole.ControlledDecreasingSubstitution0315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RationalDensity (Graph Dense)
open RelationalTail (Family Supply Cauchy Upper Lower Sep)
open NamedGraph (Agree)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open WindowSlope (le)
open CutAudit (lt)
open NamedQuotient (Controlled name)
open ControlledMapOrder0305 (ReverseRate)
open NonlinearJointCompletion0305 (ApproxMap)
open SignedOrderCore (positive oneRep mulPos)
open DerivativeSeriesChart0155 (Chart)
open ParametricMesh0230 (jointRead)
open OrderFreeValueIntegral0255 (integral)

theorem approxMap {f : Value → Value} {a b : Value} {X : Family}
    (C : Controlled f a b) (S : Supply X) : ApproxMap f a b X (name a b f X) := by
  intro n
  obtain ⟨m,M,T⟩ := CompletedControlledMap0305.mapSample C S (positive n)
  obtain ⟨d,D⟩ := oneRep M
  change m = Int.ofNat d+1 at D
  exact ⟨d,fun x WX E => T x WX (D.symm ▸ E)⟩

theorem strictly {f : Value → Value} {a b : Value} (R : ReverseRate f a b)
    {u v : Value} (U : InWindow u a b) (V : InWindow v a b) (H : lt u v) : lt (f v) (f u) := by
  have P : 1≤v.v*u.d-u.v*v.d := (SignedOrderCore.gap _ _).mp H
  have K := mulPos u.pos v.pos
  have E : Sep (u.d*v.d) u v := by
    have Q := Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt K)
    simpa only [Int.mul_one] using Q
  obtain ⟨j,J,T⟩ := R _ K
  exact RelationalTail.pos J (T u v U V E)

/-- Positive input spans are transported into the reverse-oriented
    integral on the image chart. A quantitative antitone rate supplies
    endpoint order; the modulus supplies compatible sample names. -/
theorem quotient (p q : Row) (l k : Nat)
    {f : Value → Value} {a b c d : Value} {G : Value → Graph} {X U V : Family} {s P N : Int}
    (O : le a b) (O' : le c d) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k c d (name a b f X) s P N)
    (E : ∃ w, Upper U w ∧ Lower V w)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d)
    (F : Controlled f a b) (R : ReverseRate f a b)
    (D : ∀ x, Dense (G x) a b)
    (T : DecreasingJointCompletion0315.BlockPush f a b c d G (ValueJetMeshComparison0245.actualGraph p q l k)) :
    let G0 := jointRead G a b X U V
    Supply G0 ∧ Cauchy G0 ∧ Agree G0
      (integral p q l k c d (name a b f X) (name a b f U) (name a b f V)) :=
  DecreasingJointCompletion0315.quotient p q l k O O' HX HU HV C
    (CompletedControlledMap0305.mapCenter O F HU B) (CompletedControlledMap0305.mapCenter O F HV B)
    E (ControlledMapOrder0305.backward O F HU HV E R) B
    (fun _ _ => strictly R) (approxMap F HX.1) (approxMap F HU.1) (approxMap F HV.1) D T

#print axioms approxMap
#print axioms strictly
#print axioms quotient
end CoefficientPole.ControlledDecreasingSubstitution0315
