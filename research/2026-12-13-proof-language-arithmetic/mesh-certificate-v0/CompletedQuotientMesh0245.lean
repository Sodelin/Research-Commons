import UniformMeshCompletion0245
import ValueJetMeshComparison0245
import IntegratedTaylorJet0245
import CompletedPolynomialIntegral0245
set_option autoImplicit false
namespace CoefficientPole.CompletedQuotientMesh0245
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open WindowSlope (le)
open MetricChart (Close)
open NamedContinuity (Center)
open NamedGraph (Agree)
open ParametricMesh0230 (jointRead target)
open ValueJetMeshComparison0245 (actualGraph actualValue)
open IntegratedTaylorJet0245 (rowGraph rowList)
open FiniteTaylorJetFTC0230 (atPoint)
open DerivativeSeriesChart0155 (Chart)
open SignedOrderCore (mulPos positive)
open CompletedConvergenceAlias0110 (Converges)
open CompletedSequenceLimit0155 (name)

def actual (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) : Family :=
  jointRead (actualGraph p q l k) a b X U V

def truncated (p q : Row) (l k m : Nat) (a b : Value) (X U V : Family) : Family :=
  jointRead (rowGraph p q l k m) a b X U V

def increment (p q : Row) (l k m : Nat) (a b : Value) (X U V : Family) : Family :=
  target (atPoint (rowList p q l k m)) a b X U V

theorem finite (p q : Row) (l k m : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (S : ∃ r, Upper U r ∧ Lower V r) :
    Supply (truncated p q l k m a b X U V) ∧ Cauchy (truncated p q l k m a b X U V) ∧
      Agree (truncated p q l k m a b X U V) (increment p q l k m a b X U V) := by
  have H := CompletedPolynomialIntegral0245.integral (rowList p q l k m)
    O C.1 HU HV (IntegratedTaylorJet0245.rowControl p q l k m C) S
  have h : FiniteTaylorJetFTC0230.graph (rowList p q l k m) = rowGraph p q l k m :=
    funext (IntegratedTaylorJet0245.rowGraphEq p q l k m)
  unfold truncated increment
  rwa [h] at H

theorem supply (p q : Row) (l k : Nat) {a b : Value} {X U V : Family}
    (O : le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (S : ∃ r, Upper U r ∧ Lower V r) : Supply (actual p q l k a b X U V) :=
  ParametricMesh0230.supply (actualGraph p q l k) O HX HU HV
    (fun x t _ _ TL TR TT TH => ⟨t,actualValue p q l k x t,TL,TR,TT,TH,rfl⟩) S

theorem complete (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (S : ∃ r, Upper U r ∧ Lower V r) :
    Supply (actual p q l k a b X U V) ∧ Cauchy (actual p q l k a b X U V) ∧
      Converges (fun m => increment p q l k m a b X U V) (actual p q l k a b X U V) := by
  have F := fun m => finite p q l k m O C HU HV S
  have SU := supply p q l k O C.1 HU HV S
  have R : UniformMeshCompletion0245.UniformCompare (actualGraph p q l k) (rowGraph p q l k) a b := by
    intro j J
    obtain ⟨d,D⟩ := ValueJetMeshComparison0245.near p q l k C J
    exact ⟨d,fun m M x i u v w WX WU WV B => D m M x WX i u v w WU WV B⟩
  have T := UniformMeshCompletion0245.fromGrid (X:=X) (U:=U) (V:=V) R
  have CC := UniformMeshCompletion0245.complete SU (fun m => (F m).1) (fun m => (F m).2.1) T
  refine ⟨SU,CC.1,fun j J => ?_⟩
  have J2 := mulPos (positive 1) J
  obtain ⟨d,D⟩ := CC.2.1 _ J2
  exact ⟨d,fun m M => NamedContinuity.join (F m).1
    (NamedContinuity.reverse (NamedContinuity.close_of_agree (F m).2.2 J2)) (D m M)⟩

/-- One approximation order works for all completed separated endpoints.
    Only the tail cutoffs internal to each represented name can vary. -/
theorem uniform (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) {j : Int} (J : 0<j) :
    ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center a b U → Center a b V →
      (∃ r, Upper U r ∧ Lower V r) →
      Close j (increment p q l k m a b X U V) (actual p q l k a b X U V) := by
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  obtain ⟨d,D⟩ := ValueJetMeshComparison0245.near p q l k C J4
  refine ⟨d,fun m M U V HU HV S => ?_⟩
  obtain ⟨F,FC,G⟩ := finite p q l k m O C HU HV S
  have A : UniformMeshCompletion0245.TracksAt (2*(2*j))
      (actual p q l k a b X U V) (truncated p q l k m a b X U V) := by
    refine ⟨0,fun t _ w W => ?_⟩
    obtain ⟨i,IT,x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩ := W
    obtain ⟨z,Z,E⟩ := D m M x WX _ u v w WU WV B
    exact ⟨z,⟨i,IT,x,u,v,WX,WU,WV,CX,CU,CV,UV,Z⟩,E⟩
  exact NamedContinuity.join F (NamedContinuity.reverse (NamedContinuity.close_of_agree G J2))
    (NamedContinuity.reverse (UniformMeshCompletion0245.closeOfTracks J2 FC A))

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (R : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, le a u ∧ CutAudit.lt u v ∧ le v b ∧ Center u v X ∧
      (∀ U V, Center u v U → Center u v V → (∃ r, Upper U r ∧ Lower V r) →
        Supply (actual p q l k u v X U V) ∧ Cauchy (actual p q l k u v X U V)) ∧
      ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center u v U → Center u v V →
        (∃ r, Upper U r ∧ Lower V r) →
        Close j (increment p q l k m u v X U V) (actual p q l k u v X U V) := by
  obtain ⟨u,v,s,A,B,L,M,T,C⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB R K
  exact ⟨u,v,L,M,T,C.1,fun U V HU HV S =>
    let E := complete p q l k (SignedOrderCore.weak M) C HU HV S
    ⟨E.1,E.2.1⟩,fun _ J => uniform p q l k (SignedOrderCore.weak M) C J⟩

#print axioms complete
#print axioms uniform
#print axioms atRoot
end CoefficientPole.CompletedQuotientMesh0245
