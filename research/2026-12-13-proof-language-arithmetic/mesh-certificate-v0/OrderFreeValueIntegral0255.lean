import CompletedValueTransport0255
import CompletedSequenceGeometric0155
import CutHost
set_option autoImplicit false
namespace CoefficientPole.OrderFreeValueIntegral0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late Upper Lower Sep)
open NamedContinuity (Center approximate close_of_agree join)
open NamedGraph (constant Agree)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open WindowOscillation (InWindow)
open MetricChart (Close)
open NamedBivariatePolynomial0030 (evaluate)
open IntegratedTaylorJet0245 (rowList)
open CompletedQuotientMesh0245 (increment)
open OrientedValueIntegral0250 (read ready finiteReady)
open OrientedJointQuotientFTC0225 (Orientation)
open SignedOrderCore (positive mulPos)
open CutAudit (lt)
open MovingWindow (Near)
open CompletedSequenceLimit0155 (name UniformCauchy)

private theorem gapSep {x y : Value} (h : lt x y) : Sep (x.d*y.d) x y := by
  have p : 1 ≤ y.v*x.d-x.v*y.d := by unfold lt at h; omega
  unfold RelationalTail.Sep
  simpa using Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt (Int.mul_pos x.pos y.pos))

private theorem sep {x y : Value} (h : lt x y) : ∃ z, Upper (constant x) z ∧ Lower (constant y) z := by
  let z : Value := ⟨x.v+y.v,x.d+y.d,Int.add_pos x.pos y.pos⟩
  have L : lt x z := by
    change x.v*(x.d+y.d) < (x.v+y.v)*x.d
    rw [Int.mul_add,Int.add_mul]; exact Int.add_lt_add_left h _
  have R : lt z y := by
    change (x.v+y.v)*y.d < y.v*(x.d+y.d)
    rw [Int.mul_add,Int.add_mul]; exact Int.add_lt_add_right h _
  refine ⟨z,⟨_,Int.mul_pos x.pos z.pos,0,?_⟩,⟨_,Int.mul_pos z.pos y.pos,0,?_⟩⟩
  · rintro q ⟨_,_,rfl⟩
    exact gapSep L
  · rintro q ⟨_,_,rfl⟩
    exact gapSep R

private theorem rationalOrientation (u v : Value) : Nonempty (Orientation (constant u) (constant v)) := by
  by_cases H : lt u v
  · exact ⟨.forward (sep H)⟩
  by_cases K : lt v u
  · exact ⟨.backward (sep K)⟩
  have E : AdjacentSplice.Same u v := by unfold lt at H K; unfold AdjacentSplice.Same; omega
  exact ⟨.zero ⟨fun j J => ⟨0,by rintro x y ⟨_,_,rfl⟩ ⟨_,_,rfl⟩; exact (CanonicalSecant.same_near J E).2⟩,
    fun j J => ⟨0,by rintro x y ⟨_,_,rfl⟩ ⟨_,_,rfl⟩; exact (CanonicalSecant.same_near J E.symm).2⟩⟩⟩

/-- Construct the completed family directly from finite polynomial increments.
    No comparison witness for completed endpoints is an input. -/
def integral (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) : Family :=
  name (fun m => increment p q l k m a b X U V)

theorem uniformCauchy (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) {j : Int} (J : 0<j) :
    ∃ d : Nat, ∀ m n, d≤m → d≤n → ∀ U V, Center a b U → Center a b V →
      Close j (increment p q l k m a b X U V) (increment p q l k n a b X U V) := by
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  obtain ⟨d,D⟩ := OrientedValueIntegral0250.uniform p q l k O C (mulPos (positive 1) J4)
  refine ⟨d,fun m n M N0 U V HU HV => ?_⟩
  apply CompletedSequenceGeometric0155.closeOfCofinal
    (PrimitiveIncrement.below (finiteReady p q l k m O C HV).2 (finiteReady p q l k m O C HU).2)
    (PrimitiveIncrement.below (finiteReady p q l k n O C HV).2 (finiteReady p q l k n O C HU).2) J
  intro i
  obtain ⟨u,UL,UR,CU⟩ := approximate O HU (positive i)
  obtain ⟨v,VL,VR,CV⟩ := approximate O HV (positive i)
  have R := BernsteinLocalMargin2140.rationalCenter ⟨UL,UR⟩
  have S := BernsteinLocalMargin2140.rationalCenter ⟨VL,VR⟩
  obtain ⟨T⟩ := rationalOrientation u v
  obtain ⟨e,E⟩ := join (ready p q l k O C R S T).1
    (D m M (constant u) (constant v) R S T)
    (NamedContinuity.reverse (D n N0 (constant u) (constant v) R S T))
  let t := max i e
  obtain ⟨x,XL,XR,CX⟩ := approximate O C.1 (positive t)
  have due : Int.ofNat i+1 ≤ Int.ofNat t+1 :=
    Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_left i e)) _
  let w (r : Nat) (y : Value) := FiniteTaylorJetFTC0230.atPoint (rowList p q l k r) x y
  let z (r : Nat) := EndpointMotion.add (w r v) (OrientedCut.neg (w r u))
  have Q (r : Nat) : Late (increment p q l k r a b X U V) i (z r) :=
    PrimitiveIncrement.late.mpr ⟨w r v,w r u,
      ⟨i,Nat.le_refl _,x,v,⟨XL,XR⟩,⟨VL,VR⟩,NamedContinuity.clip (positive i) due CX,CV,rfl⟩,
      ⟨i,Nat.le_refl _,x,u,⟨XL,XR⟩,⟨UL,UR⟩,NamedContinuity.clip (positive i) due CX,CU,rfl⟩,rfl⟩
  have K (r : Nat) : Late (increment p q l k r a b X (constant u) (constant v)) e (z r) :=
    PrimitiveIncrement.late.mpr ⟨w r v,w r u,
      ⟨t,Nat.le_max_right i e,x,v,⟨XL,XR⟩,⟨VL,VR⟩,CX,close_of_agree ⟨S.2.1,S.2.1⟩ (positive t),rfl⟩,
      ⟨t,Nat.le_max_right i e,x,u,⟨XL,XR⟩,⟨UL,UR⟩,CX,close_of_agree ⟨R.2.1,R.2.1⟩ (positive t),rfl⟩,rfl⟩
  exact ⟨z m,z n,Q m,Q n,E _ _ (K m) (K n)⟩

theorem complete (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V) :
    Supply (integral p q l k a b X U V) ∧ Cauchy (integral p q l k a b X U V) ∧
    CompletedConvergenceAlias0110.Converges (fun m => increment p q l k m a b X U V)
      (integral p q l k a b X U V) := by
  apply CompletedSequenceLimit0155.complete
  · exact fun m => PrimitiveIncrement.supply (finiteReady p q l k m O C HV).1 (finiteReady p q l k m O C HU).1
  · exact fun m => PrimitiveIncrement.below (finiteReady p q l k m O C HV).2 (finiteReady p q l k m O C HU).2
  intro j J
  obtain ⟨d,D⟩ := uniformCauchy p q l k O C J
  exact ⟨d,fun m n M N => D m n M N U V HU HV⟩

theorem agreesOriented (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (D : Orientation U V) :
    Agree (integral p q l k a b X U V) (read p q l k a b X D) :=
  CofinalCompletedLimitUnique0120.unique
    (fun m => ⟨m,Nat.le_refl _,PrimitiveIncrement.supply (finiteReady p q l k m O C HV).1
      (finiteReady p q l k m O C HU).1⟩)
    (complete p q l k O C HU HV).2.2 (CompletedValueTransport0255.converges p q l k O C HU HV D)

#print axioms complete
#print axioms agreesOriented
end CoefficientPole.OrderFreeValueIntegral0255
