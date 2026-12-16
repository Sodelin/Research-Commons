import UniformAnchoredFlat0505
import AnchoredRealConstantConstructive0500
set_option autoImplicit false
namespace CoefficientPole.UniformAnchoredRealConstant0505
open UniformAnchoredFlat0505 (UniformAnchoredZero)
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open MovingWindow (atom)
open RealGrid (guess)
open MetricChart (Close)
open ExpUniform0420 (HeightWindow)
open NamedGraph (Agree constant)
open GenericUniformFTC0430 (secant)
open AnchoredFlat0450 (AnchoredZero)
open ZeroDerivativeUniform0430 (zeroGraph)
open BoundedSecantLipschitz0435 (TailBound)
open SignedOrderCore (weak)

private theorem sameUnlessOrdered {X Y : Point} (E : ¬(less X Y ∨ less Y X)) : X=Y :=
  CutHost.extensional X Y (CutHost.tight (fun L => E (.inl L)) (fun R => E (.inr R)))

private theorem chartRat {a b x : Value} (AX : le a x) (XB : le x b) :
    HeightWindow a b (rat x) :=
  ⟨fun H => Int.not_lt.mpr AX (CutHost.embed.mp H),
    fun H => Int.not_lt.mpr XB (CutHost.embed.mp H)⟩

private theorem rationalAgreement (x : Value) : Agree (constant x) (guess (rat x)) := by
  have R := RealGrid.ready (rat x)
  have C : RelationalTail.Cauchy (constant x) := by
    intro j J
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ E
    exact Int.lt_irrefl _ (RelationalTail.pos J E)
  exact CofinalSameAgreement0215.agree C R.2
    (fun n => ⟨x,x,⟨n,Nat.le_refl _,rfl⟩,RealGrid.fixed x n,rfl⟩)

private theorem rationalProbe {a b : Value} (AB : le a b) {X : Point} (HX : HeightWindow a b X)
    {j : Int} (J : 0<j) :
    ∃ x : Value, le a x ∧ le x b ∧ Close j (guess X) (guess (rat x)) := by
  have R := RealGrid.ready X
  have I := RealExpConvergence0425.inside HX
  have C : NamedContinuity.Center a b (guess X) := ⟨R.1,R.2,
    fun p P => (RealGrid.tests X p).1.mpr (I.1 p P),
    fun q Q => (RealGrid.tests X q).2.mpr (I.2 q Q)⟩
  have J2 := Int.mul_pos (by decide : (0:Int)<2) J
  obtain ⟨x,L,U,W⟩ := NamedContinuity.approximate AB C J2
  exact ⟨x,L,U,NamedContinuity.join (show RelationalTail.Supply (constant x) from fun n =>
    ⟨x,n,Nat.le_refl _,rfl⟩) W (NamedContinuity.close_of_agree (rationalAgreement x) J2)⟩


theorem asAnchored {P : Point → Point} {a b : Value} (D : UniformAnchoredZero P a b) : AnchoredZero P a b := by
  intro T HT e E
  obtain ⟨m,M,H⟩ := D e E
  exact ⟨m,M,fun U HU TU CU => H T U HT HU TU CU⟩
private theorem rationalBase {P : Point → Point} {a b x : Value}
    (D : UniformAnchoredZero P a b)
    (AX : le a x) (XB : le x b) :
    Agree (guess (P (rat a))) (guess (P (rat x))) := by
  by_cases AX' : a.v*x.d<x.v*a.d
  · have D0 : UniformAnchoredZero P a x := by
      have grow {T : Point} (W : HeightWindow a x T) : HeightWindow a b T :=
        ⟨W.1,fun E => W.2 (CutHost.left.mpr (CutAudit.down T.core XB (CutHost.left.mp E)))⟩
      intro e E
      obtain ⟨m,M,H⟩ := D e E
      exact ⟨m,M,fun T Y HT HY XY Q => H T Y (grow HT) (grow HY) XY Q⟩
    exact UniformAnchoredFlat0505.rationalFlat AX' D0
  have E : rat a=rat x := sameUnlessOrdered (fun H =>
    H.elim (fun T => AX' (CutHost.embed.mp T)) (fun T => Int.not_lt.mpr AX (CutHost.embed.mp T)))
  rw [E]
  exact ⟨(RealGrid.ready _).2,(RealGrid.ready _).2⟩

/-- A shared anchored radius (only one endpoint moves) gives constancy
    at all completed points, including degenerate charts, without a bar. -/
theorem fromClosedAnchor {P : Point → Point} {a b : Value}
    (AB : le a b) (D : UniformAnchoredZero P a b)
    {X : Point} (HX : HeightWindow a b X) :
    Agree (guess (P X)) (guess (P (rat a))) := by
  have C (j : Int) (J : 0<j) : Close j (guess (P X)) (guess (P (rat a))) := by
    have J2 := Int.mul_pos (by decide : (0:Int)<2) J
    obtain ⟨m,MP,M⟩ := AnchoredRealConstantConstructive0500.continuousAt (asAnchored D) HX J2
    obtain ⟨x,L,U,N⟩ := rationalProbe AB HX MP
    have Q := M (rat x) (chartRat L U) N
    have E := rationalBase D L U
    exact NamedContinuity.join (RealGrid.supply (P (rat x))) Q
      (NamedContinuity.close_of_agree ⟨E.2,E.1⟩ J2)
  exact ⟨fun j J => let ⟨n,N⟩ := C j J; ⟨n,fun x y X Y => (N x y X Y).2⟩,
    fun j J => let ⟨n,N⟩ := C j J; ⟨n,fun x y X Y => (N y x Y X).1⟩⟩

theorem agreementClosed {P : Point → Point} {a b : Value}
    (AB : le a b) (D : UniformAnchoredZero P a b)
    {X Y : Point} (HX : HeightWindow a b X) (HY : HeightWindow a b Y) :
    Agree (guess (P X)) (guess (P Y)) := by
  have L := fromClosedAnchor AB D HX
  have R := fromClosedAnchor AB D HY
  exact NamedGraph.trans (RealGrid.supply (P (rat a))) L ⟨R.2,R.1⟩

theorem constantOnClosed {P : Point → Point} {a b : Value}
    (AB : le a b) (D : UniformAnchoredZero P a b)
    {X Y : Point} (HX : HeightWindow a b X) (HY : HeightWindow a b Y) : P X=P Y :=
  IntegratingFactor0435.eqOfAgree (agreementClosed AB D HX HY)

theorem constantOn {P : Point → Point} {a b : Value}
    (AB : lt a b) (D : UniformAnchoredZero P a b)
    {X Y : Point} (HX : HeightWindow a b X) (HY : HeightWindow a b Y) : P X=P Y :=
  constantOnClosed (weak AB) D HX HY

#print axioms agreementClosed
#print axioms constantOnClosed
#print axioms constantOn
end CoefficientPole.UniformAnchoredRealConstant0505


