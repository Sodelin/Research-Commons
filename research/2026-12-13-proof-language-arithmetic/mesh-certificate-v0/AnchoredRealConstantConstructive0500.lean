import PointLocalRationalConstant0445
import AnchoredFlatConstructive0500
import UniformDerivativeContinuity0440
set_option autoImplicit false
namespace CoefficientPole.AnchoredRealConstantConstructive0500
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

/-- The local zero-derivative condition by itself implies continuity at
    the stated completed center. The radius is allowed to depend on the
    center. Neither a common compactness certificate nor a global bound
    on the primitive values is used for this continuity step. -/
theorem continuousAt {P : Point → Point} {a b : Value} (D : AnchoredZero P a b)
    {X : Point} (HX : HeightWindow a b X) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y, HeightWindow a b Y → Close m (guess X) (guess Y) →
      Close j (guess (P X)) (guess (P Y)) := by
  let O := AnchoredFlat0450.z
  obtain ⟨M,MP,V⟩ := WeightedReal0420.namedBox (atom 0) (atom 0)
  have L : ClosureTag.Inside (atom 0) (atom 0) O :=
    ChartFreeDirectedFTC.inside_rat (SignedOrderCore.refl _) (SignedOrderCore.refl _)
  obtain ⟨i,I,_⟩ := V O O L L
  have BO : TailBound M (guess O) := ⟨i,I⟩
  have RO := RealGrid.ready O
  have RX := RealGrid.ready X
  obtain ⟨r,RP,H⟩ := D X HX 1 (by decide)
  let k := 2*(2*j)
  let t := (2*(2*k))*(M+1)
  have KP : 0<k := Int.mul_pos (by decide) (Int.mul_pos (by decide) J)
  have TP : 0<t := Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos (by decide) KP))
    (Int.add_pos MP (by decide))
  let m := max r t
  refine ⟨m,Int.lt_of_lt_of_le RP (Int.le_max_left ..),fun Y HY N => ?_⟩
  have RY := RealGrid.ready Y
  have PX := RealGrid.ready (P X)
  have PY := RealGrid.ready (P Y)
  have N0 := NamedContinuity.clip RP (Int.le_max_left ..) N
  have N1 := NamedContinuity.clip TP (Int.le_max_right ..) N
  apply UniformDerivativeContinuity0440.bySides PX PY J (S:=less X Y ∨ less Y X)
  · rintro (XY|YX)
    · have Q := H Y HY (.inl XY) N0
      exact BoundedSecantLipschitz0435.close RX RY PX PY (.inl (WindowRate.wide XY)) KP
        (UniformDerivativeContinuity0440.boundTransfer RO BO Q) N1
    · have Q := H Y HY (.inr YX) N0
      exact NamedContinuity.reverse (BoundedSecantLipschitz0435.close RY RX PY PX
        (.inl (WindowRate.wide YX)) KP (UniformDerivativeContinuity0440.boundTransfer RO BO (SignedQuotient.change_side.mp Q))
        (NamedContinuity.reverse N1))
  · intro E
    rw [sameUnlessOrdered E]
    exact ⟨PY.2,PY.2⟩

private theorem rationalBase {P : Point → Point} {a b x : Value}
    (AB : lt a b) (B : GaugeBar.Bar a b) (D : AnchoredZero P a b)
    (AX : le a x) (XB : le x b) :
    Agree (guess (P (rat a))) (guess (P (rat x))) := by
  by_cases AX' : lt a x
  · have D0 : AnchoredZero P a x := by
      have grow {T : Point} (W : HeightWindow a x T) : HeightWindow a b T :=
        ⟨W.1,fun E => W.2 (CutHost.left.mpr (CutAudit.down T.core XB (CutHost.left.mp E)))⟩
      intro T HT e E
      obtain ⟨m,M,H⟩ := D T (grow HT) e E
      exact ⟨m,M,fun Y HY XY Q => H Y (grow HY) XY Q⟩
    exact AnchoredFlatConstructive0500.rationalFlat AX' (BarTransfer.transfer AB B a x) D0
  have E : rat a=rat x := sameUnlessOrdered (fun H =>
    H.elim (fun T => AX' (CutHost.embed.mp T)) (fun T => Int.not_lt.mpr AX (CutHost.embed.mp T)))
  rw [E]
  exact ⟨(RealGrid.ready _).2,(RealGrid.ready _).2⟩

/-- One chart-level bisection bar proves constancy of a point-locally
    zero primitive at every completed point, not just rational endpoints. -/
theorem fromAnchor {P : Point → Point} {a b : Value}
    (AB : lt a b) (B : GaugeBar.Bar a b) (D : AnchoredZero P a b)
    {X : Point} (HX : HeightWindow a b X) :
    Agree (guess (P X)) (guess (P (rat a))) := by
  have C (j : Int) (J : 0<j) : Close j (guess (P X)) (guess (P (rat a))) := by
    have J2 := Int.mul_pos (by decide : (0:Int)<2) J
    obtain ⟨m,MP,M⟩ := continuousAt D HX J2
    obtain ⟨x,L,U,N⟩ := rationalProbe (weak AB) HX MP
    have Q := M (rat x) (chartRat L U) N
    have E := rationalBase AB B D L U
    exact NamedContinuity.join (RealGrid.supply (P (rat x))) Q
      (NamedContinuity.close_of_agree ⟨E.2,E.1⟩ J2)
  exact ⟨fun j J => let ⟨n,N⟩ := C j J; ⟨n,fun x y X Y => (N x y X Y).2⟩,
    fun j J => let ⟨n,N⟩ := C j J; ⟨n,fun x y X Y => (N y x Y X).1⟩⟩

theorem agreement {P : Point → Point} {a b : Value}
    (AB : lt a b) (B : GaugeBar.Bar a b) (D : AnchoredZero P a b)
    {X Y : Point} (HX : HeightWindow a b X) (HY : HeightWindow a b Y) :
    Agree (guess (P X)) (guess (P Y)) := by
  have L := fromAnchor AB B D HX
  have R := fromAnchor AB B D HY
  exact NamedGraph.trans (RealGrid.supply (P (rat a))) L ⟨R.2,R.1⟩

theorem constantOn {P : Point → Point} {a b : Value}
    (AB : lt a b) (B : GaugeBar.Bar a b) (D : AnchoredZero P a b)
    {X Y : Point} (HX : HeightWindow a b X) (HY : HeightWindow a b Y) : P X=P Y :=
  IntegratingFactor0435.eqOfAgree (agreement AB B D HX HY)

#print axioms continuousAt
#print axioms agreement
#print axioms constantOn
end AnchoredRealConstantConstructive0500

