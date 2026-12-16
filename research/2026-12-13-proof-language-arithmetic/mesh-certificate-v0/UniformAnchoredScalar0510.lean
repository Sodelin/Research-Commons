import UniformAnchoredProduct0510
set_option autoImplicit false
namespace CoefficientPole.UniformAnchoredScalar0510
open ModulusZone (Value)
open CutHost (Point less rat sub)
open MovingWindow (atom)
open ExpUniform0420 (HeightWindow)
open RealGrid (guess)
open MetricChart (Close)
open BoundedSecantLipschitz0435 (TailBound)
open UniformAnchoredProduct0510 (UniformAt fromTwoEndpoints)
open UniformProductRule0440 (OnBound GraphBound UniformContinuous)
open ScalarODEStock0450 (law next seed derivativeStock lawBound propagate tree)
open ScalarExpODE0445 (phase)
open ScalarODEUniqueness0450 (factor)
open ExpReflectedDerivative0435 (reflect)
open CompletedDeductiveExp0400 (exp)
open ProductPoint0405 (point)
open ODEUniformUniqueness0440 (pointComm)
open IntegratingFactor0435 (associate oneLeft)
open CutAudit (lt)
open WindowSlope (le)

theorem ordered {K : Point} {F : Point → Point} {l u : Value} {C : Int}
    (C0 : 0≤C) (CK : TailBound C (guess K))
    (D : UniformAt (law K F) F l u) :
    ∃ r : Int, 0<r ∧ ∀ X Y, HeightWindow l u X → HeightWindow l u Y → less X Y →
      Close r (guess X) (guess Y) → ∀ M : Int, 0≤M →
        TailBound M (guess (F X)) → TailBound (next C M) (guess (F Y)) := by
  obtain ⟨m,MP,W⟩ := D 1 (by decide)
  refine ⟨max m 1,Int.lt_of_lt_of_le MP (Int.le_max_left ..),fun X Y HX HY XY N M M0 E => ?_⟩
  let V := point K (F X)
  have RX := RealGrid.ready X
  have derivative := W X Y V HX HY rfl (.inl XY)
    (NamedContinuity.clip MP (Int.le_max_left ..) N)
  have H := propagate RX (RealGrid.ready Y) (RealGrid.ready (F X)) (RealGrid.ready (F Y))
    (.inl (WindowRate.wide XY)) (RealGrid.ready V)
    (Int.add_nonneg (Int.mul_nonneg C0 M0) (by decide))
    E (derivativeStock C0 M0 CK E) (NamedContinuity.clip (by decide) (Int.le_max_right ..) N) derivative
  simpa only [next,Int.add_assoc] using H

private theorem leftWindow (l u : Value) (H : lt l u) : HeightWindow l u (rat l) :=
  ⟨fun E => CutHost.asymm E E,fun E =>
    CutHost.asymm (CutHost.embed.mpr H) E⟩

private theorem rightWindow (l u : Value) (H : lt l u) : HeightWindow l u (rat u) :=
  ⟨fun E => CutHost.asymm (CutHost.embed.mpr H) E,fun E =>
    CutHost.asymm E E⟩

theorem stock (K : Point) {F : Point → Point} {l u : Value}
    (D : UniformAt (law K F) F l u) (LU : lt l u) :
    ∃ M : Int, 0≤M ∧ OnBound M F l u := by
  obtain ⟨C,C0,CK⟩ := seed (RealGrid.ready K)
  obtain ⟨r,RP,Step⟩ := ordered C0 CK D
  obtain ⟨S,T⟩ := CompletedMeshSupply0425.supply (G:=law K F) RP (CutHost.embed.mpr LU)
    (fun T => ⟨point K (F T),rfl⟩)
  obtain ⟨M,M0,ML⟩ := seed (RealGrid.ready (F (rat l)))
  have EXT (M : Int) (M0 : 0≤M) : M≤next C M := by
    have H := Int.mul_nonneg C0 M0
    unfold next
    omega
  obtain ⟨N,MN,H⟩ := tree RP (next C) EXT Step T (leftWindow l u LU) (rightWindow l u LU) M0 ML
  exact ⟨N,Int.le_trans M0 MN,H⟩

theorem all (K : Point) {F : Point → Point} {l u : Value}
    (D : UniformAt (law K F) F l u) (O : le l u) :
    ∃ M : Int, 0<M ∧ OnBound M F l u := by
  by_cases E : l.v*u.d < u.v*l.d
  · obtain ⟨M,M0,B⟩ := stock K D E
    exact ⟨M+1,Int.add_pos_of_nonneg_of_pos M0 (by decide),
      ODEUniformUniqueness0440.boundMono (Int.le_add_of_nonneg_right (by decide)) B⟩
  · exact ODEWithoutStock0445.collapsed O E

theorem flat {K : Point} {F : Point → Point} {a b : Value}
    (D : UniformAt (law K F) F a b) (AB : le a b) :
    UniformAnchoredFlat0505.UniformAnchoredZero (fun T => point (factor K T) (F T)) a b := by
  obtain ⟨M,MP,MF⟩ := all K D AB
  obtain ⟨N,NP,F0⟩ := ScalarODEUniqueness0450.factorBound K a b
  obtain ⟨C,C0,KC⟩ := seed (RealGrid.ready K)
  obtain ⟨E,E0,KE⟩ := seed (RealGrid.ready (reflect K))
  let U := max M (C*M+1)
  let V := max N (E*N+1)
  have UP : 0<U := Int.lt_of_lt_of_le MP (Int.le_max_left ..)
  have U1 := UniformStockManagement0440.chartMono (Int.le_max_left (b:=C*M+1) (a:=M)) MF
  have U2 := UniformStockManagement0440.graphMono (Int.le_max_right (a:=M) (b:=C*M+1))
    (lawBound C0 (Int.le_of_lt MP) KC MF)
  have V1 := UniformStockManagement0440.chartMono (Int.le_max_left (a:=N) (b:=E*N+1)) F0
  have V2 : GraphBound V (ScalarExpODE0445.law (reflect K)) a b :=
    UniformStockManagement0440.graphMono (Int.le_max_right (a:=N) (b:=E*N+1))
      (lawBound E0 (Int.le_of_lt NP) KE F0)
  obtain ⟨W,WP,P,Q,DP,DQ⟩ := UniformStockManagement0440.combine UP U1 U2 V1 V2
  have A := UniformAnchoredProduct0510.uniform WP P Q DP DQ D
    (fromTwoEndpoints (ScalarExpAll0445.uniform (reflect K) a b))
    (ScalarODEUniqueness0450.factorContinuous K a b)
  intro j J
  obtain ⟨m,MP0,W⟩ := A j J
  refine ⟨m,MP0,fun T Y HT HY O P0 => ?_⟩
  have G : UniformProductRule0440.graph (law K F) (ScalarExpODE0445.law (reflect K))
      F (factor K) T AnchoredFlat0450.z :=
    ⟨point K (F T),point (reflect K) (factor K T),rfl,rfl,
      (ScalarODEUniqueness0450.cancel K (factor K T) (F T)).symm⟩
  have W0 := W T Y AnchoredFlat0450.z HT HY G O P0
  have R : UniformProductRule0440.primitive F (factor K) = (fun T => point (factor K T) (F T)) :=
    funext fun T => pointComm _ _
  rw [R] at W0
  exact W0

/-- A chart-wide ordinary anchored modulus suffices for the exact
    scalar exponential flow; neither Bar nor stock is assumed. -/
theorem flow {K : Point} {F : Point → Point} {a b : Value} {X Y : Point}
    (D : UniformAt (law K F) F a b)
    (HX : HeightWindow a b X) (HY : HeightWindow a b Y) :
    F Y = point (exp (sub (phase K Y) (phase K X))) (F X) := by
  have C := UniformAnchoredRealConstant0505.constantOnClosed (ODEWithoutStock0445.boundsOrdered HX)
    (flat D (ODEWithoutStock0445.boundsOrdered HX)) HY HX
  let PX := phase K X
  let PY := phase K Y
  have L := CompletedExpCut0400.positive PX
  have U := CompletedExpCut0400.positive PY
  obtain ⟨l,u,LP,LU,_,_,XL,XU,YL,YU,_,_⟩ := ProductChart0405.chart L U U
  have UP := ReciprocalOrder0330.pointPositive LP (Int.le_of_lt LU)
  have NX : factor K X = ReciprocalCutPoint0350.point LP UP XL XU :=
    (ScalarODEUniqueness0450.factorEq K X).trans
      (CutHost.extensional _ _ (ExponentialNegation0410.expNeg PX LP UP XL XU))
  have NY : factor K Y = ReciprocalCutPoint0350.point LP UP YL YU :=
    (ScalarODEUniqueness0450.factorEq K Y).trans
      (CutHost.extensional _ _ (ExponentialNegation0410.expNeg PY LP UP YL YU))
  have INV : point (exp PY) (factor K Y) = rat (atom 1) := by
    rw [NY]
    exact CutHost.extensional _ _ (ProductReciprocal0405.inverse LP UP YL YU)
  have Q : exp (sub PY PX) = point (exp PY) (factor K X) := by
    rw [NX]
    exact CutHost.extensional _ _ (ExponentialQuotient0410.expSub PY PX LP UP XL XU)
  calc
    F Y = point (rat (atom 1)) (F Y) := (oneLeft _).symm
    _ = point (point (exp PY) (factor K Y)) (F Y) := congrArg (fun p => point p (F Y)) INV.symm
    _ = point (exp PY) (point (factor K Y) (F Y)) := associate _ _ _
    _ = point (exp PY) (point (factor K X) (F X)) := congrArg (point (exp PY)) C
    _ = point (point (exp PY) (factor K X)) (F X) := (associate _ _ _).symm
    _ = point (exp (sub PY PX)) (F X) := congrArg (fun p => point p (F X)) Q.symm

theorem existsUniqueOn (K X V : Point) {a b : Value}
    (HX : HeightWindow a b X) :
    ∃ F : Point → Point, UniformAt (law K F) F a b ∧ F X=V ∧
      ∀ G, UniformAt (law K G) G a b → G X=V → ∀ Y, HeightWindow a b Y → G Y=F Y := by
  obtain ⟨F,S,I,_⟩ := ScalarODEInitialExists0450.existsUniqueAt K X V
  have D : UniformAt (law K F) F a b := fromTwoEndpoints (S a b (ODEWithoutStock0445.boundsOrdered HX))
  exact ⟨F,D,I,fun G DG J Y HY => by rw [flow DG HX HY,flow D HX HY,J,I]⟩

/-- For this scalar equation the anchored hypothesis and the stronger
    two-moving-endpoint form agree on inhabited charts. This is a
    consequence of the exact flow, not assumed in proving it. -/
theorem recoverTwoEndpoints {K X : Point} {F : Point → Point} {a b : Value}
    (D : UniformAt (law K F) F a b) (HX : HeightWindow a b X) :
    GenericUniformFTC0430.UniformDerivative (law K F) F a b := by
  obtain ⟨G,SG,IX,_⟩ := ScalarODEInitialExists0450.existsUniqueAt K X (F X)
  have DD := SG a b (ODEWithoutStock0445.boundsOrdered HX)
  have A : UniformAt (law K G) G a b := fromTwoEndpoints DD
  have E (T : Point) (HT : HeightWindow a b T) : F T=G T := by
    rw [flow D HX HT,flow A HX HT,IX]
  intro j J
  obtain ⟨m,MP,W⟩ := DD j J
  refine ⟨m,MP,fun T A B V HT HA HB AB0 FV TA TB => ?_⟩
  change V=point K (F T) at FV
  have FG : law K G T V := FV.trans (congrArg (point K) (E T HT))
  have H := W T A B V HT HA HB AB0 FG TA TB
  unfold GenericUniformFTC0430.secant at H ⊢
  rw [E A HA,E B HB]
  exact H

#print axioms ordered
#print axioms all
#print axioms flat
#print axioms flow
#print axioms existsUniqueOn
#print axioms recoverTwoEndpoints
end CoefficientPole.UniformAnchoredScalar0510
