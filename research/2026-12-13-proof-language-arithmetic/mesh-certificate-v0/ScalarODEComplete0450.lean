import ScalarODEUniqueness0450
import ScalarODEStock0450
set_option autoImplicit false

namespace CoefficientPole.ScalarODEComplete0450
open ModulusZone (Value)
open CutHost (Point less rat sub)
open MovingWindow (atom)
open RealGrid (guess)
open ExpUniform0420 (HeightWindow)
open ExpReflectedDerivative0435 (reflect)
open ScalarExpODE0445 (phase solution)
open ScalarODEUniqueness0450 (factor equation)
open UniformProductRule0440 (OnBound GraphBound UniformContinuous)
open GenericUniformFTC0430 (UniformDerivative)
open ProductPoint0405 (point)
open CompletedExpCut0400 (exp)
open UniformStockManagement0440 (chartMono graphMono)

theorem stocks {K : Point} {F : Point → Point} {l u : Value}
    (D : UniformDerivative (equation K F) F l u) (O : WindowSlope.le l u) :
    ∃ M : Int, 0<M ∧ OnBound M F l u ∧ OnBound M (factor K) l u ∧
      GraphBound M (equation K F) l u ∧ GraphBound M (ScalarExpODE0445.law (reflect K)) l u := by
  obtain ⟨M,MP,B⟩ := ScalarODEStock0450.all K D O
  obtain ⟨N,NP,C⟩ := ScalarODEUniqueness0450.factorBound K l u
  obtain ⟨a,A,AK⟩ := ScalarODEStock0450.seed (RealGrid.ready K)
  obtain ⟨b,B0,BK⟩ := ScalarODEStock0450.seed (RealGrid.ready (reflect K))
  have D0 := ScalarODEStock0450.lawBound A (Int.le_of_lt MP) AK B
  have D1 := ScalarODEStock0450.lawBound B0 (Int.le_of_lt NP) BK C
  let Z := max (max M N) (max (a*M+1) (b*N+1))
  have MZ : M≤Z := Int.le_trans (Int.le_max_left ..) (Int.le_max_left ..)
  have NZ : N≤Z := Int.le_trans (Int.le_max_right ..) (Int.le_max_left ..)
  have AZ : a*M+1≤Z := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have BZ : b*N+1≤Z := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  exact ⟨Z,Int.lt_of_lt_of_le MP MZ,chartMono MZ B,chartMono NZ C,graphMono AZ D0,graphMono BZ D1⟩

theorem flow {K : Point} {F : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative (equation K F) F l u) (O : WindowSlope.le l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) :
    F Y = point (exp (sub (phase K Y) (phase K X))) (F X) := by
  obtain ⟨M,MP,PF,PA,DF,DA⟩ := stocks D O
  exact ScalarODEUniqueness0450.flow MP PF PA DF DA (ScalarODEStock0450.continuity K D O) D HX HY

theorem initialFlow {K : Point} {F : Point → Point} {l u : Value} {T : Point}
    (D : UniformDerivative (equation K F) F l u) (O : WindowSlope.le l u)
    (H0 : HeightWindow l u (rat (atom 0))) (HT : HeightWindow l u T) :
    F T = point (solution K T) (F (rat (atom 0))) := by
  obtain ⟨M,MP,PF,PA,DF,DA⟩ := stocks D O
  exact ScalarODEUniqueness0450.initialFlow MP PF PA DF DA (ScalarODEStock0450.continuity K D O) D H0 HT

/-- Global means certifying the uniform two-point derivative on each
    bounded real chart, not one uniform modulus over the whole line. -/
def Solves (K : Point) (F : Point → Point) : Prop :=
  ∀ l u : Value, WindowSlope.le l u → UniformDerivative (equation K F) F l u

private theorem common (X Y : Point) :
    ∃ l u : Value, WindowSlope.le l u ∧ HeightWindow l u X ∧ HeightWindow l u Y := by
  obtain ⟨a,A⟩ := X.left
  obtain ⟨b,B⟩ := Y.left
  obtain ⟨c,C⟩ := X.right
  obtain ⟨d,D⟩ := Y.right
  have H : ∃ l, X.L l ∧ Y.L l := by
    by_cases E : a.v*b.d≤b.v*a.d
    · exact ⟨a,A,CutAudit.down Y.core E B⟩
    · exact ⟨b,CutAudit.down X.core (Int.le_of_lt (Int.lt_of_not_ge E)) A,B⟩
  have J : ∃ u, X.U u ∧ Y.U u := by
    by_cases E : c.v*d.d≤d.v*c.d
    · exact ⟨d,CutAudit.up X.core E C,D⟩
    · exact ⟨c,C,CutAudit.up Y.core (Int.le_of_lt (Int.lt_of_not_ge E)) D⟩
  obtain ⟨l,XL,YL⟩ := H
  obtain ⟨u,XU,YU⟩ := J
  exact ⟨l,u,Int.le_of_lt (CutAudit.separated X.core XL XU),
    ⟨CutHost.asymm (CutHost.left.mpr XL),CutHost.asymm (CutHost.right.mpr XU)⟩,
    ⟨CutHost.asymm (CutHost.left.mpr YL),CutHost.asymm (CutHost.right.mpr YU)⟩⟩

theorem trajectory {K : Point} {F : Point → Point} (D : Solves K F) (X Y : Point) :
    F Y = point (exp (sub (phase K Y) (phase K X))) (F X) := by
  obtain ⟨l,u,O,HX,HY⟩ := common X Y
  exact flow (D l u O) O HX HY

theorem fromZero {K : Point} {F : Point → Point} (D : Solves K F) (T : Point) :
    F T = point (solution K T) (F (rat (atom 0))) := by
  obtain ⟨l,u,O,H0,HT⟩ := common (rat (atom 0)) T
  exact initialFlow (D l u O) O H0 HT

theorem unique {K : Point} {F G : Point → Point} (DF : Solves K F) (DG : Solves K G)
    {X : Point} (H : F X=G X) : F=G := by
  funext Y
  rw [trajectory DF X Y,trajectory DG X Y,H]

theorem normalizedExistsUnique (K : Point) :
    ∃ F : Point → Point, Solves K F ∧ F (rat (atom 0)) = rat (atom 1) ∧
      ∀ G, Solves K G → G (rat (atom 0)) = rat (atom 1) → G=F := by
  have S : Solves K (solution K) := fun l u _ => ScalarExpAll0445.uniform K l u
  have I := CutHost.extensional _ _ (ScalarExpODE0445.initial K)
  exact ⟨solution K,S,I,fun G D H => unique D S (H.trans I.symm)⟩

#print axioms stocks
#print axioms flow
#print axioms unique
#print axioms normalizedExistsUnique
end CoefficientPole.ScalarODEComplete0450
