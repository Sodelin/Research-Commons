import BranchSubstitution0320
set_option autoImplicit false
namespace CoefficientPole.CompletedBranchGlue0320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RationalDensity (Graph Dense)
open RelationalTail (Family Supply Cauchy Upper Lower)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open WindowSlope (le)
open SignedOrderCore (weak)
open DerivativeSeriesChart0155 (Chart)
open ParametricMesh0230 (jointRead)
open CompletedMeshSeam0320 (readings Split)
open OrderFreeValueIntegral0255 (integral)
open PiecewiseMesh (pair)

theorem halfLeft {a r b : Value} {U : Family} (HU : Center a b U) (L : Upper U r) : Center a r U :=
  ⟨HU.1,HU.2.1,HU.2.2.1,fun _ Y => CutAudit.up (MetricChart.core HU.1 HU.2.1) (weak Y) L⟩

theorem halfRight {a r b : Value} {V : Family} (HV : Center a b V) (R : Lower V r) : Center r b V :=
  ⟨HV.1,HV.2.1,fun _ Y => CutAudit.down (MetricChart.core HV.1 HV.2.1) (weak Y) R,HV.2.2.2⟩

theorem halfSupply {gl gr : Value → Graph} {a r b : Value} {X U V : Family}
    (AR : le a r) (RB : le r b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (L : Upper U r) (R : Lower V r)
    (DL : ∀ x, Dense (gl x) a r) (DR : ∀ x, Dense (gr x) r b) :
    Supply (readings gl a b a r X U (constant r)) ∧
    Supply (readings gr a b r b X (constant r) V) := by
  have A := FamilyFTC.trans AR RB
  obtain ⟨s,RS,US⟩ := CleanCut.roundedU HU.1 HU.2.1 L
  obtain ⟨t,TR,VT⟩ := CleanCut.roundedL HV.1 HV.2.1 R
  have LB := BernsteinLocalMargin2140.rationalCenter (a:=a) (b:=r) (x:=r) ⟨AR,SignedOrderCore.refl _⟩
  have RB0 := BernsteinLocalMargin2140.rationalCenter (a:=r) (b:=b) (x:=r) ⟨SignedOrderCore.refl _,RB⟩
  have R0 := BernsteinLocalMargin2140.rationalCenter (a:=r) (b:=r) (x:=r)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  exact ⟨CompletedMeshSeam0320.supply gl A AR HX (halfLeft HU L) LB DL
      ⟨s,US,R0.2.2.1 s RS⟩,
    CompletedMeshSeam0320.supply gr A RB HX RB0 (halfRight HV R) DR
      ⟨t,R0.2.2.2 t TR,VT⟩⟩

/-- Combining changes of variables across a seam keeps the original
    unsplit signed integrand as the source name. The image can fold,
    cross back over itself, or have equal outer endpoints. -/
theorem glue (p q : Row) (l k : Nat)
    {g gl gr : Value → Graph} {a r b c d : Value}
    {X U V X' U' R' V' : Family} {s P N : Int}
    (AR : le a r) (RB : le r b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (L : Upper U r) (R : Lower V r) (DL : ∀ x, Dense (gl x) a r) (DR : ∀ x, Dense (gr x) r b)
    (DG : ∀ x, Dense (g x) a b)
    (S : Split g gl gr a b a r b)
    (O : le c d) (C : Chart p q l k c d X' s P N)
    (HU' : Center c d U') (HR' : Center c d R') (HV' : Center c d V')
    (LC : Cauchy (readings gl a b a r X U (constant r)))
    (RC : Cauchy (readings gr a b r b X (constant r) V))
    (AL : Agree (readings gl a b a r X U (constant r)) (integral p q l k c d X' U' R'))
    (AR' : Agree (readings gr a b r b X (constant r) V) (integral p q l k c d X' R' V')) :
    Supply (jointRead g a b X U V) ∧ Cauchy (jointRead g a b X U V) ∧
      Agree (jointRead g a b X U V) (integral p q l k c d X' U' V') := by
  obtain ⟨LS,RS⟩ := halfSupply AR RB HX HU HV L R DL DR
  obtain ⟨C0,A0⟩ := CompletedMeshSeam0320.complete AR RB HU.1 HV.1 L R S LS RS LC RC
  have E := OrderFreeFoldSeams0315.glue p q l k O C HU' HR' HV' LS LC RS RC AL AR'
  exact ⟨ParametricMesh0230.supply g (FamilyFTC.trans AR RB) HX HU HV DG ⟨r,L,R⟩,
    C0,NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨LS,RS⟩) A0 E⟩

#print axioms halfLeft
#print axioms halfRight
#print axioms halfSupply
#print axioms glue
end CoefficientPole.CompletedBranchGlue0320
