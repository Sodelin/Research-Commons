import SpotMeshAnchor0250
import CompletedQuotientLocal0250
set_option autoImplicit false
namespace CoefficientPole.ActualQuotientMeshMean0250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Late)
open DerivativeSeriesChart0155 (Chart)
open NamedContinuity (Center clip join)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open CutAudit (lt)
open MovingWindow (Near)
open FreeSeam (Block)
open ValueJetMeshComparison0245 (actualGraph)
open CompletedOffCenterSecant0215 (value)
open RationalMeshMean0235 (mean)
open FiniteModulusSum (monotone)

/-- One cutoff in the completed expansion center and in the local
    endpoint neighborhood, plus one late ordinate cutoff. The comparison
    does not make an independent ordinate share its representative with
    the mesh, nor require individual cells to have positive width. -/
theorem localMean (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (HY : Center a b Y) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∃ n : Nat,
      ∀ x, InWindow x a b → Close m X (constant x) →
      ∀ i, m≤i → ∀ u w z v, lt u w →
      Close m Y (constant u) → Close m Y (constant w) →
      Block (actualGraph p q l k x) a b i u w z →
      Late (value p q l k a b X Y) n v → Near e (mean u w z) v := by
  have E2 := Int.mul_pos (by decide : (0:Int)<2) E
  obtain ⟨r,R,n,H⟩ := CompletedQuotientLocal0250.anchor p q l k C HY E2
  have R2 := Int.mul_pos (by decide : (0:Int)<2) R
  refine ⟨2*r,R2,n,fun x WX CX i I u w z v UW CU CW B V => ?_⟩
  have K : r≤2*r := by omega
  apply SpotMeshAnchor0250.block UW E B
  intro p t ord UP PW WT PT G
  have CP := LocalTagOscillation0235.between R2 CU CW UP PW
  have P : Supply (constant p) := fun d => ⟨p,d,Nat.le_refl _,rfl⟩
  have T := LocalTagOscillation0235.constantClose (monotone R2 I PT)
  exact H x t ord v WX WT (clip R K CX) (join P CP T) G V

#print axioms localMean
end CoefficientPole.ActualQuotientMeshMean0250
