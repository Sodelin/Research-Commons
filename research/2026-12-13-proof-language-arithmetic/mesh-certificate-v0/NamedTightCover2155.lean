import NamedCoverMidpoint2155
import BernsteinBallCapture2155
import BisectionBadPath2155
import BernsteinCompactRunner2150
set_option autoImplicit false
namespace CoefficientPole.NamedTightCover2155
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open NamedGraph (constant)
open MetricChart (Close)
open RelationalTail (Family Late Sep)
open PoleFixture (In)
open WindowSlope (le)
open NamedCoverMidpoint2155 (Ball Covered)
open BernsteinNamedCompact2150 (PointApart Budget)

def TightCover (a b : Value) : Prop :=
  ∀ Good : Ball → Prop,
    (∀ X : Family, Center a b X → ∃ B : Ball,
      Good B ∧ Center a b B.1 ∧ 0<B.2 ∧ Close (2*B.2) B.1 X) →
    Covered Good a b

def BranchCenters (a b : Value) : Prop :=
  ∀ l r, GaugeBar.Branch a b l r →
    ∃ X : Family, Center a b X ∧ ∀ i x, Late X i x → In (l i) (r i) x

theorem fromBar (a b : Value) (C : BranchCenters a b) (Bar : GaugeBar.Bar a b) :
    TightCover a b := by
  intro Good G
  apply Bar (Covered Good) (NamedCoverMidpoint2155.merge Good)
  intro l r Br
  obtain ⟨X,CX,L⟩ := C l r Br
  obtain ⟨B,H,_,K,A⟩ := G X CX
  have P : 0<2*B.2 := Int.mul_pos (by decide) K
  obtain ⟨i,I⟩ := GaugeBar.narrow Br (2*B.2)
  refine ⟨i,NamedCoverMidpoint2155.single Good (l i) (r i) B H ?_⟩
  intro t T
  exact NamedContinuity.join CX.1 A (BernsteinBallCapture2155.captureCell P I i (L i) t T)

theorem fromDecidable (a b : Value) (C : BranchCenters a b) (Good : Ball → Prop)
    [∀ x y, Decidable (Covered Good x y)]
    (G : ∀ X : Family, Center a b X → ∃ B : Ball,
      Good B ∧ Center a b B.1 ∧ 0<B.2 ∧ Close (2*B.2) B.1 X) :
    Covered Good a b := by
  apply BisectionBadPath2155.decidable_bar a b (Covered Good) (NamedCoverMidpoint2155.merge Good)
  intro l r Br
  obtain ⟨X,CX,L⟩ := C l r Br
  obtain ⟨B,H,_,K,A⟩ := G X CX
  have P : 0<2*B.2 := Int.mul_pos (by decide) K
  obtain ⟨i,I⟩ := GaugeBar.narrow Br (2*B.2)
  exact ⟨i,NamedCoverMidpoint2155.single Good (l i) (r i) B H
    (fun t T => NamedContinuity.join CX.1 A (BernsteinBallCapture2155.captureCell P I i (L i) t T))⟩

theorem uniform (p : Row) (a b : Value) (O : le a b) (P : PointApart p a b) (C : TightCover a b) :
    ∃ k, 0<k ∧ BernsteinLocalMargin2140.NamedAway p a b k := by
  obtain ⟨L,GL,CL⟩ := C (Budget p a b) (fun X CX => by
    obtain ⟨m,M⟩ := BernsteinNamedCompact2150.localBudget p O P CX
    exact ⟨(X,m),M,CX,M.2.1,NamedContinuity.close_of_agree ⟨CX.2.1,CX.2.1⟩
      (Int.mul_pos (by decide) M.2.1)⟩)
  obtain ⟨k,K,U⟩ := BernsteinNamedCompact2150.combine p a b L GL
  refine ⟨k,K,(BernsteinLocalMargin2140.named_away_iff p a b k).mpr ?_⟩
  intro t I
  obtain ⟨B,E,N⟩ := CL t I
  exact U B E t I N

#print axioms fromBar
#print axioms fromDecidable
#print axioms uniform
end CoefficientPole.NamedTightCover2155
