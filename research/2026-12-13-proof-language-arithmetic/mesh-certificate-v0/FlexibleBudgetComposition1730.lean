import FlexibleChartIntegral1725
import CofinalBudgetComposition1705
set_option autoImplicit false
namespace FlexibleBudgetComposition
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Family Supply)
open NamedGraph (Agree)
open SquareTagIntegration (ApproxMatch)
open SignedOrderCore
open CofinalMeshBudget (Geometry)
variable {X Y Z : Family}

/-- Compose approximate matches without any convergence or supply
    premise on the intermediate family. Its witnesses come from X. -/
theorem trans (L : ApproxMatch X Y) (R : ApproxMatch Y Z) : ApproxMatch X Z := by
  intro n j hj
  have hh := mulPos (positive 1) hj
  obtain ⟨m,P⟩ := R n (2*j) hh
  obtain ⟨k,Q⟩ := L m (2*j) hh
  refine ⟨k,?_⟩
  intro v V
  obtain ⟨w,W,L'⟩ := Q v V
  obtain ⟨u,U,R'⟩ := P w W
  exact ⟨u,U,TubeAtlas.near_join L' R'⟩

/-- A finite certificate chain needs no supplied meshes at its interior
    vertices. Each step transports the preceding step's actual witness. -/
inductive Chain : Family → Family → Type where
  | single {X Y : Family} (M : ApproxMatch X Y) : Chain X Y
  | next {X Y Z : Family} (P : Chain X Y) (M : ApproxMatch Y Z) : Chain X Z

theorem flatten (P : Chain X Y) : ApproxMatch X Y := by
  induction P with
  | single M => exact M
  | next _ M I => exact trans I M

theorem supply (P : ApproxMatch X Y) (S : Supply X) : Supply Y := by
  intro n
  obtain ⟨k,K⟩ := P n 1 (positive 0)
  obtain ⟨v,V⟩ := S k
  obtain ⟨w,W,_⟩ := K v V
  exact ⟨w,W⟩

variable {a b : Value} {f g : Value→Value} {A B C : Graph}

theorem matching (F : Geometry f a b) (G : Geometry g (f a) (f b))
    (ab : lt a b) (L : FlexibleMeshBudget.Cofinal f A B a b)
    (R : FlexibleMeshBudget.Cofinal g B C (f a) (f b)) :
    ApproxMatch (ordinary A a b) (ordinary C (g (f a)) (g (f b))) :=
  trans (FlexibleMeshBudget.matching F L ab)
    (FlexibleMeshBudget.matching G R (F.1.2 a b (refl _) ab (refl _)))

theorem integral (F : Geometry f a b) (G : Geometry g (f a) (f b))
    (ab : lt a b) (L : FlexibleMeshBudget.Cofinal f A B a b)
    (R : FlexibleMeshBudget.Cofinal g B C (f a) (f b))
    (s : Supply (ordinary A a b)) (c : Integrates C (g (f a)) (g (f b))) :
    Integrates A a b ∧ Agree (ordinary A a b) (ordinary C (g (f a)) (g (f b))) := by
  have e := SquareTagIntegration.agree_match (MixedCriterion.law c.2) (matching F G ab L R)
  exact ⟨⟨s,CleanCut.cut s (NamedGraph.trans c.1 e ⟨e.2,e.1⟩).1⟩,e⟩

#print axioms flatten
#print axioms supply
#print axioms trans
#print axioms matching
#print axioms integral
end FlexibleBudgetComposition
