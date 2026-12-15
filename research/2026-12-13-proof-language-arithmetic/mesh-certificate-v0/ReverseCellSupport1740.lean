import BidirectionalReadout1735
import RationalOrdinateRepair
set_option autoImplicit false
namespace ReverseCellSupport
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open CutAudit (lt)
open CofinalMeshBudget (Geometry)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open SquareTagIntegration (ApproxMatch)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
variable {a b : Value} {f : Value→Value} {A B : Graph}

private theorem lt_le {x y z : Value} (p : lt x y) (q : le y z) : lt x z := by
  have s := ltScale z.pos p
  have t := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at s t ⊢
  exact tri s t

private theorem le_lt {x y z : Value} (p : le x y) (q : lt y z) : lt x z := by
  have s := scale z.pos p
  have t := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at s t ⊢
  exact weakStrict s t

/-- One interior witness for each strict rational cell. No selection
    function, time sequence or dense global roster is a premise. -/
def Cells (A : Graph) (a b : Value) :=
  ∀ x y,le a x → lt x y → le y b → ∃ t v,lt x t ∧ lt t y ∧ A t v

theorem dense_iff (ab : lt a b) : Cells A a b ↔ Dense A a b := by
  constructor
  · intro C t p q at' tb pt tq
    obtain ⟨x,y,ax,xy,yb,px,yq,_,_,_,_⟩ := RationalOrdinateRepair.probe ab at' tb pt tq 0
    obtain ⟨z,v,xz,zy,H⟩ := C x y ax xy yb
    exact ⟨z,v,transV ax (weak xz),transV (weak zy) yb,lt_le px (weak xz),le_lt (weak zy) yq,H⟩
  · intro D x y ax xy yb
    obtain ⟨t,xt,ty⟩ := (CutHost.rat y).core.left x xy
    obtain ⟨z,v,_,_,xz,zy,H⟩ := D t x y (transV ax (weak xt)) (transV (weak ty) yb) xt ty
    exact ⟨z,v,xz,zy,H⟩

/-- Target density is accessed on the *same image cell* as the local
    source-retagging witness, so it need not be total everywhere. -/
def Repair (f : Value→Value) (A B : Graph) (a b : Value) :=
  ∀ x y z u,le a x → lt x y → le y b → lt (f x) z → lt z (f y) → B z u →
    ∃ t v,lt x t ∧ lt t y ∧ A t v

theorem repair_cells (F : Geometry f a b) (D : Cells B (f a) (f b))
    (R : Repair f A B a b) : Cells A a b := by
  intro x y ax xy yb
  have l := F.1.1 a x (refl _) ax (transV (weak xy) yb)
  have m := F.1.2 x y ax xy yb
  have r := F.1.1 y b (transV ax (weak xy)) yb (refl _)
  obtain ⟨z,u,lz,zr,J⟩ := D (f x) (f y) l m r
  exact R x y z u ax xy yb lz zr J

theorem repair_reverse (F : Geometry f a b) (ab : lt a b)
    (P : FlexibleMeshBudget.Cofinal f A B a b) (R : Repair f A B a b)
    (T : Integrates B (f a) (f b)) :
    ApproxMatch (ordinary B (f a) (f b)) (ordinary A a b) := by
  obtain ⟨fg,D⟩ := OrdinaryTag.supply.mp T.1
  have C := repair_cells F ((dense_iff fg).mpr D) R
  exact (BidirectionalReadout.reverse_iff_supply (FlexibleMeshBudget.matching F P ab) T).mpr
    (OrdinaryTag.supply.mpr ⟨ab,(dense_iff ab).mp C⟩)

theorem repair_exact (F : Geometry f a b) (ab : lt a b)
    (P : FlexibleMeshBudget.Cofinal f A B a b) (R : Repair f A B a b)
    (T : Integrates B (f a) (f b)) :
    Integrates A a b ∧ NamedGraph.Agree (ordinary A a b) (ordinary B (f a) (f b)) :=
  BidirectionalReadout.integral F ab P (repair_reverse F ab P R T) T

theorem repair_iff (F : Geometry f a b) (ab : lt a b)
    (P : FlexibleMeshBudget.Cofinal f A B a b) (T : Integrates B (f a) (f b)) :
    Repair f A B a b ↔ ApproxMatch (ordinary B (f a) (f b)) (ordinary A a b) := by
  refine ⟨fun R=>repair_reverse F ab P R T,?_⟩
  intro Q
  have D := (OrdinaryTag.supply.mp (FlexibleBudgetComposition.supply Q T.1)).2
  have C := (dense_iff ab).mpr D
  exact fun x y _ _ ax xy yb _ _ _=>C x y ax xy yb

#print axioms dense_iff
#print axioms repair_cells
#print axioms repair_reverse
#print axioms repair_exact
#print axioms repair_iff
end ReverseCellSupport
