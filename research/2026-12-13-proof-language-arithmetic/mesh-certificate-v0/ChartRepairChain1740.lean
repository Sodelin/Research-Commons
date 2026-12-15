import ReverseCellSupport1740
set_option autoImplicit false
namespace ChartRepairChain
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open CofinalMeshBudget (Geometry)
open SquareTagIntegration (ApproxMatch)
open CofinalChart (Chart inverse_inside)
open ClosureTag (Inside)
open IntrinsicDirectedAnchor (intrinsic)

theorem rooted {a b : Value} {f : Value→Value} {A B : Graph}
    (F : Chart f a b) (ab : lt a b)
    (P : FlexibleMeshBudget.Cofinal f A B a b)
    (R : ReverseCellSupport.Repair f A B a b) (T : Integrates B (f a) (f b))
    {U V : CutHost.Point} (h : Inside (f a) (f b) U) (g : Inside (f a) (f b) V) :
    Agree (intrinsic A (inverse_inside F h) (inverse_inside F g)) (intrinsic B h g) :=
  let E:=ReverseCellSupport.repair_exact (CofinalChartIntegral.geometry F) ab P R T
  FlexibleChartIntegral.rooted_order_free F ab P E.1.1 T h g

/-- A pair of actual endpoints and its unchosen tag graph. -/
structure Carrier where
  graph : Graph
  left : Value
  right : Value

def family (P : Carrier) := ordinary P.graph P.left P.right
def ready (P : Carrier) := Integrates P.graph P.left P.right

/-- Each interior edge retains its own legality condition. The starting,
    interior and ending families do not have independently chosen meshes. -/
inductive Path : Carrier→Carrier→Type where
  | empty (P : Carrier) : Path P P
  | step {P Q : Carrier} (f : Value→Value)
      (g : Geometry f P.left P.right)
      (span : lt P.left P.right)
      (eL : f P.left=Q.left) (eR : f P.right=Q.right)
      (F : FlexibleMeshBudget.Cofinal f P.graph Q.graph P.left P.right)
      (R : ReverseCellSupport.Repair f P.graph Q.graph P.left P.right) : Path P Q
  | append {P Q R : Carrier} (l : Path P Q) (r : Path Q R) : Path P R

theorem evaluate {P Q : Carrier} (H : Path P Q) (T : ready Q) :
    ready P ∧ Agree (family P) (family Q) := by
  induction H with
  | empty P =>
    have K := MixedCriterion.law T.2
    exact ⟨T,K,K⟩
  | @step P Q f g span eL eR F R =>
    have T' : Integrates Q.graph (f P.left) (f P.right) := by
      rw [eL,eR]; exact T
    have L := ReverseCellSupport.repair_exact g span F R T'
    unfold family
    rw [←eL,←eR]
    exact L
  | append l r I J =>
    obtain ⟨W,W'⟩ := J T
    obtain ⟨V,V'⟩ := I W
    exact ⟨V,NamedGraph.trans W.1 V' W'⟩

theorem transported {P Q : Carrier} (H : Path P Q) (T : ready Q) :
    ApproxMatch (family P) (family Q) ∧ ApproxMatch (family Q) (family P) :=
  (BidirectionalReadout.matches_iff T).mpr (evaluate H T)

#print axioms rooted
#print axioms evaluate
#print axioms transported
end ChartRepairChain
