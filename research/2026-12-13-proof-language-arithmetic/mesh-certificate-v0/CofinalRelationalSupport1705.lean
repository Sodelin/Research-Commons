import CofinalBudgetComposition1705
import ExpandingChartTagSupport1655
set_option autoImplicit false
namespace CofinalRelationalSupport
open CofinalMeshBudget (Geometry)
open MonotoneMeshBudget (Cofinal)
open ExpandingChartTagSupport (RelPull RelPreimageDense relational_density)
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open SignedOrderCore
open Spike.Stack (transV)
variable {a b x y : Value} {f : Value→Value} {W : Value→Value→Value→Prop} {G : Graph}

theorem restrict_geom (C : Geometry f a b) (ax : le a x) (yb : le y b) : Geometry f x y :=
  ⟨⟨fun p q xp pq qy=>C.1.1 p q (transV ax xp) pq (transV qy yb),
    fun p q xp pq qy=>C.1.2 p q (transV ax xp) pq (transV qy yb)⟩,
    fun j hj=>let ⟨i,hi,E⟩ := C.2 j hj
      ⟨i,hi,fun p q xp pq qy=>E p q (transV ax xp) pq (transV qy yb)⟩⟩

/-- Density of extendible legal tags remains the exact extra requirement
    for a weighted relation even when rank control has no uniform factor. -/
theorem local_iff (C : Geometry f a b) (g : Integrates G (f a) (f b))
    (ax : le a x) (xy : lt x y) (yb : le y b)
    (J : Cofinal f (RelPull f W G) G x y) :
    RelPreimageDense f W G x y ↔ Integrates (RelPull f W G) x y ∧
      Agree (ordinary (RelPull f W G) x y) (ordinary G (f x) (f y)) := by
  refine ⟨?_,fun i=>relational_density.mp (OrdinaryTag.supply.mp i.1.1).2⟩
  intro h
  have l := C.1.1 a x (refl _) ax (transV (weak xy) yb)
  have m := C.1.2 x y ax xy yb
  have r := C.1.1 y b (transV ax (weak xy)) yb (refl _)
  exact CofinalMeshBudget.recover (restrict_geom C ax yb) J xy
    (OrdinaryTag.supply.mpr ⟨xy,relational_density.mpr h⟩) (IntrinsicNamedAddition.restrict g l m r).1

#print axioms restrict_geom
#print axioms local_iff
end CofinalRelationalSupport
