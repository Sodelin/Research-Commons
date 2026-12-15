import ExpandingChartIntegral1650
set_option autoImplicit false
namespace ExpandingChartTagSupport
open ExpandingChart (Chart)
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open RelationalTail (Supply)
open AdjacentSplice (Same)
open RealLinear (mul)
open WindowSlope (le)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open SignedOrderCore
open Spike.Stack (transV)
variable {a b x y : Value} {f w : Value→Value} {G : Graph}

def Pull (f w : Value→Value) (G : Graph) : Graph :=
  fun t v=>∃ z u, G z u ∧ Same (f t) z ∧ Same v (mul (w t) u)

def Admitted (f : Value→Value) (G : Graph) (t : Value) :=
  ∃ z u, G z u ∧ Same (f t) z

def PreimageDense (f : Value→Value) (G : Graph) (a b : Value) :=
  ∀ t l r, le a t → le t b → lt l t → lt t r →
    ∃ x, le a x ∧ le x b ∧ lt l x ∧ lt x r ∧ Admitted f G x

theorem dense_iff : Dense (Pull f w G) a b ↔ PreimageDense f G a b := by
  constructor
  · intro d t l r atv tb lt tr
    obtain ⟨x,v,L,R,H,K,z,u,g,j,_⟩ := d t l r atv tb lt tr
    exact ⟨x,L,R,H,K,z,u,g,j⟩
  · intro d t l r atv tb lt tr
    obtain ⟨x,L,R,H,K,z,u,g,j⟩ := d t l r atv tb lt tr
    exact ⟨x,mul (w x) u,L,R,H,K,z,u,g,j,rfl⟩

theorem independent (w' : Value→Value) :
    Dense (Pull f w G) a b ↔ Dense (Pull f w' G) a b :=
  dense_iff.trans dense_iff.symm

theorem supply_iff (ab : lt a b) :
    Supply (ordinary (Pull f w G) a b) ↔ PreimageDense f G a b :=
  ⟨fun h=>dense_iff.mp (OrdinaryTag.supply.mp h).2,
    fun h=>OrdinaryTag.supply.mpr ⟨ab,dense_iff.mpr h⟩⟩

/-- Legal support is a necessary and sufficient extra condition once the
    cofinal cell-error receipts have been established on the subwindow. -/
theorem local_iff (c : Chart f a b) (g : Integrates G (f a) (f b))
    (ax : le a x) (xy : lt x y) (yb : le y b)
    (j : MonotoneMeshBudget.Cofinal f (Pull f w G) G x y) :
    PreimageDense f G x y ↔ Integrates (Pull f w G) x y ∧
      Agree (ordinary (Pull f w G) x y) (ordinary G (f x) (f y)) := by
  refine ⟨?_,fun h=>(supply_iff xy).mp h.1.1⟩
  intro h
  have xB := transV (weak xy) yb
  have yA := transV ax (weak xy)
  have gl := c.geometry.2.1 a x (refl _) ax xB
  have gm := c.geometry.2.2.1 x y ax xy yb
  have gr := c.geometry.2.1 y b yA yb (refl _)
  have t := (IntrinsicNamedAddition.restrict g gl gm gr).1
  have C : MonotoneMeshBudget.Geometry f x y c.D :=
    ⟨c.geometry.1,
      fun p q xp pq qy=>c.geometry.2.1 p q (transV ax xp) pq (transV qy yb),
      fun p q xp pq qy=>c.geometry.2.2.1 p q (transV ax xp) pq (transV qy yb),
      fun k p q hk xp pq qy=>c.geometry.2.2.2 k p q hk (transV ax xp) pq (transV qy yb)⟩
  exact MonotoneMeshBudget.recover C j xy ((supply_iff xy).mpr h) t

/-- The weight need not be a function. It may admit several values or
    depend on the target ordinate. What matters for supply is that one
    value is available at the chosen legal target witness. -/
def RelPull (f : Value→Value) (W : Value→Value→Value→Prop) (G : Graph) : Graph :=
  fun t v=>∃ z u,G z u ∧ Same (f t) z ∧ W t u v

def RelPreimageDense (f : Value→Value) (W : Value→Value→Value→Prop) (G : Graph) (a b : Value) :=
  ∀ t l r, le a t → le t b → lt l t → lt t r →
    ∃ x, le a x ∧ le x b ∧ lt l x ∧ lt x r ∧
      ∃ z u v, G z u ∧ Same (f x) z ∧ W x u v

theorem relational_density {W : Value→Value→Value→Prop} :
    Dense (RelPull f W G) a b ↔ RelPreimageDense f W G a b := by
  constructor
  · intro d t l r A B L R
    obtain ⟨x,v,ax,xb,lx,xr,z,u,g,e,w⟩ := d t l r A B L R
    exact ⟨x,ax,xb,lx,xr,z,u,v,g,e,w⟩
  · intro d t l r A B L R
    obtain ⟨x,ax,xb,lx,xr,z,u,v,g,e,w⟩ := d t l r A B L R
    exact ⟨x,v,ax,xb,lx,xr,z,u,g,e,w⟩

/-- Only a single extendible witness is required for each admitted
    source tag, not totality on all possible ordinates. -/
theorem relational_at_least_one {W : Value→Value→Value→Prop}
    (extend : ∀ t, le a t → le t b → Admitted f G t →
      ∃ z u v, G z u ∧ Same (f t) z ∧ W t u v) :
    Dense (RelPull f W G) a b ↔ PreimageDense f G a b := by
  constructor
  · intro d t l r A B L R
    obtain ⟨x,ax,xb,lx,xr,z,u,v,g,e,w⟩ := relational_density.mp d t l r A B L R
    exact ⟨x,ax,xb,lx,xr,z,u,g,e⟩
  · intro d
    apply relational_density.mpr
    intro t l r A B L R
    obtain ⟨x,ax,xb,lx,xr,h⟩ := d t l r A B L R
    exact ⟨x,ax,xb,lx,xr,extend x ax xb h⟩

theorem relational_integral_iff {W : Value→Value→Value→Prop}
    (c : Chart f a b) (g : Integrates G (f a) (f b))
    (ax : le a x) (xy : lt x y) (yb : le y b)
    (j : MonotoneMeshBudget.Cofinal f (RelPull f W G) G x y) :
    RelPreimageDense f W G x y ↔ Integrates (RelPull f W G) x y ∧
      Agree (ordinary (RelPull f W G) x y) (ordinary G (f x) (f y)) := by
  refine ⟨?_,fun h=>relational_density.mp (OrdinaryTag.supply.mp h.1.1).2⟩
  intro h
  have xB := transV (weak xy) yb
  have yA := transV ax (weak xy)
  have gl := c.geometry.2.1 a x (refl _) ax xB
  have gm := c.geometry.2.2.1 x y ax xy yb
  have gr := c.geometry.2.1 y b yA yb (refl _)
  have t := (IntrinsicNamedAddition.restrict g gl gm gr).1
  have C : MonotoneMeshBudget.Geometry f x y c.D :=
    ⟨c.geometry.1,
      fun p q xp pq qy=>c.geometry.2.1 p q (transV ax xp) pq (transV qy yb),
      fun p q xp pq qy=>c.geometry.2.2.1 p q (transV ax xp) pq (transV qy yb),
      fun k p q hk xp pq qy=>c.geometry.2.2.2 k p q hk (transV ax xp) pq (transV qy yb)⟩
  exact MonotoneMeshBudget.recover C j xy (OrdinaryTag.supply.mpr ⟨xy,relational_density.mpr h⟩) t

#print axioms relational_integral_iff
#print axioms relational_density
#print axioms relational_at_least_one
#print axioms dense_iff
#print axioms independent
#print axioms supply_iff
#print axioms local_iff
end ExpandingChartTagSupport
