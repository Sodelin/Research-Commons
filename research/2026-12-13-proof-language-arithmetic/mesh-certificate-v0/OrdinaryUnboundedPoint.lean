import OrdinarySqueeze
set_option autoImplicit false
namespace OrdinaryUnboundedPoint
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open RelationalTail (Supply Cauchy)
open CutShape (IsCut)
open RationalDensity (Graph Dense)
open SignedOrderCore PairArithmetic
open OrdinaryTag (ordinary)
variable {G : Graph} {a b t : Value}

/-- No density hypothesis is required once a family of meshes is supplied. -/
theorem fiber_bounded (ax : le a t) (tb : le t b)
    (sup : Supply (ordinary G a b)) (c : Cauchy (ordinary G a b)) :
    ∃ l u,∀ y,G t y → le l y ∧ le y u := by
  obtain ⟨l,u,h⟩ := OrdinaryTag.bounded sup c
  exact ⟨l,u,fun y v=>h t y ax tb v⟩

theorem unbounded_fiber (ax : le a t) (tb : le t b)
    (sup : Supply (ordinary G a b)) (cofinal : ∀ u : Value,∃ y,G t y ∧ lt u y) :
    ¬Cauchy (ordinary G a b) := by
  intro c
  obtain ⟨_,u,h⟩ := fiber_bounded ax tb sup c
  obtain ⟨y,v,s⟩ := cofinal u
  exact noLt (h y v).2 s

theorem no_cut (ax : le a t) (tb : le t b)
    (sup : Supply (ordinary G a b)) (cofinal : ∀ u : Value,∃ y,G t y ∧ lt u y) :
    ¬IsCut (ordinary G a b) :=
  fun c=>unbounded_fiber ax tb sup cofinal (MixedCriterion.law c)

def amended (t : Value) : Graph := fun x y=>Same x t ∨ y.v=0

theorem outside (x t y : Value) (off : ¬Same x t) :
    amended t x y ↔ y.v=0 := ⟨fun h=>h.elim (fun e=>False.elim (off e)) id,Or.inr⟩

theorem dense (t a b : Value) : Dense (amended t) a b :=
  fun x _ _ u v p q=>⟨x,atom 0,u,v,p,q,.inr rfl⟩

private theorem higher (u : Value) : ∃ y : Value,lt u y := by
  refine ⟨⟨u.v+u.d,u.d,u.pos⟩,?_⟩
  change u.v*u.d < (u.v+u.d)*u.d
  have h : u.v < u.v+u.d := by
    apply (gap _ _).mpr
    rw [Int.sub_eq_add_neg,comm u.v u.d,asc,PairArithmetic.inverse,Int.add_zero]
    exact u.pos
  rw [timesComm u.v, timesComm (u.v+u.d)]
  exact ltScale u.pos h

theorem amended_no_cut (ab : lt a b) (ax : le a t) (tb : le t b) :
    Supply (ordinary (amended t) a b) ∧ ¬IsCut (ordinary (amended t) a b) := by
  have sup := OrdinaryTag.supply.mpr ⟨ab,dense t a b⟩
  exact ⟨sup,no_cut ax tb sup (fun u=>let ⟨y,h⟩ := higher u;⟨y,.inl rfl,h⟩)⟩

#print axioms fiber_bounded
#print axioms unbounded_fiber
#print axioms no_cut
#print axioms outside
#print axioms dense
#print axioms amended_no_cut
end OrdinaryUnboundedPoint

