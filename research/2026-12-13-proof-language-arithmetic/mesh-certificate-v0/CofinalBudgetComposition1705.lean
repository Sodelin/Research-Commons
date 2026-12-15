import CofinalMeshBudget1705
set_option autoImplicit false
namespace CofinalBudgetComposition
open CofinalMeshBudget (Geometry Monotone GuardAt)
open MonotoneMeshBudget (Cofinal)
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open SignedOrderCore
open Spike.Stack (transV)
variable {a b : Value} {f g : Value→Value} {A B C : Graph}

theorem compose (F : Geometry f a b) (G : Geometry g (f a) (f b)) :
    Geometry (fun x=>g (f x)) a b := by
  have edge (x y : Value) (p : le a x) (q : le x y) (r : le y b) :
      le (f a) (f x) ∧ le (f y) (f b) :=
    ⟨F.1.1 a x (refl _) p (transV q r),F.1.1 y b (transV p q) r (refl _)⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y p q r
    obtain ⟨l,h⟩ := edge x y p q r
    exact G.1.1 _ _ l (F.1.1 x y p q r) h
  · intro x y p q r
    obtain ⟨l,h⟩ := edge x y p (weak q) r
    exact G.1.2 _ _ l (F.1.2 x y p q r) h
  · intro j hj
    obtain ⟨k,hk,H⟩ := G.2 j hj
    obtain ⟨i,hi,I⟩ := F.2 k hk
    refine ⟨i,hi,?_⟩
    intro x y p q r e
    obtain ⟨l,h⟩ := edge x y p (weak q) r
    exact I x y p q r (H _ _ l (F.1.2 x y p q r) h e)

/-- Two certified local error arguments compose at the exact readout.
    The middle graph itself must be legal and admits meshes, but a single
    uniform rate bound for the composite is not a premise. -/
theorem integral (F : Geometry f a b) (G : Geometry g (f a) (f b)) (ab : lt a b)
    (JF : Cofinal f A B a b) (JG : Cofinal g B C (f a) (f b))
    (sa : Supply (ordinary A a b)) (sb : Supply (ordinary B (f a) (f b)))
    (c : Integrates C (g (f a)) (g (f b))) :
    Integrates A a b ∧ Agree (ordinary A a b) (ordinary C (g (f a)) (g (f b))) := by
  have h := CofinalMeshBudget.recover G JG (F.1.2 a b (refl _) ab (refl _)) sb c
  have u := CofinalMeshBudget.recover F JF ab sa h.1
  exact ⟨u.1,NamedGraph.trans h.1.1 u.2 h.2⟩

#print axioms compose
#print axioms integral
end CofinalBudgetComposition
