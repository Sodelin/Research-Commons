import SquareTagIntegration
set_option autoImplicit false
namespace SquarePreimageAdmission
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same)
open SquareTaggedTransport (sq square_le)
open RationalSquareObstruction (squarePulled)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
variable {G : Graph} {a b : Value}

def Admits (G : Graph) (u : Value) :=
  ∃ z w, G z w ∧ Same u z

theorem exact_support (G : Graph) (t : Value) :
    (∃ w,squarePulled G t w) ↔ Admits G (sq t) := by
  constructor
  · rintro ⟨_,z,u,g,e,_⟩
    exact ⟨z,u,g,e⟩
  · rintro ⟨z,u,g,e⟩
    exact ⟨_,z,u,g,e,rfl⟩

/-- The density needed for nonlinear square substitution is exactly
    coverage of legal square-image sites in every rational source bracket. -/
def PreimageDense (G : Graph) (a b : Value) :=
  ∀ t p q, le a t → le t b → lt p t → lt t q →
    ∃ x, le a x ∧ le x b ∧ lt p x ∧ lt x q ∧ Admits G (sq x)

theorem density_iff :
    Dense (squarePulled G) a b ↔ PreimageDense G a b := by
  constructor
  · intro h t p q atb tb pt tq
    obtain ⟨x,v,ax,xb,px,xq,g⟩ := h t p q atb tb pt tq
    exact ⟨x,ax,xb,px,xq,(exact_support G x).mp ⟨v,g⟩⟩
  · intro h t p q atb tb pt tq
    obtain ⟨x,ax,xb,px,xq,g⟩ := h t p q atb tb pt tq
    obtain ⟨v,e⟩ := (exact_support G x).mpr g
    exact ⟨x,v,ax,xb,px,xq,e⟩

/-- A pointwise-total target on [1,4] gives legal source preimages
    throughout every source subwindow of [1,2]. -/
theorem square_sites (lo : le (atom 1) a) (hi : le b (atom 2))
    (h : ∀ t,le (atom 1) t → le t (atom 4) → Admits G t) :
    Dense (squarePulled G) a b := by
  apply density_iff.mpr
  intro t p q atb tb pt tq
  have za := Spike.Stack.transV lo atb
  have zb := Spike.Stack.transV tb hi
  exact ⟨t,atb,tb,pt,tq,h (sq t) (square_le (SignedOrderCore.refl _) za) (square_le za zb)⟩

/-- It suffices to admit the rational squares of source sites;
    no admission of nonsquare target tags is required. -/
theorem all_preimages (h : ∀ t,le a t → le t b → Admits G (sq t)) :
    Dense (squarePulled G) a b :=
  density_iff.mpr (fun t _ _ atb tb pt tq=>⟨t,atb,tb,pt,tq,h t atb tb⟩)

theorem supports_iff_integrates (l : SquareTagIntegration.CofinalError G)
    (g : OrdinaryFreeSeam.Integrates G (atom 1) (atom 4)) :
    OrdinaryFreeSeam.Integrates (squarePulled G) (atom 1) (atom 2) ↔
      PreimageDense G (atom 1) (atom 2) :=
  ⟨fun h=>density_iff.mp (OrdinaryTag.supply.mp h.1).2,
    fun h=>(SquareTagIntegration.recover l (density_iff.mpr h) g).1⟩

#print axioms supports_iff_integrates
#print axioms exact_support
#print axioms density_iff
#print axioms square_sites
#print axioms all_preimages
end SquarePreimageAdmission
