import PolynomialWidth1725
import NestedCofinalChartIntegral
set_option autoImplicit false
namespace PolynomialChartSubstitution
open ModulusZone (Value)
open PolynomialWidth (Term eval deriv Pull computed)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same)
open WindowSlope (le)
open CutAudit (lt)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)
open PowerIntegral (Enclosed)
open CofinalChart (Chart forward forward_inside inverse inverse_inside)
open IntrinsicDirectedAnchor (intrinsic)
open SignedOrderCore

def PreimageDense (P : Value→Value) (G : Graph) (a b : Value) :=
  ∀ t l r,le a t → le t b → lt l t → lt t r →
    ∃ x,le a x ∧ le x b ∧ lt l x ∧ lt x r ∧ SquarePreimageAdmission.Admits G (P x)

theorem density {P D : Value → Value} {G : Graph} {a b : Value} :
  Dense (Pull P D G) a b ↔ PreimageDense P G a b := by
  constructor
  · intro h t l r x y p q
    obtain ⟨z,v,a,b,c,d,u,w,g,e,_⟩ := h t l r x y p q
    exact ⟨z,a,b,c,d,u,w,g,e⟩
  · intro h t l r x y p q
    obtain ⟨z,a,b,c,d,u,w,g,e⟩ := h t l r x y p q
    exact ⟨z,_,a,b,c,d,u,w,g,e,rfl⟩

theorem rational_iff {a b : Value} (C A : Value) (l : List Term) (p : Enclosed a b)
    (c : Chart (eval C A l) a b) {G : Graph} (g : Integrates G (eval C A l a) (eval C A l b)) :
    PreimageDense (eval C A l) G a b ↔
      Integrates (Pull (eval C A l) (deriv A l) G) a b ∧
        Agree (ordinary (Pull (eval C A l) (deriv A l) G) a b)
          (ordinary G (eval C A l a) (eval C A l b)) :=
  ⟨fun d=>PolynomialWidth.rational_recover (computed C A l) p (CofinalChartIntegral.geometry c) g (density.mpr d),
    fun h=>density.mp (OrdinaryTag.supply.mp h.1.1).2⟩

theorem rooted {a b : Value} (C A : Value) (l : List Term) (p : Enclosed a b)
    (c : Chart (eval C A l) a b) {G : Graph} (g : Integrates G (eval C A l a) (eval C A l b))
    (d : PreimageDense (eval C A l) G a b) {U V : Point}
    (h : Inside (eval C A l a) (eval C A l b) U) (w : Inside (eval C A l a) (eval C A l b) V) :
    Agree (intrinsic (Pull (eval C A l) (deriv A l) G) (inverse_inside c h) (inverse_inside c w))
      (intrinsic G h w) :=
  CofinalChartIntegral.rooted_order_free c p.2.1
    (PolynomialWidth.automatic_budget (computed C A l) p (CofinalChartIntegral.geometry c) g)
    (OrdinaryTag.supply.mpr ⟨p.2.1,density.mpr d⟩) g h w

#print axioms density
#print axioms rational_iff
#print axioms rooted
end PolynomialChartSubstitution

