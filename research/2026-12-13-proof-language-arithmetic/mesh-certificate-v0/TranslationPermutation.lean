import TranslationOrder
set_option autoImplicit false
namespace TranslationPermutation
open ModulusZone (Value)
open RationalDensity (Graph)
open ConservativeTags (translate)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)

def layers (G : Graph) : List Graph → Graph
  | [] => G
  | d::ds => translate (layers G ds) d

theorem pointwise {L R : List Graph} (p : L.Perm R) (G : Graph) (t v : Value) :
    layers G L t v ↔ layers G R t v := by
  induction p generalizing v with
  | nil => exact Iff.rfl
  | cons d p ih =>
    constructor <;> rintro ⟨g,w,h,e,s⟩
    · exact ⟨g,w,(ih g).mp h,e,s⟩
    · exact ⟨g,w,(ih g).mpr h,e,s⟩
  | swap x y tail => exact TranslationOrder.swap (layers G tail) x y t v
  | trans p q ih ij => exact (ih v).trans (ij v)

theorem tests {L R : List Graph} (p : L.Perm R) (G : Graph) (a b : Value) :
    SameTests (layers G L) (layers G R) a b :=
  OrdinaryPointEdit.pointwise (pointwise p G)

theorem integrability {L R : List Graph} (p : L.Perm R) (G : Graph) (a b : Value) :
    Integrates (layers G L) a b ↔ Integrates (layers G R) a b :=
  OrdinaryPointEdit.congr (pointwise p G)

#print axioms pointwise
#print axioms tests
#print axioms integrability
end TranslationPermutation
