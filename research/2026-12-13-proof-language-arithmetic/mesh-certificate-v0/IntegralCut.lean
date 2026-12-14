import IntegralReadouts
import CutShape
import StrictTick
set_option autoImplicit false
namespace IntegralCut
open ModulusZone

theorem exists_cut {G : Value → Value → Prop} {L : Int}
    (lip : ArbitraryTag.Lip G L)
    (supply : ∀ x : Value, 0≤x.v → x.v≤x.d → ∃ y, G x y)
    (respect : ∀ x y z : Value, G x y → y.v*z.d=z.v*y.d → G x z) :
    CutShape.IsCut (IntegralReadouts.outputs G) :=
  CutShape.cut (IntegralReadouts.cofinal supply respect) (IntegralReadouts.cauchy lip)

theorem at_each_stock {G : Value → Value → Prop} {L : Int}
    (lip : ArbitraryTag.Lip G L)
    (supply : ∀ x : Value, 0≤x.v → x.v≤x.d → ∃ y, G x y)
    (respect : ∀ x y z : Value, G x y → y.v*z.d=z.v*y.d → G x z)
    (S : Int) (hs : 0<S) :
    ∃ j, RelationalTail.Bracket (IntegralReadouts.outputs G) S j hs :=
  (RelationalTail.cauchy_iff_bracket (IntegralReadouts.cofinal supply respect)).mp
    (IntegralReadouts.cauchy lip) S hs

#print axioms exists_cut
#print axioms at_each_stock
end IntegralCut
