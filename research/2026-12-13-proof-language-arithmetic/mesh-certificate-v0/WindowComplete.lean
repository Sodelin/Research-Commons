import WindowSupply
import WindowDual
import WindowCauchy
import CutShape
set_option autoImplicit false
namespace WindowComplete
open ModulusZone RelationalTail WindowAddition

variable {G : Value → Value → Prop} {a b c : Value} {L : Int}

def InnerSupply (G : Value → Value → Prop) (a b : Value) : Prop :=
  ∀ x : Value, a.v*x.d<x.v*a.d → x.v*b.d<b.v*x.d → ∃ y, AdjacentSplice.Sat G x y

theorem window_cut (lip : ArbitraryTag.Lip G L)
    (ab : a.v*b.d≤b.v*a.d) (s : InnerSupply G a b) :
    CutShape.IsCut (window G a b) :=
  CutShape.cut (supplied (WindowSupply.every ab s)) (WindowCauchy.cauchy lip a b)

theorem adjacent (lip : ArbitraryTag.Lip G L)
    (ab : a.v*b.d≤b.v*a.d) (bc : b.v*c.d≤c.v*b.d)
    (s : InnerSupply G a b) (t : InnerSupply G b c) (p : Value) :
    (Lower (window G a c) p ↔ ∃ q r, Lower (window G a b) q ∧
      Lower (window G b c) r ∧ RelationalTail.lt p (plus q r)) ∧
    (Upper (window G a c) p ↔ ∃ q r, Upper (window G a b) q ∧
      Upper (window G b c) r ∧ RelationalTail.lt (plus q r) p) := by
  have sl := supplied (WindowSupply.every ab s)
  have sr := supplied (WindowSupply.every bc t)
  have cw := WindowCauchy.cauchy lip a c
  exact ⟨add_lower_min sl sr cw p, add_upper sl sr cw p⟩

#print axioms window_cut
#print axioms adjacent
end WindowComplete
