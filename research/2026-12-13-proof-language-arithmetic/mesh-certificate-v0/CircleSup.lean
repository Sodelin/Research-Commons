import CircleTurn
set_option autoImplicit false
namespace CircleChart
open ModulusZone (Value)
open RelationalTail (Upper)
open SignedOrderCore (order noLt)
open WindowSlope (le)
open CutAudit (lt)
open SimplePole (imag)

theorem polygon_upper (p : Value) :
    Upper imag p ↔ ∃ u, lt u p ∧ ∀ q, TurnBelow q → le q u := by
  have cut := (PolygonChord.polygon _ SimplePole.ready (-1) false).2.1
  constructor
  · intro h
    obtain ⟨u,e,f⟩ := cut.rounded_upper p h
    exact ⟨u,e,fun q d => order (fun g => cut.separated _ _
      ((polygon_supremum u).mpr ⟨q,d,g⟩) f |> noLt (SignedOrderCore.refl _))⟩
  rintro ⟨u,e,f⟩
  apply (cut.located _ _ e).resolve_left
  intro h
  obtain ⟨q,g,t⟩ := (polygon_supremum u).mp h
  exact noLt (f q g) t

#print axioms polygon_upper
end CircleChart
