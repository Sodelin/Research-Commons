import LogBracketValue0345
set_option autoImplicit false
namespace CoefficientPole.LogChartIndependence0350
open ModulusZone (Value)
open ClosureTag (Inside)
open CutHost (Point rat)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open NamedGraph (Agree constant)
open RelationalTail (Supply)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open IntrinsicWindowTransport (inside_grow)
open ReciprocalIntegrable0335 (graph integrable)
open SignedOrderCore (refl weak)

theorem extend {a b c d : Value} {O X : Point} (A : 0<a.v) (AB : lt a b)
    (C : 0<c.v) (CD : lt c d) (CA : le c a) (BD : le b d)
    (HO : Inside a b O) (HX : Inside a b X) {h : Value}
    (H : Agree (intrinsic graph HO HX) (constant h)) :
    Agree (intrinsic graph (inside_grow CA BD HO) (inside_grow CA BD HX)) (constant h) := by
  have I := integrable A AB
  have J := integrable C CD
  have E := IntrinsicWindowTransport.grow CA BD (fun _ _ _ _ K => K) I J HO HX
  exact NamedGraph.trans (LogSeamCuts0345.ready I HO HX).1 ⟨E.2,E.1⟩ H

/-- Inversion certificates obtained from two positive charts name the
    same point whenever both charts are contained in a positive chart. -/
theorem compare {a b c d l u : Value} {O X Y : Point} {h : Value}
    (A : 0<a.v) (AB : lt a b) (C : 0<c.v) (CD : lt c d) (L : 0<l.v) (LU : lt l u)
    (LA : le l a) (BU : le b u) (LC : le l c) (DU : le d u)
    (O1 : Inside a b O) (O2 : Inside c d O)
    (HX : Inside a b X) (HY : Inside c d Y)
    (EX : Agree (intrinsic graph O1 HX) (constant h))
    (EY : Agree (intrinsic graph O2 HY) (constant h)) : CutHost.Same X Y := by
  have F := extend A AB L LU LA BU O1 HX EX
  have G := extend C CD L LU LC DU O2 HY EY
  have SH : Supply (constant h) := fun n => ⟨h,n,Nat.le_refl _,rfl⟩
  exact EulerRepresentedValue0345.logInjective L LU (inside_grow LA BU O1)
    (inside_grow LA BU HX) (inside_grow LC DU HY) (NamedGraph.trans SH F ⟨G.2,G.1⟩)

theorem zero {a b : Value} (A : 0<a.v) (AB : lt a b) {O : Point}
    (HO : Inside a b O) : Agree (intrinsic graph HO HO) (constant (atom 0)) := by
  have E : CutHost.Same O O := fun _ => ⟨Iff.rfl,Iff.rfl⟩
  exact PaddedAnchorChart.directed_read (anchor_left a) (integrable A AB) HO HO
    (DirectedWindowCalculus.Orientation.equal E)

theorem fixedAnchorHeight {b d : Value} {O X Y : Point} {h : Value}
    (B : lt (atom 1) b) (D : lt (atom 1) d)
    (OB : Inside (atom 1) b O) (OD : Inside (atom 1) d O)
    (HX : Inside (atom 1) b X) (HY : Inside (atom 1) d Y)
    (EX : Agree (intrinsic graph OB HX) (constant h))
    (EY : Agree (intrinsic graph OD HY) (constant h)) : CutHost.Same X Y := by
  have P : 0<(atom 1).v := by decide
  by_cases E : le b d
  · exact compare P B P D P D (refl _) E (refl _) (refl _) OB OD HX HY EX EY
  · have F : le d b := weak (Int.lt_of_not_ge E)
    exact compare P B P D P B (refl _) (refl _) (refl _) F OB OD HX HY EX EY

#print axioms fixedAnchorHeight
#print axioms extend
#print axioms compare
#print axioms zero
end CoefficientPole.LogChartIndependence0350
