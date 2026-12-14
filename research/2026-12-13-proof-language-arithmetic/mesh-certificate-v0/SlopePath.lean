import RationalSlope
set_option autoImplicit false

namespace RationalMesh
open TaggedAgreement MeshNames RealNames

structure SecantGrid (d c : Nat) where
  den : Nat
  den_pos : 0<den
  center : Nat
  center_inside : center≤den
  align : center*d=c*den
  start : Nat
  cap : Nat
  cells : List Cell
  cells_valid : valid cap cells
  span_pos : 0<span cells
  left : start≤center
  right : center≤start+span cells
  inside : start+span cells≤den

def SecantGrid.slope {d c : Nat} (I : Input) (q : SecantGrid d c) : Fraction :=
  average I q.den q.start q.cells q.span_pos

theorem SecantGrid.precision {d c : Nat} (I : Input) (hd : 0<d) (hc : c≤d)
    (q : SecantGrid d c) (k : Nat) (budget : k*(I.rate*span q.cells)≤q.den) :
    close k (q.slope I) (I.value d c) := by
  apply close_replace_center k _ (I.value q.den q.center)
  · exact I.coherent _ _ _ _ q.den_pos hd q.center_inside hc q.align
  · exact short_secant I q.den q.start k q.cap q.den_pos q.cells q.cells_valid
      q.span_pos q.center q.center_inside q.left q.right budget

def constantName (a : Fraction) : Name :=
  ⟨fun _ => a,fun k => ⟨0,fun _ _ _ _ => close_refl k a⟩⟩

def slopePath (I : Input) {d c : Nat} (hd : 0<d) (hc : c≤d)
    (path : Nat → SecantGrid d c)
    (shrinks : ∀ k, ∃ n, ∀ i, n≤i → k*(I.rate*span (path i).cells)≤(path i).den) : Name where
  value i := (path i).slope I
  cauchy k := by
    obtain ⟨n,h⟩ := shrinks (2*k)
    exact ⟨n,fun i j hi hj => half_close_triangle k _ _ _
      ((path i).precision I hd hc (2*k) (h i hi))
      (close_symm _ _ _ ((path j).precision I hd hc (2*k) (h j hj)))⟩

theorem arbitrary_slope_path_limit (I : Input) {d c : Nat} (hd : 0<d) (hc : c≤d)
    (path : Nat → SecantGrid d c)
    (shrinks : ∀ k, ∃ n, ∀ i, n≤i → k*(I.rate*span (path i).cells)≤(path i).den) :
    Quotient.mk nameSetoid (slopePath I hd hc path shrinks) =
      Quotient.mk nameSetoid (constantName (I.value d c)) := by
  apply Quotient.sound
  intro k
  obtain ⟨n,e⟩ := shrinks k
  exact ⟨n,fun i hi => (path i).precision I hd hc k (e i hi)⟩

#print axioms arbitrary_slope_path_limit
end RationalMesh
