import ExpandingChartInverse
set_option autoImplicit false
namespace ExpandingChartOrder
open ModulusZone (Value)
open CutHost (Point less)
open RealGrid (guess)
open RelationalTail (Late Sep lower_cutoff)
open ExpandingChart (Chart forward Bounded image)
open RelationalTail (mid)
open NamedWindowTransfer (projected)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
variable {X Y : Point} {a b : Value} {f : Value→Value}

theorem reflect (c : Chart f a b) (h : ClosureTag.Inside a b X) (g : ClosureTag.Inside a b Y) (e : less (forward c X h) (forward c Y g)) :
    less X Y := by
  obtain ⟨z,u,l⟩ := e
  change RelationalTail.Upper (image f a b X) z at u
  change RelationalTail.Lower (image f a b Y) z at l
  obtain ⟨j,hj,n,f⟩ := u
  obtain ⟨k,hk,m,g'⟩ := l
  have four : 0<c.D*j := mulPos c.geometry.1 hj
  have deep : 0<2*(2*(c.D*j)) := mulPos (positive 1) (mulPos (positive 1) four)
  obtain ⟨i,ci⟩ := (RealGrid.ready X).2 _ deep
  obtain ⟨r,cr⟩ := (RealGrid.ready Y).2 _ deep
  obtain ⟨x,hx⟩ := IntrinsicPolynomialSubstitution.inside_supply c.ordered h (n+i)
  obtain ⟨y,hy⟩ := IntrinsicPolynomialSubstitution.inside_supply c.ordered g (m+r)
  have li := f _ (ExpandingChart.image_late.mpr ⟨x,lower_cutoff (Nat.le_add_right n i) hx,rfl⟩)
  have ri := g' _ (ExpandingChart.image_late.mpr ⟨y,lower_cutoff (Nat.le_add_right m r) hy,rfl⟩)
  have p := CutMesh.right hj (weak (RelationalTail.pos hk ri)) li
  have bounds {Z : Point} {p : Nat} {r : Value} (e : Late (NamedWindowTransfer.restrict a b Z) p r) : Bounded a b r := by
    obtain ⟨_,_,_,h⟩ := e
    exact h
  have hx' := bounds hx
  have hy' := bounds hy
  have xy : lt x y := by
    by_cases q : x.v*y.d<y.v*x.d
    · exact q
    exact False.elim (noLt (c.geometry.2.1 y x hy'.1 (order q) hx'.2) (RelationalTail.pos hj p))
  obtain ⟨v,w⟩ := RelationalTail.halve (c.geometry.2.2.2 j x y hj hx'.1 xy hy'.2 p)
  refine ⟨mid x y, (RealGrid.tests X _).2.mp ⟨_,deep,i,?_⟩,
    (RealGrid.tests Y _).1.mp ⟨_,deep,r,?_⟩⟩
  · intro a ha
    exact (RelationalTail.split v a).resolve_left
      (ci _ _ ha (projected (lower_cutoff (Nat.le_add_left i n) hx)))
  · intro a ha
    exact (RelationalTail.split w a).resolve_right
      (cr _ _ (projected (lower_cutoff (Nat.le_add_left r m) hy)) ha)

theorem exact (c : Chart f a b) (h : ClosureTag.Inside a b X) (g : ClosureTag.Inside a b Y) :
    less (forward c X h) (forward c Y g) ↔ less X Y :=
  ⟨reflect c h g,ExpandingChart.preserves c h g⟩


theorem inverse_order (c : Chart f a b) (h : ClosureTag.Inside (f a) (f b) X)
    (g : ClosureTag.Inside (f a) (f b) Y) :
    less (ExpandingChart.inverse c X h) (ExpandingChart.inverse c Y g) ↔ less X Y :=
  (exact c (ExpandingChart.inverse_inside c h) (ExpandingChart.inverse_inside c g)).symm.trans
    (AffineOrderIsomorphism.less_congr (ExpandingChart.onto c h) (ExpandingChart.onto c g))

#print axioms inverse_order
#print axioms reflect
#print axioms exact
end ExpandingChartOrder
