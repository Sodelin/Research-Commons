import RepresentedSquareEdges
set_option autoImplicit false
namespace RepresentedSquareReflection
open ModulusZone (Value)
open CutHost (Point less)
open RealGrid (guess)
open RelationalTail (Late Sep lower_cutoff)
open SquareTaggedTransport (sq)
open RepresentedSquarePoint (point InUnit bounded)
open MovingWindow (atom)
open RelationalTail (mid)
open NamedWindowTransfer (projected)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
variable {X Y : Point}

theorem reflect (h : InUnit X) (b : InUnit Y) (e : less (point X h) (point Y b)) :
    less X Y := by
  obtain ⟨z,u,l⟩ := e
  change RelationalTail.Upper (RepresentedSquarePoint.image X) z at u
  change RelationalTail.Lower (RepresentedSquarePoint.image Y) z at l
  obtain ⟨j,hj,n,f⟩ := u
  obtain ⟨k,hk,m,g⟩ := l
  have four : 0<4*j := mulPos (by decide : (0:Int)<4) hj
  have deep : 0<2*(2*(4*j)) := mulPos (positive 1) (mulPos (positive 1) four)
  obtain ⟨i,ci⟩ := (RealGrid.ready X).2 _ deep
  obtain ⟨r,cr⟩ := (RealGrid.ready Y).2 _ deep
  have span : WindowSlope.le (atom 1) (atom 2) := by change (1:Int)≤2; decide
  obtain ⟨x,hx⟩ := IntrinsicPolynomialSubstitution.inside_supply span h (n+i)
  obtain ⟨y,hy⟩ := IntrinsicPolynomialSubstitution.inside_supply span b (m+r)
  have li := f _ (RepresentedSquarePoint.late.mpr ⟨x,lower_cutoff (Nat.le_add_right n i) hx,rfl⟩)
  have ri := g _ (RepresentedSquarePoint.late.mpr ⟨y,lower_cutoff (Nat.le_add_right m r) hy,rfl⟩)
  have p := CutMesh.right hj (weak (RelationalTail.pos hk ri)) li
  have bounds {Z : Point} {p : Nat} {r : Value} (e : Late (NamedWindowTransfer.restrict (atom 1) (atom 2) Z) p r) : bounded r := by
    obtain ⟨_,_,_,h⟩ := e
    exact h
  have hx' := bounds hx
  have hy' := bounds hy
  have xy : lt x y := by
    by_cases q : x.v*y.d<y.v*x.d
    · exact q
    exact False.elim (noLt (SquareTaggedTransport.square_le hy'.1 (order q)) (RelationalTail.pos hj p))
  obtain ⟨v,w⟩ := RelationalTail.halve (SquareTaggedTransport.fine_four hj xy hx'.2 hy'.2 p)
  refine ⟨mid x y, (RealGrid.tests X _).2.mp ⟨_,deep,i,?_⟩,
    (RealGrid.tests Y _).1.mp ⟨_,deep,r,?_⟩⟩
  · intro a ha
    exact (RelationalTail.split v a).resolve_left
      (ci _ _ ha (projected (lower_cutoff (Nat.le_add_left i n) hx)))
  · intro a ha
    exact (RelationalTail.split w a).resolve_right
      (cr _ _ (projected (lower_cutoff (Nat.le_add_left r m) hy)) ha)

theorem exact (h : InUnit X) (b : InUnit Y) :
    less (point X h) (point Y b) ↔ less X Y :=
  ⟨reflect h b,RepresentedSquarePoint.preserves h b⟩

theorem semantic (h : InUnit X) (b : InUnit Y) :
    CutHost.Same (point X h) (point Y b) ↔ CutHost.Same X Y := by
  constructor
  · intro s
    have f : ¬less (point X h) (point Y b) := by
      rintro ⟨q,a,c⟩
      exact (point X h).core.apart q ((s q).1.mpr c) a
    have g : ¬less (point Y b) (point X h) := by
      rintro ⟨q,a,c⟩
      exact (point Y b).core.apart q ((s q).1.mp c) a
    exact CutHost.tight (fun p=>f (RepresentedSquarePoint.preserves h b p))
      (fun p=>g (RepresentedSquarePoint.preserves b h p))
  · exact RepresentedSquarePoint.respects h b

#print axioms semantic
#print axioms reflect
#print axioms exact
end RepresentedSquareReflection
