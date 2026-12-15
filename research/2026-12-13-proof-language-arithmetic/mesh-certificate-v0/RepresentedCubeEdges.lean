import RepresentedCubePoint
set_option autoImplicit false
namespace RepresentedCubeEdges
open ModulusZone (Value)
open CutHost (Point less)
open RealGrid (guess)
open RelationalTail (Late)
open CubicTiltFTC (cube)
open RepresentedCubePoint (point InUnit bounded)
open MovingWindow (atom)
open RealWindow (Span)
open NamedWindowTransfer (from_late)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
variable {X Y : Point}

theorem eventually (h : InUnit X) (n : Nat) :
    ∃ m, ∀ u, Late (guess X) m u → bounded u → Late (guess (point X h)) n (cube u) := by
  obtain ⟨m,e⟩ := RepresentedAffinePullCut.eventually_guess
    (RepresentedCubePoint.ready h).1 (RepresentedCubePoint.guess_exact h) n
  exact ⟨m,fun x p q=>e _ (RepresentedCubePoint.late.mpr ⟨x,from_late p q,rfl⟩)⟩

theorem membership (p : Span (atom 1) (atom 2) X Y) : InUnit X ∧ InUnit Y := by
  have t := p.2.1
  constructor
  · refine ⟨p.1,fun q b=>?_⟩
    exact CutHost.right.mp (CutHost.trans t (CutHost.right.mpr (p.2.2 q b)))
  · refine ⟨fun q a=>?_,p.2.2⟩
    exact CutHost.left.mp (CutHost.trans (CutHost.left.mpr (p.1 q a)) t)

theorem span (h : InUnit X) (b : InUnit Y) (e : less X Y) :
    Span (atom 1) (atom 8) (point X h) (point Y b) :=
  ⟨(RepresentedCubePoint.inside h).1,RepresentedCubePoint.preserves h b e,
    (RepresentedCubePoint.inside b).2⟩

#print axioms eventually
#print axioms membership
#print axioms span
end RepresentedCubeEdges
set_option autoImplicit false
namespace RepresentedCubeReflection
open ModulusZone (Value)
open CutHost (Point less)
open RealGrid (guess)
open RelationalTail (Late Sep lower_cutoff)
open CubicTiltFTC (cube)
open CubeWindowGeometry (positive_weak fine_twelve)
open RepresentedCubePoint (point InUnit bounded)
open MovingWindow (atom)
open RelationalTail (mid)
open NamedWindowTransfer (projected)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
variable {X Y : Point}

theorem reflect (h : InUnit X) (b : InUnit Y) (e : less (point X h) (point Y b)) :
    less X Y := by
  obtain ⟨z,u,l⟩ := e
  change RelationalTail.Upper (RepresentedCubePoint.image X) z at u
  change RelationalTail.Lower (RepresentedCubePoint.image Y) z at l
  obtain ⟨j,hj,n,f⟩ := u
  obtain ⟨k,hk,m,g⟩ := l
  have four : 0<12*j := mulPos (by decide : (0:Int)<12) hj
  have deep : 0<2*(2*(12*j)) := mulPos (positive 1) (mulPos (positive 1) four)
  obtain ⟨i,ci⟩ := (RealGrid.ready X).2 _ deep
  obtain ⟨r,cr⟩ := (RealGrid.ready Y).2 _ deep
  have span : WindowSlope.le (atom 1) (atom 2) := by change (1:Int)≤2; decide
  obtain ⟨x,hx⟩ := IntrinsicPolynomialSubstitution.inside_supply span h (n+i)
  obtain ⟨y,hy⟩ := IntrinsicPolynomialSubstitution.inside_supply span b (m+r)
  have li := f _ (RepresentedCubePoint.late.mpr ⟨x,lower_cutoff (Nat.le_add_right n i) hx,rfl⟩)
  have ri := g _ (RepresentedCubePoint.late.mpr ⟨y,lower_cutoff (Nat.le_add_right m r) hy,rfl⟩)
  have p := CutMesh.right hj (weak (RelationalTail.pos hk ri)) li
  have bounds {Z : Point} {p : Nat} {r : Value} (e : Late (NamedWindowTransfer.restrict (atom 1) (atom 2) Z) p r) : bounded r := by
    obtain ⟨_,_,_,h⟩ := e
    exact h
  have hx' := bounds hx
  have hy' := bounds hy
  have xy : lt x y := by
    by_cases q : x.v*y.d<y.v*x.d
    · exact q
    exact False.elim (noLt (positive_weak hy'.1 (order q)) (RelationalTail.pos hj p))
  obtain ⟨v,w⟩ := RelationalTail.halve (fine_twelve hj hx'.1 xy hx'.2 hy'.2 p)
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
  ⟨reflect h b,RepresentedCubePoint.preserves h b⟩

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
    exact CutHost.tight (fun p=>f (RepresentedCubePoint.preserves h b p))
      (fun p=>g (RepresentedCubePoint.preserves b h p))
  · exact RepresentedCubePoint.respects h b

#print axioms semantic
#print axioms reflect
#print axioms exact
end RepresentedCubeReflection
