import RepresentedSquareRoot
set_option autoImplicit false
namespace RepresentedSquareRootOrder
open CutHost (Point less)
open RepresentedSquareRoot (InRange point inside onto)
variable {U V X : Point}

private theorem pt_trans {A B C : Point}
    (h : CutHost.Same A B) (e : CutHost.Same B C) : CutHost.Same A C :=
  fun p=>⟨(h p).1.trans (e p).1,(h p).2.trans (e p).2⟩

private theorem pt_sym {A B : Point} (h : CutHost.Same A B) : CutHost.Same B A :=
  fun p=>⟨(h p).1.symm,(h p).2.symm⟩

theorem strict (h : InRange U) (b : InRange V) :
    less (point U h) (point V b) ↔ less U V :=
  (RepresentedSquareReflection.exact (inside h) (inside b)).symm.trans
    (AffineOrderIsomorphism.less_congr (onto h) (onto b))

theorem semantic (h : InRange U) (b : InRange V) :
    CutHost.Same (point U h) (point V b) ↔ CutHost.Same U V := by
  constructor
  · intro e
    have p := RepresentedSquarePoint.respects (inside h) (inside b) e
    exact pt_trans (pt_sym (onto h)) (pt_trans p (onto b))
  · intro e
    exact (RepresentedSquareReflection.semantic (inside h) (inside b)).mp
      (pt_trans (onto h) (pt_trans e (pt_sym (onto b))))

theorem unique (h : InRange U) (a : RepresentedSquarePoint.InUnit X)
    (e : CutHost.Same (RepresentedSquarePoint.point X a) U) :
    CutHost.Same X (point U h) :=
  (RepresentedSquareReflection.semantic a (inside h)).mp (pt_trans e (pt_sym (onto h)))

#print axioms strict
#print axioms semantic
#print axioms unique
end RepresentedSquareRootOrder
