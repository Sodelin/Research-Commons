import RepresentedAffineInverse1530
set_option autoImplicit false
namespace AffineOrderIsomorphism
open ModulusZone (Value)
open CutHost (Point less)
open RepresentedAffinePoint (point preserves reverses)
open RepresentedAffineInverse (inversePoint recovers on_to)
open SignedOrderCore PairArithmetic
variable {X Y U V : Point} {r s : Value}

theorem transport (a : CutHost.Same X U) (b : CutHost.Same Y V) :
    less X Y → less U V := by
  rintro ⟨v,p,q⟩
  exact ⟨v,(a v).2.mp p,(b v).1.mp q⟩

private theorem noPos {v : Int} (h : v<0) : ¬0<v :=
  noLt (weak h)

private theorem inverse_pos (h : 0<s.v) : 0<(RationalProgram.inv s).v := by
  unfold RationalProgram.inv
  rw [dif_pos h]
  exact s.pos

private theorem inverse_neg (h : s.v<0) : (RationalProgram.inv s).v<0 := by
  unfold RationalProgram.inv
  have t := (gap s.v 0).mp h
  rw [Int.sub_eq_add_neg,comm 0,Int.add_zero] at t
  rw [dif_neg (noPos h),dif_pos t]
  have f : 0< -(-s.d) := by rw [Int.neg_neg]; exact s.pos
  exact (gap _ _).mpr (by rw [Int.sub_eq_add_neg,comm 0,Int.add_zero]; exact f)

theorem positive (h : 0<s.v) :
    less (point r s X) (point r s Y) ↔ less X Y := by
  constructor
  · intro e
    have hn : s.v≠0 := fun q=>noLt (refl _) (q ▸ h)
    exact transport (recovers r s X hn) (recovers r s Y hn)
      (preserves (inverse_pos h) e)
  · exact preserves h

theorem negative (h : s.v<0) :
    less (point r s Y) (point r s X) ↔ less X Y := by
  constructor
  · intro e
    have hn : s.v≠0 := fun q=>noLt (refl _) (q ▸ h)
    exact transport (recovers r s X hn) (recovers r s Y hn)
      (reverses (inverse_neg h) e)
  · exact reverses h

theorem less_congr (a : CutHost.Same X U) (b : CutHost.Same Y V) :
    less X Y ↔ less U V :=
  ⟨transport a b,transport
    (fun v=>⟨(a v).1.symm,(a v).2.symm⟩)
    (fun v=>⟨(b v).1.symm,(b v).2.symm⟩)⟩

theorem inside_iff (a b : Value) (X : Point) :
    ClosureTag.Inside a b X ↔ ¬less X (CutHost.rat a) ∧ ¬less (CutHost.rat b) X := by
  constructor
  · intro e
    constructor
    · intro H
      obtain ⟨x,p,q⟩ := X.core.right a (CutHost.right.mp H)
      exact X.core.apart x (e.1 x p) q
    · intro H
      obtain ⟨x,p,q⟩ := X.core.left b (CutHost.left.mp H)
      exact X.core.apart x q (e.2 x p)
  · intro h
    constructor
    · intro p e
      exact (X.core.locate p a e).resolve_right (fun q=>h.1 (CutHost.right.mpr q))
    · intro q e
      exact (X.core.locate b q e).resolve_left (fun p=>h.2 (CutHost.left.mpr p))

open PolynomialAffineCompiler (affine)

private theorem same_refl (X : Point) : CutHost.Same X X :=
  fun _=>⟨Iff.rfl,Iff.rfl⟩

theorem inside_pos (a b : Value) (X : Point) (h : 0<s.v) :
    ClosureTag.Inside (affine r s a) (affine r s b) (point r s X) ↔ ClosureTag.Inside a b X := by
  have lo := (positive (r:=r) (X:=X) (Y:=CutHost.rat a) h).symm.trans
    (less_congr (same_refl (point r s X)) (RepresentedAffinePoint.rational r s a))
  have hi := (positive (r:=r) (X:=CutHost.rat b) (Y:=X) h).symm.trans
    (less_congr (RepresentedAffinePoint.rational r s b) (same_refl (point r s X)))
  exact (inside_iff _ _ _).trans
    (Iff.trans ⟨fun q=>⟨fun e=>q.1 (lo.mp e),fun e=>q.2 (hi.mp e)⟩,
      fun q=>⟨fun e=>q.1 (lo.mpr e),fun e=>q.2 (hi.mpr e)⟩⟩ (inside_iff a b X).symm)

theorem inside_neg (a b : Value) (X : Point) (h : s.v<0) :
    ClosureTag.Inside (affine r s b) (affine r s a) (point r s X) ↔ ClosureTag.Inside a b X := by
  have hi := (negative (r:=r) (X:=CutHost.rat b) (Y:=X) h).symm.trans
    (less_congr (same_refl (point r s X)) (RepresentedAffinePoint.rational r s b))
  have lo := (negative (r:=r) (X:=X) (Y:=CutHost.rat a) h).symm.trans
    (less_congr (RepresentedAffinePoint.rational r s a) (same_refl (point r s X)))
  exact (inside_iff _ _ _).trans
    (Iff.trans ⟨fun q=>⟨fun e=>q.2 (lo.mp e),fun e=>q.1 (hi.mp e)⟩,
      fun q=>⟨fun e=>q.2 (hi.mpr e),fun e=>q.1 (lo.mpr e)⟩⟩ (inside_iff a b X).symm)

theorem same_iff (h : s.v≠0) :
    CutHost.Same (point r s X) (point r s Y) ↔ CutHost.Same X Y := by
  constructor
  · intro e t
    have x := recovers r s X h t
    have y := recovers r s Y h t
    have m := RepresentedAffinePoint.respects
      (OrientedCut.neg (RealLinear.mul r (RationalProgram.inv s))) (RationalProgram.inv s) e t
    exact ⟨x.1.symm.trans (m.1.trans y.1),x.2.symm.trans (m.2.trans y.2)⟩
  · exact RepresentedAffinePoint.respects r s

#print axioms same_iff
#print axioms inside_iff
#print axioms inside_pos
#print axioms inside_neg
#print axioms transport
#print axioms positive
#print axioms negative
end AffineOrderIsomorphism
