import Tensor2Scalar0425
set_option autoImplicit false
namespace CoefficientPole.TensorDiagonal0511
open Tensor2Scalar0425
variable {R W : Type} [Ops R] (A : Action R W)
variable {f g : V R → V R → W}

def Cross (f : V R → V R → W) (x y : V R) :=
  A.plus (f x y) (f y x)

theorem expand (F : Bilinear A f) (x y : V R) :
    f (va x y) (va x y) = A.plus (f x x) (A.plus (Cross A f x y) (f y y)) := by
  rw [F.leftAdd,F.rightAdd,F.rightAdd,A.assoc,← A.assoc (f x y)]
  rfl

theorem recoverCross (F : Bilinear A f) (G : Bilinear A g)
    (cancel : ∀ a b c, A.plus a b = A.plus a c → b=c)
    (D : ∀ x, f x x=g x x) (x y : V R) : Cross A f x y=Cross A g x y := by
  have h := D (va x y)
  rw [expand A F,expand A G,D x,D y] at h
  have q := cancel _ _ _ h
  rw [A.comm (Cross A f x y), A.comm (Cross A g x y)] at q
  exact cancel _ _ _ q

theorem recoverTensor (F : Bilinear A f) (G : Bilinear A g)
    (cancel : ∀ a b c, A.plus a b = A.plus a c → b=c)
    (undouble : ∀ a b, A.plus a a=A.plus b b → a=b)
    (Sf : ∀ x y, f x y=f y x) (Sg : ∀ x y, g x y=g y x)
    (D : ∀ x, f x x=g x x) (t : T R) : lift A f t=lift A g t := by
  apply unique A (liftLinear A f) _ t
  intro x y
  rw [liftFactors A F]
  have q := recoverCross A F G cancel D x y
  unfold Cross at q
  rw [Sf y x,Sg y x] at q
  exact undouble _ _ q

theorem invisibleSwap (F : Bilinear A f) {x y : V R} (apart : f x y ≠ f y x) :
    ∃ g, Bilinear A g ∧ (∀ z, f z z=g z z) ∧ lift A f (outer x y) ≠ lift A g (outer x y) := by
  let g := fun a b => f b a
  have G : Bilinear A g := ⟨fun a b c => F.rightAdd c a b,fun a b c => F.leftAdd b c a,
     fun n a b => F.rightScale n b a, fun n a b => F.leftScale n b a⟩
  refine ⟨g,G,fun _ => rfl,?_⟩
  rw [liftFactors A F,liftFactors A G]
  exact apart

#print axioms expand
#print axioms recoverCross
#print axioms recoverTensor
#print axioms invisibleSwap
end CoefficientPole.TensorDiagonal0511
