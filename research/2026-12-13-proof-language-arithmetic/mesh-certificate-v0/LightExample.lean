import LightSegment
set_option autoImplicit false
namespace LightGuard
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (A B D norm one quotient)
open PoleFixture (Box In)
open SegmentFTC (along)
open MovingWindow (atom)
open WindowSlope (le)
open PlaneTaylor (denom Safe inv Clear)
variable {p v z : Vector} {x y a b t : Value} {k n c d u r i j m : Int}



-- Matching on even one light coordinate already rules out a complex pole.
theorem ordinary (g : Match (plus (along p v a)) (plus (along p v b))) (e : In a b t) :
    Safe (-1) (along p v t) := by
  obtain ⟨k,i,j,u,r,pk,f⟩ := lights p v
  rw [(f a).2.1,(f b).2.1] at g
  have s := separation ((stockMatch a.pos b.pos).mp g) e
  intro bad
  obtain ⟨h,l⟩ := PlanarAlgebra.zero_iff.mp (PlanarAlgebra.complex_zero.mp bad)
  have z : plus (along p v t)=0 := by rw [plus,h,l,Int.add_zero]
  rw [(f t).2.1] at z
  have zz : line i j t=0 := by
    have b : t.d*line i j t=t.d*0 := by rw [z,Int.mul_zero]
    exact anti (unscale t.pos (by rw [b];exact refl _)) (unscale t.pos (by rw [b];exact refl _))
  rw [zz,Gap,Int.neg_zero,Int.mul_zero] at s
  exact noLt (s.elim id id) t.pos

-- The affine argument z(t)=(t,-t) gives 1-z(t)=(1-t,t).
def ray : Vector := (atom 1,atom (-1))
def half : Value := ⟨1,2,positive 1⟩

theorem contrast :
    (∀ t, In (atom 0) (atom 1) t → Safe (-1) (along PlanarAlgebra.zero ray t)) ∧
    Safe 1 (along PlanarAlgebra.zero ray (atom 0)) ∧ Safe 1 (along PlanarAlgebra.zero ray (atom 1)) ∧
    In (atom 0) (atom 1) half ∧ ¬Safe 1 (along PlanarAlgebra.zero ray half) ∧
    ¬Guard PlanarAlgebra.zero ray (atom 0) (atom 1) := by
  refine ⟨fun _ t => ordinary (by decide) t,?_,?_,?_,?_,by decide⟩
  · unfold Safe; decide
  · unfold Safe; decide
  · unfold In le; decide
  · unfold Safe; decide

#eval decide (Guard PlanarAlgebra.zero ray (atom 0) (atom 1))
#eval decide (Guard PlanarAlgebra.zero ray (atom (-1)) (atom 0))
#print axioms ordinary
#print axioms contrast
end LightGuard
