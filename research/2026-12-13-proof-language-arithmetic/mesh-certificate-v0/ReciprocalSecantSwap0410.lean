import ReciprocalDerivativeMargin0410
import ReciprocalOrder0330
set_option autoImplicit false
namespace CoefficientPole.ReciprocalSecantSwap0410
open ModulusZone (Value)
open AdjacentSplice (Same)
open WindowSlope (area)
open RationalProgram (inv)
open EndpointMotion (add)
open OrientedCut (neg)
open RelationalTail (Family Late)
open SymbolicResidual0015 (disp)

/-- Exact reciprocal-slope identity, before taking limits. The
    independently selected input and output coordinates are re-used in
    the opposite roles; no change of any rational representatives. -/
theorem swap {x f y g z : Value} (Z : 0<z.v)
    (S : Same (area x y z) (disp f g)) :
    Same (area f g (inv z)) (disp x y) := by
  rw [ReciprocalOrder0330.invPos Z]
  simp only [Same,area,AdjacentSplice.delta,disp,add,AdjacentSplice.plus,neg,
    Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at S ⊢
  exact S.symm

private theorem nonzero {x f y g z : Value} (Z : 0<z.v) (XY : ¬Same x y)
    (S : Same (area x y z) (disp f g)) : ¬Same f g := by
  intro FG
  have E := swap Z S
  have FG' : g.v*f.d-f.v*g.d=0 := Int.sub_eq_zero.mpr FG.symm
  have T : (x.d*y.v-y.d*x.v)*((g.d*f.d)*(inv z).d)=0 := by
    simp only [Same,area,AdjacentSplice.delta,FG',disp,add,AdjacentSplice.plus,neg,
      Int.neg_mul,Int.mul_neg,Int.sub_eq_add_neg,Int.zero_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at E
    simpa only [Int.neg_mul,Int.mul_neg,Int.mul_zero,Int.sub_eq_add_neg,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using E.symm
  have K := Int.mul_pos (Int.mul_pos g.pos f.pos) (inv z).pos
  have Q : x.d*y.v - y.d*x.v = 0 := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt K)
    (show (x.d*y.v-y.d*x.v)*((g.d*f.d)*(inv z).d) = 0*((g.d*f.d)*(inv z).d) from by
      rw [Int.zero_mul]
      exact T)
  exact XY (by simpa only [Int.mul_comm] using (Int.sub_eq_zero.mp Q).symm)

theorem forward {X F Y G : Family} {n : Nat} {z : Value} (Z : 0<z.v)
    (S : Late (SignedQuotient.rate X F Y G) n z) :
    Late (SignedQuotient.rate F X G Y) n (inv z) := by
  obtain ⟨x,f,y,g,X,F,Y,G,XY,E⟩ := SignedQuotient.late.mp S
  exact SignedQuotient.late.mpr ⟨f,x,g,y,F,X,G,Y,nonzero Z XY E,swap Z E⟩

theorem slopePositive {x f y g z : Value} (XY : CutAudit.lt x y) (FG : CutAudit.lt f g)
    (S : Same (area x y z) (disp f g)) : 0<z.v := by
  have H : 0<(disp f g).v := by
    change 0<g.v*f.d+(-f.v)*g.d
    rw [Int.neg_mul,←Int.sub_eq_add_neg]
    exact Int.sub_pos_of_lt FG
  have R := Int.mul_pos H (area x y z).pos
  change (area x y z).v*(disp f g).d=(disp f g).v*(area x y z).d at S
  rw [←S] at R
  have P := SignedOrderCore.reflectPos (disp f g).pos (by simpa only [Int.mul_comm] using R)
  exact SignedOrderCore.reflectPos (Int.sub_pos_of_lt XY) P

theorem backward {X F Y G : Family} {n : Nat} {z : Value}
    (XY : ∀ x y, Late X n x → Late Y n y → CutAudit.lt x y)
    (FG : ∀ f g, Late F n f → Late G n g → CutAudit.lt f g)
    (S : Late (SignedQuotient.rate F X G Y) n z) :
    ∃ d, Late (SignedQuotient.rate X F Y G) n d ∧ z=inv d := by
  obtain ⟨f,x,g,y,F,X,G,Y,_,E⟩ := SignedQuotient.late.mp S
  have Z := slopePositive (FG f g F G) (XY x y X Y) E
  exact ⟨inv z,forward Z S,(ReciprocalOrder0330.involution Z).symm⟩

#print axioms slopePositive
#print axioms backward
#print axioms swap
#print axioms forward
end CoefficientPole.ReciprocalSecantSwap0410
