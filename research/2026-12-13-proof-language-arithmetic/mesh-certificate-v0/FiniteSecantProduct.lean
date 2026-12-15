import FiniteHornerSecant
set_option autoImplicit false
namespace FiniteSecantProduct
open ModulusZone (Value)
open WindowSlope (area)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open Spike.Stack (exchange negative assoc symV)
open SignedOrderCore PairArithmetic

theorem scale {x y j u v : Value} (s : Same (area x y j) (add v (OrientedCut.neg u)))
    (c : Value) :
    Same (area x y (mul j c)) (add (mul v c) (OrientedCut.neg (mul u c))) := by
  have d : area x y (mul j c) = mul (area x y j) c := by
    dsimp only [area,mul]
    congr 1 <;> exact (slide _ _ _).symm
  rw [d]
  exact same_trans (QuadraticTiltFTC.cm s c) (QuadraticTiltFTC.dist _ _ _)

private theorem cmul (x y : Value) : mul x y = mul y x := by
  have ext {p q : Value} (h : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p;cases q;dsimp only at h d;cases h;cases d;rfl
  exact ext (timesComm _ _) (timesComm _ _)

private theorem cancel_cross (a b z : Value) :
    Same (add (add z (OrientedCut.neg a)) (add b (OrientedCut.neg z))) (add b (OrientedCut.neg a)) := by
  have e : add (add z (OrientedCut.neg a)) (add b (OrientedCut.neg z)) =
      add (add z (add b (OrientedCut.neg a))) (OrientedCut.neg z) := by
    rw [assoc,←assoc (OrientedCut.neg a),symV (OrientedCut.neg a),←assoc]
  rw [e]
  exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel _ _

/-- A product secant multiplies the first exact secant by the old
    second value, and the second exact secant by the new first value. -/
theorem change {x y f₀ f₁ g₀ g₁ s t : Value}
    (f : Same (area x y s) (add f₁ (OrientedCut.neg f₀)))
    (g : Same (area x y t) (add g₁ (OrientedCut.neg g₀))) :
    Same (area x y (add (mul s g₀) (mul t f₁)))
      (add (mul f₁ g₁) (OrientedCut.neg (mul f₀ g₀))) := by
  have fs := scale f g₀
  have gs := scale g f₁
  rw [cmul g₁ f₁,cmul g₀ f₁] at gs
  exact same_trans (GaugeLedger.linear _ _ _ _)
    (same_trans (carryAdd fs gs) (cancel_cross _ _ _))

#print axioms scale
#print axioms change
end FiniteSecantProduct
