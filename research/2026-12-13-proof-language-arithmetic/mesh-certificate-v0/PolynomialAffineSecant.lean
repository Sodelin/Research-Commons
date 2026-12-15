import PolynomialAffineCompiler
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace PolynomialAffineSecant
open ModulusZone (Value)
open AdjacentSplice (Same same_trans delta)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open WindowSlope (area le)
open CutAudit (lt)
open FiniteHornerSecant (secant)
open FiniteHornerModulus (eval)
open PolynomialAffineCompiler (affine compile)
open SignedOrderCore PairArithmetic

private theorem width_general (r s x y v : Value) :
  Same (area x y (mul v s)) (area (affine r s x) (affine r s y) v) := by
  dsimp only [Same,area,mul,delta,affine,add,AdjacentSplice.plus]
  have z (a b c : Int) : a+b-(a+c)=b-c := by
    rw [Int.sub_eq_add_neg,flipSum,comm a b,asc b a,←asc a,
      inverse,comm 0,Int.add_zero,←Int.sub_eq_add_neg]
  simp only [subTimes,timesSub,slide,distributeLeft,distribute,timesComm,switch] 
  rw [z]

private theorem cancel_area (x y u v : Value) (xy : lt x y)
    (e : Same (area x y u) (area x y v)) : Same u v := by
  have d : 0<delta y x := (gap _ _).mp xy
  dsimp only [Same,area] at e ⊢
  rw [slide (delta y x) u.v,slide (delta y x) v.v,switch u.v,switch v.v] at e
  exact anti (unscale (mulPos y.pos x.pos) (unscale d (show _≤_ from (by rw [e]; exact refl _))))
    (unscale (mulPos y.pos x.pos) (unscale d (show _≤_ from (by rw [e]; exact refl _))))

theorem strict_secant (r s x y : Value) (cs : List Value) (xy : lt x y) :
    Same (secant x y (compile r s cs)) (mul (secant (affine r s x) (affine r s y) cs) s) := by
  apply cancel_area x y _ _ xy
  exact same_trans (FiniteHornerSecant.exact_change x y _)
    (same_trans (PolynomialAffineCompiler.exact_increment r s x y cs)
      (same_trans (FiniteHornerSecant.exact_change (affine r s x) (affine r s y) cs).symm
        (width_general r s x y _).symm))

#print axioms strict_secant
end PolynomialAffineSecant
