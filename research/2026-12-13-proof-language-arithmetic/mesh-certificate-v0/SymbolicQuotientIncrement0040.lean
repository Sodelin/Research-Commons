import SymbolicSuffixIncrement0040
set_option autoImplicit false
namespace CoefficientPole.SymbolicQuotientIncrement0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedLeadingBivariate0010 (suffix suffixControl)
open SymbolicResidual0015 (disp)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open FiniteQuotientModulus (Control)
local notation "M" => RealLinear.mul
variable {a b : Value}

def cross (p q : Row) (l k : Nat) (x y : Value) : Value :=
  add (M (suffix p (l+1) x y) (suffix q k x x))
    (neg (M (suffix p l x x) (suffix q (k+1) x y)))

def stock (q : Row) (k : Nat) (x y : Value) : Value :=
  M (suffix q k x y) (suffix q k x x)

private theorem negSame {x y : Value} (H : Same x y) : Same (neg x) (neg y) := by
  unfold Same OrientedCut.neg at *
  dsimp only at *
  rw [Int.neg_mul,Int.neg_mul,H]

private theorem algebra (a c b d h : Value) :
    Same (add (M (add a (M h c)) b) (neg (M a (add b (M h d)))))
      (M h (add (M c b) (neg (M a d)))) := by
  simp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,RealLinear.mul,
    Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.neg_add,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

/-- The exact first increment after clearing the two denominator readings.
    The cross reading at x=y gives the next quotient coefficient numerator. -/
theorem exactCross (p q : Row) (l k : Nat) (x y : Value) :
    Same (add (M (suffix p l x y) (suffix q k x x))
        (neg (M (suffix p l x x) (suffix q k x y))))
      (M (disp x y) (cross p q l k x y)) :=
  same_trans (carryAdd (prod (SymbolicSuffixIncrement0040.diagonalIncrement p l x y) rfl)
    (negSame (prod rfl (SymbolicSuffixIncrement0040.diagonalIncrement q k x y)))) (algebra ..)

private theorem diag {F : Value → Value → Value} (C : Control F a b) :
    Control (fun x _ => F x x) a b := by
  obtain ⟨N,P,B⟩ := C.bound
  refine ⟨⟨N,P,fun x _ W _ => B x x W W⟩,?_⟩
  intro j J
  obtain ⟨i,I,H⟩ := C.near j J
  exact ⟨i,I,fun x _ y _ X _ Y _ G _ => H x x y y X X Y Y G G⟩

theorem crossControl (p q : Row) (l k : Nat) : Control (cross p q l k) a b :=
  ((suffixControl p (l+1)).product (diag (suffixControl q k))).sum
    (((diag (suffixControl p l)).product (suffixControl q (k+1))).reflect)

theorem stockControl (q : Row) (k : Nat) : Control (stock q k) a b :=
  (suffixControl q k).product (diag (suffixControl q k))

theorem candidateCompletion (p q : Row) (l k : Nat) {X Y : RelationalTail.Family}
    (O : WindowSlope.le a b) (HX : NamedContinuity.Center a b X) (HY : NamedContinuity.Center a b Y)
    {n : Int} (N : 0<n)
    (G : NamedBivariateQuotientCongr0035.TailAway (stock q k) a b X Y n) :
    let N₁ := NamedBivariatePolynomial0030.evaluate a b
      (NamedBivariateGuard0030.quotient (cross p q l k) (stock q k)) X Y
    RelationalTail.Supply N₁ ∧ RelationalTail.Cauchy N₁ :=
  NamedBivariateGuard0030.completion O HX HY (crossControl p q l k) (stockControl q k) N G

#print axioms exactCross
#print axioms candidateCompletion
end CoefficientPole.SymbolicQuotientIncrement0040
