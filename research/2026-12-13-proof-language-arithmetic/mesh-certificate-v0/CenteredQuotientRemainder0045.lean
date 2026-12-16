import NamedIncrementTransport0045
set_option autoImplicit false
namespace CoefficientPole.CenteredQuotientRemainder0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open EndpointMotion (add)
open OrientedCut (neg)
open NamedBivariateGuard0030 (quotient)
open NamedIncrementTransport0045 (increment)
open SymbolicQuotientIncrement0040 (cross stock)
open SymbolicResidual0015 (disp)
open NamedLeadingBivariate0010 (suffix)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd)
local notation "M" => RealLinear.mul

def secant (p q : Row) (l k : Nat) (x y : Value) :=
  quotient (cross p q l k) (stock q k) x y

def coefficientError (p q : Row) (l k : Nat) (x y : Value) :=
  add (secant p q l k x y) (neg (secant p q l k x x))

def linearRemainder (p q : Row) (l k : Nat) (x y : Value) :=
  add (increment p q l k x y) (neg (M (disp x y) (secant p q l k x x)))

private theorem distributiveDifference (h a b : Value) :
    Same (add (M h a) (neg (M h b))) (M h (add a (neg b))) := by
  simp [Same,RealLinear.mul,add,AdjacentSplice.plus,OrientedCut.neg,Int.add_mul,Int.mul_add,
    Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

/-- Subtracting the linear term leaves an exact product: displacement
    times the difference of the moving and diagonal secant readings. -/
theorem exactRemainder (p q : Row) (l k : Nat) (x y : Value)
    (B : (suffix q k x y).v≠0) (D : (suffix q k x x).v≠0) :
    Same (linearRemainder p q l k x y)
      (M (disp x y) (coefficientError p q l k x y)) :=
  same_trans (carryAdd (SymbolicQuotientSecant0040.exactChange p q l k x y B D) rfl)
    (distributiveDifference ..)

theorem eventualRemainder (p q : Row) (l k : Nat) {a b : Value}
    {X Y : RelationalTail.Family} {n : Int} (N : 0<n)
    (A : NamedBivariateQuotientCongr0035.TailAway (stock q k) a b X Y n) :
    NamedIncrementTransport0045.EventuallySame a b X Y (linearRemainder p q l k)
      (fun x y => M (disp x y) (coefficientError p q l k x y)) := by
  obtain ⟨i,I⟩ := NamedIncrementTransport0045.exactEventual p q l k N A
  exact ⟨i,fun h H x y Wx Wy Cx Cy =>
    same_trans (carryAdd (I h H x y Wx Wy Cx Cy) rfl) (distributiveDifference ..)⟩

#print axioms exactRemainder
#print axioms eventualRemainder
end CoefficientPole.CenteredQuotientRemainder0045
