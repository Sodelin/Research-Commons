import MasonSquarefreeSupport1900
import SquarefreeGuardTransfer1900
set_option autoImplicit false
namespace CoefficientPole.MasonGuardEval
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv)
open ModulusZone (Value)
open AdjacentSplice (Same)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale scale_coeff scale_eval product_eval)
open SquarefreeGuardTransfer (power scalePower transfer)
open RationalProgram (Away)

def intRead (p : Row) (x : Int) : Value :=
  ⟨eval x p.num*p.den,p.den*p.den,by
    rcases Int.lt_trichotomy p.den 0 with h | h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact False.elim (p.live h)
    · exact Int.mul_pos h h⟩

private theorem evalDivStock {p q : Row} (D : QDiv p q) (x : Int) :
    (p.den*D.quotient.den)*eval x q.num = q.den*(eval x p.num*eval x D.quotient.num) := by
  have H := FinitePolynomialPacking.eval_identical
    (scale (p.den*D.quotient.den) q.num)
    (scale q.den (IntegerRowArithmetic.product p.num D.quotient.num))
    (fun k=>(scale_coeff _ _ _).trans ((D.exact k).trans (scale_coeff _ _ _).symm)) x
  rwa [scale_eval,scale_eval,product_eval] at H

theorem literalInt {p q : Row} (D : QDiv p q) (x : Int) :
    Same (intRead q x) (RealLinear.mul (intRead p x) (intRead D.quotient x)) := by
  have E := evalDivStock D x
  unfold intRead Same RealLinear.mul
  dsimp
  calc
    _ = ((p.den*D.quotient.den)*eval x q.num) * (q.den*p.den*D.quotient.den) := by ac_rfl
    _ = (q.den*(eval x p.num*eval x D.quotient.num)) * (q.den*p.den*D.quotient.den) :=
      congrArg (fun z=>z*(q.den*p.den*D.quotient.den)) E
    _ = _ := by ac_rfl

private theorem numPower (p : List Int) (x : Int) (d : Nat) :
    eval x (PolynomialPowerWronskian.power p d) = (power (⟨eval x p,1,by decide⟩ : Value) d).v := by
  induction d with
  | zero =>
    change 1+x*0=1
    rw [Int.mul_zero,Int.add_zero]
  | succ d ih =>
    change eval x (IntegerRowArithmetic.product p (PolynomialPowerWronskian.power p d)) = _
    rw [product_eval,ih]
    rfl

private theorem denPower (p : Value) (H : p.d=1) (d : Nat) : (power p d).d=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change p.d * (power p d).d=1
    rw [H,ih,Int.mul_one]

theorem supportPowerInt {p : Row} (B : MasonRawMultiplicityBasis.Basis p.num) (x : Int) (d : Nat) :
    intRead (MasonSquarefreeSupport.supportPower B d) x =
      power (intRead (MasonSquarefreeSupport.support B) x) d := by
  have T (y : Int) : (⟨y*1,1,by decide⟩ : Value) = ⟨y,1,by decide⟩ := by
    rw [Int.mul_one]
  unfold intRead MasonSquarefreeSupport.supportPower MasonSquarefreeSupport.support
  change (⟨eval x (PolynomialPowerWronskian.power (StockDerivativeStrip.orderedProduct B.rows) d)*1,1,by decide⟩ : Value) =
    power ⟨eval x (StockDerivativeStrip.orderedProduct B.rows)*1,1,by decide⟩ d
  rw [T,T]
  cases H : power (⟨eval x (StockDerivativeStrip.orderedProduct B.rows),1,by decide⟩ : Value) d
  rename_i v e hp
  have A := numPower (StockDerivativeStrip.orderedProduct B.rows) x d
  have C := denPower (⟨eval x (StockDerivativeStrip.orderedProduct B.rows),1,by decide⟩ : Value) rfl d
  rw [H] at A C
  cases A
  cases C
  rfl

theorem guardInt {p : Row} (B : MasonRawMultiplicityBasis.Basis p.num) (x : Int)
    {n L : Int} (N : 0<n) (P : 0<L) (S : Away n (intRead (MasonSquarefreeSupport.support B) x))
    (d : Nat) (D : B.rows.length ≤ d)
    (H : PoleFixture.Box L (intRead (MasonSquarefreeSupport.upper B d D).quotient x)) :
    Away (scalePower n d * L) (intRead p x) := by
  have E := literalInt (MasonSquarefreeSupport.upper B d D) x
  rw [supportPowerInt B x d] at E
  exact transfer N S P d E (SquarefreeGuardTransfer.box_mag H)

#print axioms literalInt
#print axioms supportPowerInt
#print axioms guardInt
end CoefficientPole.MasonGuardEval
