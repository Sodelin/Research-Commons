import PolynomialDecisionNamed2200
import RawEndpointFast2205
import RawNumeratorZero2005
set_option autoImplicit false
namespace CoefficientPole.RawQuadraticVertex2210
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RawNumeratorZero (stock)
open WindowSlope (le)
open PoleFixture (In)

def vertex (l q : Int) (G : q≠0) : Value :=
  if Q : 0<q then ⟨-l,2*q,Int.mul_pos (by decide) Q⟩
  else ⟨l,2*(-q),Int.mul_pos (by decide)
    (Int.neg_pos_of_neg (by omega : q<0))⟩

def rootAt (p : Row) (a b x : Value) (_O : le a b) :
    Option {y : Value // In a b y ∧ (MasonGuardRational.read p y).v=0} :=
  letI : Decidable (In a b x) := by unfold In le; infer_instance
  if I : In a b x then
    if Z : (stock x.v x.d p.num).1=0 then some ⟨x,I,(RawNumeratorZero.fractionFree x).mp Z⟩
    else none
  else none

def probe (p : Row) (a b : Value) (O : le a b) :
    Option {y : Value // In a b y ∧ (MasonGuardRational.read p y).v=0} :=
  match (CompactEagerFTC.compact p).num with
  | [_,l,q] => if G : q≠0 then rootAt p a b (vertex l q G) O else none
  | _ => none

theorem root (p : Row) (a b : Value) (O : le a b)
    (r : {y : Value // In a b y ∧ (MasonGuardRational.read p y).v=0}) :
    PolynomialDecisionNamed2200.NamedRoot p a b :=
  PolynomialDecisionNamed2200.exactZeroBridge p a b r.val O r.property.1 r.property.2

theorem stockQuad (c l q v d : Int) :
    (stock v d [c,l,q]).1 = d*(c*d*d+l*v*d+q*v*v) := by
  simp only [stock,Int.mul_zero,Int.mul_one,Int.zero_add,Int.mul_add,Int.add_mul]
  ac_rfl

theorem repeated (c l q : Int) (G : q≠0) (D : l*l=4*q*c) :
    (stock (vertex l q G).v (vertex l q G).d [c,l,q]).1=0 := by
  rw [stockQuad]
  unfold vertex
  split
  · change (2*q)*(c*(2*q)*(2*q)+l*(-l)*(2*q)+q*(-l)*(-l))=0
    have E : c*(2*q)*(2*q)+l*(-l)*(2*q)+q*(-l)*(-l)=q*(4*q*c-l*l) := by
      simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_sub]
      have A : c*(2*q)*(2*q)=q*(4*q*c) := by rw [show (4:Int)=2*2 by decide]; ac_rfl
      have B : l*l*(2*q)=q*(l*l)+q*(l*l) := by
        rw [show (2:Int)=1+1 by decide,Int.add_mul,Int.one_mul,Int.mul_add]
        ac_rfl
      rw [A,B,show q*l*l=q*(l*l) by ac_rfl]
      omega
    rw [E,←D,Int.sub_self,Int.mul_zero,Int.mul_zero]
  · change (2*(-q))*(c*(2*(-q))*(2*(-q))+l*l*(2*(-q))+q*l*l)=0
    have E : c*(2*(-q))*(2*(-q))+l*l*(2*(-q))+q*l*l=q*(4*q*c-l*l) := by
      simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_sub]
      have A : c*(2*q)*(2*q)=q*(4*q*c) := by rw [show (4:Int)=2*2 by decide]; ac_rfl
      have B : l*l*(2*q)=q*(l*l)+q*(l*l) := by
        rw [show (2:Int)=1+1 by decide,Int.add_mul,Int.one_mul,Int.mul_add]
        ac_rfl
      rw [A,B,show q*l*l=q*(l*l) by ac_rfl]
      omega
    rw [E,←D,Int.sub_self,Int.mul_zero,Int.mul_zero]

open MovingWindow (atom)
theorem detectsTouch :
    ((probe RawEndpointFast2205.touchRow (atom 0) (atom 1) (by decide)).map (fun z => (z.val.v,z.val.d)))
      = some (4,8) := by decide

#print axioms repeated
#print axioms root
#print axioms detectsTouch
end CoefficientPole.RawQuadraticVertex2210
