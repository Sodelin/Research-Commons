import FinitePascal0405
import PolynomialIntegralLinearity
import SymbolicShift0000
set_option autoImplicit false
namespace CoefficientPole.PascalHorner0405
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open FiniteHornerModulus (eval)
open IntegerRowArithmetic (plus plus_coeff)
open PolynomialIntegralLinearity (merge eval_add)
open FinitePascal0405 (coeff)
open ListDegree (coefficients)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

def row : Nat → List Int
  | 0 => [1]
  | n+1 => plus (row n) (0::row n)

theorem atSlot (n k : Nat) : coefficients (row n) k=coeff n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n I =>
    rw [row,plus_coeff]
    cases k with
    | zero =>
      change coefficients (row n) 0+0=1
      rw [I]
      cases n <;> simp [coeff]
    | succ k =>
      change coefficients (row n) (k+1)+coefficients (row n) k=coeff n (k+1)+coeff n k
      rw [I,I]

private theorem addAtom (x y : Int) : add (atom x) (atom y)=atom (x+y) := by
  unfold atom add AdjacentSplice.plus
  simp only [Int.mul_one]

theorem castPlus (p q : List Int) : (plus p q).map atom=merge (p.map atom) (q.map atom) := by
  induction p generalizing q with
  | nil => simp [plus,merge]
  | cons a p I =>
    cases q with
    | nil => rfl
    | cons b q =>
      change atom (a+b)::(plus p q).map atom =
        add (atom a) (atom b)::merge (p.map atom) (q.map atom)
      rw [←addAtom,I]

private theorem dropZero (h y : Value) : Same (add (M h y) (atom 0)) (M h y) := by
  simp [Same,add,AdjacentSplice.plus,atom,Int.mul_comm]

theorem exact (h : Value) (n : Nat) :
    Same (eval h ((row n).map atom)) (power (add (atom 1) h) n) := by
  induction n with
  | zero => simp [row,eval,power,Same,atom,RealLinear.mul,add,AdjacentSplice.plus]
  | succ n I =>
    let u := eval h ((row n).map atom)
    have A : Same (eval h ((row (n+1)).map atom)) (add u (M h u)) := by
      rw [row,castPlus]
      exact same_trans (eval_add ..) (carryAdd rfl (dropZero ..))
    have B : Same (add u (M h u)) (M (add (atom 1) h) u) := by
      simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,atom,
        Int.one_mul,Int.mul_one,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    exact same_trans A (same_trans B (prod rfl I))

#print axioms atSlot
#print axioms exact
end CoefficientPole.PascalHorner0405

