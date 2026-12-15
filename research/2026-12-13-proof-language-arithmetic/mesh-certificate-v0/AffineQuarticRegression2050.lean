import CompiledBernsteinFTC2045
import ElevatedQuarticAudit2045
import PolynomialAffineCompiler
set_option autoImplicit false
namespace CoefficientPole.AffineQuarticRegression
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open AdjacentSplice (Same same_trans)
open MasonGuardPacket (coefficients readPacket)
open FiniteHornerModulus (eval)
open PolynomialAffineCompiler (affine compile)
open BernsteinRawCompile (scale controls)
open BernsteinRecursiveGeneric2040 (run)

def a : Value := ⟨-1,8,by decide⟩
def step : Value := ⟨9,8,by decide⟩
def q : Row := ElevatedQuarticAudit.q
def rebase : Row :=
  ⟨[603984196,-3623885136,5435856216,-58320,26244],4294967296,by decide⟩

def paired : List Value → List Value → Prop
  | [],[] => True
  | x::xs,y::ys => Same x y ∧ paired xs ys
  | _,_ => False

theorem carry {xs ys : List Value} (P : paired xs ys) (x : Value) :
    Same (eval x xs) (eval x ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim P
  | cons c cs I =>
    cases ys with
    | nil => exact False.elim P
    | cons y ys =>
      change Same c y ∧ paired cs ys at P
      exact GaugeReplay.carryAdd (CubicTiltFTC.prod rfl (I P.2)) P.1

theorem exactNumerals : paired (compile a step (coefficients q)) (coefficients rebase) := by
  refine ⟨?_,?_,?_,?_,?_,True.intro⟩ <;> (unfold Same; decide)

theorem exactRebase (x : Value) : Same (read rebase x) (read q (affine a step x)) := by
  exact same_trans (readPacket rebase x).symm
    (same_trans (carry exactNumerals x).symm
      (same_trans (PolynomialAffineCompiler.exact_eval a step x (coefficients q))
        (readPacket q _)))

def test (reserve : Int) (depth : Nat) : Bool :=
  run rebase.num.length reserve 289910784000 (controls rebase.num) depth

#eval ((List.range 6).map (controls rebase.num), CompiledBernsteinFTC.normalizedStock rebase)
#eval (test 491520 1,test 491520 2,test 245760 2)
#print axioms exactNumerals
#print axioms exactRebase
end CoefficientPole.AffineQuarticRegression
