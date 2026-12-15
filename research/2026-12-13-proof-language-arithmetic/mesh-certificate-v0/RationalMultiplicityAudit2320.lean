import WeightedFixtureAudit2315
import HornerRecentering1130
import LayerNamedMultiplicity2315
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace CoefficientPole.RationalMultiplicityAudit2320
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGuardRational (read)
open MasonGeneralRationalABC (Row)
open FormalMultiplicityOrigin1125 (Zero ExactOrder derivatives)
open HornerRecentering1130 (recenter)
open FiniteHornerModulus (eval)
open WeightedFixtureAudit2315 (p)
open NamedGraph (constant)
open NamedRootUniquenessInterface2225 (RootAt)
open LayerNamedMultiplicity2315 (Layer)

theorem origin_vanishing (cs : List Value) (k n : Nat) (H : ExactOrder n cs) (K : k<n) :
    Zero (eval (atom 0) (derivatives k cs)) := by
  have E : n=(n-k)+k := by omega
  have W := FormalMultiplicityOrigin1125.consume_exact cs (n-k) k (E ▸ H)
  generalize A : derivatives k cs = ds at W ⊢
  have N : n-k=(n-k-1)+1 := by omega
  rw [N] at W
  cases ds with
  | nil => exact False.elim W
  | cons d t => exact AdjacentSplice.same_trans (FormalMultiplicityOrigin1125.eval_origin d t) W.1

def shifted (p : Row) (u : Value) := recenter u (p.num.map atom)

theorem exactAtOne : ExactOrder 2 (shifted p (atom 1)) := by
  refine ⟨rfl,rfl,?_⟩
  intro N
  have FF : (8:Int) = 0 := N
  exact (by decide : (8:Int)≠0) FF

theorem exactAtNegOne : ExactOrder 3 (shifted p (atom (-1))) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro N
  have FF : (4:Int) = 0 := N
  exact (by decide : (4:Int)≠0) FF

theorem firstSurvivors :
    (∀ k, k<2 → Zero (eval (atom 0) (derivatives k (shifted p (atom 1))))) ∧
    ¬Zero (eval (atom 0) (derivatives 2 (shifted p (atom 1)))) ∧
    (∀ k, k<3 → Zero (eval (atom 0) (derivatives k (shifted p (atom (-1)))))) ∧
    ¬Zero (eval (atom 0) (derivatives 3 (shifted p (atom (-1))))) :=
  ⟨fun k => origin_vanishing _ k _ exactAtOne,
   FormalMultiplicityOrigin1125.survives _ _ exactAtOne,
   fun k => origin_vanishing _ k _ exactAtNegOne,
   FormalMultiplicityOrigin1125.survives _ _ exactAtNegOne⟩

def actual : MasonRawMultiplicityBasis.Basis p.num :=
  (MasonNormalizedBasis.compute p.num).get (by decide)
def first : Fin actual.rows.length := ⟨1,by decide⟩
def second : Fin actual.rows.length := ⟨2,by decide⟩

theorem actualLayerShiftedOrders :
    first.val+1=2 ∧ second.val+1=3 ∧
    RootAt (Layer actual first) (atom (-2)) (atom 2) (constant (atom 1)) ∧
    RootAt (Layer actual second) (atom (-2)) (atom 2) (constant (atom (-1))) ∧
    ExactOrder (first.val+1) (shifted p (atom 1)) ∧
    ExactOrder (second.val+1) (shifted p (atom (-1))) := by
  have A : PoleFixture.In (atom (-2)) (atom 2) (atom 1) := by constructor <;> decide
  have B : PoleFixture.In (atom (-2)) (atom 2) (atom (-1)) := by constructor <;> decide
  exact ⟨rfl,rfl,⟨BernsteinLocalMargin2140.rationalCenter A,
    BernsteinConstantZero2200.rational_named_zero _ _ _ _ A (by decide)⟩,
    ⟨BernsteinLocalMargin2140.rationalCenter B,
    BernsteinConstantZero2200.rational_named_zero _ _ _ _ B (by decide)⟩,exactAtOne,exactAtNegOne⟩


def formalIter : Nat → List Int → List Int
  | 0,cs => cs
  | k+1,cs => formalIter k (ListDegree.diffList cs)

def atInt (u : Int) (n : Nat) := IntegerSynthetic.eval u (formalIter n p.num)
theorem originalFirstDerivatives :
    [atInt 1 0,atInt 1 1,atInt 1 2]=[0,0,16] ∧
    [atInt (-1) 0,atInt (-1) 1,atInt (-1) 2,atInt (-1) 3]=[0,0,0,24] := by decide

theorem actualLabelsUnique (i : Fin actual.rows.length) :
    (RootAt (Layer actual i) (atom (-2)) (atom 2) (constant (atom 1)) → i=first) ∧
    (RootAt (Layer actual i) (atom (-2)) (atom 2) (constant (atom (-1))) → i=second) :=
  ⟨fun T => LayerNamedMultiplicity2315.uniqueLayer actual (by decide) i first T actualLayerShiftedOrders.2.2.1,
   fun T => LayerNamedMultiplicity2315.uniqueLayer actual (by decide) i second T actualLayerShiftedOrders.2.2.2.1⟩

#print axioms origin_vanishing
#print axioms firstSurvivors
#print axioms actualLayerShiftedOrders
#print axioms originalFirstDerivatives
#print axioms actualLabelsUnique
end CoefficientPole.RationalMultiplicityAudit2320
