import CompactEagerFTC2105
import BernsteinEnvelopeNoChoice2110
import AffineQuarticPackedFixture2055
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096
namespace CoefficientPole.AutomaticCapAudit
open MasonGeneralRationalABC (Row)
open MovingWindow (atom)
open EagerBernsteinFTC (initial)
open WindowBernsteinAlias (widthStock)
open CompactEagerFTC (compact check)
def a := atom 0
def b := atom 1
def cap (p : Row) : Int :=
  BernsteinEnvelope2105.cap (BernsteinMaterialized.view (initial (compact p) a b)) (compact p).num.length
def budget (p : Row) (m : Int) : Int := BernsteinCeil.least (widthStock (compact p) a b) m
def qt := AffineQuarticRegression.rebase
def octic := HigherDegreeNearMiss.q
def miss : Row := ⟨[1,-5,7],1,by decide⟩
def miss2 : Row := ⟨[2,-10,14],2,by decide⟩
#eval (cap octic,budget octic 1,budget octic 362880,check octic a b 1 (cap octic) 1,check octic a b 1 (cap octic) 2)
#eval (cap qt,budget qt 1,budget qt 491520,(List.range 11).map (fun n =>check qt a b 1 (cap qt) n),(List.range 11).map (fun n =>check qt a b 491520 (cap qt) n))
#eval (cap miss,cap miss2,(List.range 8).map (fun n=>check miss2 a b 1 (cap miss2) n))
theorem octicAudit : cap octic=428071029120 ∧ budget octic 1=380507258880 ∧
    budget octic 362880=1048576 ∧ check octic a b 1 (cap octic) 1=false ∧
    check octic a b 1 (cap octic) 2=true := by decide
theorem quarticAudit : cap qt=289910784000 ∧ budget qt 1=515396075520 ∧
    budget qt 491520=1048576 ∧ check qt a b 1 (cap qt) 7=false ∧
    check qt a b 1 (cap qt) 8=true ∧ check qt a b 491520 (cap qt) 9=false ∧
    check qt a b 491520 (cap qt) 10=true := by decide
theorem sameMiss (x : ModulusZone.Value) :
    AdjacentSplice.Same (MasonGuardRational.read miss x) (MasonGuardRational.read miss2 x) := by
  have P : AffineQuarticRegression.paired (MasonGuardPacket.coefficients miss)
      (MasonGuardPacket.coefficients miss2) := by
    refine ⟨?_,?_,?_,True.intro⟩ <;> (unfold AdjacentSplice.Same; decide)
  exact AdjacentSplice.same_trans (MasonGuardPacket.readPacket miss x).symm
    (AdjacentSplice.same_trans (AffineQuarticRegression.carry P x) (MasonGuardPacket.readPacket miss2 x))
theorem scaledPass : check miss2 a b 1 (cap miss2) 3 = true := by decide
theorem noDepth (fuel : Nat) : check miss a b 1 (cap miss) fuel=false := by
  cases C : check miss a b 1 (cap miss) fuel
  · rfl
  · change EagerBernsteinFTC.check (compact miss) a b 1 (cap miss) fuel=true at C
    rw [EagerBernsteinFTC.exact] at C
    have v := (BernsteinRecursiveGeneric2040.sound _ _ C 9 5 (by decide) (by decide)).1
    have bad : ¬ ((1:Int)*(9+5)^(compact miss).num.length ≤
        BernsteinGeneric2035.eval (CompiledBernsteinWindow.controls a b (compact miss))
          9 5 (compact miss).num.length) := by decide
    exact False.elim (bad v)
#print axioms octicAudit
#print axioms quarticAudit
#print axioms scaledPass
#print axioms noDepth
#print axioms sameMiss
end CoefficientPole.AutomaticCapAudit
