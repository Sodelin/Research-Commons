import CommonStockBracket2215
import TwoIrrationalFixture2215
set_option autoImplicit false
set_option maxRecDepth 10000
namespace CoefficientPole.StockTrackerAudit2220
open CommonStockBracket2215
open TwoIrrationalFixture2215 (p)
open MovingWindow (atom)
open MasonGuardRational (read)
open ModulusZone (Value)

def base := ofEndpoints (atom 0) (atom 1) (by decide)
def raw (x : Value) := (read p x).v
def reflected (x : Value) := -(raw x)

def lo := walk (left base) (track reflected (left base) 12)
def hi := walk (right base) (track raw (right base) 12)
def wrong := walk (left base) (track raw (left base) 12)
def data (c : Cell) := (c.L,c.R,c.D,(raw (low c)).sign,(raw (high c)).sign)

#eval data lo
#eval data hi
#eval data wrong
#eval track reflected (left base) 12
#eval track raw (right base) 12
#eval track raw (left base) 12

theorem exact12 :
    data lo = (1199,1200,8192,1,-1) ∧ data hi = (6992,6993,8192,-1,1) ∧
    data wrong = (4095,4096,8192,-1,-1) := by decide

theorem exact_threshold :
    ¬RelationalTail.Sep 8191 (low lo) (high lo) ∧
      RelationalTail.Sep 8192 (low lo) (high lo) ∧
    ¬RelationalTail.Sep 8191 (low hi) (high hi) ∧
      RelationalTail.Sep 8192 (low hi) (high hi) := by
  simp only [sep_exact]
  decide

theorem both_named : PolynomialDecisionNamed2200.NamedRoot p (low lo) (high lo) ∧
    PolynomialDecisionNamed2200.NamedRoot p (low hi) (high hi) :=
  ⟨bracket p lo (Or.inr ⟨by decide,by decide⟩),bracket p hi (Or.inl ⟨by decide,by decide⟩)⟩

theorem reversed_wrong : ¬Flanks raw (left base) ∧ ¬Flanks raw wrong ∧
      ¬Flanks reflected (right base) :=
  ⟨fun H => (by decide : ¬raw (low (left base)) ≤ 0) H.1,
   fun H => (by decide : ¬0 ≤ raw (high wrong)) H.2,
   fun H => (by decide : ¬reflected (low (right base)) ≤ 0) H.1⟩

#print axioms exact12
#print axioms exact_threshold
#print axioms both_named
#print axioms reversed_wrong
end CoefficientPole.StockTrackerAudit2220
