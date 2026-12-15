import ScannerAudit2205
import TieredPolynomialDecision2205
import BernsteinConstantZero2200
set_option autoImplicit false
namespace CoefficientPole.SparseFixtureAudit2210
open ScannerAudit2205 (profile row)
open MovingWindow (atom)

def touch := row [1,-4,4]
def pell := row [1,0,-4,0,4]
def quartic := row [5,-32,96,-128,64]
def guarded (p : MasonGeneralRationalABC.Row) (d : Nat) := HybridExact2205.precheck p (atom 0) (atom 1) (by decide) d

#eval profile touch (atom 0) (atom 1)
#eval profile pell (atom 0) (atom 1)

#eval (List.range 3).map (guarded quartic)
#eval (List.range 2).map (guarded touch)
#eval (List.range 2).map (guarded pell)

theorem touch_old : profile touch (atom 0) (atom 1) =
  some (2,279223521031328640,243598969037388203766558723,243598969037388203766558723) := by decide

theorem pell_old : (profile pell (atom 0) (atom 1)).map (fun (_,_,s,_) => s) =
  some 262259753244730843839142709654749797834284003173351367756828111946696089274299518587291166437298707846140400278096461444 := by decide

theorem quartic_first :
    guarded quartic 0 = false ∧ guarded quartic 1 = true ∧
    TieredPolynomialDecision2205.route
      (TieredPolynomialDecision2205.run quartic (atom 0) (atom 1) (by decide) 1).val = 3 := by decide

theorem quarter_fixtures : guarded touch 0 = false ∧ guarded touch 1 = false ∧
    guarded pell 0 = false ∧ guarded pell 1 = false := by decide

def half : ModulusZone.Value := ⟨1,2,by decide⟩

theorem touch_never (d : Nat) : guarded touch d = false := by
  unfold guarded HybridExact2205.precheck
  rw [if_pos (by decide : 0<BernsteinWindow.gap (atom 0) (atom 1))]
  exact BernsteinConstantZero2200.rational_no_pruned touch (atom 0) (atom 1) half
    (by decide) (by decide) (by constructor <;> decide) (by decide) [] d

#print axioms touch_old
#print axioms pell_old
#print axioms quartic_first
#print axioms quarter_fixtures
#print axioms touch_never
end CoefficientPole.SparseFixtureAudit2210
