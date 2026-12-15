import BernsteinCubic2025
import NormalizeStock2020
import RawEndpointFirst1950
set_option autoImplicit false
namespace CoefficientPole.RawCubicAudit
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open BernsteinCubic2025 (run quadraticProduct Controls)
open ExecutableRawDecision (Result)

def original : Row := ⟨[65537,-458751,524288,1048576],1048576,by decide⟩
def negativeStock : Row := ⟨[-65537,458751,-524288,-1048576],-1048576,by decide⟩
def signReversed : Row := ⟨[65537,-458751,524288,1048576],-1048576,by decide⟩

theorem packet : MasonGuardPacket.coefficients negativeStock =
    MasonGuardPacket.coefficients original := rfl
theorem normalized : NormalizeStock2020.normalize negativeStock = original := rfl
theorem expansion : IntegerRowArithmetic.product [1,1] [65537,-524288,1048576] = original.num := by decide
theorem factor_at (x : Value) : AdjacentSplice.Same (E x original.num)
    (RealLinear.mul (E x [1,1]) (E x [65537,-524288,1048576])) := by
  rw [←expansion]
  exact MasonGuardRational.productE x _ _

theorem exact_root : (read negativeStock (atom (-1))).v=0 := rfl
theorem signed_boundary :
    (read original (atom (-2))).v<0 ∧ 0<(read original (atom 0)).v ∧
    0<(read signReversed (atom (-2))).v ∧ (read signReversed (atom 0)).v<0 := by decide

theorem quick_cross :
    (RawEndpointFirst.run signReversed (atom (-2)) (atom 0) (by decide)).val =
      .bracket (atom (-2)) (atom 0) := rfl

def zeroC : Controls := quadraticProduct (65536,-196608,589824)
def belowC : Controls := quadraticProduct (65535,-196609,589823)
theorem depth_distinction :
    run 3 BernsteinCubic2025.offCenter 1=false ∧
    run 3 BernsteinCubic2025.offCenter 2=true ∧
    run 0 zeroC 2=true ∧ run 3 zeroC 2=false ∧ run 0 belowC 2=false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
def belowRow : Row := ⟨[65535,-458753,524288,1048576],1048576,by decide⟩
def quarter : Value := ⟨1,4,by decide⟩
theorem belowQuarter : (read belowRow quarter).v < 0 := by decide

#print axioms expansion
#print axioms factor_at
#print axioms quick_cross
#print axioms depth_distinction
#print axioms belowQuarter
end CoefficientPole.RawCubicAudit
