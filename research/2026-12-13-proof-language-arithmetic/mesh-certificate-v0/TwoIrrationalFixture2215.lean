import SupportEndpointFast2210
import RawQuadraticVertex2210
import ScannerAudit2205
import RationalMarginAudit2135
set_option autoImplicit false
namespace CoefficientPole.TwoIrrationalFixture2215
open ModulusZone (Value)
open MovingWindow (atom)
open PolynomialDecisionNamed2200 (NamedRoot)
open ScannerAudit2205 (profile row)

def p := row [1,-8,8]
def sq := row [1,-16,80,-128,64]
def h : Value := ⟨1,2,by decide⟩
def l : Value := ⟨1,4,by decide⟩
def r : Value := ⟨3,4,by decide⟩

theorem midpointRoutes :
    RawEndpointFast2205.label p (atom 0) (atom 1) (by decide) = none ∧
    RawEndpointFast2205.label p (atom 0) h (by decide) = some .change ∧
    RawEndpointFast2205.label p h (atom 1) (by decide) = some .change := by decide

theorem supportRoutes :
    RawEndpointFast2205.label sq (atom 0) h (by decide) = none ∧
    SupportEndpointFast2210.label sq (atom 0) (atom 1) (by decide) = none ∧
    SupportEndpointFast2210.label sq (atom 0) h (by decide) = some .change ∧
    SupportEndpointFast2210.label sq h (atom 1) (by decide) = some .change := by decide

theorem disjointBrackets : NamedRoot p (atom 0) l ∧ NamedRoot p r (atom 1) := by
  exact ⟨RawEndpointFast2205.opposite p _ _ (by decide) (Or.inr ⟨by decide,by decide⟩),
    RawEndpointFast2205.opposite p _ _ (by decide) (Or.inl ⟨by decide,by decide⟩)⟩

theorem noRational (x : Value) : (MasonGuardRational.read p x).v ≠ 0 := by
  intro Z
  have Q := (RawNumeratorZero.fractionFree (p:=p) x).mpr Z
  change (RawNumeratorZero.stock x.v x.d [1,-8,8]).1=0 at Q
  rw [RawQuadraticVertex2210.stockQuad] at Q
  have E := (Int.mul_eq_zero.mp Q).resolve_left (Int.ne_of_gt x.pos)
  rw [Int.one_mul] at E
  let t := 2*x.v-x.d
  have A : 2*(t*t)=x.d*x.d := by
    dsimp only [t]
    simp only [Int.mul_neg,Int.neg_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at E ⊢
    rw [show (2:Int)*(2*2)=8 by decide,show (2:Int)*2=4 by decide]
    have D : x.v * (x.d * 8) = x.v * (x.d * 4) + x.v * (x.d * 4) := by
      rw [show (8:Int)=4+4 by decide,Int.mul_add,Int.mul_add]
    have DD : x.d*(x.d*2)=x.d*x.d+x.d*x.d := by
      rw [show (2:Int)=1+1 by decide,Int.mul_add,Int.mul_add,Int.mul_one]
    omega
  let u := t.natAbs
  let v := x.d.toNat
  have V : x.d=(v:Int) := by have := x.pos; omega
  have pp : 0<v := by have := x.pos; omega
  have U : t=(u:Int) ∨ t= -(u:Int) := Int.natAbs_eq t
  have AA : 2*((u:Int)*(u:Int))=(v:Int)*(v:Int) := by
    rcases U with U|U
    · rwa [U,V] at A
    · rw [U,V] at A
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using A
  exact RationalMarginAudit2135.irrational v u pp (by exact_mod_cast AA)

#eval profile p (atom 0) (atom 1)
#print axioms midpointRoutes
#print axioms supportRoutes
#print axioms disjointBrackets
#print axioms noRational
end CoefficientPole.TwoIrrationalFixture2215
