import CancellationOrder2350
import ResidualPoleOrderCatalog2350
import RationalMultiplicityAudit2320
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace CoefficientPole.IrrationalCancellationOrder2355
open MasonGuardBezout (intRow)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RationalReduction2325 (reduce residualDen)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedDerivativeOrder2320 (derivativeRow)
open IntrinsicRootOrder2320 (OrderAt)
open MovingWindow (atom)
open StockPolynomialPacking (Bezout)
open ListDegree (diffList coefficients)
open PolynomialPowerWronskian (timesPower)
open IntegerSynthetic (eval)
open CancellationOrder2350 (CarrierForm)
open RelationalTail (Family)
open NamedGraph (Agree constant)
open ModulusZone (Value)

def f : List Int := [-2,0,1]
def p : Row := intRow f
def q : Row := intRow [-8,0,12,0,-6,0,1]
def Q : IntegerPseudoEuclid.Live q.num := ⟨6,by decide⟩
def R := reduce p q Q
def a := atom 1
def b := atom 2

def simple : Bezout f (diffList f) :=
  ⟨4,by decide,[-2],[0,1],fun k => by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k <;> rfl⟩

def unit : Bezout f [1] :=
  ⟨1,by decide,[],[1],fun k => by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k <;> rfl⟩

def commonForm : CarrierForm R.common f [1] 1 :=
  ⟨1,1,by decide,by decide,fun x => rfl⟩

def residualForm : CarrierForm (residualDen R) f [1] 2 :=
  ⟨1,1,by decide,by decide,fun x => rfl⟩

theorem actualAdd (X : Family) (F : RootAt p a b X) :
    OrderAt R.common a b X 1 ∧ OrderAt (residualDen R) a b X 2 ∧ OrderAt q a b X 3 :=
  CancellationOrder2350.denominatorOrders R commonForm residualForm simple unit unit (by decide) F

theorem atSqrtTwo :
    ∃ X : Family, RootAt p a b X ∧
      OrderAt R.common a b X 1 ∧ OrderAt (residualDen R) a b X 2 ∧ OrderAt q a b X 3 ∧
      NamedRootLabels2315.HasLabel (ResidualPoleOrderCatalog2350.basis p q Q) a b X 2 := by
  obtain ⟨X,H⟩ := RawEndpointFast2205.opposite p a b (by decide) (Or.inl ⟨by decide,by decide⟩)
  obtain ⟨U,V,W⟩ := actualAdd X H
  have D := V.1 0 (by decide)
  exact ⟨X,H,U,V,W,(IntrinsicRootOrder2320.labelIffOrder _ (by decide) D 2).mpr V⟩


theorem noRationalInWindow (t : Value) (I : PoleFixture.In a b t) : (read p t).v≠0 := by
  intro H
  have V : t.d ≤ t.v := by simpa [a,atom,WindowSlope.le] using I.1
  have P : 0<t.v := Int.lt_of_lt_of_le t.pos V
  have E := (RawNumeratorZero.fractionFree (p:=p) t).mpr H
  change (RawNumeratorZero.stock t.v t.d [-2,0,1]).1=0 at E
  rw [RawQuadraticVertex2210.stockQuad] at E
  have F := (Int.mul_eq_zero.mp E).resolve_left (Int.ne_of_gt t.pos)
  simp only [Int.zero_mul,Int.one_mul,Int.add_zero] at F
  let n := t.d.toNat
  let m := t.v.toNat
  have X : t.v=(m:Int) := by omega
  have Y : t.d=(n:Int) := by have := t.pos; omega
  have M : 0<m := by omega
  have A : 2*(t.d*t.d)=t.v*t.v := by
    rw [show (-2:Int)= -(2:Int) by decide,Int.neg_mul,Int.neg_mul,Int.mul_assoc] at F
    omega
  rw [X,Y] at A
  exact RationalMarginAudit2135.irrational m n M (by exact_mod_cast A)

theorem irrationalName {X : Family} (F : RootAt p a b X) (t : Value) :
    ¬Agree X (constant t) := by
  intro E
  have I := QuadraticIrrationalAudit2230.rational_agree_in F.1 E
  exact noRationalInWindow t I (QuadraticIrrationalAudit2230.rational_read_of_root p a b t X I E F.2)

theorem verifiedIrrationalOrder :
    ∃ X : Family, RootAt p a b X ∧ (∀ t, ¬Agree X (constant t)) ∧
      OrderAt R.common a b X 1 ∧ OrderAt q a b X 3 ∧
      ResidualPoleOrderCatalog2350.PoleOrder R a b X 2 ∧
      NamedRootLabels2315.HasLabel (ResidualPoleOrderCatalog2350.basis p q Q) a b X 2 := by
  obtain ⟨X,F,U,V,W,T⟩ := atSqrtTwo
  have D := V.1 0 (by decide)
  have O := RationalReduction2325.retained R (by decide) D
  exact ⟨X,F,irrationalName F,U,W,⟨O.1,by decide,V,O.2⟩,T⟩

#print axioms actualAdd
#print axioms noRationalInWindow
#print axioms verifiedIrrationalOrder
end CoefficientPole.IrrationalCancellationOrder2355
