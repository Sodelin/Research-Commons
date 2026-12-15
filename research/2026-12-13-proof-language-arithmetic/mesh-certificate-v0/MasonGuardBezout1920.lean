import MasonGuardBox1915
import MasonSupportBezout1900
import BezoutTaylorReserve1905
set_option autoImplicit false
namespace CoefficientPole.MasonGuardBezout
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open MasonGuardRational (E coeffEval plusE productE read)
open MasonGeneralRationalABC (Row)
open StockPolynomialPacking (Bezout)
open IntegerRowArithmetic (plus product)
open ListDegree (diffList)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open MasonSquarefreeSupport (support)
open MasonSupportBezout (exactBezout)
open MasonRawMultiplicityBasis (Basis)
open RationalProgram (Away)
open SquarefreeGuardTransfer (mag)
open WindowOscillation (InWindow)

local notation "mulV" => RealLinear.mul

def leftCoeff {p q : List Int} (B : Bezout p q) : Row := ⟨B.u,B.stock,B.live⟩
def rightCoeff {p q : List Int} (B : Bezout p q) : Row := ⟨B.v,B.stock,B.live⟩
def intRow (p : List Int) : Row := ⟨p,1,by decide⟩

private theorem constE (x : Value) (c : Int) : Same (E x [c]) (atom c) := by
  change Same (add (mulV x (atom 0)) (atom c)) (atom c)
  simp [Same,add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_comm]

theorem stocked {p q : List Int} (B : Bezout p q) (x : Value) :
    Same (add (mulV (E x p) (E x B.u)) (mulV (E x q) (E x B.v))) (atom B.stock) := by
  have P := same_trans (plusE x (product p B.u) (product q B.v))
    (carryAdd (productE x p B.u) (productE x q B.v))
  exact same_trans P.symm (same_trans (coeffEval x _ _ B.exact) (constE x B.stock))

private theorem unit {p : Row} (d : p.den=1) (x : Value) : Same (read p x) (E x p.num) := by
  simp [MasonGuardRational.read,Same,RealLinear.mul,d]

theorem normalizeE {p q : List Int} (B : Bezout p q) (x : Value) :
    Same (add (mulV (read (leftCoeff B) x) (E x p))
      (mulV (read (rightCoeff B) x) (E x q))) (atom 1) := by
  let u := E x B.u
  let v := E x B.v
  let s := E x p
  let t := E x q
  let k := B.stock
  have P : (s.v*u.v)*(t.d*v.d)+(t.v*v.v)*(s.d*u.d) =
      k*((s.d*u.d)*(t.d*v.d)) := by
    have J := stocked B x
    simpa [Same,add,AdjacentSplice.plus,RealLinear.mul,atom,u,v,s,t,k,Int.mul_one] using J
  simp only [MasonGuardRational.read,leftCoeff,rightCoeff,Same,add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_one,Int.one_mul]
  change ((k*u.v)*s.v)*((k*k*v.d)*t.d) + ((k*v.v)*t.v)*((k*k*u.d)*s.d) =
      ((k*k*u.d)*s.d)*((k*k*v.d)*t.d)
  calc
    _ = (k*(k*k)) * ((s.v*u.v)*(t.d*v.d)+(t.v*v.v)*(s.d*u.d)) := by
      rw [Int.mul_add]
      congr 1 <;> ac_rfl
    _ = (k*(k*k)) * (k*((s.d*u.d)*(t.d*v.d))) := congrArg (fun z=>(k*(k*k))*z) P
    _ = _ := by ac_rfl

def derivative {p : Row} (B : Basis p.num) : Row := intRow (diffList (support B).num)

theorem normalized {p : Row} (B : Basis p.num) (x : Value) :
    Same (add (mulV (read (leftCoeff (exactBezout B)) x) (read (support B) x))
      (mulV (read (rightCoeff (exactBezout B)) x) (read (derivative B) x))) (atom 1) :=
  same_trans (carryAdd (CubicTiltFTC.prod rfl (unit rfl x))
      (CubicTiltFTC.prod rfl (unit rfl x))) (normalizeE (exactBezout B) x)

theorem slopeAt {p : Row} (B : Basis p.num) (x : Value) {M L : Int} (Lpos : 0<L)
    (U : PoleFixture.Box M (read (leftCoeff (exactBezout B)) x))
    (V : PoleFixture.Box L (read (rightCoeff (exactBezout B)) x))
    (Small : (2*M)*mag (read (support B) x).v ≤ (read (support B) x).d) :
    Away (2*L) (read (derivative B) x) :=
  BezoutTaylorReserve.slope_from_sample Lpos (normalized B x) U V Small

theorem slopeWindow {p : Row} (B : Basis p.num) (a b : Value) :
    ∃ M L : Int, 0<M ∧ 0<L ∧ ∀ x, InWindow x a b →
      (2*M)*mag (read (support B) x).v ≤ (read (support B) x).d →
      Away (2*L) (read (derivative B) x) := by
  obtain ⟨M,MP,U⟩ := MasonGuardBox.quotientBox (leftCoeff (exactBezout B)) a b
  obtain ⟨L,LP,V⟩ := MasonGuardBox.quotientBox (rightCoeff (exactBezout B)) a b
  exact ⟨M,L,MP,LP,fun x X S=>slopeAt B x LP (U x X) (V x X) S⟩

#print axioms stocked
#print axioms normalized
#print axioms slopeAt
#print axioms slopeWindow
end CoefficientPole.MasonGuardBezout
