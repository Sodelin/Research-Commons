import CubicDerivativeSigns2250
import BernsteinRawCubic2030
import RootPanelRecode2240
set_option autoImplicit false
namespace CoefficientPole.CubicCriticalFactor2255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open ListDegree (coefficients)
open IntegerRowArithmetic (product)
open BernsteinRawCubic (poly)
open BernsteinWindow (quad)

def square (x : Value) : Row := ⟨[x.v*x.v,-(2*x.v*x.d),x.d*x.d],1,by decide⟩
def remaining (q w z : Int) (Z : z≠0) (x : Value) : Row :=
  ⟨[x.d*q+2*w*x.v,x.d*w], z*(x.d*x.d*x.d),by
    exact Int.ne_of_gt (Int.mul_pos (Int.mul_pos x.pos x.pos) x.pos) |> fun D =>
      fun E => (Int.mul_eq_zero.mp E).elim Z D⟩

private theorem constCoeff (c l q w r s : Int)
    (F : poly c l q w s r=0) (G : quad l (2*q) (3*w) s r=0) :
    (r*r)*(s*q+2*w*r)=(s*s*s)*c := by
  have B := congrArg (· * r) G
  unfold poly quad at *
  simp only [Int.zero_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at B F ⊢
  simp only [show (2:Int)=1+1 by decide,show (3:Int)=1+1+1 by decide,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_neg,Int.neg_mul] at B ⊢
  omega

private theorem linCoeff (l q w r s : Int)
    (G : quad l (2*q) (3*w) s r=0) :
    (r*r)*(s*w)+(-(2*r*s))*(s*q+2*w*r)=(s*s*s)*l := by
  have B := congrArg (· * s) G
  unfold quad at B
  simp only [Int.zero_mul,Int.neg_mul,Int.mul_neg,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at B ⊢
  simp only [show (2:Int)*2=4 by decide,show (2:Int)=1+1 by decide,show (3:Int)=1+1+1 by decide,
    show (4:Int)=1+1+1+1 by decide,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_neg,Int.neg_mul] at B ⊢
  omega

private theorem quadCoeff (q w r s : Int) :
    (-(2*r*s))*(s*w)+(s*s)*(s*q+2*w*r)=(s*s*s)*q := by
  simp only [Int.neg_mul,Int.mul_neg,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem exactCoefficients (c l q w r s : Int) (F : poly c l q w s r=0) (G : quad l (2*q) (3*w) s r=0)
    (i : Nat) :
    coefficients (product [r*r,-(2*r*s),s*s] [s*q+2*w*r,s*w]) i =
    (s*s*s)*coefficients [c,l,q,w] i := by
  cases i with
  | zero =>
    simpa [product,IntegerRowArithmetic.plus,IntegerRowArithmetic.scale,coefficients] using constCoeff c l q w r s F G
  | succ i =>
    cases i with
    | zero =>
      simpa [product,IntegerRowArithmetic.plus,IntegerRowArithmetic.scale,coefficients,Int.add_comm]
        using linCoeff l q w r s G
    | succ i =>
      cases i with
      | zero =>
        simpa [product,IntegerRowArithmetic.plus,IntegerRowArithmetic.scale,coefficients,Int.add_comm]
          using quadCoeff q w r s
      | succ i =>
        cases i with
        | zero =>
          simp only [product,IntegerRowArithmetic.plus,IntegerRowArithmetic.scale,coefficients,Int.add_zero]
          ac_rfl
        | succ i =>
          cases i <;> simp [product,IntegerRowArithmetic.plus,IntegerRowArithmetic.scale,coefficients]

theorem equations (c l q w z : Int) (Z : 0<z) (x : Value)
    (F : (read (BernsteinRawCubic.row c l q w z Z) x).v=0)
    (G : (read (CubicDerivativeSigns2250.derivative l q w z Z) x).v=0) :
    poly c l q w x.d x.v=0 ∧ quad l (2*q) (3*w) x.d x.v=0 := by
  have A := (RawNumeratorZero.fractionFree (p:=BernsteinRawCubic.row c l q w z Z) x).mpr F
  rw [RawNumeratorZero.exact] at A
  change (MasonGuardRational.E x [c,l,q,w]).v=0 at A
  rw [(BernsteinRawCubic.horner x c l q w).1] at A
  have B := (RawNumeratorZero.fractionFree (p:=CubicDerivativeSigns2250.derivative l q w z Z) x).mpr G
  change (RawNumeratorZero.stock x.v x.d [l,2*q,3*w]).1=0 at B
  rw [RawQuadraticVertex2210.stockQuad] at B
  exact ⟨(Int.mul_eq_zero.mp A).resolve_left (Int.ne_of_gt x.pos),
    (Int.mul_eq_zero.mp B).resolve_left (Int.ne_of_gt x.pos)⟩

def divide (c l q w z : Int) (Z : 0<z) (x : Value)
    (F : (read (BernsteinRawCubic.row c l q w z Z) x).v=0)
    (G : (read (CubicDerivativeSigns2250.derivative l q w z Z) x).v=0) :
    MasonLiteralRationalLcm.QDiv (square x) (BernsteinRawCubic.row c l q w z Z) where
  quotient := remaining q w z (Int.ne_of_gt Z) x
  exact i := by
    obtain ⟨A,B⟩ := equations c l q w z Z x F G
    change (1*(z*(x.d*x.d*x.d)))*coefficients [c,l,q,w] i =
      z*coefficients (product [x.v*x.v,-(2*x.v*x.d),x.d*x.d] [x.d*q+2*w*x.v,x.d*w]) i
    rw [exactCoefficients c l q w x.v x.d A B,Int.one_mul,Int.mul_assoc]

theorem exactRead (c l q w z : Int) (Z : 0<z) (x : Value)
    (F : (read (BernsteinRawCubic.row c l q w z Z) x).v=0)
    (G : (read (CubicDerivativeSigns2250.derivative l q w z Z) x).v=0) (y : Value) :
    AdjacentSplice.Same (read (BernsteinRawCubic.row c l q w z Z) y)
      (RealLinear.mul (read (square x) y) (read (remaining q w z (Int.ne_of_gt Z) x) y)) :=
  MasonGuardRational.literal (divide c l q w z Z x F G) y

theorem square_zero (x y : Value) : (read (square x) y).v=0 ↔ AdjacentSplice.Same y x := by
  rw [←RawNumeratorZero.fractionFree,show (square x).num=[x.v*x.v,-(2*x.v*x.d),x.d*x.d] from rfl,
    RawQuadraticVertex2210.stockQuad]
  let d := y.v*x.d-x.v*y.d
  have E : (x.v*x.v)*y.d*y.d+(-(2*x.v*x.d))*y.v*y.d+(x.d*x.d)*y.v*y.v=d*d := by
    simp only [d,Int.mul_sub,Int.sub_mul,Int.neg_mul]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    simp only [show (2:Int)=1+1 by decide,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]
    omega
  rw [E]
  change y.d*(d*d)=0 ↔ y.v*x.d=x.v*y.d
  constructor
  · intro H
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp H).resolve_left
      (Int.ne_of_gt y.pos))).elim id id)
  · intro H
    have T : d=0 := Int.sub_eq_zero_of_eq H
    rw [T,Int.mul_zero,Int.mul_zero]

theorem remaining_zero (q w z : Int) (Z : z≠0) (x y : Value) :
    (read (remaining q w z Z x) y).v=0 ↔
      (x.d*q+2*w*x.v)*y.d+(x.d*w)*y.v=0 := by
  rw [←RawNumeratorZero.fractionFree]
  change (RawNumeratorZero.stock y.v y.d [x.d*q+2*w*x.v,x.d*w]).1=0 ↔ _
  simp only [RawNumeratorZero.stock,Int.mul_one,Int.mul_zero,Int.zero_add]
  have E (c l : Int) : y.v*(l*y.d)+c*(y.d*y.d) = y.d*(c*y.d+l*y.v) := by
    simp only [Int.mul_add]
    ac_rfl
  rw [E]
  exact ⟨fun H => (Int.mul_eq_zero.mp H).resolve_left (Int.ne_of_gt y.pos),
    fun H => by rw [H,Int.mul_zero]⟩

theorem exactRationalRoots (c l q w z : Int) (Z : 0<z) (x : Value)
    (F : (read (BernsteinRawCubic.row c l q w z Z) x).v=0)
    (G : (read (CubicDerivativeSigns2250.derivative l q w z Z) x).v=0) (y : Value) :
    (read (BernsteinRawCubic.row c l q w z Z) y).v=0 ↔
      AdjacentSplice.Same y x ∨ (x.d*q+2*w*x.v)*y.d+(x.d*w)*y.v=0 :=
  (MasonSupportZero.zeroRecode (exactRead c l q w z Z x F G y)).trans
    ((MasonSupportZero.zeroMul _ _).trans (or_congr (square_zero x y) (remaining_zero q w z _ x y)))

theorem candidates (c l q w z : Int) (Z : 0<z) (W : w≠0) (x : Value)
    (F : (read (BernsteinRawCubic.row c l q w z Z) x).v=0)
    (G : (read (CubicDerivativeSigns2250.derivative l q w z Z) x).v=0) (y : Value) :
    let t := AffineRootPanel2240.candidate (x.d*q+2*w*x.v) (x.d*w)
      (fun H => (Int.mul_eq_zero.mp H).elim (Int.ne_of_gt x.pos) W)
    (read (BernsteinRawCubic.row c l q w z Z) y).v=0 ↔
      AdjacentSplice.Same y x ∨ AdjacentSplice.Same y t := by
  dsimp only
  rw [exactRationalRoots c l q w z Z x F G y]
  apply or_congr Iff.rfl
  unfold AffineRootPanel2240.candidate
  split
  · unfold AdjacentSplice.Same
    dsimp only
    rw [Int.neg_mul,Int.mul_comm y.v (x.d*w)]
    constructor <;> intro H <;> omega
  · unfold AdjacentSplice.Same
    dsimp only
    rw [Int.mul_neg,Int.mul_comm y.v (x.d*w)]
    constructor <;> intro H <;> omega

#print axioms candidates
#print axioms exactRationalRoots
#print axioms exactCoefficients
#print axioms equations
#print axioms divide
#print axioms exactRead
end CoefficientPole.CubicCriticalFactor2255
