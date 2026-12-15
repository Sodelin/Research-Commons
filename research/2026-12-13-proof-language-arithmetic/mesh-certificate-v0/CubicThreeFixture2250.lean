import DirectMonotoneCell2245
import CubicDerivativeSigns2250
import CubicSimpsonMonotone2250
set_option autoImplicit false
namespace CoefficientPole.CubicThreeFixture2250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open DirectMonotoneCell2245 (direct Monotone exactEndpointCount)
open NamedRootPanel2235 (Panel stock)
open WindowSlope (le)
open MovingWindow (atom)

def threeWing (p : Row) (a u v b : Value) (AU : le a u) (UV : le u v) (VB : le v b)
    (U : (read p u).v≠0) (V : (read p v).v≠0)
    (A : Monotone p a u) (M : Monotone p u v) (B : Monotone p v b) : Panel p a b :=
  NamedRootPointPanel2235.pointSplit AU (BernsteinDyadicCenter2155.trans UV VB) U
    (direct p a u AU A)
    (NamedRootPointPanel2235.pointSplit UV VB V (direct p u v UV M) (direct p v b VB B))

def Cross (p : Row) (a b : Value) : Prop :=
    ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0)

theorem threeWing_stock (p : Row) (a u v b : Value) (AU : le a u) (UV : le u v) (VB : le v b)
    (U : (read p u).v≠0) (V : (read p v).v≠0)
    (A : Monotone p a u) (M : Monotone p u v) (B : Monotone p v b)
    (LA : Cross p a u) (LM : Cross p u v) (LB : Cross p v b) :
    stock (threeWing p a u v b AU UV VB U V A M B) = 3 := by
  unfold threeWing NamedRootPointPanel2235.pointSplit stock
  change stock (direct p a u AU A) +
    (stock (direct p u v UV M) + stock (direct p v b VB B))=3
  unfold Cross at LA LM LB
  rw [exactEndpointCount,exactEndpointCount,exactEndpointCount,if_pos LA,if_pos LM,if_pos LB]

def p : Row := ⟨[0,-3,0,1],1,by decide⟩
def a := atom (-2)
def u := atom (-1)
def v := atom 1
def b := atom 2

theorem end_signs : (read p a).v<0 ∧ 0<(read p u).v ∧ (read p v).v<0 ∧ 0<(read p b).v := by decide

theorem exact3 (A : Monotone p a u) (M : Monotone p u v) (B : Monotone p v b) :
    stock (threeWing p a u v b (by decide) (by decide) (by decide) (by decide) (by decide) A M B) = 3 :=
  threeWing_stock p a u v b _ _ _ _ _ A M B
    (Or.inl ⟨by decide,by decide⟩) (Or.inr ⟨by decide,by decide⟩) (Or.inl ⟨by decide,by decide⟩)


theorem squareInterior (d n : Int) (D : 0<d) (A : -d < n) (B : n < d) :
    n*n < d*d := by
  have E := Int.mul_pos (show 0<d-n by omega) (show 0<d+n by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm n d] at E
  omega

theorem squareWindow (d n : Int) (A : -d ≤ n) (B : n ≤ d) :
    n*n ≤ d*d := by
  have E := Int.mul_nonneg (show 0≤d-n by omega) (show 0≤d+n by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm n d] at E
  omega

theorem squareRight (d n : Int) (D : 0<d) (A : d<n) : d*d<n*n := by
  have E := Int.mul_pos (show 0<n-d by omega) (show 0<n+d by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm n d] at E
  omega

theorem squareRightWeak (d n : Int) (D : 0<d) (A : d≤n) : d*d≤n*n := by
  have E := Int.mul_nonneg (show 0≤n-d by omega) (show 0≤n+d by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm n d] at E
  omega


open CommonStockBracket2215 (ofEndpoints low high rootEndpoints)
open CutAudit (lt)
open QuadraticSlope2225 (location)
open AdjacentSplice (Same)

theorem fields (d x : Int) (D : 0<d) :
    (read p (location d D x)).v=d*(x*x*x-3*x*d*d) ∧
    (read p (location d D x)).d=d*d*d*d := by
  simp only [p,MasonGuardRational.read,MasonGuardRational.E,location,List.map_cons,List.map_nil,
    FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,atom,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.zero_add,Int.add_zero]
  constructor
  · rw [Int.mul_sub]
    simp only [Int.mul_add,Int.mul_neg,Int.sub_eq_add_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  · ac_rfl

open CubicDerivativeSigns2250 (derivative checkExact)
open PoleFixture (In)

theorem derivative_left (x : Value) (X : In a u x) :
    0≤(read (derivative (-3) 0 1 1 (by decide)) x).v :=
  (checkExact (-3) 0 1 1 (by decide) a u (by decide) true).mp (by decide) x X

theorem derivative_mid (x : Value) (X : In u v x) :
    (read (derivative (-3) 0 1 1 (by decide)) x).v≤0 :=
  (checkExact (-3) 0 1 1 (by decide) u v (by decide) false).mp (by decide) x X

theorem derivative_right (x : Value) (X : In v b x) :
    0≤(read (derivative (-3) 0 1 1 (by decide)) x).v :=
  (checkExact (-3) 0 1 1 (by decide) v b (by decide) true).mp (by decide) x X

def repeated : Row := ⟨[2,-3,0,1],1,by decide⟩

theorem repeated_seam :
    NamedRootUniquenessInterface2225.RootAt repeated u v (NamedGraph.constant v) ∧
    NamedRootUniquenessInterface2225.RootAt repeated v b (NamedGraph.constant v) ∧
    (read (derivative (-3) 0 1 1 (by decide)) v).v=0 := by
  have L : In u v v := by constructor <;> decide
  have R : In v b v := by constructor <;> decide
  have Z : (read repeated v).v=0 := by decide
  exact ⟨⟨BernsteinLocalMargin2140.rationalCenter L,BernsteinConstantZero2200.rational_named_zero repeated u v v L Z⟩,
    ⟨BernsteinLocalMargin2140.rationalCenter R,BernsteinConstantZero2200.rational_named_zero repeated v b v R Z⟩,by decide⟩


def fixture : Panel p a b :=
  threeWing p a u v b (by decide) (by decide) (by decide) (by decide) (by decide)
    (.inl (CubicSimpsonMonotone2250.increasing 0 (-3) 0 1 1 (by decide) a u (by decide) derivative_left))
    (.inr (CubicSimpsonMonotone2250.decreasing 0 (-3) 0 1 1 (by decide) u v (by decide) derivative_mid))
    (.inl (CubicSimpsonMonotone2250.increasing 0 (-3) 0 1 1 (by decide) v b (by decide) derivative_right))

theorem fixture_count : stock fixture = 3 := by decide
#eval stock fixture
#print axioms fixture_count
#print axioms repeated_seam
#print axioms threeWing_stock
end CoefficientPole.CubicThreeFixture2250
