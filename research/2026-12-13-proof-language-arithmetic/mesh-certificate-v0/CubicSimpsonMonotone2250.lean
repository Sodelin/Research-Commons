import DirectMonotoneCell2245
import BernsteinRawCubic2030
set_option autoImplicit false
namespace CoefficientPole.CubicSimpsonMonotone2250
open ModulusZone (Value)
open MasonGuardRational (read E)
open BernsteinRawCubic (row poly)
open QuadraticSlope2225 (location)
open WindowSlope (le)
open CutAudit (lt)
open PoleFixture (In)

def deriv (l q r d u : Int) : Int := l*d*d+(2*q)*u*d+(3*r)*u*u
def rowD (l q r : Int) := BernsteinRawQuadratic.row l (2*q) (3*r) 1 (by decide)

theorem simpson (c l q r d u v : Int) :
    6*(poly c l q r d v-poly c l q r d u) =
      (v-u)*(deriv l q r d u+deriv l q r d v+deriv l q r (2*d) (u+v)) := by
  simp only [poly,deriv,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [show (2:Int)*2=4 by decide, show (2:Int)=1+1 by decide,
    show (3:Int)=1+1+1 by decide, show (4:Int)=1+1+1+1 by decide,
    show (6:Int)=1+1+1+1+1+1 by decide,Int.mul_add,Int.mul_one]
  omega


theorem curvature (l q r d u v : Int) :
    deriv l q r (2*d) (u+v)-2*(deriv l q r d u+deriv l q r d v) =
      -(3*r)*(v-u)*(v-u) := by
  simp only [deriv,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [show (2:Int)*2=4 by decide,show (2:Int)*3=6 by decide,
    show (2:Int)=1+1 by decide,show (3:Int)=1+1+1 by decide,
    show (4:Int)=1+1+1+1 by decide,show (6:Int)=1+1+1+1+1+1 by decide,Int.mul_add,Int.mul_one]
  omega

private theorem dfield (l q r : Int) (x : Value) :
    (read (rowD l q r) x).v = x.d*deriv l q r x.d x.v := by
  have P := (QuadraticSlope2225.read_fields l (2*q) (3*r) 1 (by decide) x.d x.v x.pos).1
  have E : location x.d x.pos x.v = x := by cases x; rfl
  rw [E] at P
  simpa only [rowD,deriv,BernsteinWindow.quad,Int.one_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using P

theorem secant (c l q r z : Int) (Z : 0<z) (x y : Value) (O : lt x y)
    (Q : r≠0)
    (A : 0≤(read (rowD l q r) x).v) (B : 0≤(read (rowD l q r) y).v)
    (M : 0≤(read (rowD l q r) (RelationalTail.mid x y)).v) :
    lt (read (row c l q r z Z) x) (read (row c l q r z Z) y) := by
  let d := x.d*y.d
  let D : 0<d := Int.mul_pos x.pos y.pos
  let u := x.v*y.d
  let v := y.v*x.d
  let x' := location d D u
  let y' := location d D v
  have X : AdjacentSplice.Same x' x := by change u*x.d=x.v*d; dsimp only [u,d]; ac_rfl
  have Y : AdjacentSplice.Same y' y := by change v*y.d=y.v*d; dsimp only [v,d]; ac_rfl
  have AX := (RawEndpointFast2205.sides (MasonRootFiber.readInput (rowD l q r) X)).2.mpr A
  have BY := (RawEndpointFast2205.sides (MasonRootFiber.readInput (rowD l q r) Y)).2.mpr B
  rw [dfield] at AX BY M
  have DU : 0≤deriv l q r d u := Int.nonneg_of_mul_nonneg_right AX D
  have DV : 0≤deriv l q r d v := Int.nonneg_of_mul_nonneg_right BY D
  have DM : 0≤deriv l q r (2*d) (u+v) :=
    Int.nonneg_of_mul_nonneg_right M (Int.mul_pos (by decide) D)
  have W : 0<v-u := by change u<v at O; omega
  have C := curvature l q r d u v
  have E : 0<deriv l q r d u+deriv l q r d v+deriv l q r (2*d) (u+v) := by
    apply Int.lt_of_not_ge
    intro N
    have U : deriv l q r d u=0 := by omega
    have V : deriv l q r d v=0 := by omega
    have T : deriv l q r (2*d) (u+v)=0 := by omega
    rw [U,V,T,Int.zero_add,Int.mul_zero,Int.sub_self] at C
    exact (Int.mul_ne_zero (Int.mul_ne_zero (Int.neg_ne_zero.mpr (Int.mul_ne_zero (by decide) Q))
      (Int.ne_of_gt W)) (Int.ne_of_gt W)) C.symm
  have P : 0<6*(poly c l q r d v-poly c l q r d u) := by
    rw [simpson]
    exact Int.mul_pos W E
  have L : poly c l q r d u < poly c l q r d v := by omega
  have F (t : Value) : (read (row c l q r z Z) t).v=z*(t.d*poly c l q r t.d t.v) ∧
      (read (row c l q r z Z) t).d=(z*z)*(t.d*t.d*t.d*t.d) := by
    exact ⟨congrArg (HMul.hMul z) (BernsteinRawCubic.horner t c l q r).1,
      congrArg (HMul.hMul (z*z)) (BernsteinRawCubic.horner t c l q r).2⟩
  have R : lt (read (row c l q r z Z) x') (read (row c l q r z Z) y') := by
    unfold lt
    rw [(F x').1,(F x').2,(F y').1,(F y').2]
    exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_left L D) Z)
      (Int.mul_pos (Int.mul_pos Z Z) (Int.mul_pos (Int.mul_pos (Int.mul_pos D D) D) D))
  apply Int.lt_of_not_ge
  intro H
  exact (Int.not_le.mpr R) (GaugeReplay.carryLe (MasonRootFiber.readInput _ Y).symm
    (MasonRootFiber.readInput _ X).symm H)

theorem increasing (c l q r z : Int) (Z : 0<z) (a b : Value) (Q : r≠0)
    (H : ∀ t, In a b t → 0≤(read (rowD l q r) t).v) : DirectMonotoneCell2245.Inc (row c l q r z Z) a b := by
  intro x y X Y O
  have M := BernsteinDyadicCenter2155.halves (show le x y from Int.le_of_lt O)
  exact secant c l q r z Z x y O Q (H x X) (H y Y) (H _ ⟨
    BernsteinDyadicCenter2155.trans X.1 M.1,BernsteinDyadicCenter2155.trans M.2 Y.2⟩)


theorem rowD_neg (l q r : Int) :
    rowD (-l) (-q) (-r) = RowSignReflection.reflected (rowD l q r) := by
  simp only [rowD,BernsteinRawQuadratic.row,RowSignReflection.reflected,
    List.map_cons,List.map_nil,Int.mul_neg]
  rfl

theorem decreasing (c l q r z : Int) (Z : 0<z) (a b : Value) (Q : r≠0)
    (H : ∀ t, In a b t → (read (rowD l q r) t).v≤0) : DirectMonotoneCell2245.Dec (row c l q r z Z) a b := by
  intro x y X Y O
  have T := increasing (-c) (-l) (-q) (-r) z Z a b (Int.neg_ne_zero.mpr Q)
    (fun t I => by
      rw [rowD_neg,RowSignReflection.read_eq]
      change 0≤ -(read (rowD l q r) t).v
      have N := H t I
      omega) x y X Y O
  change lt (read (RowSignReflection.reflected (row c l q r z Z)) x)
    (read (RowSignReflection.reflected (row c l q r z Z)) y) at T
  rw [RowSignReflection.read_eq,RowSignReflection.read_eq] at T
  unfold lt at T ⊢
  dsimp only [OrientedCut.neg] at T
  rw [Int.neg_mul,Int.neg_mul] at T
  omega

#print axioms decreasing
#print axioms curvature
#print axioms secant
#print axioms increasing
#print axioms simpson
end CoefficientPole.CubicSimpsonMonotone2250
