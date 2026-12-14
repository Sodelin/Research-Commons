import GaugeAtlasFTC
import OrdinateStock
import BoundedGrid
import RationalAnchor
set_option autoImplicit false
namespace GaugeMiss
open ModulusZone (Value)
open BoundedGrid (lo hi G)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open AdjacentSplice (Sat Same)
open GaugeWindow (Cover Adapted gauge increment)
open ReverseLocal (atPoint)
open RationalAnchor (At ExactOften)

def P (_ : Value) : Family := fun _ x => x=lo
def radius (x : Value) (_ : Nat) := Sat G x lo

private theorem late {x t : Value} {n : Nat} : Late (atPoint P t) n x ↔ x=lo := by
  constructor
  · rintro ⟨_,_,_,_,e⟩
    exact e
  · intro e
    exact ⟨n,Nat.le_refl _,t,rfl,e⟩

theorem supplied (t : Value) : Supply (atPoint P t) :=
  fun _ => ⟨lo,late.mpr rfl⟩

theorem cauchy (t : Value) : Cauchy (atPoint P t) := by
  intro k hk
  refine ⟨0,?_⟩
  intro x y p q bad
  rw [late.mp p,late.mp q] at bad
  exact noLt (refl _) (RelationalTail.pos hk bad)

theorem zero (a b : Value) : At (increment P a b) lo := by
  apply RationalAnchor.strict _ (PrimitiveIncrement.below (cauchy b) (cauchy a))
  intro n
  refine ⟨EndpointMotion.add lo (OrientedCut.neg lo),?_,rfl⟩
  exact PrimitiveIncrement.late.mpr ⟨lo,lo,late.mpr rfl,late.mpr rfl,rfl⟩


theorem atlas (n : Nat) : GaugeAtlas.Atlas lo hi radius n := by
  let k := Int.ofNat n+1
  let D := 2*k+1
  have kp : 0<k := positive n
  have dp : 0<D := by unfold D; omega
  refine ⟨D,0,D,dp,weak dp,?_,?_,?_⟩
  · change 0*1=0*D; rw [zeroTimes,zeroTimes]
  · change D*1=1*D; rw [timesComm]
  intro x lx xh
  change 0*x.d≤x.v*1 at lx
  change x.v*1≤1*x.d at xh
  rw [zeroTimes,Int.mul_one] at lx
  rw [Int.mul_one,Int.one_mul] at xh
  let u := OrdinateStock.tick x.v x.d D
  have band : x.d*u≤x.v*D ∧ x.v*D<x.d*(u+1) := OrdinateStock.packet _ _ _ x.pos
  have p : 0≤u := by
    have h := rightScale dp lx
    rw [zeroTimes] at h
    have g := reflectPos x.pos (weakStrict h band.2)
    omega
  have q : u≤D := by
    have h := tri band.1 (rightScale dp xh)
    exact unscale x.pos h
  refine ⟨u-1,u+1,⟨u,D,dp⟩,n,?_,?_,?_,?_,?_⟩
  · change (u-1)*x.d<x.v*D ∧ x.v*D<(u+1)*x.d
    rw [timesComm,timesComm (u+1),Int.mul_sub,Int.mul_one]
    have := x.pos
    constructor <;> omega
  · change 0*D≤u*1;rw [zeroTimes,Int.mul_one];exact p
  · change u*1≤1*D;rw [Int.mul_one,Int.one_mul];exact q
  · exact AdjacentSplice.includes (.inl ⟨⟨k,rfl⟩,rfl⟩)
  · intro y inside
    change (u-1)*y.d<y.v*D ∧ y.v*D<(u+1)*y.d at inside
    rw [Int.sub_mul,Int.add_mul,Int.one_mul] at inside
    have sm {r : Int} (s : r<y.d) : k*r< D*y.d := by
      have o := rightScale y.pos (show k≤D by unfold D;omega)
      exact Int.lt_of_lt_of_le (ltScale kp s) o
    have f : ¬Sep k y ⟨u,D,dp⟩ := by
      intro e
      change y.d*D≤k*(u*y.d-y.v*D) at e
      rw [timesComm y.d D] at e
      exact noLt e (sm (by omega))
    have g : ¬Sep k ⟨u,D,dp⟩ y := by
      intro e
      exact noLt e (sm (r:=y.v*D-u*y.d) (by omega))
    exact ⟨⟨f,f⟩,⟨g,g⟩⟩

theorem derivative : GaugeAtlasFTC.AtlasDerivative P G lo hi := by
  intro j hj
  have endTag : radius hi 0 :=
    AdjacentSplice.includes (.inl ⟨⟨0,rfl⟩,rfl⟩)
  refine ⟨radius,atlas,⟨0,endTag⟩,fun x _ _ h e => AdjacentSplice.stable ⟨x,lo,h,e,rfl⟩,
    fun _ _ h => ⟨lo,h⟩,?_⟩
  intro D S d s l r t v _ _ lr _ m ok _ g
  have z : v*1=0*S := BoundedGrid.unique g ok
  rw [timesComm,Int.one_mul,zeroTimes] at z
  subst v
  have f := mulPos ((gap l r).mp lr) s
  constructor
  · apply ((zero ⟨l,D,d⟩ ⟨r,D,d⟩ _).1).mpr
    dsimp [RelationalTail.lt,EndpointTest.low,lo]
    rw [Int.mul_zero,Int.mul_zero,Int.mul_one,zeroTimes]
    omega
  · apply ((zero ⟨l,D,d⟩ ⟨r,D,d⟩ _).2).mpr
    dsimp [RelationalTail.lt,EndpointTest.high,lo]
    rw [Int.mul_zero,Int.mul_zero,Int.mul_one,zeroTimes]
    omega

theorem obstruction :
    CutShape.IsCut (gauge P G lo hi) ∧ ¬Cauchy (window G lo hi) ∧
    Upper (increment P lo hi) hi ∧ ¬Upper (window G lo hi) hi := by
  have c := GaugeAtlasFTC.reverse (a:=lo) (b:=hi) (by unfold WindowSlope.le;decide) derivative
    (fun t _ _ => supplied t) (cauchy lo) (cauchy hi)
  exact ⟨c.2.1,BoundedGrid.not_cauchy,((zero lo hi hi).2).mpr (by unfold RelationalTail.lt;decide),
    fun h => BoundedGrid.not_located (.inr h)⟩

#print axioms supplied
#print axioms cauchy
#print axioms zero
#print axioms atlas
#print axioms derivative
#print axioms obstruction
end GaugeMiss
