import BiModularChartInverse
set_option autoImplicit false
namespace ZeroSquareBiModulus
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (atom)
open SquareTaggedTransport (sq)
open Spike.Stack (transV)
variable {x y : Value}

private theorem coord_lo (h : le (atom 0) x) : 0≤x.v := by
  change 0*x.d≤x.v*1 at h
  rwa [zeroTimes,timesComm x.v 1,Int.one_mul] at h

private theorem coord_hi (h : le x (atom 1)) : x.v≤x.d := by
  change x.v*1≤1*x.d at h
  rwa [timesComm x.v 1,Int.one_mul,Int.one_mul] at h

private theorem nonneg_scale {p x y : Int} (h : 0≤p) (q : x≤y) : p*x≤p*y := by
  by_cases t : 0<p
  · exact scale t q
  rw [anti (order t) h,zeroTimes,zeroTimes]
  exact refl _

private theorem nonneg_prod {x y : Int} (a : 0≤x) (b : 0<y) : 0≤x*y := by
  have e := rightScale b a
  rwa [zeroTimes] at e

private theorem factor (a b : Int) : (a-b)*(b+a)=a*a-b*b := by
  rw [subTimes,distribute,distribute,comm (b*b),timesComm b a,
    Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
  rfl

theorem increasing (h : le (atom 0) x) (p : lt x y) : lt (sq x) (sq y) := by
  let P := x.v*y.d
  let Q := y.v*x.d
  have A : 0≤P := nonneg_prod (coord_lo h) y.pos
  have B : 0<Q := weakStrict A p
  have a := nonneg_scale A (weak p)
  have b := ltScale B p
  rw [timesComm Q P] at b
  change (x.v*x.v)*(y.d*y.d)<(y.v*y.v)*(x.d*x.d)
  rw [Spike.Stack.mix x.v x.v y.d y.d,Spike.Stack.mix y.v y.v x.d x.d]
  change P*P<Q*Q
  exact weakStrict a b

theorem weakly (h : le (atom 0) x) (p : le x y) : le (sq x) (sq y) := by
  by_cases q : x.v*y.d<y.v*x.d
  · exact weak (increasing h q)
  have f : AdjacentSplice.Same x y := anti p (order q)
  exact Spike.Stack.asle (CubicTiltFTC.prod f f)

theorem upper_two {j : Int} (hj : 0<j) (xy : lt x y) (xb : le x (atom 1)) (yb : le y (atom 1)) :
    Sep j (sq x) (sq y) → Sep (2*j) x y := by
  let D := x.d*y.d
  let N := y.v*x.d-x.v*y.d
  let S := x.v*y.d+y.v*x.d
  intro h
  have H : D*D≤j*(N*S) := by
    change (x.d*x.d)*(y.d*y.d) ≤ j*((y.v*y.v)*(x.d*x.d)-(x.v*x.v)*(y.d*y.d)) at h
    rw [Spike.Stack.mix x.d x.d y.d y.d,Spike.Stack.mix y.v y.v x.d x.d,
      Spike.Stack.mix x.v x.v y.d y.d,←factor] at h
    exact h
  have C : S≤2*D := by
    have a := rightScale y.pos (coord_hi xb)
    have b := rightScale x.pos (coord_hi yb)
    rw [timesComm y.d x.d] at b
    have e := orderJoin a b
    change S ≤ (1+1:Int)*D
    rw [distributeLeft,Int.one_mul]
    exact e
  have dn : 0<N := (gap _ _).mp xy
  have T := tri H (scale hj (scale dn C))
  change D≤(2*j)*N
  apply unscale (mulPos x.pos y.pos : 0<D)
  have E : j*(N*(2*D)) = D*((2*j)*N) := by
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  exact E ▸ T

theorem inverse_quadratic {j : Int} (hj : 0<j) (h : le (atom 0) x)
    (p : Sep j x y) : Sep (j*j) (sq x) (sq y) := by
  let D := x.d*y.d
  let P := x.v*y.d
  let Q := y.v*x.d
  let N := Q-P
  let S := P+Q
  have d : 0<D := mulPos x.pos y.pos
  have n : 0<N := (gap _ _).mp (RelationalTail.pos hj p)
  have k : 0≤P := nonneg_prod (coord_lo h) y.pos
  have l : N≤S := by
    have a := negOrder k
    rw [Int.neg_zero] at a
    have b := orderJoin (refl Q) (tri a k)
    rw [←Int.sub_eq_add_neg,comm Q P] at b
    exact b
  have H : D*D≤(j*N)*(j*N) := tri (scale d p) (rightScale (mulPos hj n) p)
  have H' : D*D≤(j*j)*(N*N) := (Spike.Stack.mix j N j N) ▸ H
  have C := tri H' (scale (mulPos hj hj) (scale n l))
  change (x.d*x.d)*(y.d*y.d) ≤ (j*j)*((y.v*y.v)*(x.d*x.d)-(x.v*x.v)*(y.d*y.d))
  rw [Spike.Stack.mix x.d x.d y.d y.d,Spike.Stack.mix y.v y.v x.d x.d,
    Spike.Stack.mix x.v x.v y.d y.d,←factor]
  exact C

def chart : BiModularChart.Chart sq (atom 0) (atom 1) :=
  ⟨(by change (0:Int)≤1; decide),2,
    ⟨positive 1,fun _ _ ax p _=>weakly ax p,fun _ _ ax p _=>increasing ax p,
      fun _ _ _ hj _ p r=>upper_two hj p (transV (weak p) r) r⟩,
    fun j hj=>⟨j*j,mulPos hj hj,fun _ _ ax _ p=>inverse_quadratic hj ax p⟩⟩

/-- The endpoint example excludes every fixed inverse linear rank factor,
    not just the old factor one. -/
theorem no_linear_inverse (C : Int) (hC : 0<C) :
    ∃ j : Int,0<j ∧ ∃ y,le (atom 0) y ∧ le y (atom 1) ∧
      Sep j (atom 0) y ∧ ¬Sep (C*j) (sq (atom 0)) (sq y) := by
  let j := C+1
  have l : C<j := refl _
  have h : 0<j := tri hC (weak l)
  let y := (⟨1,j,h⟩ : Value)
  refine ⟨j,h,y,?_,?_,?_,?_⟩
  · change 0*j≤1*1
    rw [zeroTimes]; exact weak (positive 0)
  · change 1*1≤1*j
    rw [Int.one_mul,Int.one_mul]; exact h
  · change 1*j≤j*(1*1-0*j)
    rw [Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
    rw [show (1:Int)*1=1 from rfl,timesComm j 1,Int.one_mul]
    exact refl _
  · intro R
    change (1*1)*(j*j)≤(C*j)*((1*1)*(1*1)-(0*0)*(j*j)) at R
    rw [Int.one_mul,Int.one_mul,zeroTimes,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,
      Int.add_zero] at R
    rw [show (1:Int)*1=1 from rfl,timesComm (C*j) 1,Int.one_mul] at R
    have T := ltScale h l
    rw [timesComm j C] at T
    exact noLt R T

#print axioms increasing
#print axioms upper_two
#print axioms inverse_quadratic
#print axioms chart
#print axioms no_linear_inverse
end ZeroSquareBiModulus
