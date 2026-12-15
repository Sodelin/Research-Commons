import BoundedPolynomialTangent1750
set_option autoImplicit false
namespace BoundedPolynomialChart
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (atom Near)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same delta)
open RealLinear (mul)
open UnitPowerModulus (power ipow_mono ipow_prod ipow_pos)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV both)
open GaugeReplay (carryAdd)
open NonnegativePolynomialChart (Nonnegative Active z)
open PolynomialWidth (Term eval sec deriv)
open FinitePowerSecant (secant derivative)
open PositivePolynomialInterval (positive_left)
open PositivePolynomialSecant (floor deriv_positive)
open CofinalChart (Chart)
open FiniteIntervalBounds (Bounded)

private theorem coord {x : Value} (h : le z x) : 0≤x.v := by
  change (0:Int)*x.d≤x.v*1 at h
  rwa [zeroTimes,timesComm x.v 1,Int.one_mul] at h

private theorem nonneg_mul {u v : Int} (a : 0≤u) (b : 0≤v) : 0≤u*v := by
  by_cases p : 0<u
  · have h := scale p b
    rwa [timesComm u 0,zeroTimes] at h
  rw [anti (order p) a,zeroTimes]
  exact refl _

theorem power_cap (n : Nat) {x y b : Value} (x0 : le z x) (xy : le x y) (yb : le y b) :
    le (secant n x y) (derivative n b) := by
  let M := Int.ofNat (n+1)
  let D := x.d*y.d
  let P := x.v*y.d
  let Q := y.v*x.d
  have lo := rightScale x.pos yb
  change (y.v*b.d)*x.d≤(b.v*y.d)*x.d at lo
  rw [slide,slide,switch y.v b.d,timesComm y.d x.d] at lo
  have E := ipow_mono (nonneg_mul (weak b.pos) (nonneg_mul (coord (transV x0 xy)) (weak x.pos))) lo n
  rw [←ipow_prod b.d Q n,←ipow_prod b.v D n] at E
  have term := (FinitePowerSecant.raw_endpoints n (nonneg_mul (coord x0) (weak y.pos)) xy).2
  have R := scale (ipow_pos b.pos n) term
  rw [switch (b.d^n) M] at R
  have T := tri R (scale (positive n) E)
  change FinitePowerSecant.geom P Q n*(1*b.d^n)≤(M*b.v^n)*D^n
  rw [Int.one_mul,timesComm (FinitePowerSecant.geom P Q n),slide]
  exact T

private theorem scaling {c x y : Value} (p : 0≤c.v) (h : le x y) :
    le (mul x c) (mul y c) := by
  by_cases q : 0<c.v
  · have T := scale (mulPos q c.pos) h
    dsimp only [le,mul] at T ⊢
    simp only [slide,timesComm,switch] at T ⊢
    exact T
  have e := anti (order q) p
  dsimp only [le,mul] at *
  rw [e,timesComm _ 0,zeroTimes,zeroTimes,timesComm _ 0,zeroTimes,zeroTimes]
  exact refl _

theorem cap (A : Value) (l : List Term) (H : Nonnegative l) {x y b : Value} (x0 : le z x)
    (xy : le x y) (yb : le y b) : le (sec A l x y) (deriv A l b) := by
  induction l with
  | nil => exact refl _
  | cons p ps ih =>
    exact both (scaling (H p (.head ps)) (power_cap (p.offset+1) x0 xy yb))
      (ih (fun r m=>H r (.tail p m)))

theorem aliases (C A : Value) (l : List Term) {x y : Value} (h : Same x y) :
    Same (eval C A l x) (eval C A l y) := by
  induction l with
  | nil => exact carryAdd (CubicTiltFTC.prod h rfl) rfl
  | cons p ps ih => exact carryAdd (CubicTiltFTC.prod (PowerTagError.power_alias (p.offset+2) h) rfl) ih

theorem factor_forward (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (act : Active A l) {a b : Value} (ha : 0<a.v) {x y : Value} (ax : le a x) (xy : lt x y) (yb : le y b)
    {j : Int} (hj : 0<j) (e : Sep j (eval C A l x) (eval C A l y)) :
    Sep (j*FiniteScalarModulus.major (deriv A l b)) x y := by
  let M := FiniteScalarModulus.major (deriv A l b)
  have B := FiniteScalarModulus.major_bounds (deriv A l b)
  have P := floor A l H ha ax (weak xy)
  have Q := cap A l H (transV (positive_left ha) ax) (weak xy) yb
  have N := positive_left (deriv_positive A l hA H act ha)
  have negbound : le (atom (-M)) z := by
    change (-M)*1≤0*1
    rw [timesComm _ 1,Int.one_mul,zeroTimes]
    have u := negOrder (weak B.1)
    rwa [Int.neg_zero] at u
  have S : Bounded M (sec A l x y) := ⟨transV negbound (transV N P),transV Q B.2.2⟩
  apply order
  intro bad
  have n : Near (j*M) x y := ⟨fun p=>noLt p bad,fun p=>noLt (weak xy) (RelationalTail.pos (mulPos hj B.1) p)⟩
  exact (RateContinuity.pull hj ((PolynomialWidth.computed C A l).exact_increment x y) S n).1 e

def chart_with_factor (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (act : Active A l) {a b : Value} (ha : 0<a.v) (ab : lt a b)
    {D : Int} (hD : 0<D) (q : (deriv A l a).d≤D*(deriv A l a).v) :
    Chart (eval C A l) a b := by
  have inverse := (BoundedPolynomialTangent.iff_fixed C A l H ha ab hD).mpr q
  have strict : ∀ x y,le a x → lt x y → le y b → lt (eval C A l x) (eval C A l y) := by
    intro x y ax xy yb
    let j := x.d*y.d
    have hj := mulPos x.pos y.pos
    exact RelationalTail.pos (mulPos hj hD) (inverse j hj x y ax yb (AffineTiltFTC.strict_sep xy))
  refine ⟨weak ab,?_,strict,?_,fun j h=>⟨j*D,mulPos h hD,inverse j h⟩⟩
  · intro x y ax xy yb
    by_cases p : x.v*y.d<y.v*x.d
    · exact weak (strict x y ax p yb)
    exact Spike.Stack.asle (aliases C A l (anti xy (order p)))
  · intro j hj
    exact ⟨j*FiniteScalarModulus.major (deriv A l b),
      mulPos hj (FiniteScalarModulus.major_bounds (deriv A l b)).1,
      fun x y ax xy yb p=>factor_forward C A l hA H act ha ax xy yb hj p⟩

/-- Explicit forward multiplier from the actual upper tangent bracket,
    and least fixed positive inverse multiplier from the lower tangent. -/
def optimal_chart (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (act : Active A l) {a b : Value} (ha : 0<a.v) (ab : lt a b) : Chart (eval C A l) a b := by
  let s := deriv A l a
  let D := PolynomialTangentRank.ceiling s.d s.v
  have s0 := deriv_positive A l hA H act ha
  have T : s.d≤D*s.v := (PolynomialTangentRank.ceiling_iff s0).mp (refl _)
  have d0 : 0<D := by
    have d := tri s.pos T
    rw [timesComm D s.v] at d
    exact reflectPos s0 d
  exact chart_with_factor C A l hA H act ha ab d0 T

#print axioms optimal_chart
#print axioms power_cap
#print axioms cap
#print axioms factor_forward
#print axioms chart_with_factor
end BoundedPolynomialChart

