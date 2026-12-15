import PositivePolynomialInterval1740
set_option autoImplicit false
namespace PositivePolynomialSecant
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (atom)
open EndpointMotion (add)
open RealLinear (mul)
open UnitPowerModulus (power ipow_mono ipow_prod ipow_pos)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV symV both)
open NonnegativePolynomialChart (Nonnegative Active z o)
open PolynomialWidth (Term eval sec deriv)
open FinitePowerSecant (secant derivative)
open CofinalChart (Chart)
open PositivePolynomialInterval (positive_left fixed_rate)

/-- Exact actual secant lower bound; endpoints and the reference have
    independent positive rational stocks, including the diagonal case. -/
theorem power_secant_floor (n : Nat) {a x y : Value} (ha : 0<a.v)
    (h : le a x) (q : le x y) : le (derivative n a) (secant n x y) := by
  let M := Int.ofNat (n+1)
  let D := x.d*y.d
  let P := x.v*y.d
  let Q := y.v*x.d
  have dPos : 0<D := mulPos x.pos y.pos
  have lo := rightScale y.pos h
  change (a.v*x.d)*y.d≤(x.v*a.d)*y.d at lo
  rw [slide,slide,switch x.v a.d] at lo
  have pPos : 0<P := reflectPos a.pos (tri (mulPos ha dPos) lo)
  have E := ipow_mono (weak (mulPos ha dPos)) lo n
  rw [←ipow_prod a.v D n,←ipow_prod a.d P n] at E
  have term := (FinitePowerSecant.raw_endpoints n (weak pPos) q).1
  have R := scale (ipow_pos a.pos n) term
  rw [switch (a.d^n) M,timesComm M (a.d^n*P^n)] at R
  have T := tri (rightScale (positive n) E) R
  change (M*a.v^n)*D^n≤FinitePowerSecant.geom P Q n*(1*a.d^n)
  rw [Int.one_mul,timesComm (FinitePowerSecant.geom P Q n)]
  conv at T => lhs; simp only [slide,timesComm,switch]
  conv => lhs; simp only [slide,timesComm,switch]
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

theorem floor (A : Value) (l : List Term) (h : Nonnegative l) {a x y : Value} (ha : 0<a.v)
    (ax : le a x) (xy : le x y) : le (deriv A l a) (sec A l x y) := by
  induction l with
  | nil => exact refl _
  | cons p ps ih =>
    exact both (scaling (h p (.head ps)) (power_secant_floor (p.offset+1) ha ax xy))
      (ih (fun r m=>h r (.tail p m)))

private theorem nonneg_mul {a b : Int} (p : 0≤a) (q : 0≤b) : 0≤a*b := by
  by_cases t : 0<a
  · have r := scale t q
    rwa [timesComm a 0,zeroTimes] at r
  rw [anti (order t) p,zeroTimes]
  exact refl _

private theorem nz_merge {x y : Value} (a : 0≤x.v) (b : 0≤y.v) : 0≤(add x y).v := by
  have u := orderJoin (nonneg_mul a (weak y.pos)) (nonneg_mul (weak x.pos) b)
  rw [Int.add_zero,timesComm x.d y.v] at u
  exact u

private theorem pos_left {x y : Value} (p : 0<x.v) (q : 0≤y.v) : 0<(add x y).v := by
  have a := mulPos p y.pos
  have b := orderJoin (refl (x.v*y.d)) (nonneg_mul (weak x.pos) q)
  rw [Int.add_zero,timesComm x.d y.v] at b
  exact tri a b

theorem deriv_nonnegative (A : Value) (l : List Term) (hA : 0≤A.v) (h : Nonnegative l)
    {a : Value} (ha : 0<a.v) : 0≤(deriv A l a).v := by
  induction l with
  | nil => exact hA
  | cons p ps ih =>
    have d : 0<(derivative (p.offset+1) a).v :=
      mulPos (positive (p.offset+1)) (ipow_pos ha (p.offset+1))
    exact nz_merge (nonneg_mul (weak d) (h p (.head ps))) (ih (fun q m=>h q (.tail p m)))

theorem deriv_positive (A : Value) (l : List Term) (hA : 0≤A.v) (h : Nonnegative l) (P : Active A l)
    {a : Value} (ha : 0<a.v) : 0<(deriv A l a).v := by
  induction l with
  | nil =>
    rcases P with hp|⟨_,m,_⟩
    · exact hp
    · cases m
  | cons p ps ih =>
    let c := mul (derivative (p.offset+1) a) p.coeff
    have d : 0<(derivative (p.offset+1) a).v :=
      mulPos (positive (p.offset+1)) (ipow_pos ha (p.offset+1))
    have R := fun q m=>h q (.tail p m)
    have t : 0≤c.v := nonneg_mul (weak d) (h p (.head ps))
    have l : Active A ps → 0<(add c (deriv A ps a)).v := by
      intro g
      rw [symV]
      exact pos_left (ih R g) t
    rcases P with hp|⟨q,m,r⟩
    · exact l (.inl hp)
    cases m with
    | head => exact pos_left (mulPos d r) (deriv_nonnegative A ps hA R ha)
    | tail _ m => exact l (.inr ⟨q,m,r⟩)

def linearChart (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l) (act : Active A l)
    {a b : Value} (ha : 0<a.v) (ab : le a b) (b1 : le b o) :
    Chart (eval C A l) a b :=
  let c := NestedCofinalChartIntegral.restrict (NonnegativePolynomialChart.chart C A l hA H act)
      (positive_left ha) ab b1
  ⟨c.ordered,c.weak_order,c.strict_order,c.forward_modulus,fun j hj=>by
    obtain ⟨D,hD,K⟩ := fixed_rate C A l hA H act ha
    exact ⟨j*D,mulPos hj hD,fun x y a' b' s=>K j hj x y a' (transV b' b1) s⟩⟩

#print axioms power_secant_floor
#print axioms floor
#print axioms deriv_positive
#print axioms linearChart
end PositivePolynomialSecant

