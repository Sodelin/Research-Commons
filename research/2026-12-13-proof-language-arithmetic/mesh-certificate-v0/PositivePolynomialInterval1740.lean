import PolynomialRateSpectrum1735
set_option autoImplicit false
namespace PositivePolynomialInterval
open ModulusZone (Value)
open WindowSlope (le)
open RelationalTail (Sep)
open MovingWindow (atom)
open EndpointMotion (add)
open RealLinear (mul)
open UnitPowerModulus (power ipow_mono ipow_prod ipow_pos)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV symV)
open NonnegativePolynomialChart (Weak weak_eval weak_scale Nonnegative z o)
open PolynomialWidth (Term eval)

def LocalInv (a : Value) (f : Value→Value) (j k : Int) : Prop :=
  ∀ x y, le a x → le y o → Sep j x y → Sep k (f x) (f y)

theorem positive_left {a : Value} (h : 0<a.v) : le z a := by
  change (0:Int)*a.d≤a.v*1
  rw [zeroTimes,timesComm a.v 1,Int.one_mul]
  exact weak h

/-- Uniform lower slope for every positive power on every rational span
    lying above a positive rational endpoint a. Kept in exact integer
    stocks: actual signed increment divided by source width is at least
    (n+1)·(a.v/a.d)^n. -/
theorem raw_floor (n : Nat) {a x y : Value} (ha : 0<a.v) (h : le a x)
    {j : Int} (hj : 0<j) (s : Sep j x y) :
    (a.v^n*Int.ofNat (n+1))*(x.d^(n+1)*y.d^(n+1)) ≤
      (j*a.d^n)*(y.v^(n+1)*x.d^(n+1)-x.v^(n+1)*y.d^(n+1)) := by
  let D := x.d*y.d
  let P := x.v*y.d
  let Q := y.v*x.d
  let N := Q-P
  let K := a.v^n*Int.ofNat (n+1)
  let G := FinitePowerSecant.geom P Q n
  have dPos : 0<D := mulPos x.pos y.pos
  have q : P≤Q := weak (RelationalTail.pos hj s)
  have nPos : 0<N := (gap _ _).mp (RelationalTail.pos hj s)
  have lo := rightScale y.pos h
  change (a.v*x.d)*y.d≤(x.v*a.d)*y.d at lo
  rw [slide,slide,switch x.v a.d] at lo
  have pPos : 0<P := reflectPos a.pos (tri (mulPos ha dPos) lo)
  have E := ipow_mono (weak (mulPos ha dPos)) lo n
  rw [←ipow_prod a.v D n,←ipow_prod a.d P n] at E
  have term := (FinitePowerSecant.raw_endpoints n (weak pPos) q).1
  have R0 := scale (ipow_pos a.pos n) term
  rw [switch (a.d^n) (Int.ofNat (n+1)),timesComm (Int.ofNat (n+1)) (a.d^n*P^n)] at R0
  have R := tri (rightScale (positive n) E) R0
  have C : K*D^n≤a.d^n*G := by
    dsimp only [K,G]
    conv at R => lhs; simp only [slide,timesComm,switch]
    conv => lhs; simp only [slide,timesComm,switch]
    exact R
  have Cap : D^n*(K*D)≤D^n*(K*(j*N)) :=
    scale (ipow_pos dPos n) (scale (mulPos (ipow_pos ha n) (positive n)) s)
  have T := rightScale (mulPos hj nPos) C
  have L : K*D^(n+1) ≤ (j*a.d^n)*(Q^(n+1)-P^(n+1)) := by
    rw [Int.pow_succ,←FinitePowerSecant.factor]
    have A : K*(D^n*D)=D^n*(K*D) := switch _ _ _
    have B : D^n*(K*(j*N))=(K*D^n)*(j*N) := by rw [←slide,timesComm (D^n) K]
    have W : (a.d^n*G)*(j*N)=(j*a.d^n)*(N*G) := by
      conv => lhs; simp only [slide,timesComm,switch]
      conv => rhs; simp only [slide,timesComm,switch]
    exact A.symm ▸ W ▸ tri (B ▸ Cap) T
  rw [ipow_prod x.d y.d,ipow_prod y.v x.d,ipow_prod x.v y.d]
  exact L

theorem power_linear (n : Nat) {a x y : Value} (ha : 0<a.v) (h : le a x)
    {j : Int} (hj : 0<j) (s : Sep j x y) :
    Sep (j*a.d^n) (power (n+1) x) (power (n+1) y) := by
  have k := mulPos (ipow_pos ha n) (positive n)
  have cap := rightScale (mulPos (ipow_pos x.pos (n+1)) (ipow_pos y.pos (n+1))) (show 1≤a.v^n*Int.ofNat (n+1) from k)
  rw [Int.one_mul] at cap
  exact tri cap (raw_floor n ha h hj s)

theorem add_local_left {a : Value} {f g : Value→Value} {j k : Int} (ha : 0<a.v)
    (hj : 0<j) (hk : 0<k) (p : LocalInv a f j k) (w : Weak g) :
    LocalInv a (fun x=>add (f x) (g x)) j k := by
  intro x y x0 y1 e
  exact CutMesh.right hk (Spike.Stack.monotone _ (w.1 x y (transV (positive_left ha) x0) (weak (RelationalTail.pos hj e)) y1))
    ((FamilyFTC.shiftSep _ _ _ _).mpr (p x y x0 y1 e))

theorem add_local_right {a : Value} {f g : Value→Value} {j k : Int} (ha : 0<a.v)
    (hj : 0<j) (hk : 0<k) (w : Weak f) (p : LocalInv a g j k) :
    LocalInv a (fun x=>add (f x) (g x)) j k := by
  intro x y x0 y1 e
  change Sep k (add (f x) (g x)) (add (f y) (g y))
  rw [symV (f x),symV (f y)]
  exact add_local_left ha hj hk p w x y x0 y1 e

theorem linear_term (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (p : Term) (hp : p ∈ l) (pos : 0<p.coeff.v) {a : Value} (ha : 0<a.v) {j : Int} (hj : 0<j) :
    LocalInv a (eval C A l) j ((j*a.d^(p.offset+1))*p.coeff.d) := by
  let k := j*a.d^(p.offset+1)
  have hk : 0<k := mulPos hj (ipow_pos a.pos (p.offset+1))
  have hk' := mulPos hk p.coeff.pos
  induction l with
  | nil => cases hp
  | cons q qs ih =>
    cases hp with
    | head =>
      exact add_local_left ha hj hk'
        (fun x y hx _ e=>NonnegativePolynomialChart.scalar_inverse hk pos (power_linear (p.offset+1) ha hx hj e))
        (weak_eval C A qs hA (fun r m=>H r (.tail p m)))
    | tail _ hq =>
      have w : Weak (power (q.offset+2)) :=
        ⟨(UnitPowerModulus.chart (q.offset+1)).weak_order,fun _ h=>CofinalChart.upper (UnitPowerModulus.chart (q.offset+1)) h⟩
      exact add_local_right ha hj hk' (weak_scale w q.coeff (H q (.head qs)))
        (ih (fun r m=>H r (.tail q m)) hq)

theorem fixed_rate (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (act : NonnegativePolynomialChart.Active A l) {a : Value} (ha : 0<a.v) :
    ∃ D : Int, 0<D ∧ ∀ j,0<j → LocalInv a (eval C A l) j (j*D) := by
  rcases act with h|⟨p,mem,pos⟩
  · exact ⟨A.d,A.pos,fun j hj _ _ x0 y1 s=>
      NonnegativePolynomialChart.active_linear C A l h H hj _ _ (transV (positive_left ha) x0) y1 s⟩
  let D := a.d^(p.offset+1)*p.coeff.d
  refine ⟨D,mulPos (ipow_pos a.pos _) p.coeff.pos,fun j hj=>?_⟩
  dsimp only [D]
  rw [←slide]
  exact linear_term C A l hA H p mem pos ha hj

#print axioms raw_floor
#print axioms power_linear
#print axioms linear_term
#print axioms fixed_rate
end PositivePolynomialInterval

