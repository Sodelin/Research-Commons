import FinitePowerSecant
import WindowPacket
set_option autoImplicit false
namespace BoundedPowerTagError
open ModulusZone (Value)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open FinitePowerSecant (geom secant derivative)
open UnitPowerModulus (power ipow_pos ipow_prod)
open OptionalTailBudget (AbsAtMost)
open CubicCellBudget (width)
variable {x y t u v X Y T : Value}

def stock (p D : Int) (h : 0<D) : Value := ⟨p,D,h⟩

theorem power_alias (n : Nat) (h : Same x X) : Same (power n x) (power n X) := by
  change x.v^n*X.d^n=X.v^n*x.d^n
  rw [ipow_prod,ipow_prod,show x.v*X.d=X.v*x.d from h]

theorem derivative_alias (n : Nat) (h : Same x X) : Same (derivative n x) (derivative n X) :=
  CubicTiltFTC.prod rfl (power_alias n h)

private theorem area_inj (h : lt x y) (l : Same (area x y u) (area x y v)) : Same u v :=
  anti (order (fun e=>noLt (Spike.Stack.asle l) (AffineTiltFTC.strict_area h e)))
    (order (fun e=>noLt (Spike.Stack.asle l.symm) (AffineTiltFTC.strict_area h e)))

theorem secant_alias (n : Nat) (h : lt x y) (p : Same x X) (q : Same y Y) :
    Same (secant n x y) (secant n X Y) := by
  apply area_inj h
  have e := GaugeReplay.carryAdd (power_alias (n+1) q)
    (WindowPacket.neg_same (power_alias (n+1) p))
  exact same_trans (FinitePowerSecant.exact_increment n x y)
    (same_trans e (same_trans (FinitePowerSecant.exact_increment n X Y).symm
      (GaugeReplay.carryArea p.symm q.symm rfl)))

private theorem width_same (p : Same x X) (q : Same y Y) : Same (width x y) (width X Y) :=
  GaugeReplay.carryAdd q (WindowPacket.neg_same p)

private theorem slope_stock (n : Nat) (p q D : Int) (h : 0<D) :
    Same (secant n (stock p D h) (stock q D h)) (stock (geom p q n) (D^n) (ipow_pos h n)) := by
  dsimp only [Same,secant,stock]
  rw [FinitePowerSecant.homogeneous,←ipow_prod,slide]

private theorem derivative_stock (n : Nat) (p D : Int) (h : 0<D) :
    Same (derivative n (stock p D h))
      (stock (Int.ofNat (n+1)*p^n) (D^n) (ipow_pos h n)) := by
  dsimp only [Same,derivative,power,stock,mul,atom]
  rw [Int.one_mul]

private theorem sub_stock (p q D : Int) (h : 0<D) :
    Same (add (stock p D h) (neg (stock q D h))) (stock (p-q) D h) := by
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg,stock]
  rw [RationalProgram.nt,←Int.sub_eq_add_neg,←subTimes,slide]

private theorem width_stock (p q D C : Int) (h : 0<D) :
    Same (mul (width (stock p D h) (stock q D h)) (atom C)) (stock (C*(q-p)) D h) := by
  have s := CubicTiltFTC.prod (sub_stock q p D h) (show Same (atom C) (atom C) from rfl)
  dsimp only [width]
  refine same_trans s ?_
  dsimp only [Same,mul,atom,stock]
  rw [timesComm _ 1,Int.one_mul,timesComm (q-p) C]

private theorem abs_alias (hk : Same u v) (hd : Same x y) (E : AbsAtMost v y) :
    AbsAtMost u x :=
  ⟨GaugeReplay.carryLe hd.symm hk.symm E.1,
    GaugeReplay.carryLe (WindowPacket.neg_same hd).symm hk.symm E.2⟩

/-- For exponent n+2, actual secant and diagonal reading differ by
    at most (n+2)(n+1)M^n times width on a window with y≤M. -/
theorem common (n : Nat) (M : Int) {p q r D : Int} (h : 0<D)
    (p0 : 0≤p) (pr : p≤r) (rq : r≤q) (qD : q≤M*D) :
    AbsAtMost (mul (width (stock p D h) (stock q D h)) (atom (Int.ofNat (n+2)*Int.ofNat (n+1)*M^n)))
      (add (secant (n+1) (stock p D h) (stock q D h)) (neg (derivative (n+1) (stock r D h)))) := by
  let B := Int.ofNat (n+2)*Int.ofNat (n+1)*M^n
  let K := B*(q-p)
  let E := geom p q (n+1)-Int.ofNat (n+2)*r^(n+1)
  have Q := FinitePowerSecant.raw_error n p0 pr rq qD
  rw [←ipow_prod M D n] at Q
  have cap : AbsAtMost (stock K D h) (stock E (D^(n+1)) (ipow_pos h (n+1))) := by
    obtain ⟨a,b⟩ := Q
    have s := rightScale h b
    have t := rightScale h (by
      have k := negOrder a
      rw [Int.neg_neg] at k
      exact k)
    constructor
    · change E*D≤K*D^(n+1)
      rw [Int.pow_succ]
      dsimp only [K,B]
      conv => rhs; simp only [slide,timesComm,switch]
      conv at s => rhs; simp only [slide,timesComm,switch]
      exact s
    · change (-E)*D≤K*D^(n+1)
      rw [Int.pow_succ]
      dsimp only [K,B]
      conv => rhs; simp only [slide,timesComm,switch]
      conv at t => rhs; simp only [slide,timesComm,switch]
      exact t
  exact abs_alias (width_stock p q D B h)
    (same_trans (GaugeReplay.carryAdd (slope_stock (n+1) p q D h)
      (WindowPacket.neg_same (derivative_stock (n+1) r D h)))
     (sub_stock _ _ _ (ipow_pos h _))) cap

theorem actual (n : Nat) (M : Int) (a : le (atom 0) x) (b : le y (atom M))
    (xy : lt x y) (xt : le x t) (ty : le t y) :
    AbsAtMost (mul (width x y) (atom (Int.ofNat (n+2)*Int.ofNat (n+1)*M^n)))
      (add (secant (n+1) x y) (neg (derivative (n+1) t))) := by
  let D := x.d*y.d*t.d
  have h : 0<D := mulPos (mulPos x.pos y.pos) t.pos
  let P := x.v*y.d*t.d
  let Q := y.v*x.d*t.d
  let R := t.v*x.d*y.d
  let X := stock P D h
  let Y := stock Q D h
  let T := stock R D h
  have xX : Same x X := by
    change x.v*(x.d*y.d*t.d)=(x.v*y.d*t.d)*x.d
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  have yY : Same y Y := by
    change y.v*(x.d*y.d*t.d)=(y.v*x.d*t.d)*y.d
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  have tT : Same t T := by
    change t.v*(x.d*y.d*t.d)=(t.v*x.d*y.d)*t.d
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  have a' := GaugeReplay.carryLe rfl xX a
  have b' := GaugeReplay.carryLe yY rfl b
  have L := GaugeReplay.carryLe xX tT xt
  have R' := GaugeReplay.carryLe tT yY ty
  change (0:Int)*D≤P*1 at a'
  change Q*1≤M*D at b'
  rw [zeroTimes,timesComm P 1,Int.one_mul] at a'
  rw [timesComm Q 1,Int.one_mul] at b'
  change P*D≤R*D at L
  change R*D≤Q*D at R'
  rw [timesComm P D,timesComm R D] at L
  rw [timesComm R D,timesComm Q D] at R'
  exact abs_alias (CubicTiltFTC.prod (width_same xX yY) rfl)
    (GaugeReplay.carryAdd (secant_alias (n+1) xy xX yY) (WindowPacket.neg_same (derivative_alias (n+1) tT)))
    (common n M h a' (unscale h L) (unscale h R') b')

#print axioms secant_alias
#print axioms common
#print axioms actual
end BoundedPowerTagError

