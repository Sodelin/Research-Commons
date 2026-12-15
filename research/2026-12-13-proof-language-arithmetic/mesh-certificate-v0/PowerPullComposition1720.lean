import PowerIntegral
import RepresentedPowerIntegral
import RelationalPullComposition1715
set_option autoImplicit false
namespace PowerPullComposition
open ModulusZone (Value)
open RationalDensity (Graph)
open UnitPowerModulus (power)
open FinitePowerSecant (derivative)
open RealLinear (mul)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open SignedOrderCore PairArithmetic
open ExpandingChartTagSupport (RelPull)
variable {a b : Value} {G : Graph}

private theorem vext {x y : Value} (v : x.v=y.v) (d : x.d=y.d) : x=y := by
  cases x; cases y; dsimp only at v d; cases v; cases d; rfl

private theorem pow_add (x : Int) (n m : Nat) : x^n*x^m=x^(n+m) := by
  induction m with
  | zero => rw [Int.pow_zero,timesComm,Int.one_mul,Nat.add_zero]
  | succ m ih => rw [Int.pow_succ,←slide,ih,Nat.add_succ,Int.pow_succ]

private theorem pow_mul (x : Int) (n m : Nat) : (x^n)^m=x^(n*m) := by
  induction m with
  | zero => rw [Int.pow_zero,Nat.mul_zero,Int.pow_zero]
  | succ m ih => rw [Int.pow_succ,ih,pow_add,Nat.mul_succ]

theorem powers (n m : Nat) (t : Value) : power m (power n t) = power (n*m) t := by
  exact vext (pow_mul t.v n m) (pow_mul t.d n m)

def combine (n m : Nat) := n+(n+1)*m

theorem combine_nonzero (n m : Nat) : (n+1)*(m+1)=combine n m+1 := by
  calc
    _ = (n+1)*m+(n+1) := Nat.mul_succ _ _
    _ = ((n+1)*m+n)+1 := (Nat.add_assoc _ _ _).symm
    _ = _ := congrArg (·+1) (Nat.add_comm _ _)

theorem chain (n m : Nat) (t : Value) :
    mul (derivative n t) (derivative m (power (n+1) t)) = derivative (combine n m) t := by
  apply vext
  · change ((Int.ofNat (n+1))*t.v^n)*((Int.ofNat (m+1))*(t.v^(n+1))^m) =
      (Int.ofNat (combine n m+1))*t.v^(combine n m)
    have grid (p q r s : Int) : (p*q)*(r*s)=(p*r)*(q*s) := by
      rw [slide p,slide p,switch q r s]
    rw [pow_mul,grid,pow_add,←combine_nonzero]
    exact congrArg (· * t.v ^ combine n m) (Int.ofNat_mul (n+1) (m+1)).symm
  · change (1*t.d^n)*(1*(t.d^(n+1))^m) = 1*t.d^(combine n m)
    rw [Int.one_mul,Int.one_mul,Int.one_mul,pow_mul,pow_add]
    rfl

private theorem assoc (x y z : Value) : mul x (mul y z) = mul (mul x y) z :=
  vext (slide _ _ _).symm (slide _ _ _).symm

def Weight (n : Nat) (x u v : Value) := Same v (mul (derivative n x) u)
def pull (n : Nat) (G : Graph) : Graph := RelPull (power (n+1)) (Weight n) G

theorem weights (n m : Nat) (t u w : Value) :
    RelationalPullComposition.Weight (power (n+1)) (Weight n) (Weight m) t u w ↔
      Weight (combine n m) t u w := by
  constructor
  · rintro ⟨y,v,e,A,B⟩
    have D := PowerTagError.derivative_alias m e.symm
    have R := CubicTiltFTC.prod D (show Same u u from rfl)
    have C := CubicTiltFTC.prod (show Same (derivative n t) (derivative n t) from rfl) (same_trans A R)
    have out := same_trans B C
    rwa [assoc,chain] at out
  · intro H
    refine ⟨power (n+1) t,mul (derivative m (power (n+1) t)) u,rfl,rfl,?_⟩
    change Same w (mul (derivative n t) (mul (derivative m (power (n+1) t)) u))
    rwa [assoc,chain]

/-- The two-stage graph and its single exact power substitution have the
    same witnesses. The derivative multiplication is checked, not assumed. -/
theorem tags (n m : Nat) (t v : Value) :
    pull n (pull m G) t v ↔ pull (combine n m) G t v := by
  have A := RelationalPullComposition.tag (f:=power (n+1)) (g:=power (m+1))
    (W:=Weight n) (V:=Weight m) (G:=G) (fun _ _=>PowerTagError.power_alias (m+1)) t v
  refine A.trans ⟨?_,?_⟩
  · rintro ⟨z,u,h,e,w⟩
    change Same (power (m+1) (power (n+1) t)) z at e
    rw [powers,combine_nonzero] at e
    exact ⟨z,u,h,e,(weights n m t u v).mp w⟩
  · rintro ⟨z,u,h,e,w⟩
    rw [←combine_nonzero,←powers] at e
    exact ⟨z,u,h,e,(weights n m t u v).mpr w⟩

theorem meshes (n m : Nat) {k : Int} {u : Value} :
    OrdinaryTag.Sum (pull n (pull m G)) k a b u ↔ OrdinaryTag.Sum (pull (combine n m) G) k a b u :=
  ⟨RelationalPullComposition.sum_map (fun t v=>(tags n m t v).mp),
    RelationalPullComposition.sum_map (fun t v=>(tags n m t v).mpr)⟩

theorem integrates (n m : Nat) :
    OrdinaryFreeSeam.Integrates (pull n (pull m G)) a b ↔
      OrdinaryFreeSeam.Integrates (pull (combine n m) G) a b :=
  RelationalPullComposition.integrability (tags n m)

theorem checked_power_pull (n : Nat) (t v : Value) :
    pull (n+1) G t v ↔ PowerIntegral.pull n G t v :=
  Iff.rfl

theorem ordinary (n m : Nat) (s : OrdinaryFreeSeam.Integrates (pull n (pull m G)) a b) :
    NamedGraph.Agree (OrdinaryTag.ordinary (pull n (pull m G)) a b)
      (OrdinaryTag.ordinary (pull (combine n m) G) a b) :=
  RelationalPullComposition.ordinary_eq (tags n m) s

theorem intrinsic (n m : Nat) (s : OrdinaryFreeSeam.Integrates (pull n (pull m G)) a b)
    {X Y : CutHost.Point} (x : ClosureTag.Inside a b X) (y : ClosureTag.Inside a b Y) :
    NamedGraph.Agree (IntrinsicDirectedAnchor.intrinsic (pull n (pull m G)) x y)
      (IntrinsicDirectedAnchor.intrinsic (pull (combine n m) G) x y) :=
  RelationalPullComposition.intrinsic_eq (tags n m) s x y

def nonlinear_compose (n m : Nat) := n+(n+2)*(m+1)

theorem nonlinear_index (n m : Nat) : combine (n+1) (m+1) = nonlinear_compose n m+1 := by
  unfold combine nonlinear_compose
  rw [Nat.add_comm (n+1),←Nat.add_assoc,Nat.add_comm ((n+2)*(m+1)) n]

/-- The actual nonlinear local substitution graphs compile through the
    same chain rule, without a separate assumption on the derivative. -/
theorem nonlinear_tags (n m : Nat) (t v : Value) :
    PowerIntegral.pull n (PowerIntegral.pull m G) t v ↔
      PowerIntegral.pull (nonlinear_compose n m) G t v := by
  have H := tags (G:=G) (n+1) (m+1) t v
  rw [nonlinear_index] at H
  exact H

theorem nonlinear_readout (n m : Nat)
    (H : OrdinaryFreeSeam.Integrates (PowerIntegral.pull n (PowerIntegral.pull m G)) a b)
    {X Y : CutHost.Point} (x : ClosureTag.Inside a b X) (y : ClosureTag.Inside a b Y) :
    NamedGraph.Agree (IntrinsicDirectedAnchor.intrinsic (PowerIntegral.pull n (PowerIntegral.pull m G)) x y)
      (IntrinsicDirectedAnchor.intrinsic (PowerIntegral.pull (nonlinear_compose n m) G) x y) :=
  RelationalPullComposition.intrinsic_eq (nonlinear_tags n m) H x y

/-- Chained power substitution can be checked directly on the product
    chart. No supplied integral, sampler, or support roster for the
    intermediate coordinate is required. -/
theorem nonlinear_local (n m : Nat) (p : PowerIntegral.Enclosed a b)
    (g : OrdinaryFreeSeam.Integrates G (atom 0) (atom 1))
    (d : PowerIntegral.PreimageDense (nonlinear_compose n m) G a b)
    {X Y : CutHost.Point} (x : RepresentedUnitPower.InUnit X) (y : RepresentedUnitPower.InUnit Y)
    (L : ClosureTag.Inside (power (nonlinear_compose n m+2) a) (power (nonlinear_compose n m+2) b) X)
    (R : ClosureTag.Inside (power (nonlinear_compose n m+2) a) (power (nonlinear_compose n m+2) b) Y) :
    NamedGraph.Agree
      (IntrinsicDirectedAnchor.intrinsic (PowerIntegral.pull n (PowerIntegral.pull m G))
        ((RepresentedPowerIntegral.local_enclosure (nonlinear_compose n m) p x).mpr L)
        ((RepresentedPowerIntegral.local_enclosure (nonlinear_compose n m) p y).mpr R))
      (IntrinsicDirectedAnchor.intrinsic G x y) := by
  let k := nonlinear_compose n m
  let l := (RepresentedPowerIntegral.local_enclosure k p x).mpr L
  let r := (RepresentedPowerIntegral.local_enclosure k p y).mpr R
  have I := (PowerIntegral.recover k p g d).1
  have N := (RelationalPullComposition.integrability (nonlinear_tags n m)).mpr I
  have s := nonlinear_readout n m N l r
  have t := RepresentedPowerIntegral.local_order_free k p g d x y L R
  have J := IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left a)
    (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left a) (atom 0)) I l r
  exact NamedGraph.trans J.1 s t

#print axioms nonlinear_local
#print axioms nonlinear_index
#print axioms nonlinear_tags
#print axioms nonlinear_readout
#print axioms checked_power_pull
#print axioms ordinary
#print axioms intrinsic
#print axioms powers
#print axioms combine_nonzero
#print axioms chain
#print axioms weights
#print axioms tags
#print axioms meshes
#print axioms integrates
end PowerPullComposition
