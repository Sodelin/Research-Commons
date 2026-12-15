import ChartFreeDirectedFTC1825
import HornerPacket
set_option autoImplicit false
namespace SignedHornerControl
open ModulusZone (Value)
open WindowSlope (le area)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open CubicCellBudget (width area_width)
open OptionalTailBudget (AbsAtMost abs_add)
open FiniteIntervalBounds (Bounded)
open GaugeReplay (carryLe carryAdd carryArea)
open WindowPacket (neg_same)
open CubicTiltFTC (prod)

private theorem dist (a b c : Value) :
    Same (mul (add a b) c) (add (mul a c) (mul b c)) := by
  dsimp only [Same,mul,add,AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,timesComm,switch] <;> exact refl _

private theorem eadd (a b c d : Value) :
    Same (add (add a b) (neg (add c d))) (add (add a (neg c)) (add b (neg d))) := by
  rw [Spike.Stack.negative,Spike.Stack.exchange]
  rfl

private theorem assoc_m (a b c : Value) : mul (mul a b) c=mul a (mul b c) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

private theorem comm_m (a b : Value) : mul a b=mul b a := by
  dsimp only [mul]; congr 1 <;> exact timesComm _ _

private theorem atom_add (p q : Int) : Same (atom (p+q)) (add (atom p) (atom q)) := by
  dsimp only [Same,atom,add,AdjacentSplice.plus]
  conv => lhs; simp only [timesComm _ 1,Int.one_mul]
  conv => rhs; simp only [timesComm _ 1,Int.one_mul]
private theorem abs_cast {A B X Y : Value} (c : Same A B) (d : Same X Y)
    (p : AbsAtMost B Y) : AbsAtMost A X :=
  ⟨carryLe d.symm c.symm p.1,carryLe (neg_same d).symm c.symm p.2⟩

private theorem mass (x y p u : Value) :
    Same (area x y (mul p u)) (mul (area x y p) u) := by
  refine same_trans (area_width x y _) ?_
  rw [←assoc_m]
  exact prod (area_width x y p).symm rfl

private theorem width_nonneg {x y : Value} (h : lt x y) : 0≤(width x y).v := by
  dsimp only [width,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [RationalProgram.nt,←Int.sub_eq_add_neg]
  exact weak ((gap _ _).mp h)
private theorem times_nonneg {x y : Int} (hx : 0≤x) (hy : 0≤y) : 0≤x*y := by
  by_cases z : 0<x
  · have p := scale z hy
    rwa [timesComm x 0,zeroTimes] at p
  rw [anti (order z) hx,zeroTimes]
  exact refl _

open Spike.Stack (assoc symV transV both)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)
open CofinalChart (Chart)
open NonnegativePolynomialChart (Nonnegative Active z)
open PolynomialWidth (Term eval sec deriv)
open PositivePolynomialInterval (positive_left)
open PositivePolynomialSecant (floor deriv_positive)
open PolynomialTangentRank (exact_sep lift)
open RelationalTail (Sep)

private theorem expand_diff (p q r s : Value) :
    Same (add (mul (add p (neg r)) q) (mul (add q (neg s)) r))
      (add (mul p q) (neg (mul r s))) := by
  have a := QuadraticTiltFTC.dist p r q
  have b := QuadraticTiltFTC.dist q s r
  rw [comm_m q r,comm_m s r] at b
  refine same_trans (carryAdd a b) ?_
  rw [assoc, symV (neg (mul r q))]
  exact carryAdd rfl (cancel _ _)


open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open HornerPacket (radius radius_pos)
open WindowOscillation (InWindow)

def budget (M : Int) : List Value→Int
| [] => 0
| _::t => radius M t+(radius M t+M*budget M t)

theorem budget_nonnegative {M : Int} (h : 0<M) (cs : List Value) : 0≤budget M cs := by
  induction cs with
  | nil=>exact refl _
  | cons c t ih=>
    have p := weak (radius_pos h t)
    have r := orderJoin p (orderJoin p (times_nonneg (weak h) ih))
    rw [Int.add_zero,Int.add_zero] at r
    exact r

private theorem abs_point {x y t : Value} (xt : le x t) (ty : le t y) :
    AbsAtMost (width x y) (add x (neg t)) ∧ AbsAtMost (width x y) (add y (neg t)) := by
  have flip := @Spike.Stack.Twin.Secant.Strip.Survey.Directed.flip
  have negd (v w : Value) : neg (add v (neg w))=add w (neg v) := by
    rw [Spike.Stack.negative,OrientedCut.involution,symV]
  have U := transV xt ty
  unfold width
  refine ⟨⟨both U (flip xt),?_⟩,⟨both (refl _) (flip xt),?_⟩⟩
  · rw [negd]
    exact both ty (refl _)
  · rw [negd]
    exact both ty (flip U)

private theorem diff_eval {M : Int} (hm : 0<M) (cs : List Value) {x y t : Value}
    (h : lt x y) (bx : Bounded M x) (bt : Bounded M t) (xt : le x t) (ty : le t y) :
    AbsAtMost (mul (width x y) (atom (radius M cs))) (add (eval x cs) (neg (eval t cs))) := by
  have e := FiniteHornerSecant.exact_change t x cs
  have q := same_trans (area_width t x _).symm e
  exact abs_cast rfl q.symm (SquareBoundedSubstitution.abs_mul_int (weak (radius_pos hm cs)) (width_nonneg h)
    (abs_point xt ty).1 (HornerPacket.bound hm bt bx cs))

private theorem abs_add_same_left {w x y : Value} {C R : Int}
    (p : AbsAtMost (mul w (atom C)) x) (q : AbsAtMost (mul w (atom R)) y) :
    AbsAtMost (mul w (atom (C+R))) (add x y) := by
  have E := same_trans (prod (atom_add C R) (show Same w w from rfl)) (dist (atom C) (atom R) w)
  rw [comm_m (atom (C+R)),comm_m (atom C),comm_m (atom R)] at E
  exact abs_cast E rfl (abs_add p q)

theorem local_error {M : Int} (hm : 0<M) (cs : List Value) {x y t : Value}
    (xy : lt x y) (bx : Bounded M x) (by_ : Bounded M y) (bt : Bounded M t)
    (xt : le x t) (ty : le t y) :
    AbsAtMost (mul (width x y) (atom (budget M cs))) (add (secant x y cs) (neg (secant t t cs))) := by
  induction cs with
  | nil =>
    have u : Same (mul (width x y) (atom 0)) (atom 0) := by
      dsimp only [Same,mul,atom]
      rw [timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]
    exact abs_cast u (show Same (add (atom 0) (neg (atom 0))) (atom 0) from rfl) ⟨refl _,refl _⟩
  | cons c cs ih =>
    have A := diff_eval hm cs xy bx bt xt ty
    have B := SquareBoundedSubstitution.abs_mul_int (weak (radius_pos hm cs)) (width_nonneg xy)
      (abs_point xt ty).2 (HornerPacket.bound hm bt bt cs)
    have C := SquareBoundedSubstitution.abs_mul_int (weak hm)
      (times_nonneg (width_nonneg xy) (budget_nonnegative hm cs)) ih by_
    rw [assoc_m] at C
    have D := abs_add_same_left B C
    have E : Same (add (mul (add y (neg t)) (secant t t cs)) (mul (add (secant x y cs) (neg (secant t t cs))) y))
      (add (mul y (secant x y cs)) (neg (mul t (secant t t cs)))) := by
      rw [symV,comm_m y (secant x y cs),comm_m t (secant t t cs)]
      exact expand_diff (secant x y cs) y (secant t t cs) t
    have E' := carryAdd (show Same (add (eval x cs) (neg (eval t cs))) (add (eval x cs) (neg (eval t cs))) from rfl) E
    change AbsAtMost _ (add (add (eval x cs) (mul y (secant x y cs)))
      (neg (add (eval t cs) (mul t (secant t t cs)))))
    have Z := eadd (eval x cs) (mul y (secant x y cs)) (eval t cs) (mul t (secant t t cs))
    change AbsAtMost (mul (width x y) (atom (radius M cs+budget M cs*M))) _ at D
    rw [timesComm (budget M cs) M] at D
    exact abs_cast rfl (same_trans Z E'.symm) (abs_add_same_left A D)

theorem control (a b : Value) (cs : List Value) :
    ∃ M C : Int, SecantProduct.Control (fun x=>eval x cs) (fun x y=>secant x y cs)
      (fun t=>secant t t cs) a b M C := by
  obtain ⟨M,hm,K⟩ := CubicTiltFTC.major a b
  refine ⟨radius M cs,budget M cs,weak (radius_pos hm cs),budget_nonnegative hm cs,
    fun x y _ _ _=>FiniteHornerSecant.exact_change x y cs,fun _ _ _=>rfl,?_,?_,?_⟩
  · intro x y ax yb xy
    exact HornerPacket.bound hm (K x ⟨ax,transV (weak xy) yb⟩) (K y ⟨transV ax (weak xy),yb⟩) cs
  · intro x ax xb
    exact HornerPacket.bound hm (K x ⟨ax,xb⟩) (K x ⟨ax,xb⟩) cs
  · intro x y t ax yb xy xt ty
    exact local_error hm cs xy (K x ⟨ax,transV (weak xy) yb⟩)
      (K y ⟨transV ax (weak xy),yb⟩) (K t ⟨transV ax xt,transV ty yb⟩) xt ty

#print axioms local_error
#print axioms control
end SignedHornerControl

