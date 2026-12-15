import PolynomialSharpChart1755
set_option autoImplicit false
namespace SecantProduct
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

open Spike.Stack (assoc symV transV)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)
open CofinalChart (Chart)
open NonnegativePolynomialChart (Nonnegative Active z)
open PolynomialWidth (Term eval sec deriv)
open PositivePolynomialInterval (positive_left)
open PositivePolynomialSecant (floor deriv_positive)
open PolynomialTangentRank (exact_sep lift)
open RelationalTail (Sep)

structure Control (f : Value→Value) (S : Value→Value→Value) (d : Value→Value)
    (a b : Value) (M C : Int) : Prop where
  mag : 0≤M
  rate : 0≤C
  exact : ∀ x y, le a x → le y b → lt x y → Same (area x y (S x y)) (width (f x) (f y))
  diagonal : ∀ x, le a x → le x b → Same (S x x) (d x)
  slope : ∀ x y, le a x → le y b → lt x y → Bounded M (S x y)
  deriv : ∀ x, le a x → le x b → Bounded M (d x)
  error : ∀ x y t, le a x → le y b → lt x y → le x t → le t y →
    AbsAtMost (mul (width x y) (atom C)) (add (S x y) (neg (d t)))

private theorem left_order {c x y : Value} (p : 0≤c.v) (h : le x y) :
    le (mul x c) (mul y c) := by
  have e := times_nonneg (p) (weak c.pos)
  have T := (by
    by_cases q : 0<c.v*c.d
    · exact scale q h
    · have q' := anti (order q) e
      rw [q',zeroTimes,zeroTimes]
      exact refl _ : (c.v*c.d)*(x.v*y.d)≤(c.v*c.d)*(y.v*x.d))
  dsimp only [le,mul]
  simp only [slide,timesComm,switch] at T ⊢
  exact T

private theorem expand_diff (p q r s : Value) :
    Same (add (mul (add p (neg r)) q) (mul (add q (neg s)) r))
      (add (mul p q) (neg (mul r s))) := by
  have a := QuadraticTiltFTC.dist p r q
  have b := QuadraticTiltFTC.dist q s r
  rw [comm_m q r,comm_m s r] at b
  refine same_trans (carryAdd a b) ?_
  rw [assoc, symV (neg (mul r q))]
  exact carryAdd rfl (cancel _ _)

theorem width_bound {f : Value→Value} {x y s : Value} {M : Int}
    (h : lt x y) (p : Same (area x y s) (width (f x) (f y))) (q : Bounded M s) :
    le (width (f x) (f y)) (mul (width x y) (atom M)) :=
  carryLe p (area_width _ _ _) (Spike.Stack.Twin.Secant.Strip.increase h q.2)

theorem compose {f g : Value→Value} {S T : Value→Value→Value} {d e : Value→Value}
    {a b : Value} {M N C B : Int} (F : Chart f a b)
    (p : Control f S d a b M C) (q : Control g T e (f a) (f b) N B) :
    Control (fun x=>g (f x)) (fun x y=>mul (S x y) (T (f x) (f y)))
      (fun x=>mul (d x) (e (f x))) a b (M*N) (C*N+(M*B)*M) := by
  refine ⟨times_nonneg p.mag q.mag,orderJoin (times_nonneg p.rate q.mag) (times_nonneg (times_nonneg p.mag q.rate) p.mag),?_,?_,?_,?_,?_⟩
  · intro x y ax yb xy
    have l := F.weak_order a x (refl _) ax (transV (weak xy) yb)
    have r := F.weak_order y b (transV ax (weak xy)) yb (refl _)
    have H := F.strict_order x y ax xy yb
    exact same_trans (mass _ _ _ _) (same_trans (prod (p.exact x y ax yb xy) rfl)
      (same_trans (area_width _ _ _).symm (q.exact _ _ l r H)))
  · intro x ax xb
    exact prod (p.diagonal x ax xb)
      (q.diagonal _ (F.weak_order a x (refl _) ax xb) (F.weak_order x b ax xb (refl _)))
  · intro x y ax yb xy
    exact FiniteIntervalBounds.bounded_mul p.mag q.mag (p.slope x y ax yb xy)
      (q.slope _ _ (F.weak_order a x (refl _) ax (transV (weak xy) yb))
        (F.weak_order y b (transV ax (weak xy)) yb (refl _)) (F.strict_order x y ax xy yb))
  · intro x ax xb
    exact FiniteIntervalBounds.bounded_mul p.mag q.mag (p.deriv x ax xb)
      (q.deriv _ (F.weak_order a x (refl _) ax xb) (F.weak_order x b ax xb (refl _)))
  · intro x y t ax yb xy xt ty
    have w0 := width_nonneg xy
    have ax' := F.weak_order a x (refl _) ax (transV (weak xy) yb)
    have yb' := F.weak_order y b (transV ax (weak xy)) yb (refl _)
    have zz := F.strict_order x y ax xy yb
    have xt' := F.weak_order x t ax xt (transV ty yb)
    have ty' := F.weak_order t y (transV ax xt) ty yb
    have u := SquareBoundedSubstitution.abs_mul_int q.mag (times_nonneg w0 p.rate)
      (p.error _ _ _ ax yb xy xt ty) (q.slope _ _ ax' yb' zz)
    have b0 := left_order (c:=atom B) q.rate (width_bound xy (p.exact _ _ ax yb xy) (p.slope _ _ ax yb xy))
    rw [assoc_m] at b0
    have err := q.error _ _ _ ax' yb' zz xt' ty'
    have ey : AbsAtMost (mul (width x y) (atom (M*B))) (add (T (f x) (f y)) (neg (e (f t)))) :=
      ⟨transV err.1 b0,transV err.2 b0⟩
    have v := SquareBoundedSubstitution.abs_mul_int p.mag (times_nonneg w0 (times_nonneg p.mag q.rate))
      ey (p.deriv _ (transV ax xt) (transV ty yb))
    rw [assoc_m] at u v
    have r := abs_add u v
    apply abs_cast _ (expand_diff _ _ _ _).symm r
    have E := same_trans (prod (atom_add (C*N) ((M*B)*M)) (show Same (width x y) (width x y) from rfl))
      (dist (atom (C*N)) (atom ((M*B)*M)) (width x y))
    rw [comm_m (atom (C*N+(M*B)*M)),comm_m (atom (C*N)),comm_m (atom ((M*B)*M))] at E
    exact E

theorem polynomial (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l) (act : Active A l)
    {a b : Value} (ha : 0<a.v) :
    Control (eval C A l) (sec A l) (deriv A l) a b
      (FiniteScalarModulus.major (deriv A l b))
      (BoundedPolynomialTangent.budget (FiniteScalarModulus.major b) l) := by
  let M := FiniteScalarModulus.major (deriv A l b)
  have hM := FiniteScalarModulus.major_bounds (deriv A l b)
  have B := FiniteScalarModulus.major_bounds b
  let T := BoundedPolynomialTangent.computed B.1 C A l
  have t : le (atom (-M)) z := by
    change (-M)*1≤0*1
    rw [timesComm _ 1,Int.one_mul,zeroTimes]
    have q := negOrder (weak hM.1)
    rwa [Int.neg_zero] at q
  have ss : ∀ x y, le a x → le y b → le x y → Bounded M (sec A l x y) := by
    intro x y ax yb xy
    exact ⟨transV t (transV (positive_left (deriv_positive A l hA H act ha)) (floor A l H ha ax xy)),
      transV (BoundedPolynomialChart.cap A l H (transV (positive_left ha) ax) xy yb) hM.2.2⟩
  refine ⟨weak hM.1,T.rate,fun x y _ _ _=>T.exact_increment x y,
    fun x _ _=>T.diagonal x,fun x y ax yb xy=>ss x y ax yb (weak xy),?_,?_⟩
  · intro x ax xb
    have eq := T.diagonal x
    have B := ss x x ax xb (refl _)
    exact ⟨carryLe rfl eq B.1,carryLe eq rfl B.2⟩
  · intro x y t ax yb xy xt ty
    exact T.error _ _ _ (transV (positive_left ha) ax) (transV yb B.2.2) xy xt ty

#print axioms compose
#print axioms polynomial
end SecantProduct

