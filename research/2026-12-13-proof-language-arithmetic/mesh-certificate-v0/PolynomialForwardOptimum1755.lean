import BoundedPolynomialChart1750
set_option autoImplicit false
namespace PolynomialForwardOptimum
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans delta)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open Spike.Stack (assoc symV transV)
open GaugeReplay (carryLe carrySep)
open CubicCellBudget (width area_width)
open NonnegativePolynomialChart (Nonnegative z)
open PolynomialWidth (Term eval sec deriv)
open PolynomialTangentRank (exact_sep difference_sep)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel flip)

def Uniform (f : Value→Value) (a b : Value) (D : Int) : Prop :=
  ∀ j : Int, 0<j → ∀ x y, le a x → lt x y → le y b → Sep j (f x) (f y) → Sep (j*D) x y

theorem sufficient (C A : Value) (l : List Term) (H : Nonnegative l) {a b : Value}
    (ha : 0<a.v) {D : Int} (r : (deriv A l b).v≤D*(deriv A l b).d) : Uniform (eval C A l) a b D := by
  intro j hj x y ax xy yb e
  let S := sec A l x y
  let s := deriv A l b
  have cap := BoundedPolynomialChart.cap A l H (transV (PositivePolynomialInterval.positive_left ha) ax) (weak xy) yb
  have T := tri cap (rightScale S.pos r)
  change S.v*s.d≤(D*s.d)*S.d at T
  rw [timesComm S.v s.d,slide,switch D s.d] at T
  have U := unscale s.pos T
  have E := (exact_sep ((PolynomialWidth.computed C A l).exact_increment x y) j).mp e
  have w := (gap _ _).mp xy
  have u : j*(delta y x*S.v)≤j*(delta y x*(D*S.d)) := scale hj (scale w U)
  have a : j*(delta y x*(D*S.d))=S.d*((j*D)*delta y x) := by
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  rw [a] at u
  apply unscale S.pos
  rw [timesComm S.d (x.d*y.d)]
  exact tri E u

private theorem span_le (a b w : Value) :
    le w (width a b) ↔ w.v*(a.d*b.d)≤delta b a*w.d := by
  dsimp only [le,width,add,AdjacentSplice.plus,OrientedCut.neg,delta]
  rw [RationalProgram.nt,←Int.sub_eq_add_neg,timesComm b.d a.d]

private theorem left_shift (a b w : Value) (h : le w (width a b)) :
    le a (add b (neg w)) := by
  have q : Same (add b (neg (width a b))) a := by
    unfold width
    rw [Spike.Stack.negative,OrientedCut.involution,symV (neg b) a,←assoc]
    exact cancel b a
  exact carryLe q rfl (Spike.Stack.monotone _ (flip h))

private theorem left_width (b w : Value) : Same (width (add b (neg w)) b) w := by
  unfold width
  rw [Spike.Stack.negative,OrientedCut.involution,symV (neg b) w,←assoc]
  exact cancel b w

private theorem order_add_cancel {p q e : Value} (h : le (add p e) (add q e)) : le p q := by
  have a : Same (add (add p e) (neg e)) p := by rw [symV p e]; exact cancel e p
  have b : Same (add (add q e) (neg e)) q := by rw [symV q e]; exact cancel e q
  have r : le (add (add p e) (neg e)) (add (add q e) (neg e)) := by
    rw [symV (add p e),symV (add q e)]
    exact Spike.Stack.monotone _ h
  exact carryLe a b r

private theorem add_back {p q e : Value} (h : le (neg (add p (neg q))) e) :
    le q (add p e) := by
  rw [Spike.Stack.negative,OrientedCut.involution,symV (neg p)] at h
  have r := Spike.Stack.monotone p h
  rw [←assoc] at r
  exact carryLe (cancel p q) rfl r

private theorem target_of_slope {P : Value→Value} {x b S : Value} {j N Q : Int}
    (hj : 0<j) (hQ : 0<Q) (w : Same (width x b) ⟨N,j*Q,mulPos hj hQ⟩)
    (inc : Same (area x b S) (width (P x) (P b)))
    (p : Q*S.d≤S.v*N) : Sep j (P x) (P b) := by
  apply (difference_sep j _ _).mpr
  have E := same_trans (area_width x b S) (CubicTiltFTC.prod w (show Same S S from rfl))
  apply carrySep rfl (same_trans E.symm inc)
  change 1*((j*Q)*S.d)≤j*((N*S.v)*1-0*((j*Q)*S.d))
  rw [Int.one_mul,timesComm (N*S.v) 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,
    Int.neg_zero,Int.add_zero,slide,timesComm N S.v]
  exact scale hj p

private theorem fails_source {x b : Value} {j N Q D : Int}
    (hj : 0<j) (hQ : 0<Q) (w : Same (width x b) ⟨N,j*Q,mulPos hj hQ⟩)
    (p : D*N<Q) : ¬Sep (j*D) x b := by
  intro e
  have t := carrySep rfl w ((difference_sep (j*D) x b).mp e)
  change 1*(j*Q)≤(j*D)*(N*1-0*(j*Q)) at t
  rw [Int.one_mul,timesComm N 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,
    Int.neg_zero,Int.add_zero,slide] at t
  exact noLt (unscale hj t) p

private theorem tangent_budget {s : Value} {D B j : Int} (hD : 0<D) (v : D*s.d<s.v)
    (hj : 0<j) (h : B*(2*s.d)*(2*s.d)≤j) :
    let N := 2*s.d
    let Q := D*s.d+s.v
    let qpos : 0<Q := by
      have r := mulPos hD s.pos
      exact tri r (FiniteModulusSum.int_sum _ _ r (tri r (weak v))).1
    let w : Value := ⟨N,j*Q,mulPos hj qpos⟩
    le (add ⟨Q,N,mulPos (positive 1) s.pos⟩ (mul w (atom B))) s := by
  intro N Q qpos w
  let δ := s.v-D*s.d
  have dp : 0<δ := (gap _ _).mp v
  have jQ : 0<j*Q := mulPos hj qpos
  have A := scale hj (show 1≤Q from qpos)
  have F := rightScale jQ (show 1≤δ from dp)
  rw [timesComm j 1,Int.one_mul] at A
  rw [Int.one_mul] at F
  have H := scale s.pos (tri h (tri A F))
  have I : Q+δ = 2*s.v := by
    dsimp only [Q,δ]
    rw [Int.sub_eq_add_neg,comm s.v (-(D*s.d)),PairArithmetic.shuffle,inverse,comm 0,Int.add_zero]
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  change s.d*(B*N*N)≤s.d*(δ*(j*Q)) at H
  have T := orderJoin (refl (Q*(j*Q)*s.d)) H
  have E : Q*(j*Q)*s.d + s.d*(δ*(j*Q))=s.v*(N*(j*Q)) := by
    calc
      _ = (Q+δ)*(s.d*(j*Q)) := by
        rw [distributeLeft Q δ (s.d*(j*Q)),slide Q (j*Q) s.d,timesComm (j*Q) s.d,switch s.d δ]
      _ = _ := by
        rw [I]
        dsimp only [N]
        conv => lhs; simp only [slide,timesComm,switch]
        conv => rhs; simp only [slide,timesComm,switch]
  rw [E] at T
  change (Q*(j*Q*1)+(N*B)*N)*s.d≤s.v*(N*(j*Q*1))
  rw [timesComm (j*Q) 1,Int.one_mul,distributeLeft]
  conv at T => lhs; simp only [slide,timesComm,switch]
  conv => lhs; simp only [slide,timesComm,switch]
  exact T

theorem necessary (C A : Value) (l : List Term) {a b : Value} (ha : 0<a.v) (ab : lt a b)
    {D : Int} (hD : 0<D) (J : Uniform (eval C A l) a b D) :
    (deriv A l b).v≤D*(deriv A l b).d := by
  apply order
  intro bad
  let s := deriv A l b
  let M := FiniteScalarModulus.major b
  have ⟨mp,_,mb⟩ := FiniteScalarModulus.major_bounds b
  have T := BoundedPolynomialTangent.computed mp C A l
  let B := BoundedPolynomialTangent.budget M l
  let N := 2*s.d
  let Q := D*s.d+s.v
  have Np : 0<N := mulPos (positive 1) s.pos
  have d := mulPos hD s.pos
  have Qp : 0<Q := tri d (FiniteModulusSum.int_sum _ _ d (tri d (weak bad))).1
  let W := N*(a.d*b.d)
  let V := B*N*N
  let j := W+V+1
  have Wp : 0<W := mulPos Np (mulPos a.pos b.pos)
  have V0 : 0≤V := by
    have p := rightScale Np (rightScale Np T.rate)
    rwa [zeroTimes,zeroTimes] at p
  have Wle : W≤W+V := by
    have p := orderJoin (refl W) V0
    rwa [Int.add_zero] at p
  have Vle : V≤W+V := by
    have p := orderJoin (weak Wp) (refl V)
    rwa [comm 0 V,Int.add_zero] at p
  have plus : W+V<j := by
    apply (gap _ _).mpr
    dsimp only [j]
    rw [comm (W+V) 1,Int.sub_eq_add_neg,PairArithmetic.asc,inverse,Int.add_zero]
    exact positive 0
  have hj : 0<j := tri Wp (tri Wle (weak plus))
  have cap := scale hj (show 1≤Q from Qp)
  rw [timesComm j 1,Int.one_mul] at cap
  let w : Value := ⟨N,j*Q,mulPos hj Qp⟩
  let x := add b (neg w)
  have cap' := rightScale (mulPos hj Qp) (show 1≤delta b a from (gap _ _).mp ab)
  rw [Int.one_mul] at cap'
  have wa : le w (width a b) := (span_le a b w).mpr (tri (tri Wle (tri (weak plus) cap)) cap')
  have ax := left_shift a b w wa
  have ww := left_width b w
  have xy : lt x b := by
    have P : Sep (j*Q) z w := by
      change 1*(j*Q)≤(j*Q)*(N*1-0*(j*Q))
      rw [Int.one_mul,timesComm N 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
      have z := scale (mulPos hj Qp) (show 1≤N from Np)
      rwa [timesComm _ 1,Int.one_mul] at z
    exact RelationalTail.pos (mulPos hj Qp) ((difference_sep _ _ _).mpr (carrySep rfl ww.symm P))
  have E := T.error x b b (transV (PositivePolynomialInterval.positive_left ha) ax) mb xy (weak xy) (refl _)
  let S := sec A l x b
  let K : Value := ⟨Q,N,Np⟩
  have P : le (add K (mul w (atom B))) s := tangent_budget hD bad hj (tri Vle (weak plus))
  have e : le (neg (add S (neg s))) (mul w (atom B)) :=
    carryLe rfl (CubicTiltFTC.prod ww rfl) E.2
  have lower : le K S := order_add_cancel (transV P (add_back e))
  have target := target_of_slope hj Qp ww (T.exact_increment x b) lower
  have gap : D*N<Q := by
    dsimp only [N,Q]
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,distribute]
    apply (gap _ _).mpr
    rw [Int.sub_eq_add_neg,flipSum,PairArithmetic.shuffle,inverse,comm 0,Int.add_zero,←Int.sub_eq_add_neg]
    exact (gap _ _).mp bad
  exact fails_source hj Qp ww gap (J j hj x b ax xy (refl _) target)

theorem exact (C A : Value) (l : List Term) (H : Nonnegative l) {a b : Value} (ha : 0<a.v)
    (ab : lt a b) {D : Int} (hD : 0<D) :
    Uniform (eval C A l) a b D ↔ (deriv A l b).v≤D*(deriv A l b).d :=
  ⟨necessary C A l ha ab hD,sufficient C A l H ha⟩

#print axioms sufficient
#print axioms tangent_budget
#print axioms necessary
#print axioms exact
end PolynomialForwardOptimum

