import SecantProduct1800
set_option autoImplicit false
namespace SecantInverseSharp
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
open Spike.Stack (assoc transV symV)
open GaugeReplay (carryLe carryAdd carrySep)
open NonnegativePolynomialChart (Nonnegative z o)
open PolynomialWidth (Term eval sec deriv)
open PositivePolynomialInterval (positive_left)
open PolynomialTangentRank (difference_sep)
open CubicCellBudget (width)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)

def R (j : Int) (hj : 0<j) : Value := ⟨1,j,hj⟩

private theorem against_R (j : Int) (hj : 0<j) (v : Value) :
    le (R j hj) v ↔ Sep j z v := by
  dsimp only [le,R,RelationalTail.Sep,z,atom]
  rw [Int.one_mul,timesComm v.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    timesComm v.v j]

private theorem width_to_le {a b : Value} {j : Int} (h : 0<j) (e : Sep j a b) : le (add a (R j h)) b := by
  have p := (against_R j h _).mpr ((difference_sep j a b).mp e)
  have q : Same (add a (width a b)) b := by
    change Same (add a (add b (neg a))) b
    rw [←assoc]
    exact cancel a b
  exact carryLe rfl q (Spike.Stack.monotone _ p)

private theorem right_sep (a : Value) {j : Int} (hj : 0<j) : Sep j a (add a (R j hj)) := by
  have E : Sep j z (R j hj) := (against_R j hj _).mp (refl _)
  rw [symV a (R j hj)]
  exact GaugeReplay.carrySep (show Same (add z a) a from by rw [Spike.Stack.ze];rfl) rfl
    ((FamilyFTC.shiftSep z (R j hj) a j).mpr E)

private theorem floor_sample {a : Value} {f : Value→Value} {s : Value} {j D : Int}
    (hj : 0<j) (hD : 0<D) (h : Same (area a (add a (R j hj)) s) (width (f a) (f (add a (R j hj)))))
    (e : Sep (j*D) (f a) (f (add a (R j hj)))) : le (R D hD) s := by
  have w := same_trans (CubicCellBudget.area_width _ _ s) (CubicTiltFTC.prod (cancel a (R j hj)) rfl)
  have t := carrySep rfl (same_trans h.symm w) ((difference_sep _ _ _).mp e)
  change 1*(j*s.d)≤(j*D)*((1*s.v)*1-0*(j*s.d)) at t
  rw [Int.one_mul,Int.one_mul,timesComm s.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,
    Int.neg_zero,Int.add_zero,slide,timesComm D s.v] at t
  change 1*s.d≤s.v*D
  rw [Int.one_mul]
  exact unscale hj t

private theorem ceiling_test {s : Value} {C j D : Int}
    (hj : 0<j) (hD : 0<D) (v : D*s.v<s.d) (h : C*D*s.d<j) :
    lt (add s (mul (R j hj) (atom C))) (R D hD) := by
  have d : 1≤s.d-D*s.v := (gap _ _).mp v
  have p := scale hj d
  rw [timesComm j 1,Int.one_mul] at p
  have q := weakStrict (refl (C*D*s.d)) h
  have r : C*D*s.d<j*(s.d-D*s.v) := tri q p
  apply (gap _ _).mpr
  change 0 < 1*(s.d*(j*1)) - (s.v*(j*1)+(1*C)*s.d)*D
  rw [Int.one_mul,Int.one_mul,timesComm j 1,Int.one_mul,distributeLeft]
  have a := (gap _ _).mp r
  rw [timesSub,Int.sub_eq_add_neg,Int.sub_eq_add_neg] at a
  rw [Int.sub_eq_add_neg,flipSum,←PairArithmetic.asc]
  simp only [slide,timesComm,switch] at a ⊢
  exact a

/-- Necessary: test with exact source gap 1/j immediately above a. No
    division-based rounding or real limit enters the obstruction. -/
theorem necessary {f : Value→Value} {S : Value→Value→Value} {d : Value→Value}
    {a b : Value} {M B : Int} (m : SecantProduct.Control f S d a b M B)
    (ab : lt a b) {D : Int} (hD : 0<D)
    (J : ∀ j : Int,0<j → ∀ x y,le a x → le y b → Sep j x y → Sep (j*D) (f x) (f y)) :
    (d a).d≤D*(d a).v := by
  apply order
  intro bad
  let s := d a
  let W := a.d*b.d
  let N := (B*D)*s.d
  let j := (W+N)+1
  have W0 : 0<W := mulPos a.pos b.pos
  have N0 : 0≤N := by
    have a := rightScale s.pos (rightScale hD m.rate)
    rwa [zeroTimes,zeroTimes] at a
  have Wle : W≤W+N := by
    have q := orderJoin (refl W) N0
    rwa [Int.add_zero] at q
  have Nle : N≤W+N := by
    have q := orderJoin (weak W0) (refl N)
    rwa [comm 0 N,Int.add_zero] at q
  have plus : W+N<j := by
    apply (gap _ _).mpr
    dsimp only [j]
    rw [comm (W+N) 1,Int.sub_eq_add_neg,PairArithmetic.asc, inverse,Int.add_zero]
    exact positive 0
  have hj : 0<j := tri W0 (tri Wle (weak plus))
  let y := add a (R j hj)
  have s0 := right_sep a hj
  have yb : le y b := width_to_le hj (by
    have h := scale hj (show 1≤delta b a from (gap _ _).mp ab)
    rw [timesComm j 1,Int.one_mul] at h
    exact tri (tri Wle (weak plus)) h)
  have xy := RelationalTail.pos hj s0
  let L := S a y
  have target := J j hj a y (refl _) yb s0
  have lower := floor_sample hj hD (m.exact a y (refl _) yb xy) target
  obtain ⟨e,_⟩ := m.error a y a (refl _) yb xy (refl _) (weak xy)
  have upper : le L (add s (mul (R j hj) (atom B))) := by
    have p := Spike.Stack.monotone s e
    rw [←assoc] at p
    exact carryLe (cancel s L) (carryAdd rfl (CubicTiltFTC.prod (cancel a (R j hj)) rfl)) p
  exact noLt (transV lower upper) (ceiling_test hj hD bad (weakStrict Nle plus))


def Uniform (f : Value→Value) (a b : Value) (D : Int) : Prop :=
  ∀ j : Int,0<j → ∀ x y,le a x → le y b → Sep j x y → Sep (j*D) (f x) (f y)

theorem exact {f : Value→Value} {S : Value→Value→Value} {d : Value→Value}
    {a b : Value} {M B : Int} (T : SecantProduct.Control f S d a b M B)
    (lower : ∀ x y, le a x → le y b → lt x y → le (d a) (S x y))
    (ab : lt a b) {D : Int} (hD : 0<D) : Uniform f a b D ↔ (d a).d≤D*(d a).v :=
  ⟨necessary T ab hD,fun q j hj x y l r e=>by
    have xy := RelationalTail.pos hj e
    exact PolynomialTangentRank.lift (T.exact x y l r xy) (lower x y l r xy)
      hj (mulPos hj hD) (by rw [slide];exact scale hj q) e⟩

#print axioms exact
end SecantInverseSharp

