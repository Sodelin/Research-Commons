
namespace BernsteinGuard

inductive Cover where
  | leaf
  | split (left right : Cover)

def goodCover (n : Nat) (a : Nat → Int) (L U : Int) : Cover → Prop
  | .leaf => band n a L U
  | .split left right =>
    goodCover n (leftMid n a) ((2:Int)^n*L) ((2:Int)^n*U) left ∧
    goodCover n (rightMid n a) ((2:Int)^n*L) ((2:Int)^n*U) right

theorem doubled_eval (x y : Int) (n : Nat) (a : Nat → Int) :
    fold (2*x) (2*y) n a = (2:Int)^n * fold x y n a := by
  induction n generalizing a with
  | zero => simp only [fold,Int.pow_zero,Int.one_mul]
  | succ n ih =>
    simp only [fold,ih,Int.pow_succ,Int.mul_add]
    have a₁ : (2*y)*((2:Int)^n*fold x y n a)=((2:Int)^n*2)*(y*fold x y n a) := by ac_rfl
    have a₂ : (2*x)*((2:Int)^n*fold x y n (fun i => a (i+1))) =
        ((2:Int)^n*2)*(x*fold x y n (fun i => a (i+1))) := by ac_rfl
    rw [a₁,a₂]

private theorem scaled_band_cancel (B d k L U E : Int)
    (scalePos : 0<k)
    (balance : B=k*E)
    (n : Nat)
    (input : d^n*(k*L)≤B ∧ B≤d^n*(k*U)) :
    d^n*L≤E ∧ E≤d^n*U := by
  have l : d^n*(k*L)=k*(d^n*L) := by ac_rfl
  have u : d^n*(k*U)=k*(d^n*U) := by ac_rfl
  rw [l,u,balance] at input
  constructor
  · by_cases h : d^n*L≤E
    · exact h
    · have bad := Int.mul_lt_mul_of_pos_left (show E<d^n*L by omega) scalePos
      omega
  · by_cases h : E≤d^n*U
    · exact h
    · have bad := Int.mul_lt_mul_of_pos_left (show d^n*U<E by omega) scalePos
      omega

theorem cover_sound (n : Nat) (a : Nat → Int) (L U : Int) (tree : Cover)
    (cert : goodCover n a L U tree) (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    (x+y)^n*L≤fold x y n a ∧ fold x y n a≤(x+y)^n*U := by
  induction tree generalizing a L U x y with
  | leaf => exact coefficient_band x y n a L U hx hy cert
  | split left right ihL ihR =>
    obtain ⟨l,r⟩ := cert
    have hp : 0<(2:Int)^n := Int.pow_pos (by decide)
    by_cases h : x≤y
    · have hl := ihL (leftMid n a) ((2:Int)^n*L) ((2:Int)^n*U) l
        (2*x) (y-x) (by omega) (by omega)
      have eq := midpoint_left (2*x) (y-x) n a
      rw [show 2*x+2*(y-x)=2*y by omega,doubled_eval] at eq
      rw [show 2*x+(y-x)=x+y by omega] at hl
      exact scaled_band_cancel _ _ _ L U _ hp eq n hl
    · have hr := ihR (rightMid n a) ((2:Int)^n*L) ((2:Int)^n*U) r
        (x-y) (2*y) (by omega) (by omega)
      have eq := midpoint_right (x-y) (2*y) n a
      rw [show 2*(x-y)+2*y=2*x by omega,doubled_eval] at eq
      rw [show x-y+2*y=x+y by omega] at hr
      exact scaled_band_cancel _ _ _ L U _ hp eq n hr

theorem power_cover_sound (x y : Int) (n : Nat) (a : Nat → Int) (L U : Int)
    (tree : Cover) (cert : goodCover n (toControls n a) L U tree)
    (hx : 0≤x) (hy : 0≤y) :
    (x+y)^n*L≤scale n*homo x y n a ∧ scale n*homo x y n a≤(x+y)^n*U := by
  rw [←controls_conversion]
  exact cover_sound n _ L U tree cert x y hx hy

def stressPoly : Nat → Int := three 5 (-16) 16

theorem stress_root_coefficients :
    toControls 2 stressPoly 0=10 ∧ toControls 2 stressPoly 1= -6 ∧
      toControls 2 stressPoly 2=10 := by decide

theorem stress_tree : goodCover 2 (toControls 2 stressPoly) 2 10 (.split .leaf .leaf) := by
  constructor
  · intro i hi
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with rfl| h | h
    · decide
    · rw [h]; decide
    · rw [h]; decide
  · intro i hi
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with rfl| h | h
    · decide
    · rw [h]; decide
    · rw [h]; decide

theorem stress_quotient_gap (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    (x+y)^2≤homo x y 2 stressPoly := by
  have h := (power_cover_sound x y 2 stressPoly 2 10 _ stress_tree hx hy).1
  change (x+y)^2*2≤2*homo x y 2 stressPoly at h
  rw [Int.mul_comm ((x+y)^2) 2] at h
  omega


def signCert (positive : Bool) (L U : Int) : Prop :=
  if positive then 0<L else U<0

theorem cover_denominator_sign (x y : Int) (n : Nat) (a : Nat → Int) (L U : Int)
    (tree : Cover) (cert : goodCover n (toControls n a) L U tree)
    (hx : 0≤x) (hy : 0≤y) (hd : 0<x+y)
    (positive : Bool) (signed : signCert positive L U) :
    if positive then 0<homo x y n a else homo x y n a<0 := by
  have h := power_cover_sound x y n a L U tree cert hx hy
  have dp : 0<(x+y)^n := Int.pow_pos hd
  have sp := Int.le_of_lt (scale_pos n)
  cases positive with
  | false =>
    change U<0 at signed
    change homo x y n a<0
    have bound := Int.lt_of_le_of_lt h.2 (Int.mul_neg_of_pos_of_neg dp signed)
    by_cases hx : homo x y n a<0
    · exact hx
    · have z := Int.mul_nonneg sp (show 0≤homo x y n a by omega); omega
  | true =>
    change 0<L at signed
    change 0<homo x y n a
    have bound := Int.lt_of_lt_of_le (Int.mul_pos dp signed) h.1
    by_cases hx : 0<homo x y n a
    · exact hx
    · have z := Int.mul_le_mul_of_nonneg_left (show homo x y n a≤0 by omega) sp
      rw [Int.mul_zero] at z
      omega

theorem independent_cover_comparison
    (d e : Int) (sd se : Bool) (hd : if sd then 0<d else d<0) (he : if se then 0<e else e<0)
    (P R : Int) :
    (d*e*P≤d*e*R) ↔ (if sd=se then P≤R else R≤P) := by
  have plus (h : 0<d*e) : (d*e*P≤d*e*R) ↔ P≤R := by
    constructor
    · intro hw
      by_cases p : P≤R
      · exact p
      · have bad := Int.mul_lt_mul_of_pos_left (show R<P by omega) h; omega
    · intro p; exact Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt h)
  have minus (h : d*e<0) : (d*e*P≤d*e*R) ↔ R≤P := by
    have u : 0< -(d*e) := by omega
    constructor
    · intro hw
      by_cases p : R≤P
      · exact p
      · have bad := Int.mul_lt_mul_of_pos_left (show P<R by omega) u
        simp only [Int.neg_mul] at bad
        omega
    · intro p
      have hh := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt u)
      simp only [Int.neg_mul] at hh
      omega
  cases sd <;> cases se
  · change d<0 at hd
    change e<0 at he
    exact plus (Int.mul_pos_of_neg_of_neg hd he)
  · change d<0 at hd
    change 0<e at he
    exact minus (Int.mul_neg_of_neg_of_pos hd he)
  · change 0<d at hd
    change e<0 at he
    exact minus (Int.mul_neg_of_pos_of_neg hd he)
  · change 0<d at hd
    change 0<e at he
    exact plus (Int.mul_pos hd he)

theorem cross_cover_compare (x y u v : Int) (n m : Nat) (a b : Nat → Int)
    (L U K H P R : Int) (p q : Cover) (sa sb : Bool)
    (ca : goodCover n (toControls n a) L U p) (cb : goodCover m (toControls m b) K H q)
    (aa : 0≤x ∧ 0≤y ∧ 0<x+y) (bb : 0≤u ∧ 0≤v ∧ 0<u+v)
    (g₁ : signCert sa L U) (g₂ : signCert sb K H) :
    (homo x y n a*homo u v m b*P≤homo x y n a*homo u v m b*R) ↔
      (if sa=sb then P≤R else R≤P) :=
  independent_cover_comparison _ _ sa sb
    (cover_denominator_sign x y n a L U p ca aa.1 aa.2.1 aa.2.2 sa g₁)
    (cover_denominator_sign u v m b K H q cb bb.1 bb.2.1 bb.2.2 sb g₂) P R

#print axioms cross_cover_compare
#print axioms doubled_eval
#print axioms cover_sound
#print axioms power_cover_sound
#print axioms stress_tree
#print axioms stress_quotient_gap
end BernsteinGuard

