import SpikeCutoffWeightedOptimal
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)

open SignedOrderCore PairArithmetic

namespace CutoffInformation

namespace QueryLower



private theorem mul_add_clean (a b c : Nat) : a*(b+c)=a*b+a*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.add_succ,Nat.mul_succ,ih,Nat.mul_succ,Nat.add_assoc]

private theorem add_mul_clean (a b c : Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((mul_add_clean c a b).trans
    ((congrArg (fun j=>j+c*b) (Nat.mul_comm c a)).trans
      (congrArg (fun j=>a*c+j) (Nat.mul_comm c b))))

private theorem mul_assoc_clean (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,ih,Nat.mul_succ b,mul_add_clean]

private theorem mul_left_clean (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←mul_assoc_clean,Nat.mul_comm a b,mul_assoc_clean]

private theorem mul_right_clean (a b c : Nat) : a*b*c=a*c*b := by
  rw [mul_assoc_clean,Nat.mul_comm b c,←mul_assoc_clean]

private theorem mul_le_right_clean (c : Nat) {a b : Nat} (h : a≤b) : a*c≤b*c := by
  induction c with
  | zero => exact Nat.le_refl _
  | succ c ih => exact Nat.add_le_add ih h

private theorem mul_lt_right_clean {a b c : Nat} (h : a<b) (p : 0<c) : a*c<b*c := by
  cases c with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ c => exact Nat.add_lt_add_of_le_of_lt (mul_le_right_clean c (Nat.le_of_lt h)) h

structure RationalWeight where
  num : Nat
  den : Nat
  positive : 0<den

def commonStock (q : Nat→RationalWeight) (a : Nat) : Nat→Nat
  | 0 => 1
  | n+1 => (q a).den*commonStock q (a+1) n

def leaveFactor (q : Nat→RationalWeight) (a : Nat) : Nat→Nat→Nat
  | 0, _ => 1
  | n+1, k => if k=a then commonStock q (a+1) n else (q a).den*leaveFactor q (a+1) n k

def compileWeights (q : Nat→RationalWeight) (a n k : Nat) : Nat :=
  (q k).num*leaveFactor q a n k

theorem stock_positive (q : Nat→RationalWeight) (a n : Nat) : 0<commonStock q a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.mul_pos (q a).positive (ih (a+1))

private theorem factor_exact (q : Nat→RationalWeight) (a n k : Nat)
    (lo : a≤k) (hi : k<a+n) : (q k).den*leaveFactor q a n k=commonStock q a n := by
  induction n generalizing a with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    change (q k).den*(if k=a then commonStock q (a+1) n else (q a).den*leaveFactor q (a+1) n k)=
      (q a).den*commonStock q (a+1) n
    by_cases b : k=a
    · rw [if_pos b,b]
    · have e : a+1+n=a+(n+1) := by rw [Nat.add_right_comm a 1 n]; rfl
      have h := ih (a+1) (Nat.lt_of_le_of_ne lo (Ne.symm b)) (e.symm ▸ hi)
      rw [if_neg b,mul_left_clean,h]

theorem compile_exact (q : Nat→RationalWeight) (a n k : Nat)
    (lo : a≤k) (hi : k<a+n) :
    compileWeights q a n k*(q k).den=(q k).num*commonStock q a n := by
  unfold compileWeights
  rw [mul_assoc_clean,Nat.mul_comm (leaveFactor q a n k),factor_exact q a n k lo hi]

def SameWeights (x y : Nat→Nat) (s t a n : Nat) : Prop :=
  ∀ k, a≤k → k<a+n → x k*t=y k*s

theorem cross_cost (x y : Nat→Nat) (s t a n : Nat) (eq : SameWeights x y s t a n)
    {G : Nat} (tree : Tree G) :
    weighted x tree a n*t=weighted y tree a n*s := by
  induction n generalizing a with
  | zero =>
    change 0*t=0*s
    rw [Nat.zero_mul,Nat.zero_mul]
  | succ n ih =>
    have e : a+1+n=a+(n+1) := by rw [Nat.add_right_comm a 1 n]; rfl
    have v := eq a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
    have vv := ih (a+1) (fun k l r=>eq k (Nat.le_trans (Nat.le_succ _) l) (e ▸ r))
    change (x a*tree.cost a+weighted x tree (a+1) n)*t=
      (y a*tree.cost a+weighted y tree (a+1) n)*s
    rw [add_mul_clean,add_mul_clean,mul_right_clean (x a),mul_right_clean (y a),v,vv]

private theorem drop_pos_mul {x y s : Nat} (sp : 0<s) (h : x*s≤y*s) : x≤y := by
  apply Nat.le_of_not_lt
  intro g
  exact Nat.not_lt_of_ge h (mul_lt_right_clean g sp)

theorem rank_invariant (x y : Nat→Nat) (s t a n : Nat) (sp : 0<s) (tp : 0<t)
    (eq : SameWeights x y s t a n) {G J : Nat} (left : Tree G) (right : Tree J) :
    weighted x left a n≤weighted x right a n ↔ weighted y left a n≤weighted y right a n := by
  have l := cross_cost x y s t a n eq left
  have r := cross_cost x y s t a n eq right
  constructor
  · intro h
    have h' := mul_le_right_clean t h
    rw [l,r] at h'
    exact drop_pos_mul sp h'
  · intro h
    have h' := mul_le_right_clean s h
    rw [←l,←r] at h'
    exact drop_pos_mul tp h'

def Represents (w : Nat→Nat) (s : Nat) (q : Nat→RationalWeight) (a n : Nat) : Prop :=
  ∀ k, a≤k → k<a+n → w k*(q k).den=(q k).num*s

theorem same_profile (x y : Nat→Nat) (s t : Nat) (q : Nat→RationalWeight) (a n : Nat)
    (ex : Represents x s q a n) (ey : Represents y t q a n) :
    SameWeights x y s t a n := by
  intro k lo hi
  have hs := ex k lo hi
  have ht := ey k lo hi
  have z : x k*t*(q k).den=y k*s*(q k).den := by
    rw [mul_right_clean (x k),mul_right_clean (y k),hs,ht,mul_right_clean ((q k).num)]
  exact Nat.le_antisymm (drop_pos_mul (q k).positive (Nat.le_of_eq z))
    (drop_pos_mul (q k).positive (Nat.le_of_eq z.symm))

theorem rational_optimum (q : Nat→RationalWeight) (y : Nat→Nat) (s F a n : Nat)
    (sp : 0<s) (ey : Represents y s q a n) (enough : n≤F+1) {G : Nat}
    (competitor : Tree G) (ok : CorrectN competitor a n) :
    weighted y (wsynth (compileWeights q a n) F a n) a n≤weighted y competitor a n := by
  let x := compileWeights q a n
  let p := commonStock q a n
  have eq := same_profile x y p s q a n (compile_exact q a n) ey
  exact (rank_invariant x y p s a n (stock_positive q a n) sp eq _ _).1
    (wsynth_optimal x competitor F a n enough ok)

#print axioms compile_exact
#print axioms cross_cost
#print axioms rank_invariant
#print axioms rational_optimum
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
