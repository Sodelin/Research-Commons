import SpikeCutoffShortCount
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

private theorem width {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

private theorem cancel {a l r : Nat} (h : a+l=a+r) : l=r := by
  induction a with
  | zero => exact (Nat.zero_add l).symm.trans (h.trans (Nat.zero_add r))
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)



def mass (w : Nat→Nat) (a n : Nat) := sumFrom w a n

def weighted (w : Nat→Nat) {G : Nat} (t : Tree G) (a n : Nat) :=
  sumFrom (fun k=>w k*t.cost k) a n

private theorem arrange (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b (c+d),←Nat.add_assoc b c d,Nat.add_comm b c,
    Nat.add_assoc c b d,←Nat.add_assoc a c (b+d)]

private theorem sum_weight_succ (w f : Nat→Nat) (a n : Nat) :
    sumFrom (fun k=>w k*(f k+1)) a n=sumFrom (fun k=>w k*f k) a n+mass w a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change w a*(f a+1)+sumFrom (fun k=>w k*(f k+1)) (a+1) n =
      (w a*f a+sumFrom (fun k=>w k*f k) (a+1) n)+(w a+mass w (a+1) n)
    rw [ih,Nat.mul_succ,arrange]

theorem weighted_ask {G : Nat} (w : Nat→Nat) (p : Nat) (yes no : Tree G)
    (a n : Nat) :
    weighted w (Tree.ask p yes no) a n=
      sumFrom (fun k=>w k*(if k≤p then yes.cost k else no.cost k)) a n+mass w a n := by
  unfold weighted
  rw [sum_agree (f:=fun k=>w k*(Tree.ask p yes no).cost k)
    (g:=fun k=>w k*((if k≤p then yes.cost k else no.cost k)+1)) a n
    (fun k _ _=>by
      change w k*(if k≤p then yes.cost k+1 else no.cost k+1)=
        w k*((if k≤p then yes.cost k else no.cost k)+1)
      by_cases h : k≤p
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h])]
  exact sum_weight_succ _ _ _ _

theorem weighted_split {G : Nat} (w : Nat→Nat) (p : Nat) (yes no : Tree G)
    (a l r : Nat) (mid : a+l=p+1) :
    weighted w (Tree.ask p yes no) a (l+r)=
      (weighted w yes a l+weighted w no (p+1) r)+mass w a (l+r) := by
  rw [weighted_ask,sum_join,mid]
  apply congrArg (fun x=>x+mass w a (l+r))
  unfold weighted
  rw [sum_agree (g:=fun k=>w k*yes.cost k) a l
    (fun k _ hi=>congrArg (fun y=>w k*y)
      (if_pos (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi (Nat.le_of_eq mid)))))]
  rw [sum_agree (g:=fun k=>w k*no.cost k) (p+1) r
    (fun k lo _=>congrArg (fun y=>w k*y) (if_neg (Nat.not_le_of_lt lo)))]

/-- Lower envelope values certified by all productive splits and trivial leaves. -/
def BellmanLower (w : Nat→Nat) (v : Nat→Nat→Nat) : Prop :=
  (∀ a n, n≤1 → v a n=0) ∧
  (∀ a l r, 0<l → 0<r →
    v a (l+r)≤(v a l+v (a+l) r)+mass w a (l+r))

theorem certify_weighted {G : Nat} (w : Nat→Nat) (v : Nat→Nat→Nat)
    (safe : BellmanLower w v) (t : Tree G) (a n : Nat) (h : CorrectN t a n) :
    v a n≤weighted w t a n := by
  induction t generalizing a n with
  | @halt G p =>
    have le : n≤1 := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
        cases n with
        | zero => exact Nat.le_refl _
        | succ n =>
          have h₀ := h a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
          have h₁ := h (a+1) (Nat.le_succ _) (Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_add_right _ _)))
          exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self a) (h₀.symm.trans h₁))
    rw [safe.1 a n le]
    exact Nat.zero_le _
  | @ask G p yes no iy ineg =>
    have cy {j : Nat} (lo : a≤j) (hi : j<a+n) (b : j≤p) : yes.out j=j := by
      have w := h j lo hi
      change (if j≤p then yes.out j else no.out j)=j at w
      rw [if_pos b] at w
      exact w
    have cn {j : Nat} (lo : a≤j) (hi : j<a+n) (b : ¬j≤p) : no.out j=j := by
      have w := h j lo hi
      change (if j≤p then yes.out j else no.out j)=j at w
      rw [if_neg b] at w
      exact w
    by_cases l : p<a
    · have g (k : Nat) (lo : a≤k) : ¬k≤p := Nat.not_le_of_lt (Nat.lt_of_lt_of_le l lo)
      rw [weighted_ask,sum_agree (g:=fun k=>w k*no.cost k) a n
        (fun k lo _=>congrArg (fun j=>w k*j) (if_neg (g k lo)))]
      exact Nat.le_trans (ineg a n (fun j lo hi=>cn lo hi (g j lo))) (Nat.le_add_right _ _)
    by_cases r : a+n≤p+1
    · have g (k : Nat) (hi : k<a+n) : k≤p := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi r)
      rw [weighted_ask,sum_agree (g:=fun k=>w k*yes.cost k) a n
        (fun k _ hi=>congrArg (fun j=>w k*j) (if_pos (g k hi)))]
      exact Nat.le_trans (iy a n (fun j lo hi=>cy lo hi (g j hi))) (Nat.le_add_right _ _)
    let left := p+1-a
    let right := a+n-(p+1)
    have e : a+left=p+1 := width (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_succ _))
    have e' : p+1+right=a+n := width (Nat.le_of_lt (Nat.lt_of_not_ge r))
    have total : left+right=n :=
      cancel ((Nat.add_assoc a left right).symm.trans ((congrArg (fun x=>x+right) e).trans e'))
    have stop : a+left≤a+n :=
      Nat.le_trans (Nat.le_of_eq e) (Nat.le_of_lt (Nat.lt_of_not_ge r))
    have Lb := iy a left (fun j lo hi=>cy lo (Nat.lt_of_lt_of_le hi stop)
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e))))
    have Rb := ineg (p+1) right (fun j lo hi=>cn
      (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_trans (Nat.le_succ _) lo))
      (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e')) (Nat.not_le_of_lt lo))
    have lpos : 0<left := Nat.pos_of_ne_zero (fun z=>Nat.ne_of_lt
      (Nat.lt_succ_of_le (Nat.le_of_not_lt l)) ((congrArg (fun j=>a+j) z).symm.trans e))
    have rpos : 0<right := Nat.pos_of_ne_zero (fun z=>Nat.ne_of_lt
      (Nat.lt_of_not_ge r) ((congrArg (fun j=>p+1+j) z).symm.trans e'))
    have rule := safe.2 a left right lpos rpos
    rw [e] at rule
    rw [←total,weighted_split w p yes no a left right e]
    exact Nat.le_trans rule (Nat.add_le_add_right (Nat.add_le_add Lb Rb) _)

theorem certified_global_minimum {G : Nat} (w : Nat→Nat) (v : Nat→Nat→Nat)
    (safe : BellmanLower w v) (a n : Nat)
    (win : Tree G) (equal : weighted w win a n=v a n) {J : Nat}
    (t : Tree J) (h : CorrectN t a n) : weighted w win a n≤weighted w t a n :=
  Nat.le_trans (Nat.le_of_eq equal) (certify_weighted w v safe t a n h)

#print axioms weighted_split
#print axioms certify_weighted
#print axioms certified_global_minimum
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
