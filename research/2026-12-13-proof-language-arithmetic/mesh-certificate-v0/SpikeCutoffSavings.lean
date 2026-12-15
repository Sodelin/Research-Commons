import SpikeCutoffNearDepth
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

def sumFrom (f : Nat→Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f a+sumFrom f (a+1) n

theorem sum_agree {f g : Nat→Nat} (a n : Nat)
    (h : ∀ k,a≤k → k<a+n → f k=g k) : sumFrom f a n=sumFrom g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e : a+1+n=a+(n+1) := by rw [Nat.add_right_comm a 1 n]; rfl
    have z := h a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
    have w := ih (a+1) (fun k l r=>h k (Nat.le_trans (Nat.le_succ _) l) (e ▸ r))
    change f a+sumFrom f (a+1) n=g a+sumFrom g (a+1) n
    rw [z,w]

theorem sum_join (f : Nat→Nat) (a l r : Nat) :
    sumFrom f a (l+r)=sumFrom f a l+sumFrom f (a+l) r := by
  induction l generalizing a with
  | zero =>
    change sumFrom f a (0+r)=0+sumFrom f a r
    rw [Nat.zero_add r,Nat.zero_add]
  | succ l ih =>
    have a' : a+1+l=a+(l+1) := by rw [Nat.add_right_comm a 1 l]; rfl
    rw [Nat.succ_add]
    change f a+sumFrom f (a+1) (l+r)=(f a+sumFrom f (a+1) l)+sumFrom f (a+(l+1)) r
    rw [ih, a',Nat.add_assoc]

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

def CorrectN {H : Nat} (t : Tree H) (a n : Nat) :=
  ∀ k, a≤k → k<a+n → t.out k=k

def saved {H : Nat} (t : Tree H) (a n : Nat) := sumFrom (fun k=>H-t.cost k) a n

theorem saved_budget {H : Nat} (t : Tree H) (a n : Nat) (h : CorrectN t a n) :
    saved t a n+n≤capacity H+1 := by
  induction t generalizing a n with
  | @halt H p =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      cases n with
      | zero =>
        change (H-0+0)+1≤capacity H+1
        exact Nat.succ_le_succ (capacity_index H)
      | succ n =>
        have h₀ := h a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
        have h₁ := h (a+1) (Nat.le_succ _) (Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_add_right _ _)))
        exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self a) (h₀.symm.trans h₁))
  | @ask H p yes no iy ineg =>
    let C := capacity H
    let f := fun k => (H+1)-(Tree.ask p yes no).cost k
    let y := fun k => H-yes.cost k
    let z := fun k => H-no.cost k
    have sy (k : Nat) (g : k≤p) : f k=y k := by
      change (H+1)-(if k≤p then yes.cost k+1 else no.cost k+1)=H-yes.cost k
      rw [if_pos g,Nat.succ_sub_succ_eq_sub]
    have sn (k : Nat) (g : ¬k≤p) : f k=z k := by
      change (H+1)-(if k≤p then yes.cost k+1 else no.cost k+1)=H-no.cost k
      rw [if_neg g,Nat.succ_sub_succ_eq_sub]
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
    have mono : C+1≤capacity (H+1)+1 :=
      Nat.succ_le_succ (Nat.le_succ_of_le (Nat.le_add_right C C))
    change sumFrom f a n+n≤capacity (H+1)+1
    by_cases l : p<a
    · have g (k : Nat) (lo : a≤k) : ¬k≤p := Nat.not_le_of_lt (Nat.lt_of_lt_of_le l lo)
      rw [sum_agree a n (fun k x _=>sn k (g k x))]
      exact Nat.le_trans (ineg a n (fun j lo hi=>cn lo hi (g j lo))) mono
    by_cases r : a+n≤p+1
    · have g (k : Nat) (hi : k<a+n) : k≤p :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi r)
      rw [sum_agree a n (fun k _ x=>sy k (g k x))]
      exact Nat.le_trans (iy a n (fun j lo hi=>cy lo hi (g j hi))) mono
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
    have eq : sumFrom f a n=sumFrom y a left+sumFrom z (p+1) right := by
      rw [←total,sum_join,e]
      have yv := sum_agree (f:=f) (g:=y) a left (fun k _ t=>
        sy k (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le t (Nat.le_of_eq e))))
      have zv := sum_agree (f:=f) (g:=z) (p+1) right (fun k t _=>sn k (Nat.not_le_of_lt t))
      rw [yv,zv]
    rw [eq,←total]
    have arrange (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
      rw [Nat.add_assoc a b (c+d),←Nat.add_assoc b c d,Nat.add_comm b c,
        Nat.add_assoc c b d,←Nat.add_assoc a c (b+d)]
    rw [arrange]
    exact Nat.le_trans (Nat.add_le_add Lb Rb) (Nat.le_of_eq
      (show C+1+(C+1)=capacity (H+1)+1 by rw [Nat.succ_add]; rfl))

#print axioms sum_join
#print axioms saved_budget
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
