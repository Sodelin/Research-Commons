import SpikeCutoffLookupCount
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




def askCount {G : Nat} : Tree G→Nat
  | .halt _ => 0
  | .ask _ l r => askCount l+askCount r+1

theorem node_budget {G : Nat} (t : Tree G) (a n : Nat) (h : CorrectN t a n) :
    n≤askCount t+1 := by
  induction t generalizing a n with
  | @halt G p =>
    change n≤1
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      cases n with
      | zero => exact Nat.le_refl _
      | succ n =>
        have h₀ := h a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
        have h₁ := h (a+1) (Nat.le_succ _) (Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_add_right _ _)))
        exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self a) (h₀.symm.trans h₁))
  | @ask G p yes no iy ineg =>
    change n≤(askCount yes+askCount no+1)+1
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

    have arrange : (askCount yes+1)+(askCount no+1)=(askCount yes+askCount no+1)+1 := by
      rw [Nat.add_succ,Nat.add_right_comm (askCount yes) 1 (askCount no)]
    rw [←arrange]
    by_cases l : p<a
    · have H := ineg a n (fun j lo hi=>cn lo hi (Nat.not_le_of_lt (Nat.lt_of_lt_of_le l lo)))
      exact Nat.le_trans H (Nat.le_add_left _ _)
    by_cases r : a+n≤p+1
    · have H := iy a n (fun j lo hi=>cy lo hi (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi r)))
      exact Nat.le_trans H (Nat.le_add_right _ _)
    let left := p+1-a
    let right := a+n-(p+1)
    have e : a+left=p+1 := width (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_succ _))
    have e' : p+1+right=a+n := width (Nat.le_of_lt (Nat.lt_of_not_ge r))
    have total : left+right=n :=
      cancel ((Nat.add_assoc a left right).symm.trans ((congrArg (fun x=>x+right) e).trans e'))
    have stop : a+left≤a+n :=
      Nat.le_trans (Nat.le_of_eq e) (Nat.le_of_lt (Nat.lt_of_not_ge r))

    rw [←total]
    have Lb := iy a left (fun j lo hi=>cy lo (Nat.lt_of_lt_of_le hi stop)
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e))))
    have Rb := ineg (p+1) right (fun j lo hi=>cn
      (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_trans (Nat.le_succ _) lo))
      (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e')) (Nat.not_le_of_lt lo))
    exact Nat.add_le_add Lb Rb

theorem count_is_asks {H : Nat} (rows : BackRows H) (F a n : Nat) :
    (meteredDirect rows F a n).2=askCount (rebuildDirect rows F a n) := by
  induction F generalizing a n with
  | zero => rfl
  | succ F ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ d =>
        let i := readRows rows.picks a (d+2)
        change (meteredDirect rows F a (i+1)).2+(meteredDirect rows F (a+i+1) (d-i+1)).2+1=
          askCount (rebuildDirect rows F a (i+1))+askCount (rebuildDirect rows F (a+i+1) (d-i+1))+1
        rw [ih,ih]

theorem minimum_asks (w : Nat→Nat) (U H F a n : Nat)
    (nz : 0<n) (window : a+n≤U) (fuel : n≤F+1) (ready : n≤H)
    {G : Nat} (t : Tree G) (good : CorrectN t a n) :
    askCount (rebuildDirect (createBack w U H) F a n)≤askCount t := by
  have e := exact_lookups w U H F a n nz window fuel ready
  rw [count_is_asks] at e
  exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq e) (node_budget t a n good))

#print axioms node_budget
#print axioms count_is_asks
#print axioms minimum_asks
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
