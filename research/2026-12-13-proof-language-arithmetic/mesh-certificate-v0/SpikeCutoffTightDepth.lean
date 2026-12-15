import SpikeCutoffGlobalUniform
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


private theorem sum_next (f : Nat→Nat) (a n : Nat) :
    sumFrom (fun k=>f k+1) a n=sumFrom f a n+n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (f a+1)+sumFrom (fun k=>f k+1) (a+1) n=(f a+sumFrom f (a+1) n)+(n+1)
    rw [ih,Nat.add_assoc,Nat.add_left_comm 1,Nat.add_assoc,Nat.add_comm 1 n]

private theorem rearrange (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b (c+d),←Nat.add_assoc b c d,Nat.add_comm b c,
    Nat.add_assoc c b d,←Nat.add_assoc a c (b+d)]


private theorem strictly_more (j : Nat) : j+2<capacity (j+2) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih)
      (Nat.succ_le_succ (Nat.le_add_right (capacity (j+2)) _))

private theorem tighten {a b c d : Nat} (l : a≤b) (r : c≤d)
    (e : a+c=b+d) : a=b ∧ c=d := by
  refine ⟨Nat.le_antisymm l (Nat.le_of_not_lt (fun g=>?_)),
    Nat.le_antisymm r (Nat.le_of_not_lt (fun g=>?_))⟩
  · exact Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le g r) e
  · exact Nat.ne_of_lt (Nat.add_lt_add_of_le_of_lt l g) e

theorem tight_depth {G : Nat} (t : Tree G) (a n H : Nat) (h : CorrectN t a n)
    (tight : (H+1)*n=spent t a n+(capacity H+1))
    (k : Nat) (lo : a≤k) (hi : k<a+n) :
    H≤t.cost k+1 ∧ t.cost k≤H := by
  induction t generalizing a n H with
  | @halt G p =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
    | succ n =>
      cases n with
      | zero =>
        change H≤1 ∧ 0≤H
        refine ⟨?_,Nat.zero_le _⟩
        cases H with
        | zero => exact Nat.zero_le _
        | succ H =>
          cases H with
          | zero => exact Nat.le_refl _
          | succ H =>
            change (H+2+1)*1=0+(capacity (H+2)+1) at tight
            rw [Nat.mul_one,Nat.zero_add] at tight
            exact False.elim (Nat.ne_of_lt (Nat.succ_lt_succ (strictly_more H)) tight)
      | succ n =>
        have h₀ := h a (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
        have h₁ := h (a+1) (Nat.le_succ _) (Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.le_add_right _ _)))
        exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self a) (h₀.symm.trans h₁))
  | @ask G p yes no iy ineg =>
    let f := fun k=>if k≤p then yes.cost k else no.cost k
    have fEq : spent (Tree.ask p yes no) a n=sumFrom f a n+n := by
      unfold spent
      rw [sum_agree (f:=(Tree.ask p yes no).cost) (g:=fun k=>f k+1) a n
        (fun k _ _=>by
          change (if k≤p then yes.cost k+1 else no.cost k+1)=f k+1
          by_cases h : k≤p
          · rw [if_pos h]; exact (congrArg (fun v=>v+1) (if_pos h)).symm
          · rw [if_neg h]; exact (congrArg (fun v=>v+1) (if_neg h)).symm)]
      exact sum_next f a n

    rw [fEq] at tight
    cases H with
    | zero =>
      rw [Nat.one_mul] at tight
      have b := Nat.le_add_left n (sumFrom f a n)
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq tight.symm)
        (Nat.lt_succ_of_le b))
    | succ H =>
      let C := capacity H+1
      have dc : capacity (H+1)+1=C+C := by
        unfold C
        rw [Nat.succ_add]; rfl
      have cplus : C<C+C :=
        Nat.add_lt_add_left (Nat.zero_lt_succ (capacity H)) C
      rw [Nat.succ_mul,dc,Nat.add_right_comm (sumFrom f a n) n (C+C)] at tight
      have exactSum : (H+1)*n=sumFrom f a n+(C+C) := by
        have cancel {a b c : Nat} (h : a+c=b+c) : a=b := by
          induction c with
          | zero => exact h
          | succ c ih => exact ih (Nat.succ.inj h)
        exact cancel tight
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

      have l : ¬p<a := by
        intro l
        have g (j : Nat) (b : a≤j) : ¬j≤p := Nat.not_le_of_lt (Nat.lt_of_lt_of_le l b)
        have eb := sum_agree (f:=f) (g:=no.cost) a n (fun j x _=>if_neg (g j x))
        rw [eb] at exactSum
        have lower := cost_support no a n H (fun j x y=>cn x y (g j x))
        exact Nat.ne_of_lt (Nat.lt_of_le_of_lt lower (Nat.add_lt_add_left cplus _)) exactSum
      have r : ¬a+n≤p+1 := by
        intro r
        have g (j : Nat) (b : j<a+n) : j≤p :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le b r)
        have eb := sum_agree (f:=f) (g:=yes.cost) a n (fun j _ y=>if_pos (g j y))
        rw [eb] at exactSum
        have lower := cost_support yes a n H (fun j x y=>cy x y (g j y))
        exact Nat.ne_of_lt (Nat.lt_of_le_of_lt lower (Nat.add_lt_add_left cplus _)) exactSum
      let left := p+1-a
      let right := a+n-(p+1)
      have e : a+left=p+1 := width (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_succ _))
      have e' : p+1+right=a+n := width (Nat.le_of_lt (Nat.lt_of_not_ge r))
      have total : left+right=n :=
        cancel ((Nat.add_assoc a left right).symm.trans ((congrArg (fun x=>x+right) e).trans e'))
      have stop : a+left≤a+n :=
        Nat.le_trans (Nat.le_of_eq e) (Nat.le_of_lt (Nat.lt_of_not_ge r))

      have Lb : CorrectN yes a left := fun j lo hi=>cy lo (Nat.lt_of_lt_of_le hi stop)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e)))
      have Rb : CorrectN no (p+1) right := fun j lo hi=>cn
        (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_trans (Nat.le_succ _) lo))
        (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e')) (Nat.not_le_of_lt lo)
      have eq : sumFrom f a n=spent yes a left+spent no (p+1) right := by
        rw [←total,sum_join,e]
        have yv := sum_agree (f:=f) (g:=yes.cost) a left (fun k _ t=>
          if_pos (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le t (Nat.le_of_eq e))))
        have zv := sum_agree (f:=f) (g:=no.cost) (p+1) right (fun k t _=>if_neg (Nat.not_le_of_lt t))
        rw [yv,zv]
        rfl

      rw [eq,rearrange,←total,Nat.mul_add] at exactSum
      have parts := tighten (cost_support yes a left H Lb) (cost_support no (p+1) right H Rb) exactSum
      change H+1≤(if k≤p then yes.cost k+1 else no.cost k+1)+1 ∧
        (if k≤p then yes.cost k+1 else no.cost k+1)≤H+1
      by_cases b : k≤p
      · rw [if_pos b]
        have bh := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le b) (Nat.le_of_eq e.symm)
        have rec := iy a left H Lb parts.1 lo bh
        exact ⟨Nat.succ_le_succ rec.1,Nat.succ_le_succ rec.2⟩
      · rw [if_neg b]
        have bh := Nat.lt_of_lt_of_le hi (Nat.le_of_eq e'.symm)
        have rec := ineg (p+1) right H Rb parts.2 (Nat.lt_of_not_ge b) bh
        exact ⟨Nat.succ_le_succ rec.1,Nat.succ_le_succ rec.2⟩

theorem minimum_depth {G : Nat} (t : Tree G) (a d : Nat) (h : CorrectN t a (d+1))
    (optimal : spent t a (d+1)≤spent (synth (leastHeight d) a d) a (d+1))
    (k : Nat) (lo : a≤k) (hi : k<a+(d+1)) :
    leastHeight d≤t.cost k+1 ∧ t.cost k≤leastHeight d := by
  let H := leastHeight d
  let n := d+1
  let best := synth H a d
  have s := attain_budget H a d (least_has_floor d) (enough d)
  have e : spent best a n+(capacity H+1)=(H+1)*n := by
    rw [←s,←Nat.add_assoc,paired_sum,Nat.succ_mul]
  have same : spent t a n=spent best a n :=
    Nat.le_antisymm optimal (global_least_uniform a d t h)
  apply tight_depth t a n H h _ k lo hi
  rw [same,e]

#print axioms tight_depth
#print axioms minimum_depth
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
