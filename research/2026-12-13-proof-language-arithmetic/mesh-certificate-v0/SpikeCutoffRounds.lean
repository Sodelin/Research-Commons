import SpikeCutoffRecommendation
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










namespace Rounds
private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

private theorem add_sub (a n : Nat) : a+n-a=n := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub,ih]

private theorem left_half {d C : Nat} (h : d≤C+C+1) : (splitHalf d).1≤C := by
  let H := splitHalf d
  apply Nat.le_of_not_lt
  intro e
  have q : C+1+(C+1)≤H.1+H.2 :=
    Nat.add_le_add e (Nat.le_trans e (split_order d).1)
  have r : C+C+1 < H.1+H.2 := by
    have a : C+C+1 < C+1+(C+1) := by
      rw [Nat.succ_add,Nat.add_succ]
      exact Nat.lt_succ_self _
    exact Nat.lt_of_lt_of_le a q
  exact Nat.not_lt_of_ge h ((split_sum d) ▸ r)

theorem update (xs : List Entry) (hi : Nat) (u : Upper xs=some hi) (a : Lower xs<hi) (b : Bool) :
    let d := hi-Lower xs
    let h := splitHalf d
    let p := (balanced xs hi).1
    let cut := (p,b)::xs
    if b then
      Upper cut=some p ∧ Lower cut=Lower xs ∧ p-Lower cut=h.1
    else
      Upper cut=some hi ∧ Lower cut=p+1 ∧ hi-Lower cut=h.2-1 := by
  let l := Lower xs
  let d := hi-l
  let H := splitHalf d
  let p := pivot xs H.1
  have s := split_sum d
  have f := width_exact (Nat.le_of_lt a)
  have Lp : l≤p := Nat.le_add_right _ _
  have P : p≤hi := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right H.1 H.2) (Nat.le_of_eq s)) l) (Nat.le_of_eq f)
  cases b with
  | true =>
    have ul : Upper ((p,true)::xs)=some p := by
      change lowerUpper p (Upper xs)=some p
      rw [u,lowerUpper,if_pos P]
    exact ⟨ul,rfl,add_sub _ _⟩
  | false =>
    have lo : Lower ((p,false)::xs)=p+1 := by
      change maxN (p+1) l=p+1
      unfold maxN
      rw [if_neg (Nat.not_le_of_lt (Nat.lt_succ_of_le Lp))]
    have e : p+H.2=hi := (Nat.add_assoc l H.1 H.2).trans ((congrArg (fun e=>l+e) s).trans f)
    have dcut : hi-(p+1)=H.2-1 := by
      cases w : H.2 with
      | zero =>
        have ll : H.1=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (split_order d).1 (Nat.le_of_eq w))
        have sd : H.1+H.2=d := s
        rw [ll,w] at sd
        have h := f
        change l+d=hi at h
        rw [←sd] at h
        exact False.elim (Nat.ne_of_lt a h)
      | succ k =>
        have j : p+1+k=hi := by
          rw [Nat.add_right_comm p 1 k]
          exact (congrArg (fun n=>p+n) w).symm.trans e
        rw [←j,add_sub]
        rfl
    exact ⟨u,lo,Eq.mpr (congrArg (fun k=>hi-k=H.2-1) lo) dcut⟩

inductive Trace : List Entry → Nat → List Entry → Prop
  | done (xs : List Entry) : Trace xs 0 xs
  | step {xs ys : List Entry} {q hi : Nat} (u : Upper xs=some hi)
      (a : Lower xs<hi) (b : Bool) :
      Trace (((balanced xs hi).1,b)::xs) q ys → Trace xs (q+1) ys

theorem query_budget (H q : Nat) (xs ys : List Entry) (hi : Nat)
    (u : Upper xs=some hi) (b : hi-Lower xs≤capacity H) (r : Trace xs q ys) :
    q≤H := by
  induction H generalizing xs ys hi q with
  | zero =>
    cases r with
    | done => exact Nat.le_refl _
    | @step xs ys q cap e a resp more =>
      have z : cap=hi := Option.some.inj (e.symm.trans u)
      have aa : Lower xs<hi := Nat.lt_of_lt_of_le a (Nat.le_of_eq z)
      have k := width_exact (Nat.le_of_lt aa)
      have s : hi-Lower xs=0 := Nat.eq_zero_of_le_zero b
      rw [s] at k
      exact False.elim (Nat.ne_of_lt aa k)
  | succ H ih =>
    cases r with
    | done => exact Nat.zero_le _
    | @step xs ys q cap e a resp more =>
      have k : hi=cap := Option.some.inj (u.symm.trans e)
      have t : cap-Lower xs≤capacity (H+1) := Nat.le_trans (Nat.le_of_eq (congrArg (fun n=>n-Lower xs) k.symm)) b
      let h := splitHalf (cap-Lower xs)
      let p := (balanced xs cap).1
      have l : h.1≤capacity H := left_half t
      have m : h.2-1≤capacity H := by
        have t := Nat.le_trans (split_order (cap-Lower xs)).2 (Nat.succ_le_succ l)
        cases z : h.2 with
        | zero => exact Nat.zero_le _
        | succ j => exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq z.symm) t)
      have U := update xs cap e a resp
      cases resp with
      | true =>
        have v : p-Lower ((p,true)::xs)≤capacity H :=
          Nat.le_trans (Nat.le_of_eq U.2.2) l
        exact Nat.succ_le_succ (ih q _ ys p U.1 v more)
      | false =>
        have v : cap-Lower ((p,false)::xs)≤capacity H :=
          Nat.le_trans (Nat.le_of_eq U.2.2) m
        exact Nat.succ_le_succ (ih q _ ys cap U.1 v more)

#print axioms update
#print axioms query_budget
end Rounds
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
