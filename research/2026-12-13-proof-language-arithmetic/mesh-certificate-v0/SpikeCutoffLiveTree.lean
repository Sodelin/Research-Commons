import SpikeCutoffOptimalPlan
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
def Tree.record : {H : Nat} → Tree H → Nat → List Entry → List Entry
  | _, .halt _, _, xs => xs
  | _, .ask p yes no, k, xs =>
    if k≤p then yes.record k ((p,true)::xs)
    else no.record k ((p,false)::xs)

inductive Live (k : Nat) : List Entry → List Entry → Prop
  | done (xs : List Entry) (_ : Identifies k xs) : Live k xs xs
  | step {xs ys : List Entry} (hi p : Nat) (b : Bool)
      (_ : Upper xs=some hi) (_ : Lower xs≤p) (_ : p<hi)
      (_ : Fits k ((p,b)::xs)) :
      Live k ((p,b)::xs) ys → Live k xs ys

theorem update_yes (xs : List Entry) (p hi : Nat)
    (u : Upper xs=some hi) (h : p≤hi) :
    Lower ((p,true)::xs)=Lower xs ∧ Upper ((p,true)::xs)=some p := by
  refine ⟨rfl,?_⟩
  change lowerUpper p (Upper xs)=some p
  rw [u,lowerUpper,if_pos h]

theorem update_no (xs : List Entry) (p hi : Nat)
    (u : Upper xs=some hi) (h : Lower xs≤p) :
    Lower ((p,false)::xs)=p+1 ∧ Upper ((p,false)::xs)=some hi := by
  refine ⟨?_,u⟩
  change maxN (p+1) (Lower xs)=p+1
  unfold maxN
  rw [if_neg (Nat.not_le_of_lt (Nat.lt_succ_of_le h))]

theorem both_admissible (xs : List Entry) (p hi : Nat) (u : Upper xs=some hi)
    (l : Lower xs≤p) (r : p<hi) :
    Fits (Lower xs) ((p,true)::xs) ∧ Fits (p+1) ((p,false)::xs) := by
  have y := update_yes xs p hi u (Nat.le_of_lt r)
  have n := update_no xs p hi u l
  exact ⟨(interval_exact _ _).mpr ⟨Nat.le_of_eq y.1,Eq.mpr
      (congrArg (BoundAbove (Lower xs)) y.2) l⟩,
    (interval_exact _ _).mpr ⟨Nat.le_of_eq n.1,Eq.mpr
      (congrArg (BoundAbove (p+1)) n.2) r⟩⟩

theorem finished {k : Nat} {xs ys : List Entry} (h : Live k xs ys) : Identifies k ys := by
  induction h with
  | done _ h => exact h
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem synth_live (H a d k : Nat) (xs : List Entry) (l : Lower xs=a)
    (u : Upper xs=some (a+d)) (c : d≤capacity H) (fit : Fits k xs) :
    Live k xs ((synth H a d).record k xs) := by
  induction H generalizing a d xs with
  | zero =>
    have z : d=0 := Nat.eq_zero_of_le_zero c
    have v : Upper xs=some a := u.trans (congrArg some (congrArg (fun n=>a+n) z))
    have uid := (coincident a xs).mpr ⟨l,v⟩
    have e := uid.2 k fit
    exact e.symm ▸ Live.done xs uid
  | succ H ih =>
    cases d with
    | zero =>
      have uid := (coincident a xs).mpr ⟨l,u⟩
      have e := uid.2 k fit
      exact e.symm ▸ Live.done xs uid
    | succ d =>
      let h := splitHalf d
      let p := a+h.1
      have cs := child_bound (Nat.le_of_succ_le_succ c)
      have s : h.1+h.2=d := split_sum d
      have er : p+1+h.2=a+(d+1) := by
        change a+h.1+1+h.2 = a+(d+1)
        rw [Nat.add_assoc a h.1 1,Nat.add_assoc a (h.1+1) h.2,
          Nat.add_right_comm h.1 1 h.2,s]
      have pl : Lower xs≤p := Nat.le_trans (Nat.le_of_eq l) (Nat.le_add_right a h.1)
      have ph : p<a+(d+1) := Nat.add_lt_add_left
        (Nat.lt_succ_of_le (s ▸ Nat.le_add_right h.1 h.2)) a
      change Live k xs (if k≤p then (synth H a h.1).record k ((p,true)::xs)
        else (synth H (p+1) h.2).record k ((p,false)::xs))
      by_cases q : k≤p
      · rw [if_pos q]
        have e := update_yes xs p (a+(d+1)) u (Nat.le_of_lt ph)
        have w : Fits k ((p,true)::xs) :=
          (fits_cons k p true xs).mpr ⟨⟨fun _=>q,fun _=>rfl⟩,fit⟩
        exact .step _ p true u pl ph w (ih a h.1 _ (e.1.trans l) e.2 cs.1 w)
      rw [if_neg q]
      have e := update_no xs p (a+(d+1)) u pl
      have w : Fits k ((p,false)::xs) :=
        (fits_cons k p false xs).mpr ⟨⟨fun x=>False.elim (Bool.noConfusion x),
          fun v=>False.elim (q v)⟩,fit⟩
      exact .step _ p false u pl ph w (ih (p+1) h.2 _ e.1 (e.2.trans (congrArg some er.symm)) cs.2 w)

#print axioms both_admissible
#print axioms synth_live
#print axioms finished
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
