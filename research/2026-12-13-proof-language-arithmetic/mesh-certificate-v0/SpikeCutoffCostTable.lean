import SpikeCutoffStockInvariant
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

private theorem split_count {i d : Nat} (h : i≤d) : (i+1)+(d-i+1)=d+2 := by
  rw [Nat.add_succ,Nat.add_right_comm i 1 (d-i),width h]


def arrayRow (f : Nat→Nat) (a : Nat) : Nat→List Nat
  | 0 => []
  | n+1 => f a :: arrayRow f (a+1) n

def cell (xs : List Nat) (i : Nat) : Nat :=
  match xs,i with
  | [],_ => 0
  | x::_,0 => x
  | _::xs,i+1 => cell xs i

theorem arrayRow_exact (f : Nat→Nat) (a n i : Nat) (h : i<n) :
    cell (arrayRow f a n) i=f (a+i) := by
  induction n generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change cell (arrayRow f (a+1) n) i=f (a+(i+1))
      rw [ih (a+1) i (Nat.lt_of_succ_lt_succ h),Nat.add_right_comm a 1 i]; rfl

inductive Rows : Nat→Type where
  | zero : List Nat→Rows 0
  | next {H : Nat} : Rows H→List Nat→Rows (H+1)

def readRows {H : Nat} (rows : Rows H) (a n : Nat) : Nat :=
  match rows with
  | .zero row => cell row a
  | @Rows.next h tail row => if n=h+1 then cell row a else readRows tail a n

def createRows (w : Nat→Nat) (U : Nat) : (H : Nat)→Rows H
  | 0 => .zero (arrayRow (fun _=>0) 0 (U+1))
  | 1 => .next (createRows w U 0) (arrayRow (fun _=>0) 0 (U+1))
  | d+2 => let prev := createRows w U (d+1)
    .next prev (arrayRow (fun a=>wChoice id (fun i=>
      (readRows prev a (i+1)+readRows prev (a+i+1) (d-i+1))+mass w a (d+2)) d) 0 (U+1))

private theorem score_choice {T : Type} (f : T→Nat) (o : Nat→T) (d : Nat) :
    f (wChoice f o d)=wChoice id (fun i=>f (o i)) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change f (if f (o (d+1))<f (wChoice f o d) then o (d+1) else wChoice f o d)=
      (if f (o (d+1))<wChoice id (fun i=>f (o i)) d then f (o (d+1)) else wChoice id (fun i=>f (o i)) d)
    rw [←ih]
    by_cases q : f (o (d+1))<f (wChoice f o d)
    · rw [if_pos q,if_pos q]
    · rw [if_neg q,if_neg q]

def optimumScore (w : Nat→Nat) (a n : Nat) : Nat :=
  weighted w (wsynth w n a n) a n

private theorem fuel_same (w : Nat→Nat) (a n H : Nat) (enough : n≤H+1) :
    weighted w (wsynth w H a n) a n=optimumScore w a n :=
  Nat.le_antisymm
    (wsynth_optimal w _ H a n enough (wsynth_correct w n a n (Nat.le_succ _)))
    (wsynth_optimal w _ n a n (Nat.le_succ _) (wsynth_correct w H a n enough))

theorem optimum_step (w : Nat→Nat) (a d : Nat) :
    optimumScore w a (d+2)=wChoice id (fun i=>
      (optimumScore w a (i+1)+optimumScore w (a+i+1) (d-i+1))+mass w a (d+2)) d := by
  let o := fun i=>Tree.ask (a+i) (wsynth w (d+1) a (i+1)) (wsynth w (d+1) (a+i+1) (d-i+1))
  let f := fun (t : Tree (d+2))=>weighted w t a (d+2)
  change f (wChoice f o d)=_
  rw [score_choice f o d]
  apply wChoice_transport id id _ _ d (fun _ _=>Iff.rfl)
  intro i hi
  have sum := split_count hi
  have p := weighted_split w (a+i) (wsynth w (d+1) a (i+1))
    (wsynth w (d+1) (a+i+1) (d-i+1)) a (i+1) (d-i+1) (Nat.add_succ a i)
  rw [sum] at p
  change weighted w (o i) a (d+2)=_
  change weighted w (o i) a (d+2)=_ at p
  rw [p,fuel_same w a (i+1) (d+1) (Nat.succ_le_succ (Nat.le_trans hi (Nat.le_succ _))),
    fuel_same w (a+i+1) (d-i+1) (d+1)
      (Nat.succ_le_succ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _)))]

theorem table_exact (w : Nat→Nat) (U H a n : Nat) (h : n≤H) (window : a+n≤U) :
    readRows (createRows w U H) a n=optimumScore w a n := by
  induction H generalizing a n with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    exact (arrayRow_exact (fun _=>0) 0 (U+1) a (Nat.lt_succ_of_le window))
  | succ H ih =>
    by_cases e : n=H+1
    · cases e
      cases H with
      | zero =>
        change (if 1=1 then cell (arrayRow (fun _=>0) 0 (U+1)) a else 0)=optimumScore w a 1
        rw [if_pos rfl,arrayRow_exact (fun _=>0) 0 (U+1) a
          (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ a) window))]
        rfl
      | succ d =>
        let row := fun b=>wChoice id (fun i=>
          (readRows (createRows w U (d+1)) b (i+1)+
            readRows (createRows w U (d+1)) (b+i+1) (d-i+1))+mass w b (d+2)) d
        change (if d+2=d+2 then cell (arrayRow row 0 (U+1)) a else _)=optimumScore w a (d+2)
        rw [if_pos rfl,arrayRow_exact row 0 (U+1) a
          (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a (d+2)) window)),Nat.zero_add,optimum_step]
        unfold row
        apply wChoice_transport id id _ _ d (fun _ _=>Iff.rfl)
        intro i hi
        have whole := split_count hi
        have le : i+1≤d+2 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq whole)
        rw [ih a (i+1) (Nat.succ_le_succ hi) (Nat.le_trans (Nat.add_le_add_left le _) window),
          ih (a+i+1) (d-i+1) (Nat.succ_le_succ (Nat.sub_le _ _))
            (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc a (i+1) _).trans
              (congrArg (fun z=>a+z) whole))) window)]
    · have lesser : n≤H := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e)
      cases H with
      | zero =>
        change (if n=1 then _ else readRows (createRows w U 0) a n)=_
        rw [if_neg e]
        exact ih a n lesser window
      | succ H =>
        change (if n=H+2 then _ else readRows (createRows w U (H+1)) a n)=_
        rw [if_neg e]
        exact ih a n lesser window

#print axioms arrayRow_exact
#print axioms optimum_step
#print axioms table_exact
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
