import SpikeCutoffRebuildRows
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




private def pairRow (f : Nat→Nat×Nat) (a : Nat) : Nat→List (Nat×Nat)
  | 0 => []
  | n+1 => f a :: pairRow f (a+1) n

private theorem pairRow_map (f : Nat→Nat×Nat) (g : Nat×Nat→Nat) (a n : Nat) :
    List.map g (pairRow f a n)=arrayRow (fun j=>g (f j)) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change g (f a)::List.map g (pairRow f (a+1) n)=g (f a)::arrayRow (fun j=>g (f j)) (a+1) n
    rw [ih]

private theorem array_agree (f g : Nat→Nat) (h : ∀ j,f j=g j) (a n : Nat) :
    arrayRow f a n=arrayRow g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change f a::arrayRow f (a+1) n=g a::arrayRow g (a+1) n
    rw [h,ih]

structure BackRows (H : Nat) where
  costs : Rows H
  picks : Rows H

def createBack (w : Nat→Nat) (U : Nat) : (H : Nat)→BackRows H
  | 0 =>
    let z := Rows.zero (arrayRow (fun _=>0) 0 (U+1))
    ⟨z,z⟩
  | 1 =>
    let old := createBack w U 0
    let z := arrayRow (fun _=>0) 0 (U+1)
    ⟨.next old.costs z,.next old.picks z⟩
  | d+2 =>
    let old := createBack w U (d+1)
    let row := pairRow (fun a=>
      let f := rowCandidate old.costs w a d
      let i := wChoice f id d
      (f i,i)) 0 (U+1)
    ⟨.next old.costs (List.map Prod.fst row),.next old.picks (List.map Prod.snd row)⟩

theorem back_costs (w : Nat→Nat) (U H : Nat) :
    (createBack w U H).costs=createRows w U H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    cases H with
    | zero => rfl
    | succ d =>
      let old := createBack w U (d+1)
      let f := fun a=>rowCandidate old.costs w a d
      let g := fun a=>rowCandidate (createRows w U (d+1)) w a d
      change Rows.next old.costs (List.map Prod.fst
        (pairRow (fun a=>(f a (wChoice (f a) id d),wChoice (f a) id d)) 0 (U+1)))=
        Rows.next (createRows w U (d+1)) (arrayRow (fun a=>wChoice id (g a) d) 0 (U+1))
      rw [pairRow_map]
      have z (a : Nat) : f a (wChoice (f a) id d)=wChoice id (g a) d := by
        unfold f g old
        rw [ih]
        exact mapped_choice id _ d
      rw [array_agree _ _ z,ih]

private theorem appended_candidate {H : Nat} (rows : Rows H) (row : List Nat)
    (w : Nat→Nat) (a d : Nat) (bound : d+1≤H) :
    wChoice (rowCandidate (Rows.next rows row) w a d) id d=
      wChoice (rowCandidate rows w a d) id d := by
  apply bounded_argmin
  intro i hi
  have l : i+1≠H+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_succ hi) bound))
  have r : d-i+1≠H+1 := Nat.ne_of_lt (Nat.lt_succ_of_le
    (Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) bound))
  unfold rowCandidate
  change ((if i+1=H+1 then _ else readRows rows a (i+1))+
    (if d-i+1=H+1 then _ else readRows rows (a+i+1) (d-i+1)))+mass w a (d+2)=_
  rw [if_neg l,if_neg r]

theorem stored_first (w : Nat→Nat) (U H a d : Nat) (atA : a≤U) (enough : d+2≤H) :
    readRows (createBack w U H).picks a (d+2)=
      wChoice (rowCandidate (createRows w U H) w a d) id d := by
  induction H with
  | zero => exact False.elim (Nat.not_succ_le_zero _ enough)
  | succ H ih =>
    cases H with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ enough))
    | succ h =>
      let old := createBack w U (h+1)
      let f := fun a=>rowCandidate old.costs w a h
      let pair := fun a=>(f a (wChoice (f a) id h),wChoice (f a) id h)
      let row := List.map Prod.snd (pairRow pair 0 (U+1))
      let prev := createRows w U (h+1)
      let newRow := arrayRow (fun a=>wChoice id (rowCandidate prev w a h) h) 0 (U+1)
      change (if d+2=h+2 then cell row a else readRows old.picks a (d+2))=
        wChoice (rowCandidate (Rows.next prev newRow) w a d) id d
      have b : d+1≤h+1 := Nat.le_of_succ_le_succ enough
      rw [appended_candidate prev newRow w a d b]
      by_cases same : d+2=h+2
      · rw [if_pos same]
        have e : d=h := Nat.succ.inj (Nat.succ.inj same)
        cases e
        unfold row pair
        rw [pairRow_map,arrayRow_exact _ 0 (U+1) a (Nat.lt_succ_of_le atA),Nat.zero_add]
        change wChoice (rowCandidate old.costs w a d) id d=
          wChoice (rowCandidate prev w a d) id d
        unfold old prev
        rw [back_costs]
      · rw [if_neg same]
        exact ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne enough same))

#print axioms back_costs
#print axioms stored_first
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
