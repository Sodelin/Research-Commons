import SpikeCutoffDirectRebuild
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




def meteredDirect {H : Nat} (rows : BackRows H) : (F : Nat)→Nat→Nat→Tree F×Nat
  | 0, a, _ => (.halt a,0)
  | _+1, a, 0 => (.halt a,0)
  | _+1, a, 1 => (.halt a,0)
  | F+1, a, d+2 =>
    let i := readRows rows.picks a (d+2)
    let l := meteredDirect rows F a (i+1)
    let r := meteredDirect rows F (a+i+1) (d-i+1)
    (.ask (a+i) l.1 r.1,l.2+r.2+1)

theorem metered_tree {H : Nat} (rows : BackRows H) (F a n : Nat) :
    (meteredDirect rows F a n).1=rebuildDirect rows F a n := by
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
        change Tree.ask (a+i) (meteredDirect rows F a (i+1)).1
          (meteredDirect rows F (a+i+1) (d-i+1)).1 =
          Tree.ask (a+i) (rebuildDirect rows F a (i+1)) (rebuildDirect rows F (a+i+1) (d-i+1))
        rw [ih,ih]

theorem metered_empty {H : Nat} (rows : BackRows H) (F a : Nat) :
    (meteredDirect rows F a 0).2=0 := by cases F <;> rfl

theorem exact_lookups (w : Nat→Nat) (U H F a n : Nat)
    (nz : 0<n) (window : a+n≤U) (fuel : n≤F+1) (ready : n≤H) :
    (meteredDirect (createBack w U H) F a n).2+1=n := by
  induction F generalizing a n with
  | zero => exact Nat.le_antisymm nz fuel
  | succ F ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ nz)
    | succ n =>
      cases n with
      | zero => rfl
      | succ d =>
        let r := createBack w U H
        let i := readRows r.picks a (d+2)
        let score := rowCandidate (createRows w U H) w a d
        have pick : i=wChoice score id d :=
          stored_first w U H a d (Nat.le_trans (Nat.le_add_right _ _) window) ready
        have hi : i≤d := pick.symm ▸ wChoice_valid score id d (fun j=>j≤d) (fun _ h=>h)
        have dm := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ fuel)
        have rm : d-i≤d := Nat.sub_le _ _
        have wsum := split_count hi
        have le : i+1≤d+2 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq wsum)
        have re : d-i+1≤d+2 := Nat.le_trans (Nat.succ_le_succ rm) (Nat.le_succ _)
        have endEq : (a+i+1)+(d-i+1)=a+(d+2) :=
          (Nat.add_assoc a (i+1) _).trans (congrArg (fun z=>a+z) wsum)
        let l := (meteredDirect r F a (i+1)).2
        let k := (meteredDirect r F (a+i+1) (d-i+1)).2
        have L : l+1=i+1 := ih a (i+1) (Nat.zero_lt_succ _)
          (Nat.le_trans (Nat.add_le_add_left le a) window)
          (Nat.succ_le_succ (Nat.le_trans hi dm)) (Nat.le_trans le ready)
        have R : k+1=d-i+1 := ih (a+i+1) (d-i+1) (Nat.zero_lt_succ _)
          (endEq.symm ▸ window)
          (Nat.succ_le_succ (Nat.le_trans rm dm)) (Nat.le_trans re ready)
        change (l+k+1)+1=d+2
        calc
          (l+k+1)+1 = ((l+1)+k)+1 := by rw [Nat.add_right_comm l k 1]
          _ = (l+1)+(k+1) := Nat.add_assoc _ _ _
          _ = (i+1)+(d-i+1) := by rw [L,R]
          _ = d+2 := wsum

#print axioms metered_tree
#print axioms metered_empty
#print axioms exact_lookups
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
