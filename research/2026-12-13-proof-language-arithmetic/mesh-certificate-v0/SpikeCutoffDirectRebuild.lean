import SpikeCutoffBackRows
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




def rebuildDirect {H : Nat} (rows : BackRows H) : (F : Nat)→Nat→Nat→Tree F
  | 0, a, _ => .halt a
  | _+1, a, 0 => .halt a
  | _+1, a, 1 => .halt a
  | F+1, a, d+2 =>
    let i := readRows rows.picks a (d+2)
    .ask (a+i) (rebuildDirect rows F a (i+1)) (rebuildDirect rows F (a+i+1) (d-i+1))

theorem direct_same (w : Nat→Nat) (U H F a n : Nat)
    (window : a+n≤U) (ready : n≤H) :
    rebuildDirect (createBack w U H) F a n=rebuildRows (createRows w U H) w F a n := by
  induction F generalizing a n with
  | zero => rfl
  | succ F ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ d =>
        let x := createBack w U H
        let y := createRows w U H
        let score := rowCandidate y w a d
        let i := wChoice score id d
        have hi : i≤d := wChoice_valid score id d (fun j=>j≤d) (fun _ z=>z)
        have l : i+1≤d+2 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (split_count hi))
        have r : d-i+1≤d+2 := Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) (Nat.le_succ _)
        have e : (a+i+1)+(d-i+1)=a+(d+2) :=
          (Nat.add_assoc a (i+1) _).trans (congrArg (fun z=>a+z) (split_count hi))
        have q : readRows x.picks a (d+2)=i :=
          stored_first w U H a d (Nat.le_trans (Nat.le_add_right _ _) window) ready
        let j := readRows x.picks a (d+2)
        change Tree.ask (a+j) (rebuildDirect x F a (j+1))
          (rebuildDirect x F (a+j+1) (d-j+1))=
          Tree.ask (a+i) (rebuildRows y w F a (i+1)) (rebuildRows y w F (a+i+1) (d-i+1))
        have eq : j=i := q
        rw [eq,ih a (i+1) (Nat.le_trans (Nat.add_le_add_left l a) window) (Nat.le_trans l ready),
          ih (a+i+1) (d-i+1) (e.symm ▸ window) (Nat.le_trans r ready)]

theorem direct_optimal (w : Nat→Nat) (U H F a n : Nat)
    (window : a+n≤U) (enough : n≤F+1) (ready : n≤H) :
    CorrectN (rebuildDirect (createBack w U H) F a n) a n ∧
      ∀ {G : Nat} (t : Tree G), CorrectN t a n →
        weighted w (rebuildDirect (createBack w U H) F a n) a n≤weighted w t a n := by
  rw [direct_same w U H F a n window ready]
  exact ⟨rebuilt_correct w U H F a n window enough ready,
    fun t h=>rebuilt_optimal w U H F a n window enough ready t h⟩

#print axioms direct_same
#print axioms direct_optimal
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
