import SpikeCutoffCostTable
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



theorem mapped_choice {T : Type} (f : T→Nat) (o : Nat→T) (d : Nat) :
    o (wChoice (fun i=>f (o i)) id d)=wChoice f o d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change o (if f (o (d+1))<f (o (wChoice (fun i=>f (o i)) id d))
      then d+1 else wChoice (fun i=>f (o i)) id d)=
      (if f (o (d+1))<f (wChoice f o d) then o (d+1) else wChoice f o d)
    rw [←ih]
    by_cases q : f (o (d+1))<f (o (wChoice (fun i=>f (o i)) id d))
    · rw [if_pos q,if_pos q]
    · rw [if_neg q,if_neg q]

theorem bounded_argmin (f g : Nat→Nat) (d : Nat) (eq : ∀ i, i≤d → f i=g i) :
    wChoice f id d=wChoice g id d := by
  obtain ⟨i,hi,ei,li⟩ := wChoice_first f id d
  obtain ⟨j,hj,ej,lj⟩ := wChoice_first g id d
  change wChoice f id d=i at ei
  change wChoice g id d=j at ej
  rw [ei,ej]
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro bad
    have z := li j bad
    have q := wChoice_best g id d i hi
    rw [ej] at q
    change g j≤g i at q
    rw [←eq i hi,←eq j hj] at q
    exact Nat.not_lt_of_ge q z
  · apply Nat.le_of_not_lt
    intro bad
    have z := lj i bad
    have q := wChoice_best f id d j hj
    rw [ei] at q
    change f i≤f j at q
    rw [eq i hi,eq j hj] at q
    exact Nat.not_lt_of_ge q z

def rowCandidate {H : Nat} (rows : Rows H) (w : Nat→Nat) (a d : Nat) : Nat→Nat :=
  let m := mass w a (d+2)
  fun i=>(readRows rows a (i+1)+readRows rows (a+i+1) (d-i+1))+m

def rebuildRows {H : Nat} (rows : Rows H) (w : Nat→Nat) : (G : Nat)→Nat→Nat→Tree G
  | 0, a, _ => .halt a
  | _+1, a, 0 => .halt a
  | _+1, a, 1 => .halt a
  | G+1, a, d+2 =>
    let i := wChoice (rowCandidate rows w a d) id d
    .ask (a+i) (rebuildRows rows w G a (i+1)) (rebuildRows rows w G (a+i+1) (d-i+1))

private theorem fuel_same (w : Nat→Nat) (a n H : Nat) (enough : n≤H+1) :
    weighted w (wsynth w H a n) a n=optimumScore w a n :=
  Nat.le_antisymm
    (wsynth_optimal w _ H a n enough (wsynth_correct w n a n (Nat.le_succ _)))
    (wsynth_optimal w _ n a n (Nat.le_succ _) (wsynth_correct w H a n enough))

theorem rebuilt_same (w : Nat→Nat) (U H F a n : Nat)
    (window : a+n≤U) (enough : n≤F+1) (ready : n≤H) :
    rebuildRows (createRows w U H) w F a n=wsynth w F a n := by
  induction F generalizing a n with
  | zero => rfl
  | succ F ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ d =>
        let rows := createRows w U H
        let fs := rowCandidate rows w a d
        let o := fun i=>Tree.ask (a+i) (wsynth w F a (i+1)) (wsynth w F (a+i+1) (d-i+1))
        let f := fun (tree : Tree (F+1))=>weighted w tree a (d+2)
        let i := wChoice fs id d
        have hi : i≤d := wChoice_valid fs id d (fun j=>j≤d) (fun _ z=>z)
        have bounds (j : Nat) (hj : j≤d) :
            a+(j+1)≤U ∧ (a+j+1)+(d-j+1)≤U := by
          have s := split_count hj
          have b : j+1≤d+2 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq s)
          exact ⟨Nat.le_trans (Nat.add_le_add_left b a) window,
            Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc a (j+1) _).trans
              (congrArg (fun z=>a+z) s))) window⟩
        have hm : d≤F := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ enough)
        have hd : d+1≤H := Nat.le_trans (Nat.le_succ _) ready
        have jl (j : Nat) (h : j≤d) : j+1≤H := Nat.le_trans (Nat.succ_le_succ h) hd
        have jr (j : Nat) : d-j+1≤H := Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) hd
        have sc (j : Nat) (hj : j≤d) : fs j=f (o j) := by
          have s := split_count hj
          have p := weighted_split w (a+j) (wsynth w F a (j+1))
            (wsynth w F (a+j+1) (d-j+1)) a (j+1) (d-j+1) (Nat.add_succ a j)
          rw [s] at p
          change f (o j)=_ at p
          have a₁ := table_exact w U H a (j+1) (jl j hj) (bounds j hj).1
          have a₂ := table_exact w U H (a+j+1) (d-j+1) (jr j) (bounds j hj).2
          unfold fs rowCandidate rows
          rw [p,a₁,a₂,fuel_same w a (j+1) F (Nat.succ_le_succ (Nat.le_trans hj hm)),
            fuel_same w (a+j+1) (d-j+1) F (Nat.succ_le_succ (Nat.le_trans (Nat.sub_le _ _) hm))]
        have pick : i=wChoice (fun j=>f (o j)) id d := bounded_argmin fs _ d sc
        have l := ih a (i+1) (bounds i hi).1 (Nat.succ_le_succ (Nat.le_trans hi hm)) (jl i hi)
        have r := ih (a+i+1) (d-i+1) (bounds i hi).2
          (Nat.succ_le_succ (Nat.le_trans (Nat.sub_le _ _) hm)) (jr i)
        change Tree.ask (a+i) (rebuildRows rows w F a (i+1))
          (rebuildRows rows w F (a+i+1) (d-i+1))=wChoice f o d
        rw [l,r]
        change o i=wChoice f o d
        rw [pick,mapped_choice f o d]

theorem rebuilt_correct (w : Nat→Nat) (U H F a n : Nat)
    (window : a+n≤U) (enough : n≤F+1) (ready : n≤H) :
    CorrectN (rebuildRows (createRows w U H) w F a n) a n := by
  rw [rebuilt_same w U H F a n window enough ready]
  exact wsynth_correct w F a n enough

theorem rebuilt_optimal (w : Nat→Nat) (U H F a n : Nat)
    (window : a+n≤U) (enough : n≤F+1) (ready : n≤H) {G : Nat}
    (other : Tree G) (correct : CorrectN other a n) :
    weighted w (rebuildRows (createRows w U H) w F a n) a n≤weighted w other a n := by
  rw [rebuilt_same w U H F a n window enough ready]
  exact wsynth_optimal w other F a n enough correct

#print axioms bounded_argmin
#print axioms rebuilt_same
#print axioms rebuilt_correct
#print axioms rebuilt_optimal
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
