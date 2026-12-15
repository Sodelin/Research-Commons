import SpikeCutoffRationalClean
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


theorem wChoice_transport {T : Type} (f g : T→Nat) (x y : Nat→T) (d : Nat)
    (rank : ∀ u v, f u<f v ↔ g u<g v) (same : ∀ i, i≤d → x i=y i) :
    wChoice f x d=wChoice g y d := by
  induction d with
  | zero => exact same 0 (Nat.le_refl _)
  | succ d ih =>
    have prev := ih (fun i h=>same i (Nat.le_trans h (Nat.le_succ _)))
    have curr := same (d+1) (Nat.le_refl _)
    change (if f (x (d+1))<f (wChoice f x d) then x (d+1) else wChoice f x d)=
      (if g (y (d+1))<g (wChoice g y d) then y (d+1) else wChoice g y d)
    rw [prev,curr]
    by_cases q : f (y (d+1))<f (wChoice g y d)
    · rw [if_pos q,if_pos ((rank _ _).1 q)]
    · rw [if_neg q,if_neg (fun z=>q ((rank _ _).2 z))]

theorem wChoice_first {T : Type} (score : T→Nat) (x : Nat→T) (d : Nat) :
    ∃ i, i≤d ∧ wChoice score x d=x i ∧
      ∀ j, j<i → score (x i)<score (x j) := by
  induction d with
  | zero => exact ⟨0,Nat.le_refl _,rfl,fun j h=>False.elim (Nat.not_lt_zero j h)⟩
  | succ d ih =>
    change ∃ i, i≤d+1 ∧
      (if score (x (d+1))<score (wChoice score x d) then x (d+1) else wChoice score x d)=x i ∧
      ∀ j, j<i → score (x i)<score (x j)
    by_cases q : score (x (d+1))<score (wChoice score x d)
    · rw [if_pos q]
      exact ⟨d+1,Nat.le_refl _,rfl,fun j hj=>Nat.lt_of_lt_of_le q
        (wChoice_best score x d j (Nat.le_of_lt_succ hj))⟩
    · rw [if_neg q]
      obtain ⟨i,hi,e,h⟩ := ih
      exact ⟨i,Nat.le_trans hi (Nat.le_succ _),e,h⟩

theorem wsynth_same_stock (x y : Nat→Nat) (s t a n F : Nat) (sp : 0<s) (tp : 0<t)
    (same : SameWeights x y s t a n) : wsynth x F a n=wsynth y F a n := by
  induction F generalizing a n with
  | zero => rfl
  | succ F ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ d =>
        let n := d+2
        let ox := fun i=>Tree.ask (a+i) (wsynth x F a (i+1)) (wsynth x F (a+i+1) (d-i+1))
        let oy := fun i=>Tree.ask (a+i) (wsynth y F a (i+1)) (wsynth y F (a+i+1) (d-i+1))
        let f := fun (tree : Tree (F+1))=>weighted x tree a n
        let g := fun (tree : Tree (F+1))=>weighted y tree a n
        change wChoice f ox d=wChoice g oy d
        apply wChoice_transport f g ox oy d
        · intro u v
          have re := rank_invariant x y s t a n sp tp same v u
          exact ⟨fun b=>Nat.lt_of_not_ge (fun h=>Nat.not_le_of_lt b (re.2 h)),
            fun b=>Nat.lt_of_not_ge (fun h=>Nat.not_le_of_lt b (re.1 h))⟩
        · intro i hi
          have p := split_count hi
          have le : i+1≤n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq p)
          have e : (a+i+1)+(d-i+1)=a+n :=
            (Nat.add_assoc a (i+1) _).trans (congrArg (fun j=>a+j) p)
          have l := ih a (i+1) (fun j jl jh=>same j jl
            (Nat.lt_of_lt_of_le jh (Nat.add_le_add_left le a)))
          have r := ih (a+i+1) (d-i+1) (fun j jl jh=>same j
            (Nat.le_trans (Nat.le_add_right a (i+1)) jl) (e ▸ jh))
          unfold ox oy
          rw [l,r]

theorem wsynth_rational_same (q : Nat→RationalWeight) (y : Nat→Nat) (s a n F : Nat)
    (sp : 0<s) (hy : Represents y s q a n) :
    wsynth (compileWeights q a n) F a n=wsynth y F a n :=
  wsynth_same_stock _ _ _ s a n F (stock_positive q a n) sp
    (same_profile _ y _ s q a n (compile_exact q a n) hy)

def firstProbe {G : Nat} : Tree G→Option Nat
  | .halt _ => none
  | .ask p _ _ => some p

theorem root_probe_same (q : Nat→RationalWeight) (y : Nat→Nat) (s a n F : Nat)
    (sp : 0<s) (hy : Represents y s q a n) :
    firstProbe (wsynth (compileWeights q a n) F a n)=firstProbe (wsynth y F a n) :=
  congrArg firstProbe (wsynth_rational_same q y s a n F sp hy)

#print axioms wChoice_first
#print axioms wsynth_same_stock
#print axioms wsynth_rational_same
#print axioms root_probe_same
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
