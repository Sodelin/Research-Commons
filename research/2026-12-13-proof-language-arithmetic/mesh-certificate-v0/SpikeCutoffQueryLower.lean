import SpikeCutoffRounds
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

inductive Tree : Nat → Type where
  | halt {H : Nat} (guess : Nat) : Tree H
  | ask {H : Nat} (p : Nat) (yes no : Tree H) : Tree (H+1)

def Tree.out : {H : Nat} → Tree H → Nat → Nat
  | _, .halt g, _ => g
  | _, .ask p y n, k => if k≤p then Tree.out y k else Tree.out n k

def Correct {H : Nat} (t : Tree H) (a d : Nat) :=
  ∀ k, a≤k → k≤a+d → t.out k=k

private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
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

theorem necessary {H : Nat} (t : Tree H) (a d : Nat) (h : Correct t a d) :
    d≤capacity H := by
  induction t generalizing a d with
  | halt g =>
    have q := (h a (Nat.le_refl _) (Nat.le_add_right _ _)).symm.trans
      (h (a+d) (Nat.le_add_right _ _) (Nat.le_refl _))
    have e : 0=d := cancel q
    exact e ▸ Nat.zero_le _
  | @ask H p yes no iy iy' =>
    have keep {n : Nat} (g : n≤capacity H) : n≤capacity (H+1) :=
      Nat.le_trans g (Nat.le_succ_of_le (Nat.le_add_right _ _))
    by_cases l : p<a
    · apply keep (iy' a d ?_)
      intro k b e
      have z := h k b e
      change (if k≤p then yes.out k else no.out k)=k at z
      rw [if_neg (Nat.not_le_of_lt (Nat.lt_of_lt_of_le l b))] at z
      exact z
    by_cases r : a+d≤p
    · apply keep (iy a d ?_)
      intro k b e
      have z := h k b e
      change (if k≤p then yes.out k else no.out k)=k at z
      rw [if_pos (Nat.le_trans e r)] at z
      exact z
    let left := p-a
    let right := a+d-(p+1)
    have el : a+left=p := width_exact (Nat.le_of_not_lt l)
    have er : p+1+right=a+d := width_exact (Nat.lt_of_not_ge r)
    have masses : left+right+1=d := by
      apply cancel (a:=a)
      have z : a + (left+right+1) = p+1+right :=
        calc
          a + (left+right+1) = a+(left+1+right) := congrArg (Nat.add a) (Nat.add_right_comm left right 1)
          _ = (a+left+1)+right := (Nat.add_assoc a (left+1) right).symm.trans (congrArg (fun n=>n+right) (Nat.add_assoc a left 1).symm)
          _ = _ := by rw [el]
      exact z.trans er
    have Lfit : Correct yes a left := by
      intro k b e
      have kp := Nat.le_trans e (Nat.le_of_eq el)
      have z := h k b (Nat.le_trans kp (Nat.le_of_lt (Nat.lt_of_not_ge r)))
      change (if k≤p then yes.out k else no.out k)=k at z
      rw [if_pos kp] at z
      exact z
    have Rfit : Correct no (p+1) right := by
      intro k b e
      have z := h k (Nat.le_trans (Nat.le_of_not_lt l) (Nat.le_trans (Nat.le_succ _) b))
        (Nat.le_trans e (Nat.le_of_eq er))
      change (if k≤p then yes.out k else no.out k)=k at z
      rw [if_neg (Nat.not_le_of_lt b)] at z
      exact z
    exact masses ▸ Nat.succ_le_succ (Nat.add_le_add (iy a left Lfit) (iy' (p+1) right Rfit))

theorem receipt_lower {H : Nat} (t : Tree H) (xs : List Entry) (hi : Nat)
    (u : Upper xs=some hi) (a : Lower xs≤hi) (h : ∀ k,Fits k xs → t.out k=k) :
    hi-Lower xs≤capacity H := by
  apply necessary t (Lower xs) (hi-Lower xs)
  intro k l r
  have v := Nat.le_trans r (Nat.le_of_eq (width_exact a))
  exact h k ((interval_exact k xs).mpr ⟨l,Eq.mpr (congrArg (BoundAbove k) u) v⟩)

theorem impossible {H : Nat} (t : Tree H) (xs : List Entry) (hi : Nat)
    (u : Upper xs=some hi) (a : Lower xs≤hi) (b : capacity H<hi-Lower xs) :
    ¬(∀ k,Fits k xs → t.out k=k) :=
  fun h=>Nat.not_lt_of_ge (receipt_lower t xs hi u a h) b

#print axioms necessary
#print axioms receipt_lower
#print axioms impossible
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
