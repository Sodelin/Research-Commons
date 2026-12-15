import SpikeCutoffCardinality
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








def pivot (xs : List Entry) (l : Nat) := Lower xs+l

def branches (xs : List Entry) (l r : Nat) : List Nat × List Nat :=
  (run (Lower xs) (l+1),run (pivot xs l+1) r)

theorem branch_yes (xs : List Entry) (l r k : Nat)
    (h : Upper xs=some (Lower xs+(l+r))) :
    k∈(branches xs l r).1 ↔ Fits k ((pivot xs l,true)::xs) := by
  let a := Lower xs
  refine (run_range a (l+1) k).trans ((fits_cons k (pivot xs l) true xs).trans ?_).symm
  constructor
  · intro t
    exact ⟨((interval_exact k xs).mp t.2).1,Nat.lt_succ_of_le (t.1.mp rfl)⟩
  intro t
  have v : k≤a+l := Nat.le_of_lt_succ t.2
  have j : k≤a+(l+r) := Nat.le_trans v (Nat.add_le_add_left (Nat.le_add_right l r) a)
  exact ⟨⟨fun _=>v,fun _=>rfl⟩,(interval_exact k xs).mpr
    ⟨t.1,Eq.mpr (congrArg (BoundAbove k) h) j⟩⟩

theorem branch_no (xs : List Entry) (l r k : Nat)
    (h : Upper xs=some (Lower xs+(l+r))) :
    k∈(branches xs l r).2 ↔ Fits k ((pivot xs l,false)::xs) := by
  let a := Lower xs
  let p := pivot xs l
  have rw₁ : p+1+r=a+(l+r)+1 := by
    change a+l+1+r = a+(l+r)+1
    rw [Nat.add_assoc a l 1,Nat.add_assoc a (l+1) r,Nat.add_right_comm l 1 r,Nat.add_assoc a (l+r) 1]
  refine (run_range (p+1) r k).trans ((fits_cons k p false xs).trans ?_).symm
  constructor
  · intro t
    have u := (interval_exact k xs).mp t.2
    have o : k≤a+(l+r) := Eq.mp (congrArg (BoundAbove k) h) u.2
    exact ⟨Nat.lt_of_not_ge (fun q=>Bool.noConfusion (t.1.mpr q)),
      rw₁.symm ▸ Nat.lt_succ_of_le o⟩
  intro t
  have g : k≤a+(l+r) := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le t.2 (Nat.le_of_eq rw₁))
  exact ⟨⟨fun q=>False.elim (Bool.noConfusion q),fun q=>False.elim (Nat.not_lt_of_ge q t.1)⟩,
    (interval_exact k xs).mpr ⟨Nat.le_trans (Nat.le_add_right a l) (Nat.le_trans (Nat.le_succ p) t.1),
      Eq.mpr (congrArg (BoundAbove k) h) g⟩⟩

theorem branch_counts (xs : List Entry) (l r : Nat) :
    (branches xs l r).1.length=l+1 ∧ (branches xs l r).2.length=r ∧
    (branches xs l r).1.Nodup ∧ (branches xs l r).2.Nodup :=
  ⟨run_count _ _,run_count _ _,run_unique _ _,run_unique _ _⟩

def balanced (xs : List Entry) (hi : Nat) : Nat × (List Nat × List Nat) :=
  let h := splitHalf (hi-Lower xs)
  (pivot xs h.1,branches xs h.1 h.2)

private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

theorem balanced_exact (xs : List Entry) (hi k : Nat)
    (u : Upper xs=some hi) (a : Lower xs≤hi) :
    (k∈(balanced xs hi).2.1 ↔ Fits k (((balanced xs hi).1,true)::xs)) ∧
    (k∈(balanced xs hi).2.2 ↔ Fits k (((balanced xs hi).1,false)::xs)) := by
  let h := splitHalf (hi-Lower xs)
  have e : Lower xs+(h.1+h.2)=hi :=
    (congrArg (fun x=>Lower xs+x) (split_sum (hi-Lower xs))).trans (width_exact a)
  exact ⟨branch_yes xs h.1 h.2 k (u.trans (congrArg some e.symm)),
    branch_no xs h.1 h.2 k (u.trans (congrArg some e.symm))⟩

theorem balanced_minimax (xs : List Entry) (hi : Nat)
    (l r : Nat) (d : l+r=hi-Lower xs) :
    let h := splitHalf (hi-Lower xs)
    (balanced xs hi).2.1.length = h.1+1 ∧ (balanced xs hi).2.2.length≤h.1+1 ∧
      (h.1+1≤(branches xs l r).1.length ∨ h.1+1≤(branches xs l r).2.length) := by
  let H := splitHalf (hi-Lower xs)
  have ord := split_order (hi-Lower xs)
  have eq : H.1+H.2 = l+r := (split_sum _).trans d.symm
  refine ⟨run_count _ _,Nat.le_trans (Nat.le_of_eq (run_count _ _)) ord.2,?_⟩
  cases Nat.lt_or_ge l H.1 with
  | inr p => exact .inl (Nat.le_trans (Nat.succ_le_succ p) (Nat.le_of_eq (run_count _ _).symm))
  | inl p =>
    have res : H.1+1≤r := Nat.le_of_not_lt (fun q=>
      Nat.not_lt_of_ge (Nat.le_of_eq eq)
        (Nat.add_lt_add_of_lt_of_le p (Nat.le_trans (Nat.le_of_lt_succ q) ord.1)))
    exact .inr (Nat.le_trans res (Nat.le_of_eq (run_count _ _).symm))

#print axioms branch_yes
#print axioms branch_no
#print axioms branch_counts
#print axioms balanced_exact
#print axioms balanced_minimax
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
