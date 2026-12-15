import SpikeCutoffMinimum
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







def run (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => a::run (a+1) n

private theorem mem_split {x y : Nat} {xs : List Nat} (h : x ∈ y::xs) :
    x=y ∨ x∈xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem run_range (a n k : Nat) : k∈run a n ↔ a≤k ∧ k<a+n := by
  induction n generalizing a with
  | zero =>
    exact ⟨fun h=>False.elim (List.not_mem_nil h),fun h=>False.elim (Nat.not_lt_of_ge h.1 h.2)⟩
  | succ n ih =>
    have e : a+1+n=a+(n+1) := by rw [Nat.add_right_comm a 1 n]; rfl
    constructor
    · intro h
      cases mem_split h with
      | inl z =>
        exact z.symm ▸ ⟨Nat.le_refl a,Nat.lt_of_le_of_lt (Nat.le_add_right a n) (Nat.lt_succ_self _)⟩
      | inr z =>
        have x := (ih (a+1)).mp z
        exact ⟨Nat.le_trans (Nat.le_succ _) x.1,e ▸ x.2⟩
    intro h
    by_cases z : k=a
    · exact z.symm ▸ List.Mem.head _
    exact List.Mem.tail a ((ih (a+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun q=>z q.symm),e.symm ▸ h.2⟩)

theorem run_count (a n : Nat) : (run a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (a+1))

theorem run_unique (a n : Nat) : (run a n).Nodup := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    exact .cons (fun k p e=>Nat.not_lt_of_ge (e ▸ Nat.le_refl a) ((run_range (a+1) n k).mp p).1)
      (ih (a+1))

private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

private theorem sub_zero {a b : Nat} (h : a≤b) : a-b=0 := by
  induction b generalizing a with
  | zero => exact Nat.eq_zero_of_le_zero h
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_sub _
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

def finiteCandidates (xs : List Entry) (hi : Nat) : List Nat :=
  run (Lower xs) (hi+1-Lower xs)

def enumerate (xs : List Entry) : Option (List Nat) :=
  match Upper xs with
  | none => none
  | some hi => some (finiteCandidates xs hi)

theorem finite_exact (xs : List Entry) (hi k : Nat) (h : Upper xs=some hi) :
    k∈finiteCandidates xs hi ↔ Fits k xs := by
  have p : Lower xs≤hi+1 ∨ hi+1<Lower xs :=
    (Nat.lt_or_ge (hi+1) (Lower xs)).elim Or.inr Or.inl
  cases p with
  | inl q =>
    refine (run_range _ _ _).trans ?_
    change (Lower xs≤k ∧ k<Lower xs+(hi+1-Lower xs)) ↔ Fits k xs
    rw [width_exact q]
    exact ⟨fun r=>(interval_exact k xs).mpr ⟨r.1,Eq.mpr (congrArg (BoundAbove k) h) (Nat.le_of_lt_succ r.2)⟩,
      fun r=>let s := (interval_exact k xs).mp r
        ⟨s.1,Nat.lt_succ_of_le (Eq.mp (congrArg (BoundAbove k) h) s.2)⟩⟩
  | inr q =>
    have z := sub_zero (Nat.le_of_lt q)
    unfold finiteCandidates
    rw [z]
    refine ⟨fun r=>False.elim (List.not_mem_nil r),?_⟩
    intro r
    have s := (interval_exact k xs).mp r
    exact False.elim (Nat.not_lt_of_ge
      (Nat.le_trans s.1 (Nat.le_succ_of_le (Eq.mp (congrArg (BoundAbove k) h) s.2))) q)

theorem exact_count (xs : List Entry) (hi : Nat) :
    (finiteCandidates xs hi).length=hi+1-Lower xs ∧ (finiteCandidates xs hi).Nodup :=
  ⟨run_count _ _,run_unique _ _⟩

theorem unbounded_exact (xs : List Entry) (h : Upper xs=none) (k : Nat) :
    Fits k xs ↔ Lower xs≤k :=
  (interval_exact k xs).trans
    ⟨And.left,fun q=>⟨q,Eq.mpr (congrArg (BoundAbove k) h) True.intro⟩⟩

theorem arbitrary_many (xs : List Entry) (h : Upper xs=none) (n : Nat) :
    (run (Lower xs) n).length=n ∧ (run (Lower xs) n).Nodup ∧
      ∀ k, k∈run (Lower xs) n → Fits k xs :=
  ⟨run_count _ _,run_unique _ _,fun k q=>(unbounded_exact xs h k).mpr ((run_range _ _ _).mp q).1⟩

#print axioms sub_zero
#print axioms finite_exact
#print axioms exact_count
#print axioms unbounded_exact
#print axioms arbitrary_many
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
