import SpikeLadderFuelRoundtrip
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

def Fits (k : Nat) (xs : List Entry) :=
  ∀ e : Entry, e∈xs → (e.2=true ↔ k≤e.1)

def Identifies (k : Nat) (xs : List Entry) :=
  Fits k xs ∧ ∀ j, Fits j xs → j=k

def Boundary : Nat → List Entry → Prop
  | 0,xs => (0,true) ∈ xs
  | k+1,xs => (k+1,true)∈xs ∧ (k,false)∈xs

private theorem mem_split {x y : Entry} {xs : List Entry} (h : x ∈ y::xs) :
    x=y ∨ x∈xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

def memReceipt (e : Entry) : (xs : List Entry) → Decidable (e∈xs)
  | [] => isFalse List.not_mem_nil
  | z::zs =>
    if h : e=z then isTrue (h.symm ▸ List.Mem.head zs) else
      match memReceipt e zs with
      | isTrue w => isTrue (List.Mem.tail z w)
      | isFalse w => isFalse (fun j=>(mem_split j).elim h w)

theorem upper_alternative {k : Nat} {xs : List Entry} (h : Fits k xs) (missing : (k,true)∉xs) :
    Fits (k+1) xs := by
  rintro ⟨j,b⟩ m
  have w := h (j,b) m
  constructor
  · intro s
    have p := w.mp s
    have n : j≠k := fun e=>missing (e ▸ s ▸ m)
    exact Nat.lt_of_le_of_ne p (fun e=>n e.symm)
  exact fun r=>w.mpr (Nat.le_trans (Nat.le_succ _) r)

theorem lower_alternative {k : Nat} {xs : List Entry} (h : Fits (k+1) xs) (missing : (k,false)∉xs) :
    Fits k xs := by
  rintro ⟨j,b⟩ m
  have w := h (j,b) m
  constructor
  · exact fun g=>Nat.le_trans (Nat.le_succ _) (w.mp g)
  intro r
  cases Nat.lt_or_ge k j with
  | inr a =>
    have q := Nat.le_antisymm a r
    cases b with
    | false => exact False.elim (missing (q ▸ m))
    | true => rfl
  | inl a => exact w.mpr a

theorem identify_iff (k : Nat) (xs : List Entry) (fit : Fits k xs) :
    Identifies k xs ↔ Boundary k xs := by
  constructor
  · intro g
    have hi : (k,true)∈xs := by
      cases memReceipt (k,true) xs with
      | isTrue h => exact h
      | isFalse h => exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self k) (g.2 (k+1) (upper_alternative fit h)).symm)
    cases k with
    | zero => exact hi
    | succ k =>
      refine ⟨hi,?_⟩
      cases memReceipt (k,false) xs with
      | isTrue h => exact h
      | isFalse h => exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self k) (g.2 k (lower_alternative fit h)))
  intro h
  refine ⟨fit,?_⟩
  intro j w
  cases k with
  | zero => exact Nat.eq_zero_of_le_zero ((w (0,true) h).mp rfl)
  | succ k =>
    have x := (w (k+1,true) h.1).mp rfl
    have z := Nat.lt_of_not_ge (fun y=>Bool.noConfusion ((w (k,false) h.2).mpr y))
    exact Nat.le_antisymm x z

theorem actual_fits (c : Segment L) {k : Nat} (h : c.First k)
    (xs : List Entry) (s : c.SoundEntries xs) : Fits k xs := by
  induction xs with
  | nil => exact fun e m=>False.elim (List.not_mem_nil m)
  | cons z xs ih =>
    obtain ⟨i,b⟩ := z
    intro e m
    cases mem_split m with
    | inl w =>
      cases w
      exact ⟨fun v=>Nat.le_of_not_lt (fun n=>h.2 i n (s.1.mp v)),
        fun q=>s.1.mpr (c.strict_persists q h.1)⟩
    | inr q => exact ih s.2 e q

#print axioms upper_alternative
#print axioms lower_alternative
#print axioms identify_iff
#print axioms actual_fits
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
