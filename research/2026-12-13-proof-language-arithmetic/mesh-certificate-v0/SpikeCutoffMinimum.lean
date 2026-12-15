import SpikeCutoffActual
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






def EvidenceSize : Nat → Nat
  | 0 => 1
  | _+1 => 2

private theorem single_elim {x y : Entry} (m : x∈[y]) : x=y := by
  cases m with
  | head => rfl
  | tail _ h => exact False.elim (List.not_mem_nil h)

theorem one_receipt (k : Nat) (e : Entry) :
    Identifies k [e] ↔ k=0 ∧ e=(0,true) := by
  constructor
  · intro h
    have b := (identify_iff k [e] h.1).mp h
    cases k with
    | zero => exact ⟨rfl,(single_elim b).symm⟩
    | succ k =>
      have z := (single_elim b.1).trans (single_elim b.2).symm
      exact False.elim (Bool.noConfusion (congrArg Prod.snd z))
  rintro ⟨rfl,rfl⟩
  have f : Fits 0 [(0,true)] :=
    fun x h=>single_elim h ▸ (show (true=true ↔ (0:Nat)≤0) from ⟨fun _=>Nat.le_refl _,fun _=>rfl⟩)
  exact (identify_iff 0 _ f).mpr (List.Mem.head [])

theorem unique_needs (k : Nat) (xs : List Entry) (h : Identifies k xs) :
    EvidenceSize k≤xs.length := by
  have b := (identify_iff k xs h.1).mp h
  cases xs with
  | nil =>
    cases k with
    | zero => exact False.elim (List.not_mem_nil b)
    | succ k => exact False.elim (List.not_mem_nil b.1)
  | cons e xs =>
    cases k with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ k =>
      cases xs with
      | nil =>
        exact False.elim (Nat.noConfusion ((one_receipt (k+1) e).mp h).1)
      | cons e xs => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem basis_unique (k : Nat) (xs : List Entry) (h : Identifies k xs) :
    Identifies k (basis xs) :=
  ⟨(basis_exact k xs).mpr h.1,fun j p=>h.2 j ((basis_exact j xs).mp p)⟩

theorem unique_minimum (k : Nat) (xs : List Entry) (h : Identifies k xs) :
    (basis xs).length=EvidenceSize k ∧ Identifies k (basis xs) ∧
      (∀ e, e∈basis xs → e∈xs) := by
  have p := (coincident k xs).mp h
  have r : (basis xs).length=EvidenceSize k := by
    unfold basis
    rw [p.1,p.2]
    cases k <;> rfl
  exact ⟨r,basis_unique k xs h,basis_members xs⟩

theorem conflict_needs (xs : List Entry) (h : ¬∃ k,Fits k xs) : 2≤xs.length := by
  obtain ⟨a,b,x,y,_⟩ := (empty_iff_conflict xs).mp h
  cases xs with
  | nil => exact False.elim (List.not_mem_nil x)
  | cons e xs =>
    cases xs with
    | nil =>
      exact False.elim (Bool.noConfusion (congrArg Prod.snd ((single_elim x).trans (single_elim y).symm)))
    | cons e xs => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem conflict_minimum (xs : List Entry) (h : ¬∃ k,Fits k xs) :
    (basis xs).length=2 ∧ (¬∃ k,Fits k (basis xs)) ∧
      (∀ e, e∈basis xs → e∈xs) := by
  have t : ¬∃ k,Fits k (basis xs) := fun ⟨k,w⟩=>h ⟨k,(basis_exact k xs).mp w⟩
  exact ⟨Nat.le_antisymm (basis_size xs) (conflict_needs _ t),t,basis_members xs⟩

theorem empty_uninformative (k : Nat) : Fits k [] :=
  fun _ z=>False.elim (List.not_mem_nil z)

#print axioms one_receipt
#print axioms unique_needs
#print axioms unique_minimum
#print axioms conflict_needs
#print axioms conflict_minimum
#print axioms empty_uninformative
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
