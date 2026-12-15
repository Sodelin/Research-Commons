import SpikeCutoffAssessment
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



def lowerReceipt : Nat → List Entry
  | 0 => []
  | i+1 => [(i,false)]
def upperReceipt : Option Nat → List Entry
  | none => []
  | some i => [(i,true)]

def basis (xs : List Entry) : List Entry :=
  lowerReceipt (Lower xs) ++ upperReceipt (Upper xs)

private theorem mem_split {x y : Entry} {xs : List Entry} (h : x ∈ y::xs) :
    x=y ∨ x∈xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem member_append {e : Entry} {xs ys : List Entry} :
    e∈xs++ys ↔ e∈xs ∨ e∈ys := by
  induction xs with
  | nil => exact ⟨Or.inr, fun h=>h.elim (fun q=>False.elim (List.not_mem_nil q)) id⟩
  | cons x xs ih =>
    constructor
    · intro m
      exact (mem_split m).elim (fun p=>.inl (p.symm ▸ List.Mem.head xs))
        (fun q=>(ih.mp q).elim (fun v=>.inl (List.Mem.tail x v)) Or.inr)
    rintro (m|m)
    · exact (mem_split m).elim (fun p=>p.symm ▸ List.Mem.head _)
        (fun q=>List.Mem.tail x (ih.mpr (.inl q)))
    exact List.Mem.tail x (ih.mpr (.inr m))

theorem fits_append (k : Nat) (xs ys : List Entry) :
    Fits k (xs++ys) ↔ Fits k xs ∧ Fits k ys :=
  ⟨fun h=>⟨fun i m=>h i (member_append.mpr (.inl m)),fun i m=>h i (member_append.mpr (.inr m))⟩,
   fun h i m=>(member_append.mp m).elim (h.1 i) (h.2 i)⟩

theorem basis_members (xs : List Entry) (e : Entry) (h : e∈basis xs) : e∈xs := by
  have low : ∀ i, Lower xs=i+1 → (i,false)∈xs := by
    intro i p
    cases lower_read xs with
    | inl z => exact False.elim (Nat.noConfusion (z.symm.trans p))
    | inr w =>
      obtain ⟨j,g,q⟩ := w
      exact Nat.succ.inj (q.symm.trans p) ▸ g
  rcases member_append.mp h with h|h
  · cases z : Lower xs with
    | zero =>
      have a : e∈([] : List Entry) := by
        change e∈lowerReceipt (Lower xs) at h
        rw [z] at h
        exact h
      exact False.elim (List.not_mem_nil a)
    | succ i =>
      change e∈lowerReceipt (Lower xs) at h
      rw [z] at h
      have a := (mem_split h).resolve_right List.not_mem_nil
      exact a.symm ▸ low i z
  cases z : Upper xs with
  | none =>
    change e∈upperReceipt (Upper xs) at h
    rw [z] at h
    exact False.elim (List.not_mem_nil h)
  | some i =>
    change e∈upperReceipt (Upper xs) at h
    rw [z] at h
    exact ((mem_split h).resolve_right List.not_mem_nil).symm ▸ upper_read xs i z

theorem basis_size (xs : List Entry) : (basis xs).length≤2 := by
  unfold basis
  cases Lower xs <;> cases Upper xs <;> first | exact Nat.zero_le _ | exact Nat.le_succ _ | exact Nat.le_refl _

theorem basis_exact (k : Nat) (xs : List Entry) : Fits k (basis xs) ↔ Fits k xs := by
  refine ⟨fun h=>?_,fun h e w=>h e (basis_members xs e w)⟩
  have b := (fits_append k (lowerReceipt (Lower xs)) (upperReceipt (Upper xs))).mp h
  apply (interval_exact k xs).mpr
  constructor
  · cases e : Lower xs with
    | zero => exact Nat.zero_le _
    | succ i =>
      have z : Fits k (lowerReceipt (i+1)) := e ▸ b.1
      exact Nat.lt_of_not_ge (fun h=>Bool.noConfusion ((z _ (List.Mem.head [])).mpr h))
  cases e : Upper xs with
  | none => exact True.intro
  | some i =>
    have z : Fits k (upperReceipt (some i)) := e ▸ b.2
    exact (z _ (List.Mem.head [])).mp rfl

def merge (xs ys : List Entry) : List Entry := basis (basis xs ++ basis ys)

theorem merge_size (xs ys : List Entry) : (merge xs ys).length≤2 := basis_size _
theorem merge_exact (k : Nat) (xs ys : List Entry) :
    Fits k (merge xs ys) ↔ Fits k (xs++ys) := by
  refine (basis_exact k _).trans ((fits_append k _ _).trans ?_)
  exact ⟨fun h=>(fits_append k xs ys).mpr ⟨(basis_exact k xs).mp h.1,(basis_exact k ys).mp h.2⟩,
    fun h=>let q := (fits_append k xs ys).mp h
      ⟨(basis_exact k xs).mpr q.1,(basis_exact k ys).mpr q.2⟩⟩

#print axioms basis_members
#print axioms basis_size
#print axioms basis_exact
#print axioms merge_exact
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
