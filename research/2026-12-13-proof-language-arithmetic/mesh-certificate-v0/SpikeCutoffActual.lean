import SpikeCutoffTriage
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





private theorem sound_mem (c : Segment L) {xs : List Entry} (h : c.SoundEntries xs)
    {i : Nat} {b : Bool} (m : (i,b)∈xs) : b=true ↔ c.Wins i := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons z xs ih =>
    obtain ⟨j,w⟩ := z
    have aux {z e : Entry} {xs : List Entry} (m : z∈e::xs) : z=e ∨ z∈xs := by
      cases m with
      | head => exact .inl rfl
      | tail _ h => exact .inr h
    refine (aux m).elim ?_ (fun p=>ih h.2 p)
    intro p
    have e := Prod.mk.inj p
    rw [e.1,e.2]
    exact h.1


theorem actual_boundary (c : Segment L) (xs : List Entry) (s : c.SoundEntries xs) (k : Nat)
    (b : Boundary k xs) : c.First k := by
  cases k with
  | zero => exact c.first_zero.mpr ((sound_mem c s b).mp rfl)
  | succ k =>
    exact (c.first_succ k).mpr
      ⟨(sound_mem c s b.1).mp rfl,fun w=>Bool.noConfusion ((sound_mem c s b.2).mpr w)⟩

theorem exact_actual (c : Segment L) (xs : List Entry) (s : c.SoundEntries xs)
    (k : Nat) (h : Identifies k xs) :
    c.First k ∧ c.Optimal k (c.K k) ∧ cutCount (c.keep k)=k+1 := by
  have a := actual_boundary c xs s k ((identify_iff k xs h.1).mp h)
  have q := (c.strict_exact k).mp a.1
  exact ⟨a,(c.keep_optimal k).mpr ((c.keep_iff k).mp (CutHost.asymm q)),c.keep_count k⟩

#print axioms actual_boundary
#print axioms exact_actual
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
