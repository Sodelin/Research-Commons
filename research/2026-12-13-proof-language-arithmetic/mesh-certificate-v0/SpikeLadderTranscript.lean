import SpikeLadderReplay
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















abbrev Entry := Nat × Bool

/-- Deterministic list replay. Fuel exhaustion at a nonsingleton
    interval, missing records, incorrect pivots, and extra records reject. -/
def interpret : Nat → Nat → Nat → List Entry → Option Nat
  | _, a, 0, [] => some a
  | _, _, 0, _::_ => none
  | 0, _, _+1, _ => none
  | _+1, _, _+1, [] => none
  | f+1, a, d+1, (i,v)::xs =>
    let h := splitHalf d
    let p := a+h.1
    if i=p then
      if v then interpret f a h.1 xs else interpret f (p+1) h.2 xs
    else none

def SoundEntries (c : Segment L) : List Entry → Prop
  | [] => True
  | (i,v)::xs => (v=true ↔ c.Wins i) ∧ SoundEntries c xs

theorem interpret_sound (f a d : Nat) (xs : List Entry) (k : Nat)
    (h : interpret f a d xs = some k) (w : c.Wins (a+d))
    (lo : ∀ j, j<a → ¬c.Wins j) (s : c.SoundEntries xs) :
    a≤k ∧ k≤a+d ∧ c.First k := by
  induction f generalizing a d xs with
  | zero =>
    cases d with
    | zero =>
      cases xs with
      | nil =>
        have e : a=k := Option.some.inj h
        exact e ▸ ⟨Nat.le_refl _,Nat.le_refl _,w,lo⟩
      | cons => exact False.elim (Option.noConfusion h)
    | succ d => exact False.elim (Option.noConfusion h)
  | succ f ih =>
    cases d with
    | zero =>
      cases xs with
      | nil =>
        have e : a=k := Option.some.inj h
        exact e ▸ ⟨Nat.le_refl _,Nat.le_refl _,w,lo⟩
      | cons => exact False.elim (Option.noConfusion h)
    | succ d =>
      cases xs with
      | nil => exact False.elim (Option.noConfusion h)
      | cons e xs =>
        obtain ⟨i,v⟩ := e
        let H := splitHalf d
        let p := a+H.1
        have hs : H.1+H.2=d := split_sum d
        have l : H.1≤d := hs ▸ Nat.le_add_right _ _
        have top : p≤a+(d+1) := Nat.add_le_add_left (Nat.le_succ_of_le l) a
        have eq : p+1+H.2=a+(d+1) := by
          change a+H.1+1+H.2=a+(d+1)
          rw [Nat.add_assoc a H.1 1,Nat.add_assoc a (H.1+1) H.2,
            Nat.add_right_comm H.1 1 H.2,hs]
        change (if i=p then if v=true then interpret f a H.1 xs
          else interpret f (p+1) H.2 xs else none) = some k at h
        by_cases c₀ : i=p
        · rw [if_pos c₀] at h
          have test : v=true ↔ c.Wins p := c₀ ▸ s.1
          cases v with
          | true =>
            have z := ih a H.1 xs h (test.mp rfl) lo s.2
            exact ⟨z.1,Nat.le_trans z.2.1 top,z.2.2⟩
          | false =>
            have z := ih (p+1) H.2 xs h (eq.symm ▸ w)
              (fun j q e=>Bool.noConfusion (test.mpr (c.strict_persists (Nat.le_of_lt_succ q) e))) s.2
            exact ⟨Nat.le_trans (Nat.le_add_right a H.1) (Nat.le_trans (Nat.le_succ _) z.1),
              eq ▸ z.2.1,z.2.2⟩
        rw [if_neg c₀] at h
        exact False.elim (Option.noConfusion h)

theorem singleton_only (f a : Nat) (xs : List Entry) (k : Nat) :
    interpret f a 0 xs = some k ↔ xs=[] ∧ k=a := by
  cases f <;> cases xs
  all_goals
    first
    | exact ⟨fun h=>⟨rfl,(Option.some.inj h).symm⟩,fun h=>congrArg some h.2.symm⟩
    | exact ⟨fun h=>False.elim (Option.noConfusion h),fun h=>False.elim (List.noConfusion h.1)⟩

def certifyTranscript (f a d : Nat) (xs : List Entry)
    (w : c.Wins (a+d)) (lo : ∀ j, j<a → ¬c.Wins j) (s : c.SoundEntries xs) :
    Option {k : Nat // a≤k ∧ k≤a+d ∧ c.First k} :=
  match h : interpret f a d xs with
  | none => none
  | some k => some ⟨k,c.interpret_sound f a d xs k h w lo s⟩

#print axioms interpret_sound
#print axioms singleton_only
#print axioms certifyTranscript
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
