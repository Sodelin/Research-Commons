import SpikeLadderPermutedClean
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





















namespace Fuel

theorem interpreter_fuel (xs : List Entry) (f a d k : Nat)
    (h : interpret f a d xs = some k) :
    xs.length≤f ∧ ∀ g, xs.length≤g → interpret g a d xs=some k := by
  induction xs generalizing f a d with
  | nil =>
    cases d with
    | zero =>
      have x := ((singleton_only f a [] k).mp h).2
      exact ⟨Nat.zero_le _, fun g _=>(singleton_only g a [] k).mpr ⟨rfl,x⟩⟩
    | succ d =>
      cases f <;> exact False.elim (Option.noConfusion h)
  | cons e xs ih =>
    cases d with
    | zero =>
      have a' := ((singleton_only f a (e::xs) k).mp h).1
      exact False.elim (List.noConfusion a')
    | succ d =>
      cases f with
      | zero => exact False.elim (Option.noConfusion h)
      | succ f =>
        obtain ⟨i,v⟩ := e
        let H := splitHalf d
        let p := a+H.1
        change (if i=p then if v=true then interpret f a H.1 xs
          else interpret f (p+1) H.2 xs else none)=some k at h
        by_cases q : i=p
        · rw [if_pos q] at h
          cases v with
          | true =>
            have t := ih f a H.1 h
            refine ⟨Nat.succ_le_succ t.1,?_⟩
            intro g hg
            cases g with
            | zero => exact False.elim (Nat.not_succ_le_zero _ hg)
            | succ g =>
              change (if i=p then interpret g a H.1 xs else none)=some k
              rw [if_pos q]
              exact t.2 g (Nat.le_of_succ_le_succ hg)
          | false =>
            have t := ih f (p+1) H.2 h
            refine ⟨Nat.succ_le_succ t.1,?_⟩
            intro g hg
            cases g with
            | zero => exact False.elim (Nat.not_succ_le_zero _ hg)
            | succ g =>
              change (if i=p then interpret g (p+1) H.2 xs else none)=some k
              rw [if_pos q]
              exact t.2 g (Nat.le_of_succ_le_succ hg)
        rw [if_neg q] at h
        exact False.elim (Option.noConfusion h)

def interpretExact (a d : Nat) (xs : List Entry) : Option Nat :=
  interpret xs.length a d xs

theorem exists_fuel (a d : Nat) (xs : List Entry) (k : Nat) :
    interpretExact a d xs=some k ↔ ∃ f, interpret f a d xs=some k :=
  ⟨fun h=>⟨xs.length,h⟩,fun ⟨f,h⟩=>(interpreter_fuel xs f a d k h).2 _ (Nat.le_refl _)⟩

theorem exact_minimal (a d : Nat) (xs : List Entry) (k : Nat)
    (h : interpretExact a d xs=some k) (f : Nat) :
    interpret f a d xs=some k ↔ xs.length≤f :=
  ⟨fun t=>(interpreter_fuel xs f a d k t).1,
   fun t=>(interpreter_fuel xs xs.length a d k h).2 f t⟩

def certifyExact (c : Segment L) (a d : Nat) (xs : List Entry)
    (w : c.Wins (a+d)) (lo : ∀ j, j<a → ¬c.Wins j) (s : c.SoundEntries xs) :
    Option {k : Nat // a≤k ∧ k≤a+d ∧ c.First k} :=
  c.certifyTranscript xs.length a d xs w lo s

#print axioms interpreter_fuel
#print axioms exists_fuel
#print axioms exact_minimal
#print axioms certifyExact
end Fuel
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
