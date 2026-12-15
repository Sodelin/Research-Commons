import SpikeLadderFuel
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






















namespace UnorderedFuel

theorem pull_length (p : Nat) (xs : List Entry) (v : Bool) (rest : List Entry)
    (h : pull p xs=some (v,rest)) : rest.length+1=xs.length := by
  induction xs generalizing v rest with
  | nil => exact False.elim (Option.noConfusion h)
  | cons e xs ih =>
    obtain ⟨i,b⟩ := e
    by_cases z : i=p
    · rw [pull,if_pos z] at h
      have e := Option.some.inj h
      cases e
      rfl
    rw [pull,if_neg z] at h
    cases e : pull p xs with
    | none =>
      rw [e] at h
      exact False.elim (Option.noConfusion h)
    | some t =>
      obtain ⟨g,tail⟩ := t
      have j := ih g tail e
      rw [e] at h
      have h' := Option.some.inj h
      cases h'
      exact congrArg Nat.succ j

theorem fuel (f a d : Nat) (xs ys : List Entry) (h : reorder f a d xs=some ys) :
    xs.length≤f ∧ ∀ g, xs.length≤g → reorder g a d xs=some ys := by
  induction f generalizing a d xs ys with
  | zero =>
    cases d with
    | zero =>
      cases xs with
      | nil => exact ⟨Nat.le_refl _,fun g _=>by cases g <;> exact h⟩
      | cons => exact False.elim (Option.noConfusion h)
    | succ => exact False.elim (Option.noConfusion h)
  | succ f ih =>
    cases d with
    | zero =>
      cases xs with
      | nil => exact ⟨Nat.zero_le _,fun g _=>by cases g <;> exact h⟩
      | cons => exact False.elim (Option.noConfusion h)
    | succ d =>
      let H := splitHalf d
      let p := a+H.1
      change (match pull p xs with
        | none => none
        | some (v,rest) =>
          match (if v=true then reorder f a H.1 rest else reorder f (p+1) H.2 rest) with
          | none => none
          | some out => some ((p,v)::out))=some ys at h
      cases z : pull p xs with
      | none =>
        rw [z] at h
        exact False.elim (Option.noConfusion h)
      | some b =>
        obtain ⟨v,rest⟩ := b
        have s := pull_length p xs v rest z
        rw [z] at h
        let q := if v=true then a else p+1
        let t := if v=true then H.1 else H.2
        have select (g : Nat) :
            (if v=true then reorder g a H.1 rest else reorder g (p+1) H.2 rest)=reorder g q t rest := by
          cases v <;> rfl
        change (match (if v=true then reorder f a H.1 rest else reorder f (p+1) H.2 rest) with
          | none => none
          | some out => some ((p,v)::out))=some ys at h
        rw [select f] at h
        cases e : reorder f q t rest with
        | none =>
          rw [e] at h
          exact False.elim (Option.noConfusion h)
        | some out =>
          have j := ih q t rest out e
          refine ⟨s ▸ Nat.succ_le_succ j.1,?_⟩
          intro g gh
          cases g with
          | zero => exact False.elim (Nat.not_succ_le_zero _ (s.symm ▸ gh))
          | succ g =>
            have u := j.2 g (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq s) gh))
            change (match pull p xs with
              | none => none
              | some (v,rest) =>
                match (if v=true then reorder g a H.1 rest else reorder g (p+1) H.2 rest) with
                | none => none
                | some out => some ((p,v)::out))=some ys
            rw [z]
            change (match (if v=true then reorder g a H.1 rest else reorder g (p+1) H.2 rest) with
              | none => none
              | some out => some ((p,v)::out))=some ys
            rw [select g,u]
            rw [e] at h
            exact h

def reorderExact (a d : Nat) (xs : List Entry) := reorder xs.length a d xs

theorem minimal (a d : Nat) (xs ys : List Entry) (h : reorderExact a d xs=some ys) (f : Nat) :
    reorder f a d xs=some ys ↔ xs.length≤f :=
  ⟨fun t=>(fuel f a d xs ys t).1,fun t=>(fuel xs.length a d xs ys h).2 f t⟩

theorem independent (a d : Nat) (xs ys : List Entry) :
    reorderExact a d xs=some ys ↔ ∃ f, reorder f a d xs=some ys :=
  ⟨fun h=>⟨xs.length,h⟩,fun ⟨f,h⟩=>(fuel f a d xs ys h).2 _ (Nat.le_refl _)⟩

def certifyExact (c : Segment L) (a d : Nat) (xs : List Entry)
    (w : c.Wins (a+d)) (lo : ∀ j, j<a → ¬c.Wins j) (s : c.SoundEntries xs) :
    Option {k : Nat // a≤k ∧ k≤a+d ∧ c.First k} :=
  c.certifyUnordered xs.length a d xs w lo s

#print axioms pull_length
#print axioms fuel
#print axioms minimal
#print axioms independent
#print axioms certifyExact
end UnorderedFuel
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
