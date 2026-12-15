import SpikeLadderUniqueProbes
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


















def pull (p : Nat) : List Entry → Option (Bool × List Entry)
  | [] => none
  | (i,v)::xs =>
    if i=p then some (v,xs) else
      match pull p xs with
      | none => none
      | some (w,rest) => some (w,(i,v)::rest)

theorem pull_sound (p : Nat) (xs : List Entry) (v : Bool) (rest : List Entry)
    (e : pull p xs = some (v,rest)) (s : c.SoundEntries xs) :
    (v=true ↔ c.Wins p) ∧ c.SoundEntries rest := by
  induction xs generalizing v rest with
  | nil => exact False.elim (Option.noConfusion e)
  | cons z xs ih =>
    obtain ⟨i,w⟩ := z
    by_cases q : i=p
    · rw [pull,if_pos q] at e
      have h := Option.some.inj e
      cases h
      exact ⟨q ▸ s.1,s.2⟩
    rw [pull,if_neg q] at e
    cases k : pull p xs with
    | none =>
      rw [k] at e
      exact False.elim (Option.noConfusion e)
    | some t =>
      obtain ⟨z,ys⟩ := t
      rw [k] at e
      have m := ih z ys k s.2
      have h := Option.some.inj e
      cases h
      exact ⟨m.1,s.1,m.2⟩

def reorder : Nat → Nat → Nat → List Entry → Option (List Entry)
  | _, _, 0, [] => some []
  | _, _, 0, _::_ => none
  | 0, _, _+1, _ => none
  | f+1, a, d+1, xs =>
    let H := splitHalf d
    let p := a+H.1
    match pull p xs with
    | none => none
    | some (v,rest) =>
      let z := if v then reorder f a H.1 rest else reorder f (p+1) H.2 rest
      match z with
      | none => none
      | some out => some ((p,v)::out)

theorem reorder_sound (f a d : Nat) (xs ys : List Entry)
    (e : reorder f a d xs = some ys) (s : c.SoundEntries xs) :
    c.SoundEntries ys ∧ ∃ k, interpret f a d ys = some k := by
  induction f generalizing a d xs ys with
  | zero =>
    cases d with
    | zero =>
      cases xs with
      | nil =>
        have q : [] = ys := Option.some.inj e
        cases q
        exact ⟨True.intro,a,rfl⟩
      | cons => exact False.elim (Option.noConfusion e)
    | succ => exact False.elim (Option.noConfusion e)
  | succ f ih =>
    cases d with
    | zero =>
      cases xs with
      | nil =>
        have q : [] = ys := Option.some.inj e
        cases q
        exact ⟨True.intro,a,rfl⟩
      | cons => exact False.elim (Option.noConfusion e)
    | succ d =>
      let H := splitHalf d
      let p := a+H.1
      change (match pull p xs with
        | none => none
        | some (v,rest) =>
          match (if v=true then reorder f a H.1 rest else reorder f (p+1) H.2 rest) with
          | none => none
          | some out => some ((p,v)::out)) = some ys at e
      cases h : pull p xs with
      | none =>
        rw [h] at e
        exact False.elim (Option.noConfusion e)
      | some z =>
        obtain ⟨v,rest⟩ := z
        have q := c.pull_sound p xs v rest h s
        rw [h] at e
        cases v with
        | false =>
          change (match reorder f (p+1) H.2 rest with
            | none => none
            | some out => some ((p,false)::out))=some ys at e
          cases e₂ : reorder f (p+1) H.2 rest with
          | none =>
            rw [e₂] at e
            exact False.elim (Option.noConfusion e)
          | some out =>
            rw [e₂] at e
            have z := Option.some.inj e
            cases z
            obtain ⟨w,k,t⟩ := ih (p+1) H.2 rest out e₂ q.2
            exact ⟨⟨q.1,w⟩,k,by
              change (if p=p then interpret f (p+1) H.2 out else none)=some k
              rw [if_pos rfl]
              exact t⟩
        | true =>
          change (match reorder f a H.1 rest with
            | none => none
            | some out => some ((p,true)::out))=some ys at e
          cases e₂ : reorder f a H.1 rest with
          | none =>
            rw [e₂] at e
            exact False.elim (Option.noConfusion e)
          | some out =>
            rw [e₂] at e
            have z := Option.some.inj e
            cases z
            obtain ⟨w,k,t⟩ := ih a H.1 rest out e₂ q.2
            exact ⟨⟨q.1,w⟩,k,by
              change (if p=p then interpret f a H.1 out else none)=some k
              rw [if_pos rfl]
              exact t⟩

def certifyUnordered (f a d : Nat) (xs : List Entry)
    (w : c.Wins (a+d)) (lo : ∀ j, j<a → ¬c.Wins j) (s : c.SoundEntries xs) :
    Option {k : Nat // a≤k ∧ k≤a+d ∧ c.First k} :=
  match h : reorder f a d xs with
  | none => none
  | some ys => c.certifyTranscript f a d ys w lo (c.reorder_sound f a d xs ys h s).1

#print axioms pull_sound
#print axioms reorder_sound
#print axioms certifyUnordered
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
