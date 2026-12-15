import SpikeLadderPermuteClean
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




















private theorem no_key (p : Nat) (xs : List Entry) (h : p∉xs.map Prod.fst) :
    collect (picks p) xs=[] := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨i,v⟩ := e
    have q : i≠p := fun e=>h (e ▸ List.Mem.head _)
    rw [collect]
    have n : picks p (i,v)=none := by
      unfold picks
      exact if_neg q
    rw [n]
    exact ih (fun z=>h (List.Mem.tail i z))

theorem accepts_permutation (f a d : Nat) (xs ys : List Entry) (k : Nat)
    (parsed : interpret f a d ys=some k) (p : xs.Perm ys) (distinct : (ys.map Prod.fst).Nodup) :
    reorder f a d xs=some ys := by
  induction f generalizing a d xs ys with
  | zero =>
    cases d with
    | zero =>
      have s := (singleton_only 0 a ys k).mp parsed
      have x := (perm_nil (s.1 ▸ p))
      rw [x,s.1]
      rfl
    | succ d => exact False.elim (Option.noConfusion parsed)
  | succ f ih =>
    cases d with
    | zero =>
      have s := (singleton_only (f+1) a ys k).mp parsed
      have x := (perm_nil (s.1 ▸ p))
      rw [x,s.1]
      rfl
    | succ d =>
      cases ys with
      | nil => exact False.elim (Option.noConfusion parsed)
      | cons e ys =>
        obtain ⟨i,v⟩ := e
        let H := splitHalf d
        let pivot := a+H.1
        change (if i=pivot then if v=true then interpret f a H.1 ys
          else interpret f (pivot+1) H.2 ys else none)=some k at parsed
        by_cases q : i=pivot
        · rw [if_pos q] at parsed
          have headfree : i∉ys.map Prod.fst := by
            cases distinct with
            | cons n _ => exact fun h=>n i h rfl
          have h := pull_permuted pivot v xs ys (q ▸ p) (no_key _ _ (q ▸ headfree))
          obtain ⟨rest,retrieved,pr⟩ := h
          have tailDistinct : (ys.map Prod.fst).Nodup := by
            cases distinct with
            | cons _ h => exact h
          rw [reorder,retrieved]
          cases v with
          | false =>
            have z := ih (pivot+1) H.2 rest ys parsed pr tailDistinct
            change (match reorder f (pivot+1) H.2 rest with
              | none => none
              | some out => some ((pivot,false)::out))=some ((i,false)::ys)
            rw [z,q]
          | true =>
            have z := ih a H.1 rest ys parsed pr tailDistinct
            change (match reorder f a H.1 rest with
              | none => none
              | some out => some ((pivot,true)::out))=some ((i,true)::ys)
            rw [z,q]
        rw [if_neg q] at parsed
        exact False.elim (Option.noConfusion parsed)

private theorem raw_keys (flag : Nat → Bool) (f a d : Nat) :
    (raw flag f a d).map Prod.fst=(logged flag f a d).2 := by
  unfold raw
  induction (logged flag f a d).2 with
  | nil => rfl
  | cons i t ih => exact congrArg (List.cons i) ih

theorem honest_permutations (flag : Nat → Bool) (f a d : Nat) (xs : List Entry)
    (fuel : d≤f) (h : xs.Perm (raw flag f a d)) :
    reorder f a d xs=some (raw flag f a d) :=
  accepts_permutation f a d xs _ _ (honest_gen flag f a d fuel) h
    ((raw_keys flag f a d).symm ▸ probe_nodup flag f a d)

#print axioms accepts_permutation
#print axioms honest_permutations
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
